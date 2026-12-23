import OMAStatements.S_mo_81205
open Algebra renaming adjoin → 𝓚,subset_adjoin → 𝔟,adjoin_le → 𝔫,toModule → 𝕾,algebraMap_eq_smul_one → 𝕿,HasGoingDown → 𝖀
open Complex renaming ext → 𝓪,mul_re → 𝔲,mul_im → 𝔳,add_re → 𝔴,add_im → 𝔵,zero_re → 𝕸,zero_im → 𝕹,re → 𝕺,one_re → 𝕻,one_im → 𝕼,im → 𝕽
open Finset renaming range → 𝒲,sum_congr → 𝒷,mem_range → 𝒿,mem_insert → 𝓅,mem_insert_of_mem → 𝓋,induction_on → 𝓍,mem_insert_self → 𝓏,sum_eq_single → 𝓔,mem_image → 𝓖,sum_eq_zero → 𝓗,mem_univ → 𝓥,sum_mul → 𝓨,mem_biUnion → 𝓩,prod_congr → 𝓭,mem_powersetCard → 𝓯,mem_image_of_mem → 𝓰,single_le_sum → 𝓴,subset_univ → 𝓹,sum_insert → 𝓼,not_nonempty_iff_eq_empty → 𝓿,univ → 𝔁,mul_sum → 𝔇,mem_coe → 𝔈,not_nonempty_empty → 𝔎,mem_singleton_self → 𝔏,mem_of_mem_erase → 𝔚,sum_add_distrib → 𝔜,ne_of_mem_erase → 𝔞,mem_singleton → 𝔣,add_sum_erase → 𝔤,sum_ite_eq' → 𝔩,prod_insert → 𝔪,sum_subset → 𝔮,sum_ite_eq → 𝔯,range_mono → 𝔰,card_map → 𝔱,univ_nonempty → 𝖁,sum_range_succ → 𝖂,sum_pair → 𝖃,sum_neg_distrib → 𝖄,sum_map → 𝖅,sum_lt_sum_of_nonempty → 𝖆,sum_fin_eq_sum_range → 𝖇,sum_empty → 𝖈,sum_const → 𝖉,sum_comm → 𝖊,prod_subset → 𝖋,prod_pow_eq_pow_sum → 𝖌,prod_pair → 𝖍,prod_mul_distrib → 𝖎,prod_map → 𝖏,prod_eq_zero_iff → 𝖐,prod_eq_zero → 𝖑,prod_bij → 𝖒,powersetCard → 𝖓,notMem_empty → 𝖔,iInf_insert → 𝖕,ext_iff → 𝖖,card_powersetCard → 𝖗,card_eq_two → 𝖘
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝓊,antidiagonal → 𝔬
open Function renaming Surjective → 𝓆,Injective → 𝓈,comp_apply → 𝕷
open Multiset renaming esymm → 𝔃,mem_toFinset → 𝔙,mem_map → 𝔧,map_map → 𝔨,sum_eq_zero → 𝕰,prod_eq_zero_iff → 𝕱,mem_powersetCard → 𝕲,map_coe → 𝕳,length_toList → 𝕴,coe_toList → 𝕵,card_le_card → 𝕶
open MvPolynomial renaming homogeneousComponent → 𝒜,coeff → 𝒞,monomial → 𝒢,aeval → 𝒥,map → 𝒦,eval → 𝒩,homogeneousComponent_isHomogeneous → 𝒪,C → 𝒬,X → 𝒯,sum_homogeneousComponent → 𝒱,mem_support_iff → 𝒳,homogeneousComponent_eq_self → 𝒵,aeval_C → 𝒶,homogeneousComponent_eq_zero → 𝒸,homogeneousComponent_of_mem → 𝒹,aeval_X → 𝒻,induction_on → 𝒾,isHomogeneous_monomial → 𝓀,isHomogeneous_X → 𝓁,eval_X → 𝓂,notMem_support_iff → 𝓉,coeff_map → 𝓌,map_surjective → 𝓎,monomial_mul → 𝓑,eval_C → 𝓒,isHomogeneous_zero → 𝓘,eval_eq' → 𝓙,isHomogeneous_C → 𝓢,map_X → 𝓣,finSuccEquiv → 𝓦,coeff_C_mul → 𝓧,coeff_homogeneousComponent → 𝓮,homogeneousSubmodule → 𝓲,coeff_monomial → 𝓺,C_mul_monomial → 𝓻,smul_monomial → 𝓽,smul_eq_C_mul → 𝓾,monomial_eq → 𝔀,coeff_zero → 𝔂,coeff_sum → 𝔅,map_map → 𝔊,map_id → 𝔍,map_C → 𝔓,esymm → 𝔔,support_nonempty → 𝕀,rename_X → 𝕁,rename_C → 𝕂,rename → 𝕃,isEmptyRingEquiv → 𝕄,homogeneousComponent_zero → 𝕆,ext → 𝕊,eval_eq_eval_mv_eval' → 𝕌,esymmAlgHom_surjective → 𝕍,esymmAlgHom_apply → 𝕎,algHom_ext → 𝕏,aeval_esymm_eq_multiset_esymm → 𝕐,X_pow_eq_monomial → 𝕒
open MvPolynomial.IsHomogeneous renaming sum → 𝓇,prod → 𝔡
open Nat renaming ne_of_gt → 𝔥,eq_zero_of_le_zero → 𝔦,zero_le → 𝔭,find_spec → 𝔹,find_min → 𝔾,find → 𝕯
open Polynomial renaming eval → 𝒰,C → 𝒴,X → 𝒽,coeff_C_mul → 𝓃,finsetSum_coeff → 𝓐,eval_map → 𝓓,prod_multiset_X_sub_C_of_monic_of_roots_card_eq → 𝓛,coeff_map → 𝓜,aeval_def → 𝓠,map_X → 𝓫,map_C → 𝓬,mem_roots → 𝓱,map_sub → 𝓳,eval_X → 𝓵,eval_C → 𝓶,aeval → 𝓸,monic_X_sub_C → 𝔄,coeff_X_pow → 𝔉,eval_prod → 𝔐,coeff_one → 𝔑,coeff_mul → 𝔒,map_prod → 𝔖,eval_sub → 𝔗,eval_mul → 𝔘,map_pow → 𝔛,Monic → 𝔢,natDegree_prod_of_monic → 𝕘,natDegree_map_eq_of_injective → 𝕙,natDegree_le_iff_coeff_eq_zero → 𝕚,natDegree_X_sub_C → 𝕛,monic_prod_of_monic → 𝕜,map_sum → 𝕝,map_mul → 𝕞,map_add → 𝕟,leadingCoeff_map_of_injective → 𝕠,leadingCoeff → 𝕡,le_natDegree_of_ne_zero → 𝕢,ext → 𝕣,eval_pow → 𝕤,eval_finsetSum → 𝕥,eq_one_of_monic_natDegree_zero → 𝕦,coeff_zero → 𝕧,coeff_eq_zero_of_natDegree_lt → 𝕨,coeff_add → 𝕩,coeff_X → 𝕪,coeff_C → 𝕫,aeval_algebraMap_apply → 𝕬,aeval_X → 𝕭,aeval_C → 𝕮
open Set renaming range → 𝓷
open Set.Finite renaming subset → 𝕔,pi → 𝕕,mem_toFinset → 𝕖,image → 𝕗


namespace Mo81205Proof

open OMA.S_mo_81205 Polynomial


section ComplexSubfield

lemma imaginaryUnit_sq (H : Type*) [Field H] :
    (imaginaryUnit H : AlgebraicClosure H) ^ 2 = -1 :=
  Classical.choose_spec
    (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure H) (Nat.zero_lt_succ 1))

lemma imaginaryUnit_mul_self (H : Type*) [Field H] :
    (imaginaryUnit H : AlgebraicClosure H) * imaginaryUnit H = -1 := by
  simpa [sq] using imaginaryUnit_sq H

lemma sum_sq_ne_zero {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    {a b : H} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  rcases h with ha0 | hb0
  · exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha0) hb)
  · exact ne_of_gt (add_pos_of_nonneg_of_pos ha (sq_pos_of_ne_zero hb0))

lemma pair_eq_iff {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    {a₁ b₁ a₂ b₂ : H} :
    algebraMap H (AlgebraicClosure H) a₁ +
        algebraMap H (AlgebraicClosure H) b₁ * imaginaryUnit H =
      algebraMap H (AlgebraicClosure H) a₂ +
        algebraMap H (AlgebraicClosure H) b₂ * imaginaryUnit H ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    by_cases hb : b₁ = b₂
    · subst hb
      have ha : algebraMap H (AlgebraicClosure H) a₁ = algebraMap H (AlgebraicClosure H) a₂ :=
        add_right_cancel h
      exact ⟨(algebraMap H (AlgebraicClosure H)).injective ha, rfl⟩
    · exfalso
      have h1 : algebraMap H (AlgebraicClosure H) (a₁ - a₂) =
          algebraMap H (AlgebraicClosure H) (b₂ - b₁) * imaginaryUnit H := by
        rw [map_sub, map_sub]
        linear_combination h
      have h2 : algebraMap H (AlgebraicClosure H) ((a₁ - a₂) ^ 2) =
          algebraMap H (AlgebraicClosure H) (-((b₂ - b₁) ^ 2)) := by
        rw [map_pow, map_neg, map_pow, h1, mul_pow, imaginaryUnit_sq]
        ring
      have h3 : (a₁ - a₂) ^ 2 = -((b₂ - b₁) ^ 2) :=
        (algebraMap H (AlgebraicClosure H)).injective h2
      have hpos : 0 < (b₂ - b₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hb))
      linarith [sq_nonneg (a₁ - a₂)]
  · rintro ⟨rfl, rfl⟩; rfl

def complexSubfield (H : Type*) [Field H] [LinearOrder H] [IsStrictOrderedRing H] :
    Subfield (AlgebraicClosure H) where
  carrier := {w | ∃ a b : H, w = algebraMap H (AlgebraicClosure H) a +
    algebraMap H (AlgebraicClosure H) b * imaginaryUnit H}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [map_add]; ring
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    simp only [map_neg]; ring
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    have hi : imaginaryUnit H * imaginaryUnit H = -1 := imaginaryUnit_mul_self H
    simp only [map_sub, map_add, map_mul]
    linear_combination (algebraMap H (AlgebraicClosure H) b₁ *
      algebraMap H (AlgebraicClosure H) b₂) * hi
  inv_mem' := by
    rintro w ⟨a, b, rfl⟩
    by_cases h : a = 0 ∧ b = 0
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨0, 0, by simp⟩
    · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hd : a ^ 2 + b ^ 2 ≠ 0 := sum_sq_ne_zero hne
      refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
      have hi : imaginaryUnit H ^ 2 = -1 := imaginaryUnit_sq H
      set dK := algebraMap H (AlgebraicClosure H) (a ^ 2 + b ^ 2)
      have hdd : dK ≠ 0 := (map_ne_zero (algebraMap H (AlgebraicClosure H))).mpr hd
      have hmul : (algebraMap H (AlgebraicClosure H) a +
            algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
          (algebraMap H (AlgebraicClosure H) (a / (a ^ 2 + b ^ 2)) +
            algebraMap H (AlgebraicClosure H) (-b / (a ^ 2 + b ^ 2)) * imaginaryUnit H) = 1 := by
        rw [map_div₀, map_div₀, map_neg]
        have hd_eq : dK = algebraMap H (AlgebraicClosure H) a ^ 2 +
            algebraMap H (AlgebraicClosure H) b ^ 2 := by
          simp [dK]
        have h1 : (algebraMap H (AlgebraicClosure H) a +
              algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
            (algebraMap H (AlgebraicClosure H) a +
              -(algebraMap H (AlgebraicClosure H) b) * imaginaryUnit H) = dK := by
          rw [hd_eq]
          linear_combination -(algebraMap H (AlgebraicClosure H) b ^ 2) * hi
        calc (algebraMap H (AlgebraicClosure H) a +
                algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
              (algebraMap H (AlgebraicClosure H) a / dK +
                -(algebraMap H (AlgebraicClosure H) b) / dK * imaginaryUnit H)
            = ((algebraMap H (AlgebraicClosure H) a +
                algebraMap H (AlgebraicClosure H) b * imaginaryUnit H) *
              (algebraMap H (AlgebraicClosure H) a +
                -(algebraMap H (AlgebraicClosure H) b) * imaginaryUnit H)) / dK := by ring
          _ = dK / dK := by rw [h1]
          _ = 1 := div_self hdd
      exact (eq_inv_of_mul_eq_one_right hmul).symm

lemma mem_complexSubfield_of_algebraMap {H : Type*} [Field H] [LinearOrder H]
    [IsStrictOrderedRing H] (a : H) :
    algebraMap H (AlgebraicClosure H) a ∈ complexSubfield H :=
  ⟨a, 0, by simp⟩

lemma e_mono {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) : Monotone e :=
  OrderHomClass.monotone e

lemma e_strictMono {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) : StrictMono e :=
  (e_mono e).strictMono_of_injective (RingHom.injective e.toRingHom)

lemma e_le_iff {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {x y : ℝ} : e x ≤ e y ↔ x ≤ y :=
  (e_strictMono e).le_iff_le

lemma e_pos {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {x : ℝ} (hx : 0 < x) : 0 < e x := by
  simpa using e_strictMono e hx

lemma abs_e {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) (x : ℝ) : |e x| = e |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using e_mono e h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using e_mono e h), map_neg]

noncomputable def stReal {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) (a : H) : ℝ :=
  sSup {r : ℝ | e r ≤ a}

lemma stReal_spec {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {a : H} {M : ℝ} (hM : |a| ≤ e M) :
    ∀ ε : ℝ, 0 < ε → |a - e (stReal e a)| < e ε := by
  have hne : {r : ℝ | e r ≤ a}.Nonempty := by
    refine ⟨-M, ?_⟩
    change e (-M) ≤ a
    rw [map_neg]
    exact neg_le_of_abs_le hM
  have hbdd : BddAbove {r : ℝ | e r ≤ a} := by
    refine ⟨M, fun r hr => ?_⟩
    have : e r ≤ e M := hr.trans (le_of_abs_le hM)
    exact (e_le_iff e).mp this
  intro ε hε
  rw [abs_lt]
  constructor
  · have hlt : stReal e a - ε < stReal e a := by linarith
    obtain ⟨r, hr_mem, hr_gt⟩ := exists_lt_of_lt_csSup hne hlt
    have h1 : e (stReal e a - ε) < e r := e_strictMono e hr_gt
    rw [map_sub] at h1
    linarith [show e r ≤ a from hr_mem]
  · have hnot : stReal e a + ε ∉ {r : ℝ | e r ≤ a} := by
      intro hmem
      have hle : stReal e a + ε ≤ stReal e a := le_csSup hbdd hmem
      linarith
    have hlt : a < e (stReal e a + ε) := lt_of_not_ge hnot
    rw [map_add] at hlt
    linarith

lemma stReal_unique {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {a : H} {r₁ r₂ : ℝ}
    (h1 : ∀ ε : ℝ, 0 < ε → |a - e r₁| < e ε)
    (h2 : ∀ ε : ℝ, 0 < ε → |a - e r₂| < e ε) : r₁ = r₂ := by
  by_contra hne
  have hpos : 0 < |r₁ - r₂| / 2 := by
    have : 0 < |r₁ - r₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  have k1 := h1 _ hpos
  have k2 := h2 _ hpos
  have htri : |e r₁ - e r₂| < e (|r₁ - r₂| / 2) + e (|r₁ - r₂| / 2) := by
    have : e r₁ - e r₂ = (a - e r₂) - (a - e r₁) := by ring
    rw [this]
    calc |(a - e r₂) - (a - e r₁)| ≤ |a - e r₂| + |a - e r₁| := abs_sub _ _
      _ < e (|r₁ - r₂| / 2) + e (|r₁ - r₂| / 2) := add_lt_add k2 k1
  have hsum : e (|r₁ - r₂| / 2) + e (|r₁ - r₂| / 2) = e |r₁ - r₂| := by
    rw [← map_add]; congr 1; ring
  rw [hsum, ← map_sub, abs_e] at htri
  exact lt_irrefl _ htri

lemma stReal_eq_of_spec {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H]
    (e : ℝ →+*o H) {a : H} {M : ℝ} (hM : |a| ≤ e M) {r : ℝ}
    (hr : ∀ ε : ℝ, 0 < ε → |a - e r| < e ε) : stReal e a = r :=
  stReal_unique e (stReal_spec e hM) hr

end ComplexSubfield

section RealClosedClosure

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]


lemma exists_sq_eq_in_complexSubfield {w : (AlgebraicClosure H)} (hw : w ∈ complexSubfield H) :
    ∃ z ∈ complexSubfield H, z ^ 2 = w := by
  rcases hw with ⟨a, b, rfl⟩
  have hsum : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  obtain ⟨r0, hr0⟩ := IsRealClosed.exists_eq_pow_of_nonneg hsum (n := 2) (by norm_num)
  set r := |r0|
  have hr_nonneg : 0 ≤ r := abs_nonneg r0
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := by
    simp only [r, sq_abs, ← hr0]
  have ha_le_r : |a| ≤ r := by
    have h1 : |a| ^ 2 ≤ r ^ 2 := by
      rw [sq_abs, hr_sq]
      linarith [sq_nonneg b]
    nlinarith [abs_nonneg a]
  have h1 : 0 ≤ (r + a) / 2 := by
    have := neg_abs_le a
    linarith
  have h2 : 0 ≤ (r - a) / 2 := by
    have := le_abs_self a
    linarith
  obtain ⟨u0, hu0⟩ := IsRealClosed.exists_eq_pow_of_nonneg h1 (n := 2) (by norm_num)
  obtain ⟨v0, hv0⟩ := IsRealClosed.exists_eq_pow_of_nonneg h2 (n := 2) (by norm_num)
  set u := |u0|
  set v := |v0|
  have hu_sq : u ^ 2 = (r + a) / 2 := by simp [u, sq_abs, ← hu0]
  have hv_sq : v ^ 2 = (r - a) / 2 := by simp [v, sq_abs, ← hv0]
  have huv_sq : (2 * u * v) ^ 2 = b ^ 2 := by
    have : (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
    rw [this, hu_sq, hv_sq]
    nlinarith [hr_sq]
  have h2uv_nonneg : 0 ≤ 2 * u * v := by positivity
  have h2uv : 2 * u * v = |b| := by
    have h3 : (2 * u * v) ^ 2 = |b| ^ 2 := by rw [huv_sq, sq_abs]
    nlinarith [abs_nonneg b]
  set v' := if 0 ≤ b then v else -v
  have hv'_sq : v' ^ 2 = v ^ 2 := by
    dsimp only [v']
    split_ifs <;> simp
  have h2uv' : 2 * u * v' = b := by
    dsimp only [v']
    split_ifs with hb
    · rw [h2uv, abs_of_nonneg hb]
    · have hb' : b < 0 := lt_of_not_ge hb
      linarith [abs_of_neg hb']
  refine ⟨algebraMap H (AlgebraicClosure H) u + algebraMap H (AlgebraicClosure H) v' * (imaginaryUnit H), ⟨u, v', rfl⟩, ?_⟩
  have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) ^ 2 = -1 := imaginaryUnit_sq H
  have hre : u ^ 2 - v' ^ 2 = a := by linarith [hu_sq, hv_sq, hv'_sq]
  have him : 2 * u * v' = b := h2uv'
  calc (algebraMap H (AlgebraicClosure H) u + algebraMap H (AlgebraicClosure H) v' * (imaginaryUnit H)) ^ 2
      = algebraMap H (AlgebraicClosure H) (u ^ 2 - v' ^ 2) + algebraMap H (AlgebraicClosure H) (2 * u * v') * (imaginaryUnit H) := by
        simp only [map_sub, map_pow, map_mul, map_ofNat]
        linear_combination (algebraMap H (AlgebraicClosure H) v' ^ 2) * hi
    _ = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) := by rw [hre, him]

lemma mem_complexSubfield_of_quadratic {p q α : (AlgebraicClosure H)}
    (hp : p ∈ complexSubfield H) (hq : q ∈ complexSubfield H)
    (hα : α ^ 2 + p * α + q = 0) : α ∈ complexSubfield H := by
  have hdisc : (p / 2) ^ 2 - q ∈ complexSubfield H :=
    sub_mem (pow_mem (div_mem hp (ofNat_mem (complexSubfield H) 2)) 2) hq
  obtain ⟨δ, hδ, hδsq⟩ := exists_sq_eq_in_complexSubfield hdisc
  have hfac : (α + p / 2 - δ) * (α + p / 2 + δ) = 0 := by
    linear_combination hα - hδsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have : α = δ - p / 2 := by linear_combination h1
    rw [this]; exact sub_mem hδ (div_mem hp (ofNat_mem (complexSubfield H) 2))
  · have : α = -δ - p / 2 := by linear_combination h2
    rw [this]; exact sub_mem (neg_mem hδ) (div_mem hp (ofNat_mem (complexSubfield H) 2))

lemma nat_choose_two_not_dvd {k d : ℕ} (h1 : 2 ^ (k + 1) ∣ d) (h2 : ¬ 2 ^ (k + 2) ∣ d) :
    ¬ 2 ^ (k + 1) ∣ d.choose 2 := by
  rcases h1 with ⟨m, rfl⟩
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | hodd
    · exfalso; apply h2
      refine ⟨r, ?_⟩
      ring
    · exact hodd
  have hchoose : (2 ^ (k + 1) * m).choose 2 = 2 ^ k * (m * (2 ^ (k + 1) * m - 1)) := by
    rw [Nat.choose_two_right]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow]
    have : 2 * 2 ^ k * m * (2 * 2 ^ k * m - 1) = 2 * (2 ^ k * (m * (2 * 2 ^ k * m - 1))) := by ring
    rw [this, Nat.mul_div_right _ (by norm_num)]
  rw [hchoose]
  intro hdvd
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
  rw [hpow] at hdvd
  have h2dvd : 2 ∣ m * (2 ^ (k + 1) * m - 1) :=
    (mul_dvd_mul_iff_left (by positivity : 2 ^ k ≠ 0)).mp hdvd
  have hodd2 : Odd (2 ^ (k + 1) * m - 1) := by
    have hm_pos : 0 < m := by rcases hm_odd with ⟨r, rfl⟩; omega
    have heven : Even (2 ^ (k + 1) * m) := by
      refine ⟨2 ^ k * m, ?_⟩; ring
    rcases heven with ⟨t, ht⟩
    have htpos : 1 ≤ t := by
      have : 0 < 2 ^ (k + 1) * m := by positivity
      omega
    refine ⟨t - 1, ?_⟩; omega
  have hprod_odd : Odd (m * (2 ^ (k + 1) * m - 1)) := hm_odd.mul hodd2
  exact Nat.not_even_iff_odd.mpr hprod_odd (even_iff_two_dvd.mpr h2dvd)

lemma exists_root_in_complexSubfield :
    ∀ k : ℕ, ∀ f : H[X], f.Monic → f.natDegree ≠ 0 → ¬ 2 ^ (k + 1) ∣ f.natDegree →
      ∃ α ∈ complexSubfield H, aeval α f = 0 := by
  intro k
  induction k with
  | zero =>
    intro f _ _ hnd
    have hodd : Odd f.natDegree := Nat.odd_iff.mpr (by
      have : ¬ 2 ∣ f.natDegree := by simpa using hnd
      omega)
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
    refine ⟨algebraMap H (AlgebraicClosure H) r, mem_complexSubfield_of_algebraMap r, ?_⟩
    simp [𝕬                                , hr.eq_zero]
  | succ k ih =>
    intro f hf hdeg hnd
    by_cases hprev : ¬ 2 ^ (k + 1) ∣ f.natDegree
    · exact ih f hf hdeg hprev
    push Not at hprev
    set d := f.natDegree
    have hfm : (f.map (algebraMap H (AlgebraicClosure H))).Monic := hf.map _
    have hsplits : (f.map (algebraMap H (AlgebraicClosure H))).Splits := IsAlgClosed.splits _
    have hcard : (f.map (algebraMap H (AlgebraicClosure H))).roots.card = d := by
      rw [hsplits.natDegree_eq_card_roots.symm, hf.natDegree_map]
    let rootsList := (f.map (algebraMap H (AlgebraicClosure H))).roots.toList
    have hlen : rootsList.length = d := by
      rw [𝕴                     , hcard]
    let α : Fin d → (AlgebraicClosure H) := fun j => rootsList.get (j.cast hlen.symm)
    have hroots_eq : (f.map (algebraMap H (AlgebraicClosure H))).roots = (𝔁           : Finset (Fin d)).val.map α := by
      have h1 : (f.map (algebraMap H (AlgebraicClosure H))).roots = (rootsList : Multiset (AlgebraicClosure H)) :=
        (𝕵                   _).symm
      rw [h1]
      have h2 : List.ofFn α = rootsList := by
        apply List.ext_getElem
        · simp [hlen]
        · intro n hn1 hn2
          simp [α]
      have h3 : (𝔁           : Finset (Fin d)).val.map α = (List.ofFn α : Multiset (AlgebraicClosure H)) := by
        have huniv : (𝔁           : Finset (Fin d)).val = (List.finRange d : Multiset (Fin d)) := rfl
        rw [huniv, 𝕳               , List.ofFn_eq_map]
      rw [h3, h2]
    have hf_prod : f.map (algebraMap H (AlgebraicClosure H)) = ∏ j : Fin d, (X - C (α j)) := by
      have hp := 𝓛                                                          hfm
        (by rw [hcard, hf.natDegree_map])
      rw [← hp, hroots_eq, 𝔨               ]
      rfl
    have hesymm_mem : ∀ r : ℕ, 𝒥                  α (𝔔                  (Fin d) H r) ∈
        (algebraMap H (AlgebraicClosure H)).range := by
      intro r
      rw [𝕐                                         , ← hroots_eq]
      by_cases hr : r ≤ d
      · have hcoeff := (f.map (algebraMap H (AlgebraicClosure H))).coeff_eq_esymm_roots_of_splits hsplits
          (k := d - r) (by rw [hf.natDegree_map]; omega)
        rw [hf.natDegree_map, 𝓜                   , hfm.leadingCoeff, one_mul,
          Nat.sub_sub_self hr] at hcoeff
        refine ⟨(-1) ^ r * f.coeff (d - r), ?_⟩
        rw [map_mul, map_pow, map_neg, map_one, hcoeff]
        have : (-1 : (AlgebraicClosure H)) ^ r * ((-1 : (AlgebraicClosure H)) ^ r * 𝔃              (f.map (algebraMap H (AlgebraicClosure H))).roots r) =
            𝔃              (f.map (algebraMap H (AlgebraicClosure H))).roots r := by
          rw [← mul_assoc, ← mul_pow]; simp
        exact this
      · refine ⟨0, ?_⟩
        rw [map_zero, 𝔃             ]
        symm
        apply 𝕰                   
        intro x hx
        rw [𝔧               ] at hx
        rcases hx with ⟨t, ht, _⟩
        rw [𝕲                        ] at ht
        have := 𝕶                     ht.1
        omega
    let pairs := 𝖓                   2 (𝔁           : Finset (Fin d))
    have hstep : ∀ c : H, ∃ s ∈ pairs,
        (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c * (∏ j ∈ s, α j) ∈ complexSubfield H := by
      intro c
      let Pc : (MvPolynomial (Fin d) H)[X] :=
        ∏ s ∈ pairs, (𝒽            - 𝒴           
          ((∑ j ∈ s, 𝒯              j) + 𝒬              c * (∏ j ∈ s, 𝒯              j)))
      have hPc_monic : Pc.Monic :=
        𝕜                              _ _ (fun _ _ => 𝔄                        _)
      have hPc_deg : Pc.natDegree = d.choose 2 := by
        rw [𝕘                                  _ _ (fun _ _ => 𝔄                        _)]
        have h1 : ∀ s ∈ pairs, (𝒽            - 𝒴           
            ((∑ j ∈ s, 𝒯              j) + 𝒬              c * (∏ j ∈ s, 𝒯              j))).natDegree = 1 :=
          fun _ _ => 𝕛                            _
        rw [𝒷                rfl h1, 𝖉               , smul_eq_mul, mul_one]
        simp [pairs, 𝖗                       ]
      have hPc_symm : ∀ m : ℕ, (Pc.coeff m).IsSymmetric := by
        intro m σ
        have hmap : Pc.map (𝕃                   σ).toRingHom = Pc := by
          simp only [Pc, 𝔖                  , 𝓳                 , 𝓫               ,
            𝓬               ]
          refine 𝖒               (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
          · intro s hs
            rw [𝓯                      ] at hs ⊢
            exact ⟨𝓹                  _, by rw [𝔱              , hs.2]⟩
          · intro s₁ _ s₂ _ h
            ext x
            have := 𝖖.mp              h (σ x)
            simpa using this
          · intro s hs
            refine ⟨s.map σ.symm.toEmbedding, ?_, ?_⟩
            · rw [𝓯                      ] at hs ⊢
              exact ⟨𝓹                  _, by rw [𝔱              , hs.2]⟩
            · ext x; simp
          · intro s _
            congr 2
            simp only [map_add, map_mul, map_sum, map_prod, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, 𝕁                    , 𝕂                    ,
              𝖅             , 𝖏              ]
            rfl
        have := congr_arg (fun p => p.coeff m) hmap
        simpa [𝓜                   ] using this
      have hcoeff_mem : ∀ m : ℕ, 𝒥                  α (Pc.coeff m) ∈ (algebraMap H (AlgebraicClosure H)).range := by
        intro m
        obtain ⟨q, hq⟩ := 𝕍                                   (σ := Fin d) (R := H) (n := d)
          (by simp) ⟨Pc.coeff m, hPc_symm m⟩
        have hq' : Pc.coeff m = 𝒥                  (fun i : Fin d =>
            𝔔                  (Fin d) H (i.1 + 1)) q := by
          have := congr_arg Subtype.val hq
          simpa [𝕎                             ] using this.symm
        rw [hq']
        clear hq hq'
        induction q using 𝒾                         with
        | C a =>
          rw [𝒶                   , AlgHom.commutes]
          exact ⟨a, rfl⟩
        | add p₁ p₂ ih₁ ih₂ =>
          simp only [map_add]
          exact add_mem ih₁ ih₂
        | mul_X p j ihp =>
          simp only [map_mul, 𝒻                   ]
          exact mul_mem ihp (hesymm_mem (j.1 + 1))
      choose coeffH hcoeffH using hcoeff_mem
      let gc : H[X] := ∑ m ∈ 𝒲            (Pc.natDegree + 1),
        𝒴            (coeffH m) * 𝒽            ^ m
      have hgc_map : gc.map (algebraMap H (AlgebraicClosure H)) = Pc.map (𝒥                  α).toRingHom := by
        ext m
        simp only [gc, 𝕝                 , 𝕞                 , 𝓬               ,
          𝔛                 , 𝓫               , 𝓐                         ,
          𝓃                     , 𝔉                     , mul_ite, mul_one, mul_zero,
          𝓜                   ]
        rw [𝔯                 (𝒲            (Pc.natDegree + 1)) m]
        split_ifs with hm
        · exact hcoeffH m
        · rw [𝒿               ] at hm
          rw [𝕨                                        (by omega), map_zero]
      have hgc_monic : gc.Monic := by
        rw [𝔢               ]
        apply (algebraMap H (AlgebraicClosure H)).injective
        rw [map_one, ← 𝕠                                        (algebraMap H (AlgebraicClosure H)).injective,
          hgc_map]
        exact (hPc_monic.map _).leadingCoeff
      have hgc_deg : gc.natDegree = d.choose 2 := by
        rw [← 𝕙                                        (algebraMap H (AlgebraicClosure H)).injective,
          hgc_map, hPc_monic.natDegree_map, hPc_deg]
      have hdeg_pos : d.choose 2 ≠ 0 := by
        have hd2 : 2 ≤ d := by
          have h2 : 2 ≤ 2 ^ (k + 1) := by
            calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rcases hprev with ⟨m, hm⟩
          have : 0 < m := by
            by_contra hm0; simp at hm0; rw [hm0, mul_zero] at hm; exact hdeg hm
          nlinarith
        exact ne_of_gt (Nat.choose_pos hd2)
      obtain ⟨β, hβS, hβroot⟩ := ih gc hgc_monic (by rw [hgc_deg]; exact hdeg_pos)
        (by rw [hgc_deg]; exact nat_choose_two_not_dvd hprev hnd)
      have hβroot' : 𝒰               β (Pc.map (𝒥                  α).toRingHom) = 0 := by
        rw [← hgc_map, 𝓓                  , ← 𝓠                   ]
        exact hβroot
      simp only [Pc, 𝔖                  , 𝓳                 , 𝓫               , 𝓬               ,
        𝔐                   , 𝔗                  , 𝓵                , 𝓶                ,
        𝖐                      ] at hβroot'
      obtain ⟨s, hs, hsub⟩ := hβroot'
      have heq : β = (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c * (∏ j ∈ s, α j) := by
        have := sub_eq_zero.mp hsub
        simpa [RingHom.coe_coe, map_add, map_mul, map_sum, map_prod] using this
      exact ⟨s, hs, heq ▸ hβS⟩
    choose fpair hfpair_mem hfpair_val using hstep
    let g : H → pairs := fun c => ⟨fpair c, hfpair_mem c⟩
    obtain ⟨c₁, c₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
    have hs_eq : fpair c₁ = fpair c₂ := congr_arg Subtype.val heq
    set s := fpair c₁
    have hs_mem : s ∈ pairs := hfpair_mem c₁
    have h1 : (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₁ * (∏ j ∈ s, α j) ∈ complexSubfield H :=
      hfpair_val c₁
    have h2 : (∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₂ * (∏ j ∈ s, α j) ∈ complexSubfield H :=
      hs_eq ▸ hfpair_val c₂
    have hdiff : algebraMap H (AlgebraicClosure H) (c₁ - c₂) * (∏ j ∈ s, α j) ∈ complexSubfield H := by
      have : algebraMap H (AlgebraicClosure H) (c₁ - c₂) * (∏ j ∈ s, α j) =
          ((∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₁ * (∏ j ∈ s, α j)) -
          ((∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₂ * (∏ j ∈ s, α j)) := by
        rw [map_sub]; ring
      rw [this]
      exact sub_mem h1 h2
    have hprod_mem : ∏ j ∈ s, α j ∈ complexSubfield H := by
      have hne' : algebraMap H (AlgebraicClosure H) (c₁ - c₂) ≠ 0 :=
        (map_ne_zero (algebraMap H (AlgebraicClosure H))).mpr (sub_ne_zero.mpr hne)
      have : ∏ j ∈ s, α j = (algebraMap H (AlgebraicClosure H) (c₁ - c₂))⁻¹ *
          (algebraMap H (AlgebraicClosure H) (c₁ - c₂) * ∏ j ∈ s, α j) := by
        rw [inv_mul_cancel_left₀ hne']
      rw [this]
      exact mul_mem (inv_mem (mem_complexSubfield_of_algebraMap _)) hdiff
    have hsum_mem : ∑ j ∈ s, α j ∈ complexSubfield H := by
      have : ∑ j ∈ s, α j = ((∑ j ∈ s, α j) + algebraMap H (AlgebraicClosure H) c₁ * ∏ j ∈ s, α j) -
          algebraMap H (AlgebraicClosure H) c₁ * ∏ j ∈ s, α j := by ring
      rw [this]
      exact sub_mem h1 (mul_mem (mem_complexSubfield_of_algebraMap _) hprod_mem)
    rw [𝓯                      ] at hs_mem
    obtain ⟨j₁, j₂, hjne, hs2⟩ := 𝖘.mp                  hs_mem.2
    rw [hs2, 𝖃               hjne] at hsum_mem
    rw [hs2, 𝖍                hjne] at hprod_mem
    have hα₁_mem : α j₁ ∈ complexSubfield H := by
      apply mem_complexSubfield_of_quadratic (p := -(α j₁ + α j₂)) (q := α j₁ * α j₂)
        (neg_mem hsum_mem) hprod_mem
      ring
    refine ⟨α j₁, hα₁_mem, ?_⟩
    rw [𝓠                   , ← 𝓓                  , hf_prod, 𝔐                   ]
    exact 𝖑                   (𝓥               j₁) (by simp)

lemma eq_add_mul_imaginaryUnit (w : (AlgebraicClosure H)) :
    ∃ a b : H, w = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) := by
  have hint : IsIntegral H w := (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
  set f := minpoly H w
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_irred : Irreducible f := minpoly.irreducible hint
  have hf_deg : f.natDegree ≠ 0 := ne_of_gt (minpoly.natDegree_pos hint)
  have hnd : ¬ 2 ^ (f.natDegree + 1) ∣ f.natDegree := by
    intro hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hf_deg) hdvd
    have hlt : f.natDegree < 2 ^ (f.natDegree + 1) :=
      lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    omega
  obtain ⟨β, ⟨a, b, rfl⟩, hβ⟩ := exists_root_in_complexSubfield f.natDegree f hf_monic hf_deg hnd
  let q : H[X] := (X - C a) ^ 2 + C (b ^ 2)
  have hq_map : q.map (algebraMap H (AlgebraicClosure H)) =
      (X - C (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H))) *
      (X - C (algebraMap H (AlgebraicClosure H) a - algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H))) := by
    have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) ^ 2 = -1 := imaginaryUnit_sq H
    simp only [q, 𝕟                 , 𝔛                 , 𝓳                 , 𝓫               ,
      𝓬               , map_add, map_sub, map_pow]
    have hC : C (algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) ^ 2 = - C (algebraMap H (AlgebraicClosure H) b) ^ 2 := by
      rw [← map_pow, mul_pow, hi, mul_neg_one, map_neg, map_pow]
    linear_combination hC
  have hq_root : aeval (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) q = 0 := by
    rw [𝓠                   , ← 𝓓                  , hq_map]
    simp
  have hfq : f ∣ q := by
    have hmin_eq : minpoly H (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) = f :=
      (minpoly.eq_of_irreducible_of_monic hf_irred hβ hf_monic).symm
    rw [← hmin_eq]
    exact minpoly.dvd H _ hq_root
  have hw_q : aeval w q = 0 := by
    rcases hfq with ⟨r, hr⟩
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  rw [𝓠                   , ← 𝓓                  , hq_map] at hw_q
  simp only [𝔘                  , 𝔗                  , 𝓵                , 𝓶                ,
    mul_eq_zero, sub_eq_zero] at hw_q
  rcases hw_q with rfl | rfl
  · exact ⟨a, b, rfl⟩
  · exact ⟨a, -b, by simp only [map_neg]; ring⟩


noncomputable def reK (w : (AlgebraicClosure H)) : H :=
  (eq_add_mul_imaginaryUnit w).choose

noncomputable def imK (w : (AlgebraicClosure H)) : H :=
  (eq_add_mul_imaginaryUnit w).choose_spec.choose

lemma eq_reK_add_imK (w : (AlgebraicClosure H)) :
    w = algebraMap H (AlgebraicClosure H) (reK w) + algebraMap H (AlgebraicClosure H) (imK w) * (imaginaryUnit H) :=
  (eq_add_mul_imaginaryUnit w).choose_spec.choose_spec

lemma reK_imK_eq {w : (AlgebraicClosure H)} {a b : H}
    (h : w = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) :
    reK w = a ∧ imK w = b :=
  pair_eq_iff.mp ((eq_reK_add_imK w).symm.trans h)

lemma reK_zero : reK (0 : (AlgebraicClosure H)) = 0 := (reK_imK_eq (a := 0) (b := 0) (by simp)).1
lemma imK_zero : imK (0 : (AlgebraicClosure H)) = 0 := (reK_imK_eq (a := 0) (b := 0) (by simp)).2
lemma reK_one : reK (1 : (AlgebraicClosure H)) = 1 := (reK_imK_eq (a := 1) (b := 0) (by simp)).1
lemma imK_one : imK (1 : (AlgebraicClosure H)) = 0 := (reK_imK_eq (a := 1) (b := 0) (by simp)).2

lemma reK_add (w₁ w₂ : (AlgebraicClosure H)) : reK (w₁ + w₂) = reK w₁ + reK w₂ := by
  refine (reK_imK_eq (a := reK w₁ + reK w₂) (b := imK w₁ + imK w₂) ?_).1
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  simp only [map_add]; ring

lemma imK_add (w₁ w₂ : (AlgebraicClosure H)) : imK (w₁ + w₂) = imK w₁ + imK w₂ := by
  refine (reK_imK_eq (a := reK w₁ + reK w₂) (b := imK w₁ + imK w₂) ?_).2
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  simp only [map_add]; ring

lemma reK_neg (w : (AlgebraicClosure H)) : reK (-w) = -reK w := by
  refine (reK_imK_eq (a := -reK w) (b := -imK w) ?_).1
  conv_lhs => rw [eq_reK_add_imK w]
  simp only [map_neg]; ring

lemma imK_neg (w : (AlgebraicClosure H)) : imK (-w) = -imK w := by
  refine (reK_imK_eq (a := -reK w) (b := -imK w) ?_).2
  conv_lhs => rw [eq_reK_add_imK w]
  simp only [map_neg]; ring

lemma reK_mul (w₁ w₂ : (AlgebraicClosure H)) : reK (w₁ * w₂) = reK w₁ * reK w₂ - imK w₁ * imK w₂ := by
  refine (reK_imK_eq (a := reK w₁ * reK w₂ - imK w₁ * imK w₂)
    (b := reK w₁ * imK w₂ + imK w₁ * reK w₂) ?_).1
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) * (imaginaryUnit H) = -1 := imaginaryUnit_mul_self H
  simp only [map_sub, map_add, map_mul]
  linear_combination (algebraMap H (AlgebraicClosure H) (imK w₁) * algebraMap H (AlgebraicClosure H) (imK w₂)) * hi

lemma imK_mul (w₁ w₂ : (AlgebraicClosure H)) : imK (w₁ * w₂) = reK w₁ * imK w₂ + imK w₁ * reK w₂ := by
  refine (reK_imK_eq (a := reK w₁ * reK w₂ - imK w₁ * imK w₂)
    (b := reK w₁ * imK w₂ + imK w₁ * reK w₂) ?_).2
  conv_lhs => rw [eq_reK_add_imK w₁, eq_reK_add_imK w₂]
  have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) * (imaginaryUnit H) = -1 := imaginaryUnit_mul_self H
  simp only [map_sub, map_add, map_mul]
  linear_combination (algebraMap H (AlgebraicClosure H) (imK w₁) * algebraMap H (AlgebraicClosure H) (imK w₂)) * hi

lemma inv_eq_reK_imK (w : (AlgebraicClosure H)) :
    w⁻¹ = algebraMap H (AlgebraicClosure H) (reK w / (reK w ^ 2 + imK w ^ 2)) +
      algebraMap H (AlgebraicClosure H) (-imK w / (reK w ^ 2 + imK w ^ 2)) * (imaginaryUnit H) := by
  by_cases hw : w = 0
  · subst hw; simp [reK_zero, imK_zero]
  · set a := reK w
    set b := imK w
    have hw_eq : w = algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) := eq_reK_add_imK w
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hw
      rw [hw_eq, h.1, h.2]; simp
    have hd : a ^ 2 + b ^ 2 ≠ 0 := sum_sq_ne_zero hne
    have hmul : w * (algebraMap H (AlgebraicClosure H) (a / (a ^ 2 + b ^ 2)) +
        algebraMap H (AlgebraicClosure H) (-b / (a ^ 2 + b ^ 2)) * (imaginaryUnit H)) = 1 := by
      rw [hw_eq]
      have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) ^ 2 = -1 := imaginaryUnit_sq H
      set dK := algebraMap H (AlgebraicClosure H) (a ^ 2 + b ^ 2)
      have hdd : dK ≠ 0 := (map_ne_zero (algebraMap H (AlgebraicClosure H))).mpr hd
      rw [map_div₀, map_div₀, map_neg]
      have h1 : (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) *
          (algebraMap H (AlgebraicClosure H) a + -(algebraMap H (AlgebraicClosure H) b) * (imaginaryUnit H)) = dK := by
        simp only [dK, map_add, map_pow]
        linear_combination -(algebraMap H (AlgebraicClosure H) b ^ 2) * hi
      calc (algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) *
            (algebraMap H (AlgebraicClosure H) a / dK + -(algebraMap H (AlgebraicClosure H) b) / dK * (imaginaryUnit H))
          = ((algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H)) *
            (algebraMap H (AlgebraicClosure H) a + -(algebraMap H (AlgebraicClosure H) b) * (imaginaryUnit H))) / dK := by ring
        _ = dK / dK := by rw [h1]
        _ = 1 := div_self hdd
    exact (eq_inv_of_mul_eq_one_right hmul).symm

lemma reK_inv (w : (AlgebraicClosure H)) : reK w⁻¹ = reK w / (reK w ^ 2 + imK w ^ 2) :=
  (reK_imK_eq (inv_eq_reK_imK w)).1

lemma imK_inv (w : (AlgebraicClosure H)) : imK w⁻¹ = -imK w / (reK w ^ 2 + imK w ^ 2) :=
  (reK_imK_eq (inv_eq_reK_imK w)).2

noncomputable def finiteVal (e : ℝ →+*o H) : ValuationSubring (AlgebraicClosure H) where
  carrier := {w : (AlgebraicClosure H) | ∃ M : ℝ, |reK w| ≤ e M ∧ |imK w| ≤ e M}
  zero_mem' := ⟨0, by simp [reK_zero, imK_zero]⟩
  one_mem' := ⟨1, by simp [reK_one, imK_one]⟩
  add_mem' := by
    rintro w₁ w₂ ⟨M₁, ha₁, hb₁⟩ ⟨M₂, ha₂, hb₂⟩
    refine ⟨M₁ + M₂, ?_, ?_⟩
    · rw [reK_add, map_add]
      exact (abs_add_le _ _).trans (add_le_add ha₁ ha₂)
    · rw [imK_add, map_add]
      exact (abs_add_le _ _).trans (add_le_add hb₁ hb₂)
  neg_mem' := by
    rintro w ⟨M, ha, hb⟩
    exact ⟨M, by rwa [reK_neg, abs_neg], by rwa [imK_neg, abs_neg]⟩
  mul_mem' := by
    rintro w₁ w₂ ⟨M₁, ha₁, hb₁⟩ ⟨M₂, ha₂, hb₂⟩
    have hM₁ : 0 ≤ e M₁ := (abs_nonneg _).trans ha₁
    refine ⟨2 * (M₁ * M₂), ?_, ?_⟩
    · rw [reK_mul]
      have h1 : |reK w₁ * reK w₂ - imK w₁ * imK w₂| ≤
          |reK w₁| * |reK w₂| + |imK w₁| * |imK w₂| := by
        simpa [abs_mul] using abs_sub (reK w₁ * reK w₂) (imK w₁ * imK w₂)
      have h2 : |reK w₁| * |reK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul ha₁ ha₂ (abs_nonneg _) hM₁
      have h3 : |imK w₁| * |imK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul hb₁ hb₂ (abs_nonneg _) hM₁
      calc |reK w₁ * reK w₂ - imK w₁ * imK w₂|
          ≤ e M₁ * e M₂ + e M₁ * e M₂ := h1.trans (add_le_add h2 h3)
        _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
    · rw [imK_mul]
      have h1 : |reK w₁ * imK w₂ + imK w₁ * reK w₂| ≤
          |reK w₁| * |imK w₂| + |imK w₁| * |reK w₂| := by
        simpa [abs_mul] using abs_add_le (reK w₁ * imK w₂) (imK w₁ * reK w₂)
      have h2 : |reK w₁| * |imK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul ha₁ hb₂ (abs_nonneg _) hM₁
      have h3 : |imK w₁| * |reK w₂| ≤ e M₁ * e M₂ :=
        mul_le_mul hb₁ ha₂ (abs_nonneg _) hM₁
      calc |reK w₁ * imK w₂ + imK w₁ * reK w₂|
          ≤ e M₁ * e M₂ + e M₁ * e M₂ := h1.trans (add_le_add h2 h3)
        _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
  mem_or_inv_mem' := by
    intro w
    by_cases h : ∃ M : ℝ, |reK w| ≤ e M ∧ |imK w| ≤ e M
    · exact Or.inl h
    · right
      push Not at h
      have h1 : e 1 < |reK w| ∨ e 1 < |imK w| := by
        by_contra hle
        push Not at hle
        exact not_lt_of_ge hle.2 (h 1 hle.1)
      have hd_gt : 1 < reK w ^ 2 + imK w ^ 2 := by
        rcases h1 with ha | hb
        · rw [map_one] at ha
          have : 1 < |reK w| ^ 2 := by nlinarith [abs_nonneg (reK w)]
          rw [sq_abs] at this
          linarith [sq_nonneg (imK w)]
        · rw [map_one] at hb
          have : 1 < |imK w| ^ 2 := by nlinarith [abs_nonneg (imK w)]
          rw [sq_abs] at this
          linarith [sq_nonneg (reK w)]
      have hd_pos : 0 < reK w ^ 2 + imK w ^ 2 := by linarith
      refine ⟨1, ?_, ?_⟩
      · rw [reK_inv, abs_div, abs_of_pos hd_pos, map_one, div_le_one hd_pos]
        have hsq : |reK w| ^ 2 ≤ reK w ^ 2 + imK w ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg (imK w)]
        nlinarith [abs_nonneg (reK w)]
      · rw [imK_inv, abs_div, abs_neg, abs_of_pos hd_pos, map_one, div_le_one hd_pos]
        have hsq : |imK w| ^ 2 ≤ reK w ^ 2 + imK w ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg (reK w)]
        nlinarith [abs_nonneg (imK w)]

noncomputable def stHom (e : ℝ →+*o H) : finiteVal e →+* ℂ where
  toFun w := ⟨stReal e (reK w.1), stReal e (imK w.1)⟩
  map_one' := by
    apply 𝓪          
    · simp only [OneMemClass.coe_one, reK_one, 𝕻             ]
      exact stReal_eq_of_spec e (M := 1) (by simp) fun ε hε => by
        rw [map_one, sub_self, abs_zero]; exact e_pos e hε
    · simp only [OneMemClass.coe_one, imK_one, 𝕼             ]
      exact stReal_eq_of_spec e (M := 0) (by simp) fun ε hε => by
        rw [map_zero, sub_self, abs_zero]; exact e_pos e hε
  map_zero' := by
    apply 𝓪          
    · simp only [ZeroMemClass.coe_zero, reK_zero, 𝕸              ]
      exact stReal_eq_of_spec e (M := 0) (by simp) fun ε hε => by
        rw [map_zero, sub_self, abs_zero]; exact e_pos e hε
    · simp only [ZeroMemClass.coe_zero, imK_zero, 𝕹              ]
      exact stReal_eq_of_spec e (M := 0) (by simp) fun ε hε => by
        rw [map_zero, sub_self, abs_zero]; exact e_pos e hε
  map_add' := by
    intro w₁ w₂
    rcases w₁.2 with ⟨M₁, ha₁, hb₁⟩
    rcases w₂.2 with ⟨M₂, ha₂, hb₂⟩
    have hadd_coe : ((w₁ + w₂ : finiteVal e) : (AlgebraicClosure H)) = (w₁ : (AlgebraicClosure H)) + (w₂ : (AlgebraicClosure H)) := rfl
    apply 𝓪          
    · simp only [hadd_coe, reK_add, 𝔴             ]
      apply stReal_eq_of_spec e (M := M₁ + M₂)
        (by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add ha₁ ha₂))
      intro ε hε
      have h1 := stReal_spec e ha₁ (ε / 2) (by linarith)
      have h2 := stReal_spec e ha₂ (ε / 2) (by linarith)
      rw [map_add]
      have : reK w₁.1 + reK w₂.1 - (e (stReal e (reK w₁.1)) + e (stReal e (reK w₂.1))) =
          (reK w₁.1 - e (stReal e (reK w₁.1))) + (reK w₂.1 - e (stReal e (reK w₂.1))) := by ring
      rw [this]
      calc |(reK w₁.1 - e (stReal e (reK w₁.1))) + (reK w₂.1 - e (stReal e (reK w₂.1)))|
          ≤ |reK w₁.1 - e (stReal e (reK w₁.1))| + |reK w₂.1 - e (stReal e (reK w₂.1))| :=
            abs_add_le _ _
        _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
        _ = e ε := by rw [← map_add]; congr 1; ring
    · simp only [hadd_coe, imK_add, 𝔵             ]
      apply stReal_eq_of_spec e (M := M₁ + M₂)
        (by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add hb₁ hb₂))
      intro ε hε
      have h1 := stReal_spec e hb₁ (ε / 2) (by linarith)
      have h2 := stReal_spec e hb₂ (ε / 2) (by linarith)
      rw [map_add]
      have : imK w₁.1 + imK w₂.1 - (e (stReal e (imK w₁.1)) + e (stReal e (imK w₂.1))) =
          (imK w₁.1 - e (stReal e (imK w₁.1))) + (imK w₂.1 - e (stReal e (imK w₂.1))) := by ring
      rw [this]
      calc |(imK w₁.1 - e (stReal e (imK w₁.1))) + (imK w₂.1 - e (stReal e (imK w₂.1)))|
          ≤ |imK w₁.1 - e (stReal e (imK w₁.1))| + |imK w₂.1 - e (stReal e (imK w₂.1))| :=
            abs_add_le _ _
        _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
        _ = e ε := by rw [← map_add]; congr 1; ring
  map_mul' := by
    intro w₁ w₂
    rcases w₁.2 with ⟨M₁, ha₁, hb₁⟩
    rcases w₂.2 with ⟨M₂, ha₂, hb₂⟩
    have hmul_coe : ((w₁ * w₂ : finiteVal e) : (AlgebraicClosure H)) = (w₁ : (AlgebraicClosure H)) * (w₂ : (AlgebraicClosure H)) := rfl
    have hmul_aux : ∀ {x y : H} {Mx My : ℝ}, |x| ≤ e Mx → |y| ≤ e My →
        ∀ ε : ℝ, 0 < ε → |x * y - e (stReal e x * stReal e y)| < e ε := by
      intro x y Mx My hx hy ε hε
      set rx := stReal e x
      set ry := stReal e y
      set B : ℝ := max (|rx| + 1) (max My 1)
      have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_of_le_right (le_max_right _ _))
      have hrx_le : |rx| < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hMy_le : My ≤ B := le_max_of_le_right (le_max_left _ _)
      have hyB : |y| ≤ e B := hy.trans (e_mono e hMy_le)
      have hδ_pos : 0 < ε / (2 * B) := div_pos hε (by linarith)
      have hdx := stReal_spec e hx (ε / (2 * B)) hδ_pos
      have hdy := stReal_spec e hy (ε / (2 * B)) hδ_pos
      have hsplit : x * y - e (rx * ry) = (x - e rx) * y + e rx * (y - e ry) := by
        rw [map_mul]; ring
      rw [hsplit]
      have ht1 : |(x - e rx) * y| < e (ε / 2) := by
        rw [abs_mul]
        have heB_pos : 0 < e B := e_pos e hB_pos
        calc |x - e rx| * |y| ≤ |x - e rx| * e B :=
              mul_le_mul_of_nonneg_left hyB (abs_nonneg _)
          _ < e (ε / (2 * B)) * e B := mul_lt_mul_of_pos_right hdx heB_pos
          _ = e (ε / 2) := by rw [← map_mul]; congr 1; field_simp [ne_of_gt hB_pos]
      have ht2 : |e rx * (y - e ry)| < e (ε / 2) := by
        rw [abs_mul]
        have herx_le : |e rx| ≤ e B := by
          rw [abs_e]
          exact e_mono e (le_of_lt hrx_le)
        have heB_pos : 0 < e B := e_pos e hB_pos
        calc |e rx| * |y - e ry| ≤ e B * |y - e ry| :=
              mul_le_mul_of_nonneg_right herx_le (abs_nonneg _)
          _ < e B * e (ε / (2 * B)) := mul_lt_mul_of_pos_left hdy heB_pos
          _ = e (ε / 2) := by rw [← map_mul]; congr 1; field_simp [ne_of_gt hB_pos]
      calc |(x - e rx) * y + e rx * (y - e ry)|
          ≤ |(x - e rx) * y| + |e rx * (y - e ry)| := abs_add_le _ _
        _ < e (ε / 2) + e (ε / 2) := add_lt_add ht1 ht2
        _ = e ε := by rw [← map_add]; congr 1; ring
    have hM₁ : 0 ≤ e M₁ := (abs_nonneg _).trans ha₁
    apply 𝓪          
    · simp only [hmul_coe, reK_mul, 𝔲             ]
      apply stReal_eq_of_spec e (M := 2 * (M₁ * M₂))
      · have h1 : |reK w₁.1 * reK w₂.1 - imK w₁.1 * imK w₂.1| ≤
            |reK w₁.1| * |reK w₂.1| + |imK w₁.1| * |imK w₂.1| := by
          simpa [abs_mul] using abs_sub (reK w₁.1 * reK w₂.1) (imK w₁.1 * imK w₂.1)
        calc |reK w₁.1 * reK w₂.1 - imK w₁.1 * imK w₂.1|
            ≤ e M₁ * e M₂ + e M₁ * e M₂ :=
              h1.trans (add_le_add (mul_le_mul ha₁ ha₂ (abs_nonneg _) hM₁)
                (mul_le_mul hb₁ hb₂ (abs_nonneg _) hM₁))
          _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
      · intro ε hε
        have h1 := hmul_aux ha₁ ha₂ (ε / 2) (by linarith)
        have h2 := hmul_aux hb₁ hb₂ (ε / 2) (by linarith)
        rw [map_sub]
        have : reK w₁.1 * reK w₂.1 - imK w₁.1 * imK w₂.1 -
            (e (stReal e (reK w₁.1) * stReal e (reK w₂.1)) -
              e (stReal e (imK w₁.1) * stReal e (imK w₂.1))) =
            (reK w₁.1 * reK w₂.1 - e (stReal e (reK w₁.1) * stReal e (reK w₂.1))) -
            (imK w₁.1 * imK w₂.1 - e (stReal e (imK w₁.1) * stReal e (imK w₂.1))) := by ring
        rw [this]
        calc _ ≤ |reK w₁.1 * reK w₂.1 - e (stReal e (reK w₁.1) * stReal e (reK w₂.1))| +
                 |imK w₁.1 * imK w₂.1 - e (stReal e (imK w₁.1) * stReal e (imK w₂.1))| :=
               abs_sub _ _
          _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
          _ = e ε := by rw [← map_add]; congr 1; ring
    · simp only [hmul_coe, imK_mul, 𝔳             ]
      apply stReal_eq_of_spec e (M := 2 * (M₁ * M₂))
      · have h1 : |reK w₁.1 * imK w₂.1 + imK w₁.1 * reK w₂.1| ≤
            |reK w₁.1| * |imK w₂.1| + |imK w₁.1| * |reK w₂.1| := by
          simpa [abs_mul] using abs_add_le (reK w₁.1 * imK w₂.1) (imK w₁.1 * reK w₂.1)
        calc |reK w₁.1 * imK w₂.1 + imK w₁.1 * reK w₂.1|
            ≤ e M₁ * e M₂ + e M₁ * e M₂ :=
              h1.trans (add_le_add (mul_le_mul ha₁ hb₂ (abs_nonneg _) hM₁)
                (mul_le_mul hb₁ ha₂ (abs_nonneg _) hM₁))
          _ = e (2 * (M₁ * M₂)) := by simp only [map_mul, map_ofNat]; ring
      · intro ε hε
        have h1 := hmul_aux ha₁ hb₂ (ε / 2) (by linarith)
        have h2 := hmul_aux hb₁ ha₂ (ε / 2) (by linarith)
        rw [map_add]
        have : reK w₁.1 * imK w₂.1 + imK w₁.1 * reK w₂.1 -
            (e (stReal e (reK w₁.1) * stReal e (imK w₂.1)) +
              e (stReal e (imK w₁.1) * stReal e (reK w₂.1))) =
            (reK w₁.1 * imK w₂.1 - e (stReal e (reK w₁.1) * stReal e (imK w₂.1))) +
            (imK w₁.1 * reK w₂.1 - e (stReal e (imK w₁.1) * stReal e (reK w₂.1))) := by ring
        rw [this]
        calc _ ≤ |reK w₁.1 * imK w₂.1 - e (stReal e (reK w₁.1) * stReal e (imK w₂.1))| +
                 |imK w₁.1 * reK w₂.1 - e (stReal e (imK w₁.1) * stReal e (reK w₂.1))| :=
               abs_add_le _ _
          _ < e (ε / 2) + e (ε / 2) := add_lt_add h1 h2
          _ = e ε := by rw [← map_add]; congr 1; ring

noncomputable def embedC (e : ℝ →+*o H) : ℂ →+* finiteVal e where
  toFun z := ⟨algebraMap H (AlgebraicClosure H) (e z.re) + algebraMap H (AlgebraicClosure H) (e z.im) * (imaginaryUnit H), by
    refine ⟨max |z.re| |z.im|, ?_, ?_⟩
    · rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).1, abs_e]
      exact e_mono e (le_max_left _ _)
    · rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).2, abs_e]
      exact e_mono e (le_max_right _ _)⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' z₁ z₂ := by
    apply Subtype.ext
    change algebraMap H (AlgebraicClosure H) (e (z₁ + z₂).re) + algebraMap H (AlgebraicClosure H) (e (z₁ + z₂).im) * (imaginaryUnit H) =
      (algebraMap H (AlgebraicClosure H) (e z₁.re) + algebraMap H (AlgebraicClosure H) (e z₁.im) * (imaginaryUnit H)) +
      (algebraMap H (AlgebraicClosure H) (e z₂.re) + algebraMap H (AlgebraicClosure H) (e z₂.im) * (imaginaryUnit H))
    simp only [𝔴             , 𝔵             , map_add]
    ring
  map_mul' z₁ z₂ := by
    apply Subtype.ext
    change algebraMap H (AlgebraicClosure H) (e (z₁ * z₂).re) + algebraMap H (AlgebraicClosure H) (e (z₁ * z₂).im) * (imaginaryUnit H) =
      (algebraMap H (AlgebraicClosure H) (e z₁.re) + algebraMap H (AlgebraicClosure H) (e z₁.im) * (imaginaryUnit H)) *
      (algebraMap H (AlgebraicClosure H) (e z₂.re) + algebraMap H (AlgebraicClosure H) (e z₂.im) * (imaginaryUnit H))
    have hi : ((imaginaryUnit H) : (AlgebraicClosure H)) * (imaginaryUnit H) = -1 := imaginaryUnit_mul_self H
    simp only [𝔲             , 𝔳             , map_sub, map_add, map_mul]
    linear_combination -(algebraMap H (AlgebraicClosure H) (e z₁.im) * algebraMap H (AlgebraicClosure H) (e z₂.im)) * hi

lemma stHom_embedC (e : ℝ →+*o H) (z : ℂ) : stHom e (embedC e z) = z := by
  apply 𝓪          
  · change stReal e (reK (algebraMap H (AlgebraicClosure H) (e z.re) + algebraMap H (AlgebraicClosure H) (e z.im) * (imaginaryUnit H))) = z.re
    rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).1]
    exact stReal_eq_of_spec e (M := |z.re|) (le_of_eq (abs_e e z.re)) fun ε hε => by
      rw [sub_self, abs_zero]; exact e_pos e hε
  · change stReal e (imK (algebraMap H (AlgebraicClosure H) (e z.re) + algebraMap H (AlgebraicClosure H) (e z.im) * (imaginaryUnit H))) = z.im
    rw [(reK_imK_eq (a := e z.re) (b := e z.im) rfl).2]
    exact stReal_eq_of_spec e (M := |z.im|) (le_of_eq (abs_e e z.im)) fun ε hε => by
      rw [sub_self, abs_zero]; exact e_pos e hε

lemma stHom_surjective (e : ℝ →+*o H) : 𝓆                   (stHom e) :=
  fun z => ⟨embedC e z, stHom_embedC e z⟩

lemma ker_stHom_eq_maximalIdeal (e : ℝ →+*o H) :
    RingHom.ker (stHom e) = IsLocalRing.maximalIdeal (finiteVal e) :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (stHom e) (stHom_surjective e))

lemma infinitesimallyClose_iff (e : ℝ →+*o H) (z : ℂ) (w : (AlgebraicClosure H)) :
    InfinitesimallyClose e z w ↔ ∃ h : w ∈ finiteVal e, stHom e ⟨w, h⟩ = z := by
  constructor
  · rintro ⟨a, b, rfl, hclose⟩
    have hre := (reK_imK_eq (a := a) (b := b) rfl).1
    have him := (reK_imK_eq (a := a) (b := b) rfl).2
    have h1 := hclose 1 (by norm_num)
    have hmem : algebraMap H (AlgebraicClosure H) a + algebraMap H (AlgebraicClosure H) b * (imaginaryUnit H) ∈ finiteVal e := by
      refine ⟨max (|z.re| + 1) (|z.im| + 1), ?_, ?_⟩
      · rw [hre]
        have ha : |a| ≤ |e z.re| + e 1 := by
          have := abs_sub_abs_le_abs_sub a (e z.re)
          linarith [h1.1]
        rw [abs_e, ← map_add] at ha
        exact ha.trans (e_mono e (le_max_left _ _))
      · rw [him]
        have hb : |b| ≤ |e z.im| + e 1 := by
          have := abs_sub_abs_le_abs_sub b (e z.im)
          linarith [h1.2]
        rw [abs_e, ← map_add] at hb
        exact hb.trans (e_mono e (le_max_right _ _))
    refine ⟨hmem, ?_⟩
    rcases hmem with ⟨M, hMa, hMb⟩
    apply 𝓪          
    · exact stReal_eq_of_spec e hMa (fun ε hε => by rw [hre]; exact (hclose ε hε).1)
    · exact stReal_eq_of_spec e hMb (fun ε hε => by rw [him]; exact (hclose ε hε).2)
  · rintro ⟨hmem, hst⟩
    refine ⟨reK w, imK w, eq_reK_add_imK w, ?_⟩
    rcases hmem with ⟨M, hMa, hMb⟩
    have hre_st : stReal e (reK w) = z.re := congr_arg 𝕺          hst
    have him_st : stReal e (imK w) = z.im := congr_arg 𝕽          hst
    intro ε hε
    exact ⟨hre_st ▸ stReal_spec e hMa ε hε, him_st ▸ stReal_spec e hMb ε hε⟩

end RealClosedClosure


section HomogeneousAndNoether

def IsHomogeneousIdeal {σ R : Type*} [CommRing R] (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∀ f ∈ I, ∀ d : ℕ, 𝒜                                 d f ∈ I

lemma homogeneousComponent_map {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d : ℕ) (f : MvPolynomial σ R) :
    𝒜                                 d (𝒦                φ f) =
      𝒦                φ (𝒜                                 d f) := by
  ext m
  rw [𝓮                                      , 𝓌                     ,
    𝓌                     , 𝓮                                      ]
  split_ifs <;> simp

lemma isHomogeneousIdeal_comap {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {I : Ideal (MvPolynomial σ S)} (hI : IsHomogeneousIdeal I) :
    IsHomogeneousIdeal (I.comap (𝒦                φ)) := by
  intro f hf d
  change 𝒦                φ (𝒜                                 d f) ∈ I
  rw [← homogeneousComponent_map]
  exact hI _ hf d

lemma isHomogeneousIdeal_map_of_surjective {σ R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : 𝓆                   φ)
    {I : Ideal (MvPolynomial σ R)} (hI : IsHomogeneousIdeal I) :
    IsHomogeneousIdeal (I.map (𝒦                φ)) := by
  have hsurj : 𝓆                   (𝒦                (σ := σ) φ) :=
    𝓎                           φ hφ
  intro g hg d
  rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hg ⊢
  rcases hg with ⟨f, hf, rfl⟩
  exact ⟨𝒜                                 d f, hI f hf d, (homogeneousComponent_map φ d f).symm⟩

lemma homogeneousComponent_mul_sum {σ R : Type*} [CommRing R]
    (f g : MvPolynomial σ R) (d N : ℕ) (hfN : f.totalDegree ≤ N) (hgN : g.totalDegree ≤ N) :
    𝒜                                 d (f * g) =
      ∑ i ∈ 𝒲            (N + 1), ∑ j ∈ 𝒲            (N + 1),
        if i + j = d then
          𝒜                                 i f * 𝒜                                 j g
        else 0 := by
  have hf_sum : f = ∑ i ∈ 𝒲            (N + 1), 𝒜                                 i f := by
    conv_lhs => rw [← 𝒱                                     f]
    apply 𝔮                 (𝔰                 (by omega))
    intro i _ hi
    rw [𝒿               ] at hi
    exact 𝒸                                         i f (by omega)
  have hg_sum : g = ∑ j ∈ 𝒲            (N + 1), 𝒜                                 j g := by
    conv_lhs => rw [← 𝒱                                     g]
    apply 𝔮                 (𝔰                 (by omega))
    intro j _ hj
    rw [𝒿               ] at hj
    exact 𝒸                                         j g (by omega)
  conv_lhs => rw [hf_sum, hg_sum, 𝓨             ]
  simp only [𝔇             , map_sum]
  refine 𝒷                rfl fun i _ => 𝒷                rfl fun j _ => ?_
  have hhom : (𝒜                                 i f * 𝒜                                 j g).IsHomogeneous (i + j) :=
    (𝒪                                               i f).mul
      (𝒪                                               j g)
  split_ifs with hij
  · subst hij
    exact 𝒵                                         hhom
  · rw [𝒹                                        hhom, if_neg (Ne.symm hij)]

lemma isHomogeneousIdeal_of_mem_minimalPrimes {σ R : Type*} [CommRing R]
    {I P : Ideal (MvPolynomial σ R)} (hI : IsHomogeneousIdeal I) (hP : P ∈ I.minimalPrimes) :
    IsHomogeneousIdeal P := by
  have hP_prime : P.IsPrime := hP.1.1
  have hIP : I ≤ P := hP.1.2
  let Pstar : Ideal (MvPolynomial σ R) :=
    { carrier := {f | ∀ d, 𝒜                                 d f ∈ P}
      zero_mem' := fun d => by simp
      add_mem' := fun hf hg d => by rw [map_add]; exact P.add_mem (hf d) (hg d)
      smul_mem' := fun c f hf d => by
        change 𝒜                                 d (c * f) ∈ P
        set N := max c.totalDegree f.totalDegree
        rw [homogeneousComponent_mul_sum c f d N (le_max_left _ _) (le_max_right _ _)]
        refine P.sum_mem fun i _ => P.sum_mem fun j _ => ?_
        split_ifs
        · exact P.mul_mem_left _ (hf j)
        · exact P.zero_mem }
  have hPstar_prime : Pstar.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial σ R) ∈ Pstar := htop ▸ Submodule.mem_top
      have h10 := h1 0
      rw [show (1 : MvPolynomial σ R) = 𝒬              1 from rfl,
        𝒵                                         (𝓢                            σ (1 : R))] at h10
      exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P h10 isUnit_one)
    · intro f g hfg
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hf, hg⟩
      have hf' : ∃ d, 𝒜                                 d f ∉ P := by
        by_contra hall; push Not at hall; exact hf hall
      have hg' : ∃ d, 𝒜                                 d g ∉ P := by
        by_contra hall; push Not at hall; exact hg hall
      classical
      let d₁ := 𝕯        hf'
      let d₂ := 𝕯        hg'
      have hd₁ : 𝒜                                 d₁ f ∉ P := 𝔹             hf'
      have hd₂ : 𝒜                                 d₂ g ∉ P := 𝔹             hg'
      have hd₁_lt : ∀ i < d₁, 𝒜                                 i f ∈ P := fun i hi =>
        by_contra fun h => 𝔾            hf' hi h
      have hd₂_lt : ∀ j < d₂, 𝒜                                 j g ∈ P := fun j hj =>
        by_contra fun h => 𝔾            hg' hj h
      set N := max f.totalDegree (max g.totalDegree (d₁ + d₂))
      have hsum_mem : 𝒜                                 (d₁ + d₂) (f * g) ∈ P := hfg (d₁ + d₂)
      rw [homogeneousComponent_mul_sum f g (d₁ + d₂) N (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))] at hsum_mem
      have hd₁_mem : d₁ ∈ 𝒲            (N + 1) := 𝒿.mpr                (by omega)
      have hd₂_mem : d₂ ∈ 𝒲            (N + 1) := 𝒿.mpr                (by omega)
      have hrest : ∀ i ∈ 𝒲            (N + 1), ∀ j ∈ 𝒲            (N + 1),
          (i ≠ d₁ ∨ j ≠ d₂) →
          (if i + j = d₁ + d₂ then
            𝒜                                 i f * 𝒜                                 j g
          else 0) ∈ P := by
        intro i _ j _ hne
        split_ifs with hij
        · by_cases hi : i < d₁
          · exact P.mul_mem_right _ (hd₁_lt i hi)
          · have hj : j < d₂ := by omega
            exact P.mul_mem_left _ (hd₂_lt j hj)
        · exact P.zero_mem
      have hprod_mem : 𝒜                                 d₁ f *
          𝒜                                 d₂ g ∈ P := by
        have hsplit1 : (∑ i ∈ 𝒲            (N + 1), ∑ j ∈ 𝒲            (N + 1),
            if i + j = d₁ + d₂ then
              𝒜                                 i f * 𝒜                                 j g
            else 0) -
            𝒜                                 d₁ f * 𝒜                                 d₂ g ∈ P := by
          rw [← 𝔤                    _ _ hd₁_mem]
          rw [← 𝔤                    _ _ hd₂_mem]
          simp only [if_true]
          have hsub : (𝒜                                 d₁ f * 𝒜                                 d₂ g +
              ∑ j ∈ (𝒲            (N + 1)).erase d₂, (if d₁ + j = d₁ + d₂ then
                𝒜                                 d₁ f * 𝒜                                 j g else 0) +
              ∑ i ∈ (𝒲            (N + 1)).erase d₁, ∑ j ∈ 𝒲            (N + 1), (if i + j = d₁ + d₂ then
                𝒜                                 i f * 𝒜                                 j g else 0)) -
              𝒜                                 d₁ f * 𝒜                                 d₂ g =
              (∑ j ∈ (𝒲            (N + 1)).erase d₂, (if d₁ + j = d₁ + d₂ then
                𝒜                                 d₁ f * 𝒜                                 j g else 0)) +
              (∑ i ∈ (𝒲            (N + 1)).erase d₁, ∑ j ∈ 𝒲            (N + 1), (if i + j = d₁ + d₂ then
                𝒜                                 i f * 𝒜                                 j g else 0)) := by
            ring
          rw [hsub]
          refine P.add_mem ?_ ?_
          · refine P.sum_mem fun j hj => hrest d₁ hd₁_mem j (𝔚                       hj)
              (Or.inr (𝔞                      hj))
          · refine P.sum_mem fun i hi => P.sum_mem fun j hj =>
              hrest i (𝔚                       hi) j hj (Or.inl (𝔞                      hi))
        have heq : 𝒜                                 d₁ f * 𝒜                                 d₂ g =
            (∑ i ∈ 𝒲            (N + 1), ∑ j ∈ 𝒲            (N + 1),
              if i + j = d₁ + d₂ then
                𝒜                                 i f * 𝒜                                 j g
              else 0) -
            ((∑ i ∈ 𝒲            (N + 1), ∑ j ∈ 𝒲            (N + 1),
              if i + j = d₁ + d₂ then
                𝒜                                 i f * 𝒜                                 j g
              else 0) -
              𝒜                                 d₁ f * 𝒜                                 d₂ g) := by
          ring
        rw [heq]
        exact P.sub_mem hsum_mem hsplit1
      exact (hP_prime.mem_or_mem hprod_mem).elim hd₁ hd₂
  have hIPstar : I ≤ Pstar := fun f hf d => hIP (hI f hf d)
  have hPstarP : Pstar ≤ P := fun f hf => by
    rw [← 𝒱                                     f]
    exact P.sum_mem fun d _ => hf d
  have hP_le : P ≤ Pstar := hP.2 ⟨hPstar_prime, hIPstar⟩ hPstarP
  exact fun f hf d => hP_le hf d

lemma exists_eval_ne_zero_of_ne_zero :
    ∀ {m : ℕ} {F : MvPolynomial (Fin m) ℂ}, F ≠ 0 → ∃ a : Fin m → ℂ, 𝒩                 a F ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro F hF
    refine ⟨Fin.elim0, ?_⟩
    intro hev
    apply hF
    ext s
    have hs : s = 0 := by ext i; exact Fin.elim0 i
    subst hs
    have : 𝒩                 Fin.elim0 F = 𝒞                  0 F := by
      rw [𝓙                    ]
      rw [𝓔                    0]
      · simp
      · intro b _ hb; exact absurd (by ext i; exact Fin.elim0 i) hb
      · intro h0
        simp [𝓉.mp                               h0]
    rw [← this, hev, 𝔂                      ]
  | succ m ih =>
    intro F hF
    let P : (MvPolynomial (Fin m) ℂ)[X] := 𝓦                         ℂ m F
    have hP_ne : P ≠ 0 := by
      intro h0
      exact hF ((𝓦                         ℂ m).injective (by simp [P, h0]))
    obtain ⟨k, hk⟩ : ∃ k, P.coeff k ≠ 0 := by
      by_contra h
      push Not at h
      exact hP_ne (𝕣              fun k => by simp [h k])
    obtain ⟨b, hb⟩ := ih hk
    let q : ℂ[X] := P.map (𝒩                 b)
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congr_arg (fun p => p.coeff k) h0
      simp [q, 𝓜                   , hb] at this
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset q.roots.toFinset
    have hqt : 𝒰               t q ≠ 0 := by
      intro hev
      apply ht
      rw [𝔙                    , 𝓱                    hq_ne]
      exact hev
    refine ⟨Fin.cons t b, ?_⟩
    have heval : 𝒩                 (Fin.cons t b) F = 𝒰               t q :=
      𝕌                                  b t F
    rw [heval]
    exact hqt

lemma homogeneous_eval_smul {σ F : Type*} [Fintype σ] [CommRing F] {p : MvPolynomial σ F} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (a : σ → F) :
    𝒩                 (c • a) p = c ^ d * 𝒩                 a p := by
  rw [𝓙                    , 𝓙                    , 𝔇             ]
  refine 𝒷                rfl fun s hs => ?_
  have hdeg : s.sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply] using hp (𝒳.mp                            hs)
  have hdeg_univ : ∑ i : σ, s i = d := by
    rwa [← Finsupp.sum_fintype s (fun _ k => k) (fun _ => rfl)]
  have hprod : (∏ i : σ, (c • a) i ^ s i) = c ^ d * ∏ i : σ, a i ^ s i := by
    calc ∏ i : σ, (c • a) i ^ s i
        = ∏ i : σ, (c ^ s i * a i ^ s i) :=
          𝓭                 rfl fun i _ => mul_pow c (a i) (s i)
      _ = (∏ i : σ, c ^ s i) * ∏ i : σ, a i ^ s i := 𝖎                      
      _ = c ^ d * ∏ i : σ, a i ^ s i := by rw [𝖌                         , hdeg_univ]
  rw [hprod]; ring

lemma isHomogeneous_aeval_linear {σ τ R : Type*} [CommRing R]
    {L : τ → MvPolynomial σ R} (hL : ∀ j, (L j).IsHomogeneous 1)
    {F : MvPolynomial τ R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (𝒥                  L F).IsHomogeneous d := by
  rw [F.as_sum, map_sum]
  refine 𝓇                              _ _ _ fun s hs => ?_
  have hdeg : s.sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply] using hF (𝒳.mp                            hs)
  rw [𝔀                       , map_mul, 𝒶                   , 𝕿                             ,
    smul_mul_assoc, one_mul]
  have hprod : (𝒥                  L (s.prod fun i k => (𝒯              i : MvPolynomial τ R) ^ k)).IsHomogeneous d := by
    rw [Finsupp.prod, map_prod]
    have h1 := 𝔡                               s.support (fun i => (L i) ^ s i) (fun i => s i)
      (fun i _ => by simpa [mul_one] using (hL i).pow (s i))
    have h2 : ∑ i ∈ s.support, s i = d := hdeg
    have h3 : (∏ i ∈ s.support, (𝒥                  L) ((𝒯              i : MvPolynomial τ R) ^ s i)) =
        ∏ i ∈ s.support, L i ^ s i :=
      𝓭                 rfl fun i _ => by rw [map_pow, 𝒻                   ]
    rw [h3, ← h2]
    exact h1
  rw [𝓾                         ]
  simpa [zero_add] using (𝓢                            σ (𝒞                  s F)).mul hprod

lemma aeval_homogeneousComponent_linear {σ τ R : Type*} [CommRing R]
    {L : τ → MvPolynomial σ R} (hL : ∀ j, (L j).IsHomogeneous 1)
    (F : MvPolynomial τ R) (d : ℕ) :
    𝒜                                 d (𝒥                  L F) =
      𝒥                  L (𝒜                                 d F) := by
  conv_lhs => rw [← 𝒱                                     F, map_sum, map_sum]
  by_cases hd : d ≤ F.totalDegree
  · rw [𝓔                    d]
    · exact 𝒵                                        
        (isHomogeneous_aeval_linear hL (𝒪                                               d F))
    · intro k _ hkd
      rw [𝒹                                       
        (isHomogeneous_aeval_linear hL (𝒪                                               k F)),
        if_neg (Ne.symm hkd)]
    · intro hmem; exact absurd (𝒿.mpr                (by omega)) hmem
  · rw [𝒸                                         d F (by omega), map_zero]
    apply 𝓗                 
    intro k hk
    rw [𝒿               ] at hk
    rw [𝒹                                       
      (isHomogeneous_aeval_linear hL (𝒪                                               k F)),
      if_neg (by omega)]

lemma coeff_mul_of_coeff_eq_zero_gt {R : Type*} [CommSemiring R]
    {p q : R[X]} {d₁ d₂ : ℕ}
    (hp : ∀ r > d₁, p.coeff r = 0) (hq : ∀ r > d₂, q.coeff r = 0) :
    (∀ r > d₁ + d₂, (p * q).coeff r = 0) ∧
      (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  constructor
  · intro r hr
    rw [𝔒                   ]
    apply 𝓗                 
    rintro ⟨a, b⟩ hab
    have hab' : a + b = r := 𝓊.mp                                       hab
    by_cases ha : d₁ < a
    · rw [hp a ha, zero_mul]
    · rw [hq b (by omega), mul_zero]
  · rw [𝔒                   ]
    rw [𝓔                    (d₁, d₂)]
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = d₁ + d₂ := 𝓊.mp                                       hab
      by_cases ha : d₁ < a
      · rw [hp a ha, zero_mul]
      · have hb : d₂ < b := by
          have : a ≠ d₁ := by
            intro heq; apply hne; ext
            · exact heq
            · omega
          omega
        rw [hq b hb, mul_zero]
    · intro hmem
      have hmem' : (d₁, d₂) ∈ 𝔬                                   (d₁ + d₂) :=
        𝓊.mpr                                       rfl
      exact absurd hmem' hmem

lemma coeff_linear_pow {R : Type*} [CommRing R] (u w : R) (k : ℕ) :
    (∀ r > k, ((𝒴            u + 𝒴            w * 𝒽           ) ^ k).coeff r = 0) ∧
      ((𝒴            u + 𝒴            w * 𝒽           ) ^ k).coeff k = w ^ k := by
  induction k with
  | zero =>
    refine ⟨fun r hr => ?_, by simp⟩
    simp [𝔑                   , 𝔥            hr]
  | succ k ih =>
    have h1 : (∀ r > 1, (𝒴            u + 𝒴            w * 𝒽           ).coeff r = 0) ∧
        (𝒴            u + 𝒴            w * 𝒽           ).coeff 1 = w := by
      refine ⟨fun r hr => ?_, ?_⟩
      · rw [𝕩                   , 𝕫                 , 𝓃                     , 𝕪                 ]
        have hr0 : r ≠ 0 := by omega
        have hr1 : 1 ≠ r := by omega
        simp [hr0, hr1]
      · simp
    rw [pow_succ]
    have hmul := coeff_mul_of_coeff_eq_zero_gt ih.1 h1.1
    exact ⟨hmul.1, by rw [hmul.2, ih.2, h1.2, pow_succ]⟩

lemma coeff_prod_linear_pow {ι R : Type*} [CommRing R] (s : Finset ι) (u w : ι → R) (e : ι → ℕ) :
    (∀ r > ∑ i ∈ s, e i,
      (∏ i ∈ s, (𝒴            (u i) + 𝒴            (w i) * 𝒽           ) ^ e i).coeff r = 0) ∧
    (∏ i ∈ s, (𝒴            (u i) + 𝒴            (w i) * 𝒽           ) ^ e i).coeff (∑ i ∈ s, e i) =
      ∏ i ∈ s, (w i) ^ e i := by
  classical
  induction s using 𝓍                   with
  | empty =>
    refine ⟨fun r hr => ?_, by simp⟩
    simp only [𝖈               ] at hr
    simp [𝔑                   , 𝔥            hr]
  | insert a s ha ih =>
    rw [𝓼                 ha, 𝔪                  ha, 𝔪                  ha]
    have h1 := coeff_linear_pow (u a) (w a) (e a)
    have hmul := coeff_mul_of_coeff_eq_zero_gt h1.1 ih.1
    exact ⟨hmul.1, by rw [hmul.2, h1.2, ih.2]⟩

lemma isIntegral_of_subalgebra_le_integralClosure {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (T S' : Subalgebra R B) (hST : ∀ s : S', IsIntegral T (s : B))
    {x : B} (hx : IsIntegral S' x) : IsIntegral T x := by
  let ιS : S' →+* integralClosure T B :=
    { toFun := fun s => ⟨s.1, hST s⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmem : IsIntegral (integralClosure T B) x := by
    rcases hx with ⟨p, hpm, hpr⟩
    exact ⟨p.map ιS, hpm.map ιS, by rw [Polynomial.eval₂_map]; exact hpr⟩
  exact isIntegral_trans (R := T) (A := integralClosure T B) (B := B) x hmem

lemma graded_noether_normalization_aux {n : ℕ} (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ_hom : IsHomogeneousIdeal J) (hJ_ne : J ≠ ⊤) :
    ∀ (m : ℕ) (y : Fin m → MvPolynomial (Fin (n + 1)) ℂ),
      (∀ i, (y i).IsHomogeneous 1) →
      ∃ (k : ℕ) (L : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        (∀ j, (L j).IsHomogeneous 1) ∧
        𝓈                  ((Ideal.Quotient.mk J).comp (𝒥                  (R := ℂ) L).toRingHom) ∧
        ∀ i : Fin m, IsIntegral (𝓚              ℂ (𝓷         (Ideal.Quotient.mk J ∘ L)))
          (Ideal.Quotient.mk J (y i)) := by
  intro m
  induction m with
  | zero =>
    intro y _
    refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, ?_, fun i => Fin.elim0 i⟩
    rw [injective_iff_map_eq_zero]
    intro F hF
    have hF_eq : F = 𝒬              (𝒞                  0 F) := by
      ext s
      have hs : s = 0 := by ext i; exact Fin.elim0 i
      subst hs
      simp
    rw [hF_eq] at hF ⊢
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, 𝒶                   ,
      Ideal.Quotient.eq_zero_iff_mem] at hF
    have hc0 : 𝒞                  0 F = 0 := by
      by_contra hc
      have hu : IsUnit (𝒬              (𝒞                  0 F) : MvPolynomial (Fin (n + 1)) ℂ) :=
        (Ne.isUnit hc).map 𝒬             
      exact hJ_ne (Ideal.eq_top_of_isUnit_mem J hF hu)
    rw [hc0, map_zero]
  | succ m ih =>
    intro y hy
    by_cases hinj : 𝓈                  ((Ideal.Quotient.mk J).comp (𝒥                  (R := ℂ) y).toRingHom)
    · refine ⟨m + 1, y, hy, hinj, fun i => ?_⟩
      let T := 𝓚              ℂ (𝓷         (Ideal.Quotient.mk J ∘ y))
      have hmem : Ideal.Quotient.mk J (y i) ∈ T :=
        𝔟                     ⟨i, rfl⟩
      exact isIntegral_algebraMap (x := (⟨Ideal.Quotient.mk J (y i), hmem⟩ : T))
    · rw [injective_iff_map_eq_zero] at hinj
      push Not at hinj
      obtain ⟨F, hF_zero, hF_ne⟩ := hinj
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.Quotient.eq_zero_iff_mem] at hF_zero
      have hD_ex : ∃ D : ℕ, 𝒜                                 D F ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hF_ne
        rw [← 𝒱                                     F]
        exact 𝓗                  fun d _ => hall d
      obtain ⟨D, hFD_ne⟩ := hD_ex
      set FD := 𝒜                                 D F
      have hFD_hom : FD.IsHomogeneous D := 𝒪                                               D F
      have hFD_J : 𝒥                  y FD ∈ J := by
        rw [← aeval_homogeneousComponent_linear hy F D]
        exact hJ_hom _ hF_zero D
      have hD_pos : 0 < D := by
        by_contra hD0
        have hD0' : D = 0 := by omega
        subst hD0'
        have hFD_C : FD = 𝒬              (𝒞                  0 F) :=
          𝕆                                      F
        rw [hFD_C] at hFD_J hFD_ne
        have hc_ne : 𝒞                  0 F ≠ 0 := by
          intro hc; apply hFD_ne; rw [hc, map_zero]
        have hu : IsUnit (𝒥                  y (𝒬              (𝒞                  0 F))) := by
          rw [𝒶                   ]
          exact (Ne.isUnit hc_ne).map (algebraMap ℂ _)
        exact hJ_ne (Ideal.eq_top_of_isUnit_mem J hFD_J hu)
      obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hFD_ne
      have ha_ne0 : ∃ i₀ : Fin (m + 1), a i₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        have ha0 : a = 0 := funext h0
        rw [ha0] at ha
        have hzero : 𝒩                 (0 : Fin (m + 1) → ℂ) FD = 0 := by
          have := homogeneous_eval_smul hFD_hom (0 : ℂ) (0 : Fin (m + 1) → ℂ)
          simpa [zero_pow (𝔥            hD_pos)] using this
        exact ha hzero
      obtain ⟨i₀, hi₀⟩ := ha_ne0
      let b : Fin (m + 1) → ℂ := (a i₀)⁻¹ • a
      have hbi₀ : b i₀ = 1 := by simp [b, inv_mul_cancel₀ hi₀]
      have hFb_ne : 𝒩                 b FD ≠ 0 := by
        rw [homogeneous_eval_smul hFD_hom]
        exact mul_ne_zero (pow_ne_zero D (inv_ne_zero hi₀)) ha
      let z : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ℂ :=
        fun i => y i - 𝒬              (b i) * y i₀
      have hz_hom : ∀ i, (z i).IsHomogeneous 1 := fun i => by
        have h1 : (𝒬              (b i) * y i₀).IsHomogeneous 1 := by
          simpa [zero_add] using (𝓢                            _ (b i)).mul (hy i₀)
        exact (hy i).sub h1
      let y' : Fin m → MvPolynomial (Fin (n + 1)) ℂ := fun j => z (i₀.succAbove j)
      have hy'_hom : ∀ j, (y' j).IsHomogeneous 1 := fun j => hz_hom (i₀.succAbove j)
      obtain ⟨k, L, hL_hom, hL_inj, hL_int⟩ := ih y' hy'_hom
      refine ⟨k, L, hL_hom, hL_inj, ?_⟩
      let B := MvPolynomial (Fin (n + 1)) ℂ ⧸ J
      let T : Subalgebra ℂ B := 𝓚              ℂ (𝓷         (Ideal.Quotient.mk J ∘ L))
      let S' : Subalgebra ℂ B := 𝓚              ℂ (𝓷         (Ideal.Quotient.mk J ∘ y'))
      have hz_mem_S' : ∀ i, Ideal.Quotient.mk J (z i) ∈ S' := by
        intro i
        by_cases hi : i = i₀
        · rw [hi]
          have hz0 : z i₀ = 0 := by simp [z, hbi₀]
          rw [hz0, map_zero]
          exact S'.zero_mem
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact 𝔟                     ⟨j, rfl⟩
      have hyi₀_int_S' : IsIntegral S' (Ideal.Quotient.mk J (y i₀)) := by
        let v : Fin (m + 1) → S'[X] := fun i =>
          𝒴            ⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ +
            𝒴            (algebraMap ℂ S' (b i)) * 𝒽           
        let P : S'[X] := 𝒥                  v FD
        let c0 : ℂ := 𝒩                 b FD
        let P' : S'[X] := 𝒴            (algebraMap ℂ S' c0⁻¹) * P
        have hP_coeff : (∀ r > D, P.coeff r = 0) ∧ P.coeff D = algebraMap ℂ S' c0 := by
          have hP_sum : P = ∑ s ∈ FD.support,
              𝒴            (algebraMap ℂ S' (𝒞                  s FD)) *
                ∏ i ∈ s.support, (𝒴            ⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ +
                  𝒴            (algebraMap ℂ S' (b i)) * 𝒽           ) ^ s i := by
            dsimp only [P]
            conv_lhs => rw [FD.as_sum, map_sum]
            refine 𝒷                rfl fun s _ => ?_
            rw [𝔀                       , map_mul, 𝒶                   , Finsupp.prod, map_prod]
            congr 1
            exact 𝓭                 rfl fun i _ => by rw [map_pow, 𝒻                   ]
          rw [hP_sum]
          constructor
          · intro r hr
            rw [𝓐                         ]
            apply 𝓗                 
            intro s hs
            have hdeg : ∑ i ∈ s.support, s i = D := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hFD_hom (𝒳.mp                            hs)
            rw [𝓃                     ]
            have h0 := (coeff_prod_linear_pow s.support
              (fun i => (⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ : S'))
              (fun i => algebraMap ℂ S' (b i)) s).1 r (by omega)
            rw [h0, mul_zero]
          · rw [𝓐                         ]
            have hc0_eq : algebraMap ℂ S' c0 =
                ∑ s ∈ FD.support, algebraMap ℂ S' (𝒞                  s FD) *
                  ∏ i ∈ s.support, (algebraMap ℂ S' (b i)) ^ s i := by
              dsimp only [c0]
              rw [𝓙                    , map_sum]
              refine 𝒷                rfl fun s _ => ?_
              rw [map_mul, map_prod]
              congr 1
              rw [← 𝖋                  (𝓹                  s.support)]
              · exact 𝓭                 rfl fun i _ => map_pow _ _ _
              · intro i _ hi
                rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one]
            rw [hc0_eq]
            refine 𝒷                rfl fun s hs => ?_
            have hdeg : ∑ i ∈ s.support, s i = D := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hFD_hom (𝒳.mp                            hs)
            rw [𝓃                     , ← hdeg]
            congr 1
            exact (coeff_prod_linear_pow s.support
              (fun i => (⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩ : S'))
              (fun i => algebraMap ℂ S' (b i)) s).2
        have hP'_monic : P'.Monic := by
          haveI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hJ_ne
          have h10 : (1 : S') ≠ 0 := fun h => one_ne_zero (congr_arg Subtype.val h)
          have hP'_gt : ∀ r > D, P'.coeff r = 0 := fun r hr => by
            simp [P', 𝓃                     , hP_coeff.1 r hr]
          have hP'_D : P'.coeff D = 1 := by
            simp only [P', 𝓃                     , hP_coeff.2, ← map_mul]
            rw [show c0⁻¹ * c0 = 1 from inv_mul_cancel₀ hFb_ne, map_one]
          have hdeg : P'.natDegree = D := by
            apply le_antisymm
            · exact 𝕚.mpr                                         hP'_gt
            · exact 𝕢                                  (by rw [hP'_D]; exact h10)
          rw [𝔢               , 𝕡                      , hdeg, hP'_D]
        have hP'_root : 𝓸                (Ideal.Quotient.mk J (y i₀)) P' = 0 := by
          have hP_root : 𝓸                (Ideal.Quotient.mk J (y i₀)) P = 0 := by
            let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] B :=
              ((𝓸                (Ideal.Quotient.mk J (y i₀))).restrictScalars ℂ).comp
                (𝒥                  v)
            change φ FD = 0
            have hφ_eq : φ = (Ideal.Quotient.mkₐ ℂ J).comp (𝒥                  y) := by
              apply 𝕏                      
              intro i
              simp only [φ, AlgHom.comp_apply, AlgHom.coe_restrictScalars', 𝒻                   ,
                v, map_add, map_mul, 𝕮                 , 𝕭                 ,
                Ideal.Quotient.mkₐ_eq_mk]
              change Ideal.Quotient.mk J (z i) +
                (algebraMap ℂ B (b i)) * Ideal.Quotient.mk J (y i₀) = Ideal.Quotient.mk J (y i)
              have : algebraMap ℂ B (b i) = Ideal.Quotient.mk J (𝒬              (b i)) := rfl
              rw [this, ← map_mul, ← map_add]
              congr 1
              simp [z]
            rw [hφ_eq]
            simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr hFD_J
          simp [P', hP_root]
        exact ⟨P', hP'_monic, hP'_root⟩
      have hS'_int_T : ∀ s : S', IsIntegral T (s : B) := by
        intro ⟨s, hs⟩
        have hle : S' ≤ (integralClosure T B).restrictScalars ℂ := by
          refine 𝔫                 ?_
          rintro _ ⟨j, rfl⟩
          exact hL_int j
        exact hle hs
      have hyi₀_int_T : IsIntegral T (Ideal.Quotient.mk J (y i₀)) :=
        isIntegral_of_subalgebra_le_integralClosure T S' hS'_int_T hyi₀_int_S'
      intro i
      have hy_eq : Ideal.Quotient.mk J (y i) = Ideal.Quotient.mk J (z i) +
          (algebraMap T B (algebraMap ℂ T (b i))) * Ideal.Quotient.mk J (y i₀) := by
        have h1 : (algebraMap T B (algebraMap ℂ T (b i))) * Ideal.Quotient.mk J (y i₀) =
            Ideal.Quotient.mk J (𝒬              (b i) * y i₀) := by
          change Ideal.Quotient.mk J (𝒬              (b i)) * Ideal.Quotient.mk J (y i₀) =
            Ideal.Quotient.mk J (𝒬              (b i) * y i₀)
          rw [map_mul]
        rw [h1, ← map_add]
        congr 1
        simp [z]
      change IsIntegral T (Ideal.Quotient.mk J (y i))
      rw [hy_eq]
      exact (hS'_int_T ⟨Ideal.Quotient.mk J (z i), hz_mem_S' i⟩).add
        (isIntegral_algebraMap.mul hyi₀_int_T)

lemma exists_degree_surj_of_integral {n k : ℕ}
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ_hom : IsHomogeneousIdeal J) (hJ_ne : J ≠ ⊤)
    (L : Fin k → MvPolynomial (Fin (n + 1)) ℂ) (hL_hom : ∀ j, (L j).IsHomogeneous 1)
    (hint : ∀ i : Fin (n + 1),
      IsIntegral (𝓚              ℂ (𝓷         (Ideal.Quotient.mk J ∘ L)))
        (Ideal.Quotient.mk J (𝒯              i))) :
    ∃ N : ℕ, 0 < N ∧
      ∀ f : MvPolynomial (Fin (n + 1)) ℂ, f.IsHomogeneous N →
        ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
          h ∈ J ∧ (∀ j, (q j).IsHomogeneous (N - 1)) ∧ f = h + ∑ j, L j * q j := by
  let B := MvPolynomial (Fin (n + 1)) ℂ ⧸ J
  let T : Subalgebra ℂ B := 𝓚              ℂ (𝓷         (Ideal.Quotient.mk J ∘ L))
  have hT_range : ∀ t : T, ∃ Q : MvPolynomial (Fin k) ℂ,
      (t : B) = Ideal.Quotient.mk J (𝒥                  L Q) := by
    intro ⟨t, ht⟩
    have hle : T ≤ ((Ideal.Quotient.mkₐ ℂ J).comp (𝒥                  L)).range := by
      refine 𝔫                 ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨𝒯              j, by simp⟩
    obtain ⟨Q, hQ⟩ := hle ht
    exact ⟨Q, hQ.symm⟩
  have haeval_decomp : ∀ (s : ℕ), 0 < s → ∀ Q : MvPolynomial (Fin k) ℂ, Q.IsHomogeneous s →
      ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
        (∀ j, (q j).IsHomogeneous (s - 1)) ∧ 𝒥                  L Q = ∑ j, L j * q j := by
    intro s hs Q hQ
    have hmon : ∀ m : Fin k →₀ ℕ, m.sum (fun _ e => e) = s →
        ∀ c : ℂ, ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
          (∀ j, (q j).IsHomogeneous (s - 1)) ∧
          𝒥                  L (𝒢                     m c) = ∑ j, L j * q j := by
      intro m hm c
      have hm_ne : m ≠ 0 := by
        intro h0; subst h0; simp at hm; omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, 0 < m j₀ := by
        by_contra h
        push Not at h
        apply hm_ne
        ext j; exact 𝔦                      (h j)
      let m' : Fin k →₀ ℕ := m - Finsupp.single j₀ 1
      have hm_eq : m = Finsupp.single j₀ 1 + m' := by
        ext j
        by_cases hj : j = j₀
        · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [m', hj]
      have hm'_deg : m'.sum (fun _ e => e) = s - 1 := by
        have hadd : (Finsupp.single j₀ 1 + m').sum (fun _ e => e) =
            (Finsupp.single j₀ 1).sum (fun _ e => e) + m'.sum (fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [← hm_eq, hm, Finsupp.sum_single_index rfl] at hadd
        omega
      let q : Fin k → MvPolynomial (Fin (n + 1)) ℂ := fun j =>
        if j = j₀ then 𝒥                  L (𝒢                     m' c) else 0
      refine ⟨q, fun j => ?_, ?_⟩
      · dsimp only [q]
        split_ifs
        · exact isHomogeneous_aeval_linear hL_hom
            (𝓀                                   c hm'_deg)
        · exact 𝓘                               _ _ _
      · rw [𝓔                    j₀]
        · simp only [q, if_true]
          have hsplit : 𝒢                     m c =
              𝒯              j₀ * 𝒢                     m' c := by
            rw [𝒯             , 𝓑                        , one_mul, ← hm_eq]
          rw [hsplit, map_mul, 𝒻                   ]
        · intro j _ hne; simp [q, hne]
        · intro h; exact absurd (𝓥               j₀) h
    classical
    have hsum_rec : ∀ (S : Finset (Fin k →₀ ℕ)),
        (∀ m ∈ S, m.sum (fun _ e => e) = s) →
        ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
          (∀ j, (q j).IsHomogeneous (s - 1)) ∧
          ∑ m ∈ S, 𝒥                  L (𝒢                     m (𝒞                  m Q)) =
            ∑ j, L j * q j := by
      intro S
      induction S using 𝓍                   with
      | empty =>
        intro _
        exact ⟨0, fun _ => 𝓘                               _ _ _, by simp⟩
      | insert a S ha ihS =>
        intro hS
        obtain ⟨q₁, hq₁_hom, hq₁_eq⟩ := hmon a (hS a (𝓏                      a S))
          (𝒞                  a Q)
        obtain ⟨q₂, hq₂_hom, hq₂_eq⟩ := ihS (fun m hm => hS m (𝓋                        hm))
        refine ⟨q₁ + q₂, fun j => (hq₁_hom j).add (hq₂_hom j), ?_⟩
        rw [𝓼                 ha, hq₁_eq, hq₂_eq, ← 𝔜                     ]
        refine 𝒷                rfl fun j _ => by simp [mul_add]
    obtain ⟨q, hq_hom, hq_eq⟩ := hsum_rec Q.support (fun m hm => by
      simpa [Finsupp.weight_apply] using hQ (𝒳.mp                            hm))
    exact ⟨q, hq_hom, by rw [Q.as_sum, map_sum, hq_eq]⟩
  have hpow : ∀ i : Fin (n + 1), ∃ (d : ℕ), 0 < d ∧
      ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        h ∈ J ∧ (∀ j, (q j).IsHomogeneous (d - 1)) ∧
        (𝒯              i : MvPolynomial (Fin (n + 1)) ℂ) ^ d = h + ∑ j, L j * q j := by
    intro i
    obtain ⟨p, hpm, hpr⟩ := hint i
    set d := p.natDegree
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := by omega
      have hp1 : p = 1 := 𝕦                                         hpm hd0'
      rw [hp1, Polynomial.eval₂_one] at hpr
      have h1J : (1 : MvPolynomial (Fin (n + 1)) ℂ) ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact hpr
      exact hJ_ne (Ideal.eq_top_of_isUnit_mem J h1J isUnit_one)
    choose Q hQ using fun r : Fin d => hT_range (p.coeff r.1)
    have hrel_J : (𝒯              i : MvPolynomial (Fin (n + 1)) ℂ) ^ d +
        ∑ r : Fin d, 𝒥                  L (Q r) * (𝒯              i) ^ r.1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, map_sum]
      have hp_eq : p = 𝒽            ^ d + ∑ r ∈ 𝒲            d, 𝒴            (p.coeff r) * 𝒽            ^ r := by
        conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
        rw [𝖂                    , hpm.coeff_natDegree, map_one, one_mul]
        abel
      have hpr' := hpr
      rw [hp_eq, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at hpr'
      rw [← hpr']
      congr 1
      rw [𝖇                          ]
      refine 𝒷                rfl fun r hr => ?_
      rw [𝒿               ] at hr
      simp only [hr, dite_true, map_mul, map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      rw [← hQ ⟨r, hr⟩]
      rfl
    have hrel_hom := hJ_hom _ hrel_J d
    rw [map_add, 𝒵                                        
      (by simpa [mul_one] using (𝓁                            ℂ i).pow d), map_sum] at hrel_hom
    have hterm : ∀ r : Fin d, ∃ q : Fin k → MvPolynomial (Fin (n + 1)) ℂ,
        (∀ j, (q j).IsHomogeneous (d - 1)) ∧
        𝒜                                 d (𝒥                  L (Q r) * 𝒯              i ^ r.1) =
          ∑ j, L j * q j := by
      intro r
      have hcomp : 𝒜                                 d (𝒥                  L (Q r) * 𝒯              i ^ r.1) =
          𝒥                  L (𝒜                                 (d - r.1) (Q r)) * 𝒯              i ^ r.1 := by
        rw [← aeval_homogeneousComponent_linear hL_hom]
        set g := 𝒥                  L (Q r)
        conv_lhs => rw [← 𝒱                                     g, 𝓨             , map_sum]
        by_cases hle : d - r.1 ≤ g.totalDegree
        · rw [𝓔                    (d - r.1)]
          · have hhom : (𝒜                                 (d - r.1) g * 𝒯              i ^ r.1).IsHomogeneous d := by
              have h1 := (𝒪                                               (d - r.1) g).mul
                (by simpa [mul_one] using (𝓁                            ℂ i).pow r.1)
              have hsub : d - r.1 + r.1 = d := Nat.sub_add_cancel (le_of_lt r.2)
              rwa [hsub] at h1
            exact 𝒵                                         hhom
          · intro s _ hne
            have hhom := (𝒪                                               s g).mul
              (by simpa [mul_one] using (𝓁                            ℂ i).pow r.1)
            have hne' : d ≠ s + r.1 := by have := r.2; omega
            rw [𝒹                                        hhom, if_neg hne']
          · intro hmem; exact absurd (𝒿.mpr                (by omega)) hmem
        · rw [𝒸                                         (d - r.1) g (by omega), zero_mul]
          apply 𝓗                 
          intro s hs
          rw [𝒿               ] at hs
          have hhom := (𝒪                                               s g).mul
            (by simpa [mul_one] using (𝓁                            ℂ i).pow r.1)
          have hne' : d ≠ s + r.1 := by have := r.2; omega
          rw [𝒹                                        hhom, if_neg hne']
      rw [hcomp]
      obtain ⟨q, hq_hom, hq_eq⟩ := haeval_decomp (d - r.1) (by omega)
        (𝒜                                 (d - r.1) (Q r))
        (𝒪                                               _ _)
      refine ⟨fun j => q j * 𝒯              i ^ r.1, fun j => ?_, ?_⟩
      · have h1 := (hq_hom j).mul (by simpa [mul_one] using (𝓁                            ℂ i).pow r.1)
        have hsub : d - r.1 - 1 + r.1 = d - 1 := by omega
        rwa [hsub] at h1
      · rw [hq_eq, 𝓨             ]
        refine 𝒷                rfl fun j _ => by ring
    choose qr hqr_hom hqr_eq using hterm
    refine ⟨d, hd_pos, 𝒯              i ^ d + ∑ r : Fin d,
      𝒜                                 d (𝒥                  L (Q r) * 𝒯              i ^ r.1),
      fun j => -(∑ r : Fin d, qr r j), hrel_hom, fun j => ?_, ?_⟩
    · exact (𝓇                              _ _ _ fun r _ => hqr_hom r j).neg
    · have hsum_eq : ∑ j, L j * -(∑ r : Fin d, qr r j) =
          -(∑ r : Fin d, ∑ j, L j * qr r j) := by
        simp only [mul_neg, 𝖄                     , 𝔇             ]
        rw [𝖊              ]
      rw [hsum_eq]
      simp_rw [← hqr_eq]
      ring
  choose di hdi_pos hi qi hhi_J hqi_hom hxi_eq using hpow
  let N := ∑ i : Fin (n + 1), di i
  have hN_pos : 0 < N := by
    calc 0 < di 0 := hdi_pos 0
      _ ≤ ∑ i : Fin (n + 1), di i := 𝓴                    (fun i _ => 𝔭           _) (𝓥               0)
  refine ⟨N, hN_pos, ?_⟩
  have hmonN : ∀ m : Fin (n + 1) →₀ ℕ, m.sum (fun _ e => e) = N → ∀ c : ℂ,
      ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        h ∈ J ∧ (∀ j, (q j).IsHomogeneous (N - 1)) ∧
        𝒢                     m c = h + ∑ j, L j * q j := by
    intro m hm c
    have hex : ∃ i : Fin (n + 1), di i ≤ m i := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin (n + 1), m i < ∑ i : Fin (n + 1), di i :=
        𝖆                             𝖁                    fun i _ => hall i
      have hm_eq : m.sum (fun _ e => e) = ∑ i : Fin (n + 1), m i :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    let m' : Fin (n + 1) →₀ ℕ := m - Finsupp.single i₀ (di i₀)
    have hm_eq : m = Finsupp.single i₀ (di i₀) + m' := by
      ext i
      by_cases h : i = i₀
      · subst h; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', h]
    have hm'_deg : m'.sum (fun _ e => e) = N - di i₀ := by
      have hadd : (Finsupp.single i₀ (di i₀) + m').sum (fun _ e => e) =
          (Finsupp.single i₀ (di i₀)).sum (fun _ e => e) + m'.sum (fun _ e => e) :=
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hm_eq, hm, Finsupp.sum_single_index rfl] at hadd
      omega
    have hsplit : 𝒢                     m c =
        (𝒯              i₀ : MvPolynomial (Fin (n + 1)) ℂ) ^ di i₀ *
          𝒢                     m' c := by
      rw [𝕒                             , 𝓑                        , one_mul, ← hm_eq]
    rw [hsplit, hxi_eq i₀, add_mul, 𝓨             ]
    refine ⟨hi i₀ * 𝒢                     m' c,
      fun j => qi i₀ j * 𝒢                     m' c,
      J.mul_mem_right _ (hhi_J i₀), fun j => ?_, ?_⟩
    · have h1 := (hqi_hom i₀ j).mul (𝓀                                   c hm'_deg)
      have hle : di i₀ ≤ N :=
        𝓴                    (fun i _ => 𝔭           _) (𝓥               i₀)
      have hsub : di i₀ - 1 + (N - di i₀) = N - 1 := by
        have := hdi_pos i₀; omega
      rwa [hsub] at h1
    · congr 1
      refine 𝒷                rfl fun j _ => by ring
  intro f hf
  classical
  have hsum_rec : ∀ (S : Finset (Fin (n + 1) →₀ ℕ)),
      (∀ m ∈ S, m.sum (fun _ e => e) = N) →
      ∃ (h : MvPolynomial (Fin (n + 1)) ℂ) (q : Fin k → MvPolynomial (Fin (n + 1)) ℂ),
        h ∈ J ∧ (∀ j, (q j).IsHomogeneous (N - 1)) ∧
        ∑ m ∈ S, 𝒢                     m (𝒞                  m f) = h + ∑ j, L j * q j := by
    intro S
    induction S using 𝓍                   with
    | empty =>
      intro _
      exact ⟨0, 0, J.zero_mem, fun _ => 𝓘                               _ _ _, by simp⟩
    | insert a S ha ihS =>
      intro hS
      obtain ⟨h₁, q₁, hh₁, hq₁, heq₁⟩ := hmonN a (hS a (𝓏                      a S))
        (𝒞                  a f)
      obtain ⟨h₂, q₂, hh₂, hq₂, heq₂⟩ := ihS (fun m hm => hS m (𝓋                        hm))
      refine ⟨h₁ + h₂, q₁ + q₂, J.add_mem hh₁ hh₂, fun j => (hq₁ j).add (hq₂ j), ?_⟩
      rw [𝓼                 ha, heq₁, heq₂]
      have : ∑ j, L j * (q₁ + q₂) j = (∑ j, L j * q₁ j) + ∑ j, L j * q₂ j := by
        rw [← 𝔜                     ]
        refine 𝒷                rfl fun j _ => by simp [mul_add]
      rw [this]; ring
  obtain ⟨h, q, hh, hq, heq⟩ := hsum_rec f.support (fun m hm => by
    simpa [Finsupp.weight_apply] using hf (𝒳.mp                            hm))
  exact ⟨h, q, hh, hq, by rw [f.as_sum, heq]⟩

end HomogeneousAndNoether


section ValuationAndNakayama

lemma isIntegrallyClosed_mvPolynomial_fin (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : ∀ k : ℕ, IsIntegrallyClosed (MvPolynomial (Fin k) R) := by
  intro k
  induction k with
  | zero =>
    exact IsIntegrallyClosed.of_equiv (𝕄                             R (Fin 0)).symm
  | succ k ih =>
    haveI : IsIntegrallyClosed (MvPolynomial (Fin k) R) := ih
    exact IsIntegrallyClosed.of_equiv (𝓦                         R k).symm.toRingEquiv

lemma valuationSubring_exists_gcd {F : Type*} [Field F] (O : ValuationSubring F)
    (s : Finset O) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ∃ c : O, b = a * c := by
  classical
  induction s using 𝓍                   with
  | empty => exact absurd hs 𝔎                        
  | insert x s hx ih =>
    by_cases hse : s.Nonempty
    · obtain ⟨a, ha, hadvd⟩ := ih hse
      by_cases hx0 : x = 0
      · refine ⟨a, 𝓋                        ha, fun b hb => ?_⟩
        rcases 𝓅.mp                 hb with rfl | hbs
        · exact ⟨0, by simp [hx0]⟩
        · exact hadvd b hbs
      · by_cases ha0 : a = 0
        · refine ⟨x, 𝓏                      x s, fun b hb => ?_⟩
          rcases 𝓅.mp                 hb with rfl | hbs
          · exact ⟨1, by simp⟩
          · obtain ⟨c, hc⟩ := hadvd b hbs
            rw [ha0, zero_mul] at hc
            exact ⟨0, by simp [hc]⟩
        · have hxK : (x : F) ≠ 0 := by intro h; exact hx0 (Subtype.ext h)
          have haK : (a : F) ≠ 0 := by intro h; exact ha0 (Subtype.ext h)
          rcases O.mem_or_inv_mem ((a : F) / (x : F)) with h1 | h2
          · refine ⟨x, 𝓏                      x s, fun b hb => ?_⟩
            rcases 𝓅.mp                 hb with hbx | hbs
            · subst hbx; exact ⟨1, by simp⟩
            · obtain ⟨c, hc⟩ := hadvd b hbs
              refine ⟨⟨(a : F) / (x : F), h1⟩ * c, ?_⟩
              apply Subtype.ext
              rw [hc]
              change (a : F) * (c : F) = (x : F) * (((a : F) / (x : F)) * (c : F))
              field_simp [hxK]
          · have h2' : (x : F) / (a : F) ∈ O := by simpa [inv_div] using h2
            refine ⟨a, 𝓋                        ha, fun b hb => ?_⟩
            rcases 𝓅.mp                 hb with hbx | hbs
            · rw [hbx]
              refine ⟨⟨(x : F) / (a : F), h2'⟩, ?_⟩
              apply Subtype.ext
              change (x : F) = (a : F) * ((x : F) / (a : F))
              field_simp [haK]
            · exact hadvd b hbs
    · rw [𝓿                               ] at hse
      subst hse
      exact ⟨x, 𝔏                         x, fun b hb => by
        rw [𝔣.mp                    hb]; exact ⟨1, by simp⟩⟩

lemma finsupp_exists_split_degree {n : ℕ} (m : Fin (n + 1) →₀ ℕ) {N : ℕ}
    (hN : N ≤ m.sum (fun _ e => e)) :
    ∃ m₁ m₂ : Fin (n + 1) →₀ ℕ, m = m₁ + m₂ ∧ m₁.sum (fun _ e => e) = N := by
  induction N generalizing m with
  | zero =>
    exact ⟨0, m, by simp, by simp⟩
  | succ N ih =>
    have hm_ne : m ≠ 0 := by
      intro h0; subst h0; simp at hN
    obtain ⟨i, hi⟩ : ∃ i, 0 < m i := by
      by_contra h; push Not at h; apply hm_ne; ext j; exact 𝔦                      (h j)
    let m' := m - Finsupp.single i 1
    have hm_eq : m = Finsupp.single i 1 + m' := by
      ext j
      by_cases hj : j = i
      · subst hj; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [m', hj]
    have hm'_deg : m'.sum (fun _ e => e) + 1 = m.sum (fun _ e => e) := by
      have hadd := Finsupp.sum_add_index' (f := Finsupp.single i 1) (g := m')
        (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
      rw [← hm_eq, Finsupp.sum_single_index rfl] at hadd
      omega
    obtain ⟨m₁, m₂, heq, hdeg⟩ := ih m' (by omega)
    refine ⟨Finsupp.single i 1 + m₁, m₂, by rw [hm_eq, heq, add_assoc], ?_⟩
    have hadd := Finsupp.sum_add_index' (f := Finsupp.single i 1) (g := m₁)
      (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hadd, Finsupp.sum_single_index rfl, hdeg]; omega

lemma finite_monomials_of_degree_le (n N : ℕ) :
    Set.Finite {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) ≤ N} := by
  have hsub : {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) ≤ N} ⊆
      (Finsupp.equivFunOnFinite.symm) ''
        {f : Fin (n + 1) → ℕ | ∀ i, f i ≤ N} := by
    intro m hm
    change m.sum (fun _ e => e) ≤ N at hm
    refine ⟨m, fun i => ?_, Finsupp.equivFunOnFinite.symm_apply_apply m⟩
    have h1 : m i ≤ ∑ j : Fin (n + 1), m j :=
      𝓴                    (fun j _ => 𝔭           _) (𝓥               i)
    have h2 : m.sum (fun _ e => e) = ∑ j : Fin (n + 1), m j :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    omega
  refine 𝕔                 (𝕗                _ ?_) hsub
  have hpi : {f : Fin (n + 1) → ℕ | ∀ i, f i ≤ N} =
      Set.pi Set.univ (fun (_ : Fin (n + 1)) => Set.Iic N) := by
    ext f
    exact ⟨fun hf i _ => hf i, fun hf i => hf i (Set.mem_univ i)⟩
  rw [hpi]
  exact 𝕕             fun _ => Set.finite_Iic N

end ValuationAndNakayama


section MainProof

variable {H : Type*} [Field H] [LinearOrder H] [IsStrictOrderedRing H] [IsRealClosed H]


def algebraOfRingHom {R S : Type*} [CommSemiring R] [Semiring S]
    (f : R →+* S) (hcomm : ∀ r s, f r * s = s * f r) : Algebra R S where
  algebraMap := f
  smul r s := f r * s
  commutes' := hcomm
  smul_def' _ _ := rfl

def projectiveVanishingIdeal {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure H)) where
  carrier := {f | ∀ (w : Fin (n + 1) → (AlgebraicClosure H)) (hw : w ≠ 0),
    Projectivization.mk (AlgebraicClosure H) w hw ∈ V → 𝒩                 w f = 0}
  zero_mem' := fun _ _ _ => by simp
  add_mem' := fun hf hg w hw hV => by simp [hf w hw hV, hg w hw hV]
  smul_mem' := fun c f hf w hw hV => by simp [hf w hw hV]

lemma projectiveVanishingIdeal_isHomogeneous {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    IsHomogeneousIdeal (projectiveVanishingIdeal V) := by
  intro f hf d w hw hV
  let q : (AlgebraicClosure H)[X] := ∑ k ∈ 𝒲            (f.totalDegree + 1),
    𝒴            (𝒩                 w (𝒜                                 k f)) * 𝒽            ^ k
  have hq_zero : ∀ t : (AlgebraicClosure H), t ≠ 0 → 𝒰               t q = 0 := by
    intro t ht
    have htw : t • w ≠ 0 := smul_ne_zero ht hw
    have hmk : Projectivization.mk (AlgebraicClosure H) (t • w) htw = Projectivization.mk (AlgebraicClosure H) w hw := by
      rw [Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 t ht, rfl⟩
    have hfev := hf (t • w) htw (hmk ▸ hV)
    rw [← 𝒱                                     f, map_sum] at hfev
    simp only [q, 𝕥                        , 𝔘                  , 𝓶                ,
      𝕤                  , 𝓵                ]
    rw [← hfev]
    refine 𝒷                rfl fun k _ => ?_
    rw [homogeneous_eval_smul (𝒪                                               k f) t w, mul_comm]
  have hq_eq0 : q = 0 := by
    classical
    by_contra hq_ne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : (AlgebraicClosure H)) q.roots.toFinset)
    have ht0 : t ≠ 0 := fun h => ht (𝓅.mpr                 (Or.inl h))
    have hroot : t ∈ q.roots.toFinset := by
      rw [𝔙                    , 𝓱                    hq_ne]
      exact hq_zero t ht0
    exact ht (𝓅.mpr                 (Or.inr hroot))
  by_cases hd : d ≤ f.totalDegree
  · have := congr_arg (fun p => p.coeff d) hq_eq0
    simp only [q, 𝓐                         , 𝓃                     , 𝔉                     ,
      mul_ite, mul_one, mul_zero, 𝕧                    ] at this
    rw [𝔯                 (𝒲            (f.totalDegree + 1)) d] at this
    simpa [𝒿               , Nat.lt_succ_of_le hd] using this
  · rw [𝒸                                         d f (by omega), map_zero]

lemma projectiveVanishingIdeal_isRadical {n : ℕ} (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) :
    (projectiveVanishingIdeal V).IsRadical := by
  intro f ⟨k, hfk⟩ w hw hV
  have := hfk w hw hV
  rw [map_pow] at this
  exact eq_zero_of_pow_eq_zero this

lemma eval_rep_eq_zero_iff {F : Type*} [Field F] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) F} {d : ℕ} (hf : f.IsHomogeneous d)
    {w : Fin (n + 1) → F} (hw : w ≠ 0) :
    𝒩                 (Projectivization.mk F w hw).rep f = 0 ↔ 𝒩                 w f = 0 := by
  have hmk : Projectivization.mk F (Projectivization.mk F w hw).rep
      (Projectivization.rep_nonzero _) = Projectivization.mk F w hw :=
    Projectivization.mk_rep _
  rw [Projectivization.mk_eq_mk_iff] at hmk
  rcases hmk with ⟨u, hu⟩
  rw [← hu, Units.smul_def, homogeneous_eval_smul hf (u : F) w]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero d u.ne_zero),
    fun h => by rw [h, mul_zero]⟩

lemma exists_mem_of_integral_over_valuationSubring
    {F : Type*} [Field F] [IsAlgClosed F] (O : ValuationSubring F)
    {D : Type*} [CommRing D] [IsDomain D] (fO : O →+* D) (hfO : 𝓈                  fO)
    {x : D} (hx : ∃ p : O[X], p.Monic ∧ Polynomial.eval₂ fO x p = 0) :
    ∃ r : O, x = fO r := by
  obtain ⟨p, hpm, hpr⟩ := hx
  let E := FractionRing D
  let gOE : O →+* E := (algebraMap D E).comp fO
  have hgOE_inj : 𝓈                  gOE := (IsFractionRing.injective D E).comp hfO
  let jFE : F →+* E := IsLocalization.lift (M := nonZeroDivisors O) (g := gOE) (fun ⟨r, hr⟩ => by
    rw [isUnit_iff_ne_zero]
    intro h0
    exact nonZeroDivisors.ne_zero hr (hgOE_inj (by rw [h0, map_zero])))
  have hjFE_comp : jFE.comp O.subtype = gOE := by
    ext r; exact IsLocalization.lift_eq _ r
  let pF : F[X] := p.map O.subtype
  have hpF_monic : pF.Monic := hpm.map O.subtype
  have hpF_splits : pF.Splits := IsAlgClosed.splits pF
  have hpF_prod : pF = (pF.roots.map fun a => 𝒽            - 𝒴            a).prod :=
    (𝓛                                                          hpF_monic
      hpF_splits.natDegree_eq_card_roots.symm).symm
  have hev0 : Polynomial.eval₂ jFE (algebraMap D E x) pF = 0 := by
    dsimp only [pF]
    rw [Polynomial.eval₂_map, hjFE_comp]
    have h0 := congr_arg (algebraMap D E) hpr
    rw [map_zero, Polynomial.hom_eval₂] at h0
    exact h0
  rw [hpF_prod, Polynomial.eval₂_multiset_prod, 𝔨               ] at hev0
  rw [𝕱                        , 𝔧               ] at hev0
  rcases hev0 with ⟨w, hw_root, hw_ev⟩
  have hw_eq : algebraMap D E x = jFE w := by
    simp only [𝕷                  , Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
      sub_eq_zero] at hw_ev
    exact hw_ev
  have hw_int : IsIntegral O w := by
    refine ⟨p, hpm, ?_⟩
    have hroot : 𝒰               w pF = 0 := (𝓱                    hpF_monic.ne_zero).mp hw_root
    rwa [𝓓                  ] at hroot
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) hw_int
  refine ⟨r, ?_⟩
  apply IsFractionRing.injective D E
  rw [hw_eq, ← hr]
  exact IsLocalization.lift_eq _ r

lemma eval_eq_zero_of_mem_prime_lift
    {F : Type*} [Field F] {n : ℕ} (O : ValuationSubring F)
    (P : Ideal (MvPolynomial (Fin (n + 1)) F))
    {D : Type*} [CommRing D]
    (fO : O →+* D) (hfO : 𝓈                  fO)
    (π : MvPolynomial (Fin (n + 1)) O →+* D)
    (hπ_ker : ∀ g, 𝒦                O.subtype g ∈ P → π g = 0)
    (hπ_C : ∀ r : O, π (𝒬              r) = fO r)
    (wO : Fin (n + 1) → O)
    (hπ_X : ∀ i : Fin (n + 1), π (𝒯              i) = fO (wO i))
    {g : MvPolynomial (Fin (n + 1)) F} (hgP : g ∈ P) :
    𝒩                 (fun i => (wO i : F)) g = 0 := by
  classical
  have hex_denom : ∃ d : O, d ≠ 0 ∧ ∀ s ∈ g.support, (d : F) * 𝒞                  s g ∈ O := by
    have hrec : ∀ (S : Finset (Fin (n + 1) →₀ ℕ)),
        ∃ d : O, d ≠ 0 ∧ ∀ s ∈ S, (d : F) * 𝒞                  s g ∈ O := by
      intro S
      induction S using 𝓍                   with
      | empty => exact ⟨1, one_ne_zero, fun _ h => absurd h (𝖔                   _)⟩
      | insert a S ha ihS =>
        obtain ⟨d₁, hd₁0, hd₁⟩ := ihS
        by_cases hmem : 𝒞                  a g ∈ O
        · refine ⟨d₁, hd₁0, fun s hs => ?_⟩
          rcases 𝓅.mp                 hs with hsa | hS
          · rw [hsa]; exact mul_mem d₁.2 hmem
          · exact hd₁ s hS
        · have hinv : (𝒞                  a g)⁻¹ ∈ O :=
            (O.mem_or_inv_mem _).resolve_left hmem
          have hc_ne : 𝒞                  a g ≠ 0 := fun h0 => hmem (h0 ▸ O.zero_mem)
          let d₂ : O := ⟨(𝒞                  a g)⁻¹, hinv⟩
          have hd₂0 : d₂ ≠ 0 := fun h0 => inv_ne_zero hc_ne (congr_arg Subtype.val h0)
          refine ⟨d₁ * d₂, mul_ne_zero hd₁0 hd₂0, fun s hs => ?_⟩
          rcases 𝓅.mp                 hs with hsa | hS
          · rw [hsa]
            change (d₁ : F) * (𝒞                  a g)⁻¹ * 𝒞                  a g ∈ O
            rw [mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
            exact d₁.2
          · change (d₁ : F) * (d₂ : F) * 𝒞                  s g ∈ O
            rw [show (d₁ : F) * (d₂ : F) * 𝒞                  s g =
              (d₂ : F) * ((d₁ : F) * 𝒞                  s g) by ring]
            exact mul_mem d₂.2 (hd₁ s hS)
    exact hrec g.support
  obtain ⟨d, hd0, hd_mem⟩ := hex_denom
  let gO : MvPolynomial (Fin (n + 1)) O :=
    ∑ s ∈ g.support, 𝒢                     s
      (if hs : s ∈ g.support then ⟨(d : F) * 𝒞                  s g, hd_mem s hs⟩ else 0)
  have hgO_map : 𝒦                O.subtype gO = 𝒬              (d : F) * g := by
    ext s
    rw [𝓌                     , 𝓧                       ]
    simp only [gO, 𝔅                     , 𝓺                          ]
    rw [𝔩                  g.support s]
    split_ifs with hs
    · rfl
    · rw [map_zero, 𝓉.mp                               hs, mul_zero]
  have hgO_eval : 𝒩                 wO gO = 0 := by
    apply hfO
    rw [map_zero]
    have hev_eq : ∀ q : MvPolynomial (Fin (n + 1)) O,
        fO (𝒩                 wO q) = π q := by
      intro q
      induction q using 𝒾                         with
      | C r => rw [𝓒                  , hπ_C r]
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p i ihp => rw [map_mul, map_mul, map_mul, ihp, 𝓂                  , hπ_X i]
    rw [hev_eq gO]
    exact hπ_ker gO (hgO_map.symm ▸ P.mul_mem_left _ hgP)
  have hdF : (d : F) ≠ 0 := fun h0 => hd0 (Subtype.ext h0)
  have hev_map : ∀ q : MvPolynomial (Fin (n + 1)) O,
      O.subtype (𝒩                 wO q) =
        𝒩                 (fun i => (wO i : F)) (𝒦                O.subtype q) := by
    intro q
    induction q using 𝒾                         with
    | C r => simp
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X p i ihp =>
      rw [map_mul, map_mul, map_mul, map_mul, ihp, 𝓂                  ,
        𝓣                 , 𝓂                  ]
      rfl
  have h0 : O.subtype (𝒩                 wO gO) = 0 := by rw [hgO_eval, map_zero]
  rw [hev_map gO, hgO_map, map_mul, 𝓒                  ] at h0
  exact (mul_eq_zero.mp h0).resolve_left hdF

lemma exists_shadow_lift_of_prime (e : ℝ →+*o H) {n : ℕ}
    (z : Fin (n + 1) → ℂ) (hz : z ≠ 0)
    (P : Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure H))) (hP_prime : P.IsPrime)
    (hP_hom : IsHomogeneousIdeal P)
    (hPO_le_ker : P.comap (𝒦                (finiteVal e).subtype) ≤
      RingHom.ker ((𝒩                 z).comp (𝒦                (stHom e)))) :
    ∃ (w : Fin (n + 1) → (AlgebraicClosure H)) (_ : w ≠ 0),
      (∀ g ∈ P, 𝒩                 w g = 0) ∧
      ∀ i, InfinitesimallyClose e (z i) (w i) := by
  classical
  let O := finiteVal e
  let Φz : MvPolynomial (Fin (n + 1)) O →+* ℂ :=
    (𝒩                 z).comp (𝒦                (stHom e))
  let PO : Ideal (MvPolynomial (Fin (n + 1)) O) := P.comap (𝒦                O.subtype)
  have hPO_prime : PO.IsPrime := Ideal.IsPrime.comap (𝒦                O.subtype)
  have hPO_hom : IsHomogeneousIdeal PO := isHomogeneousIdeal_comap O.subtype hP_hom
  let JP : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := PO.map (𝒦                (stHom e))
  have hJP_hom : IsHomogeneousIdeal JP :=
    isHomogeneousIdeal_map_of_surjective (stHom_surjective e) hPO_hom
  have hJP_ne_top : JP ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin (n + 1)) ℂ) ∈ JP := htop ▸ Submodule.mem_top
    have hsurj : 𝓆                   (𝒦                (σ := Fin (n + 1)) (stHom e)) :=
      𝓎                           _ (stHom_surjective e)
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at h1
    rcases h1 with ⟨g, hgPO, hgst⟩
    have h0 : Φz g = 0 := hPO_le_ker hgPO
    change 𝒩                 z (𝒦                (stHom e) g) = 0 at h0
    rw [hgst, map_one] at h0
    exact one_ne_zero h0
  obtain ⟨k, L, hL_hom, hL_inj, hL_int⟩ :=
    graded_noether_normalization_aux JP hJP_hom hJP_ne_top (n + 1) 𝒯             
      (fun i => 𝓁                            ℂ i)
  obtain ⟨N, hN_pos, hN_surj⟩ := exists_degree_surj_of_integral JP hJP_hom hJP_ne_top L hL_hom hL_int
  let Ltilde : Fin k → MvPolynomial (Fin (n + 1)) O :=
    fun j => 𝒦                (embedC e) (L j)
  have hLtilde_hom : ∀ j, (Ltilde j).IsHomogeneous 1 := fun j =>
    (hL_hom j).map (embedC e)
  have hLtilde_st : ∀ j, 𝒦                (stHom e) (Ltilde j) = L j := fun j => by
    rw [𝔊                   ]
    have hcomp : (stHom e).comp (embedC e) = RingHom.id ℂ := by
      ext c; exact stHom_embedC e c
    rw [hcomp, 𝔍                  ]
  let R := MvPolynomial (Fin k) O
  let A := MvPolynomial (Fin (n + 1)) O ⧸ PO
  let ι : R →+* A := (Ideal.Quotient.mk PO).comp (𝒥                  Ltilde).toRingHom
  letI : Algebra R A := algebraOfRingHom ι (fun r a => mul_comm (ι r) a)
  letI : Module R A := 𝕾               
  have hι_inj : 𝓈                  ι := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    by_contra hF_ne
    have hsupp_ne : F.support.Nonempty := 𝕀.mpr                             hF_ne
    let coeffs : Finset O := F.support.image (fun m => 𝒞                  m F)
    have hcoeffs_ne : coeffs.Nonempty := hsupp_ne.image _
    obtain ⟨a, ha_mem, hadvd⟩ := valuationSubring_exists_gcd O coeffs hcoeffs_ne
    rw [𝓖               ] at ha_mem
    rcases ha_mem with ⟨m₀, hm₀_supp, hm₀_eq⟩
    have ha_ne0 : a ≠ 0 := by
      rw [← hm₀_eq]; exact 𝒳.mp                            hm₀_supp
    have hdiv : ∀ m : Fin k →₀ ℕ, ∃ c : O, 𝒞                  m F = a * c := by
      intro m
      by_cases hm : m ∈ F.support
      · exact hadvd _ (𝓰                       _ hm)
      · exact ⟨0, by rw [mul_zero, 𝓉.mp                               hm]⟩
    choose coeffF' hcoeffF' using hdiv
    let F' : R := ∑ m ∈ F.support, 𝒢                     m (coeffF' m)
    have hF_eq : F = 𝒬              a * F' := by
      apply 𝕊               
      intro m
      rw [𝓧                       , 𝔅                     ]
      simp only [𝓺                          ]
      rw [𝔩                  F.support m]
      split_ifs with hm
      · exact hcoeffF' m
      · rw [mul_zero, 𝓉.mp                               hm]
    have hF'_m0 : 𝒞                  m₀ F' = 1 := by
      have h1 : a * 𝒞                  m₀ F' = a * 1 := by
        rw [mul_one, ← 𝓧                       , ← hF_eq, hm₀_eq]
      exact mul_left_cancel₀ ha_ne0 h1
    have hF'_PO : 𝒥                  Ltilde F' ∈ PO := by
      have hF_PO : 𝒥                  Ltilde F ∈ PO :=
        Ideal.Quotient.eq_zero_iff_mem.mp hF
      rw [hF_eq, map_mul, 𝒶                   ] at hF_PO
      change 𝒦                O.subtype (𝒬              a * 𝒥                  Ltilde F') ∈ P at hF_PO
      rw [map_mul, 𝔓                 ] at hF_PO
      have hCa_not : 𝒬              (a : (AlgebraicClosure H)) ∉ P := by
        intro hmem
        have haK : (a : (AlgebraicClosure H)) ≠ 0 := fun h0 => ha_ne0 (Subtype.ext h0)
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hmem ((Ne.isUnit haK).map 𝒬             ))
      exact (hP_prime.mem_or_mem hF_PO).resolve_left hCa_not
    have hF'_JP : 𝒥                  L (𝒦                (stHom e) F') ∈ JP := by
      have hmap_eq : ∀ G : R, 𝒦                (stHom e) (𝒥                  Ltilde G) =
          𝒥                  L (𝒦                (stHom e) G) := by
        intro G
        induction G using 𝒾                         with
        | C r => simp
        | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
        | mul_X p j ihp =>
          rw [map_mul, map_mul, map_mul, map_mul, ihp, 𝒻                   ,
            𝓣                 , 𝒻                   , hLtilde_st j]
      rw [← hmap_eq F']
      exact Ideal.mem_map_of_mem _ hF'_PO
    have hstF'_0 : 𝒦                (stHom e) F' = 0 := by
      apply hL_inj
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hF'_JP
    have h10 := congr_arg (𝒞                  m₀) hstF'_0
    rw [𝓌                     , hF'_m0, map_one, 𝔂                      ] at h10
    exact one_ne_zero h10
  have _ : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hι_inj
  let mkO : MvPolynomial (Fin (n + 1)) O →ₗ[O] A :=
    (Ideal.Quotient.mkₐ O PO).toLinearMap
  let MN : Submodule O A := (𝓲                                 (Fin (n + 1)) O N).map mkO
  let SN : Submodule O A :=
    ⨆ j : Fin k, ((𝓲                                 (Fin (n + 1)) O (N - 1)).map
      (LinearMap.mulLeft O (Ltilde j))).map mkO
  have hMN_fg : MN.FG := by
    have hfin : Set.Finite {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) = N} :=
      (finite_monomials_of_degree_le n N).subset fun m hm => le_of_eq hm
    refine ⟨hfin.toFinset.image fun m => mkO (𝒢                     m 1), ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rw [𝔈             , 𝓖               ] at hx
      rcases hx with ⟨m, hm, rfl⟩
      rw [𝕖                      ] at hm
      exact ⟨𝒢                     m 1, 𝓀                                   1 hm, rfl⟩
    · rintro _ ⟨g, hg, rfl⟩
      rw [g.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hdeg : m.sum (fun _ e => e) = N := by
        simpa [Finsupp.weight_apply] using hg (𝒳.mp                            hm)
      rw [show 𝒢                     m (𝒞                  m g) =
          𝒞                  m g • 𝒢                     m 1 by simp [𝓽                         ],
        map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (𝓰                       _ (hfin.mem_toFinset.mpr hdeg)))
  have hMN_le_nak : MN ≤ SN ⊔ (IsLocalRing.maximalIdeal O) • MN := by
    rintro _ ⟨g, hg, rfl⟩
    have hg_st : (𝒦                (stHom e) g).IsHomogeneous N := hg.map (stHom e)
    obtain ⟨hJP, q, hhJP, hq_hom, hgst_eq⟩ := hN_surj (𝒦                (stHom e) g) hg_st
    have hsurj : 𝓆                   (𝒦                (σ := Fin (n + 1)) (stHom e)) :=
      𝓎                           _ (stHom_surjective e)
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hhJP
    rcases hhJP with ⟨hO_raw, hhO_raw, hhO_st⟩
    let hO : MvPolynomial (Fin (n + 1)) O := 𝒜                                 N hO_raw
    have hhO_PO : hO ∈ PO := hPO_hom hO_raw hhO_raw N
    have hhO_hom : hO.IsHomogeneous N := 𝒪                                               N hO_raw
    have hhO_st' : 𝒦                (stHom e) hO = 𝒜                                 N hJP := by
      rw [← homogeneousComponent_map, hhO_st]
    have hJP_hom : hJP.IsHomogeneous N := by
      have hsum_hom : (∑ j, L j * q j).IsHomogeneous N := by
        refine 𝓇                              _ _ _ fun j _ => ?_
        have h1 := (hL_hom j).mul (hq_hom j)
        have hN1 : 1 + (N - 1) = N := by omega
        rwa [hN1] at h1
      have : hJP = 𝒦                (stHom e) g - ∑ j, L j * q j := by
        linear_combination -hgst_eq
      rw [this]
      exact hg_st.sub hsum_hom
    rw [𝒵                                         hJP_hom] at hhO_st'
    let qO : Fin k → MvPolynomial (Fin (n + 1)) O := fun j => 𝒦                (embedC e) (q j)
    have hqO_hom : ∀ j, (qO j).IsHomogeneous (N - 1) := fun j => (hq_hom j).map (embedC e)
    have hqO_st : ∀ j, 𝒦                (stHom e) (qO j) = q j := fun j => by
      rw [𝔊                   ]
      have hcomp : (stHom e).comp (embedC e) = RingHom.id ℂ := by
        ext c; exact stHom_embedC e c
      rw [hcomp, 𝔍                  ]
    let diff : MvPolynomial (Fin (n + 1)) O := g - hO - ∑ j, Ltilde j * qO j
    have hdiff_hom : diff.IsHomogeneous N := by
      refine (hg.sub hhO_hom).sub (𝓇                              _ _ _ fun j _ => ?_)
      have h1 := (hLtilde_hom j).mul (hqO_hom j)
      have hN1 : 1 + (N - 1) = N := by omega
      rwa [hN1] at h1
    have hdiff_st : 𝒦                (stHom e) diff = 0 := by
      simp only [diff, map_sub, map_sum, map_mul, hhO_st', hLtilde_st, hqO_st, hgst_eq]
      ring
    have hdiff_mem : mkO diff ∈ (IsLocalRing.maximalIdeal O) • MN := by
      rw [diff.as_sum, map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hc_ker : 𝒞                  m diff ∈ IsLocalRing.maximalIdeal O := by
        rw [← ker_stHom_eq_maximalIdeal e, RingHom.mem_ker]
        have := congr_arg (𝒞                  m) hdiff_st
        simpa [𝓌                     ] using this
      have hdeg : m.sum (fun _ e => e) = N := by
        simpa [Finsupp.weight_apply] using hdiff_hom (𝒳.mp                            hm)
      rw [show 𝒢                     m (𝒞                  m diff) =
          𝒞                  m diff • 𝒢                     m 1 by simp [𝓽                         ],
        map_smul]
      exact Submodule.smul_mem_smul hc_ker
        ⟨𝒢                     m 1, 𝓀                                   1 hdeg, rfl⟩
    have hSN_mem : mkO (∑ j, Ltilde j * qO j) ∈ SN := by
      rw [map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      refine Submodule.mem_iSup_of_mem j ?_
      exact ⟨Ltilde j * qO j, ⟨qO j, hqO_hom j, rfl⟩, rfl⟩
    have hmk_eq : mkO g = mkO (∑ j, Ltilde j * qO j) + mkO diff := by
      have : g - (∑ j, Ltilde j * qO j + diff) = hO := by simp [diff]
      have h0 : mkO (g - (∑ j, Ltilde j * qO j + diff)) = 0 := by
        rw [this]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hhO_PO
      rw [map_sub, map_add, sub_eq_zero] at h0
      exact h0
    rw [hmk_eq]
    exact Submodule.add_mem_sup hSN_mem hdiff_mem
  have hjac : IsLocalRing.maximalIdeal O ≤ Ideal.jacobson (⊥ : Ideal O) := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hMN_le_SN : MN ≤ SN :=
    Submodule.le_of_le_smul_of_le_jacobson_bot hMN_fg hjac hMN_le_nak
  have hA_fin : Module.Finite R A := by
    rw [Module.finite_def]
    have hfin_lt : Set.Finite {m : Fin (n + 1) →₀ ℕ | m.sum (fun _ e => e) < N} :=
      (finite_monomials_of_degree_le n N).subset fun m hm =>
        le_of_lt (show m.sum (fun _ e => e) < N from hm)
    let gens : Finset A := hfin_lt.toFinset.image fun m =>
      Ideal.Quotient.mk PO (𝒢                     m 1)
    refine ⟨gens, ?_⟩
    let T : Submodule R A := Submodule.span R (gens : Set A)
    have hT_mul : ∀ (r : R) (a : A), a ∈ T → ι r * a ∈ T := fun r a ha =>
      T.smul_mem r ha
    have hmon_mem : ∀ (d : ℕ) (m : Fin (n + 1) →₀ ℕ), m.sum (fun _ e => e) = d →
        Ideal.Quotient.mk PO (𝒢                     m 1) ∈ T := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ihd =>
        intro m hm
        by_cases hdN : d < N
        · have hm' : m.sum (fun _ e => e) < N := hm.symm ▸ hdN
          exact Submodule.subset_span
            (𝓰                       _ (hfin_lt.mem_toFinset.mpr hm'))
        · have hNle : N ≤ m.sum (fun _ e => e) := by omega
          obtain ⟨m₁, m₂, hm_eq, hm₁_deg⟩ := finsupp_exists_split_degree m hNle
          have hm₂_deg : m₂.sum (fun _ e => e) = d - N := by
            have hadd := Finsupp.sum_add_index' (f := m₁) (g := m₂)
              (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
            rw [← hm_eq, hm, hm₁_deg] at hadd; omega
          have hsplit : 𝒢                     m (1 : O) =
              𝒢                     m₁ 1 * 𝒢                     m₂ 1 := by
            rw [𝓑                        , mul_one, hm_eq]
          have hm₁_MN : mkO (𝒢                     m₁ 1) ∈ MN :=
            ⟨𝒢                     m₁ 1, 𝓀                                   1 hm₁_deg, rfl⟩
          have hm₁_SN : mkO (𝒢                     m₁ 1) ∈ SN := hMN_le_SN hm₁_MN
          have hmul_T : ∀ a ∈ SN, a * (Ideal.Quotient.mk PO (𝒢                     m₂ 1) : A) ∈ T := by
            let Ksub : Submodule O A :=
              { carrier := {a : A | a * (Ideal.Quotient.mk PO (𝒢                     m₂ 1) : A) ∈ T}
                zero_mem' := by simp
                add_mem' := fun hx hy => by
                  change (_ + _) * _ ∈ T; rw [add_mul]; exact T.add_mem hx hy
                smul_mem' := fun r a ha => by
                  change (r • a) * _ ∈ T
                  have hr : r • a = ι (𝒬              r) * a := by
                    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
                    change Ideal.Quotient.mk PO (r • f) =
                      Ideal.Quotient.mk PO (𝒥                  Ltilde (𝒬              r)) *
                        Ideal.Quotient.mk PO f
                    rw [𝒶                   , ← map_mul, 𝓾                         ]
                    rfl
                  rw [hr, mul_assoc]
                  exact hT_mul (𝒬              r) _ ha }
            suffices SN ≤ Ksub from fun a ha => this ha
            refine iSup_le fun j => ?_
            rintro _ ⟨_, ⟨q, hq_hom, rfl⟩, rfl⟩
            change Ideal.Quotient.mk PO (Ltilde j * q) *
              (Ideal.Quotient.mk PO (𝒢                     m₂ 1) : A) ∈ T
            rw [map_mul, mul_assoc]
            have hsmul : (Ideal.Quotient.mk PO (Ltilde j) : A) *
                ((Ideal.Quotient.mk PO q : A) * (Ideal.Quotient.mk PO (𝒢                     m₂ 1) : A)) =
                ι (𝒯              j) *
                  (Ideal.Quotient.mk PO (q * 𝒢                     m₂ 1) : A) := by
              rw [map_mul]
              congr 1
              change Ideal.Quotient.mk PO (Ltilde j) =
                Ideal.Quotient.mk PO (𝒥                  Ltilde (𝒯              j))
              rw [𝒻                   ]
            rw [hsmul]
            refine hT_mul (𝒯              j) _ ?_
            rw [q.as_sum, 𝓨             , map_sum]
            refine Submodule.sum_mem T fun m' hm' => ?_
            have hm'_deg : m'.sum (fun _ e => e) = N - 1 := by
              simpa [Finsupp.weight_apply] using hq_hom (𝒳.mp                            hm')
            rw [𝓑                        , mul_one]
            have hsm : (Ideal.Quotient.mk PO (𝒢                     (m' + m₂) (𝒞                  m' q)) : A) =
                ι (𝒬              (𝒞                  m' q)) *
                  (Ideal.Quotient.mk PO (𝒢                     (m' + m₂) 1) : A) := by
              change Ideal.Quotient.mk PO (𝒢                     (m' + m₂) (𝒞                  m' q)) =
                Ideal.Quotient.mk PO (𝒥                  Ltilde (𝒬              (𝒞                  m' q))) *
                  Ideal.Quotient.mk PO (𝒢                     (m' + m₂) 1)
              rw [𝒶                   , ← map_mul, show (algebraMap O (MvPolynomial (Fin (n + 1)) O))
                  (𝒞                  m' q) = 𝒬              (𝒞                  m' q) from rfl,
                𝓻                          , mul_one]
            rw [hsm]
            refine hT_mul (𝒬              (𝒞                  m' q)) _ (ihd (d - 1) (by omega) (m' + m₂) ?_)
            have hadd := Finsupp.sum_add_index' (f := m') (g := m₂)
              (h := fun (_ : Fin (n + 1)) (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
            rw [hadd, hm'_deg, hm₂_deg]; omega
          rw [hsplit, map_mul]
          exact hmul_T _ hm₁_SN
    rw [eq_top_iff]
    intro a _
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem T fun m _ => ?_
    have hsm : (Ideal.Quotient.mk PO (𝒢                     m (𝒞                  m g)) : A) =
        ι (𝒬              (𝒞                  m g)) *
          (Ideal.Quotient.mk PO (𝒢                     m 1) : A) := by
      change Ideal.Quotient.mk PO (𝒢                     m (𝒞                  m g)) =
        Ideal.Quotient.mk PO (𝒥                  Ltilde (𝒬              (𝒞                  m g))) *
          Ideal.Quotient.mk PO (𝒢                     m 1)
      rw [𝒶                   , ← map_mul, show (algebraMap O (MvPolynomial (Fin (n + 1)) O))
          (𝒞                  m g) = 𝒬              (𝒞                  m g) from rfl,
        𝓻                          , mul_one]
    rw [hsm]
    exact hT_mul (𝒬              (𝒞                  m g)) _ (hmon_mem _ m rfl)
  have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have _ : IsIntegrallyClosed R := isIntegrallyClosed_mvPolynomial_fin O k
  have _ : 𝖀                    R A := inferInstance
  let c : Fin k → ℂ := fun j => 𝒩                 z (L j)
  let evc : R →+* O := 𝒩                 (fun j => embedC e (c j))
  let q₁ : Ideal R := RingHom.ker evc
  have hq₁_prime : q₁.IsPrime := RingHom.ker_isPrime evc
  let ψ : A →+* ℂ := Ideal.Quotient.lift PO Φz hPO_le_ker
  let M : Ideal A := RingHom.ker ψ
  have hM_prime : M.IsPrime := RingHom.ker_isPrime ψ
  have hq₁_le : q₁ ≤ M.comap (algebraMap R A) := by
    intro F hF
    change ψ (ι F) = 0
    have hψι : ∀ G : R, ψ (ι G) = stHom e (evc G) := by
      intro G
      change Φz (𝒥                  Ltilde G) =
        stHom e (𝒩                 (fun j => embedC e (c j)) G)
      induction G using 𝒾                         with
      | C r => simp [Φz]
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p j ihp =>
        rw [map_mul, map_mul, map_mul, map_mul, 𝒻                   ,
          𝓂                  , ihp]
        congr 1
        change 𝒩                 z (𝒦                (stHom e) (Ltilde j)) =
          stHom e (embedC e (c j))
        rw [hLtilde_st j, stHom_embedC e (c j)]
    rw [hψι F, RingHom.mem_ker.mp hF, map_zero]
  obtain ⟨P₁, hP₁_le, hP₁_prime, hP₁_over⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (R := R) (S := A) M hq₁_le
  let D₁ := A ⧸ P₁
  have _ : IsDomain D₁ := Ideal.Quotient.isDomain P₁
  let fO : O →+* D₁ := (Ideal.Quotient.mk P₁).comp ((Ideal.Quotient.mk PO).comp 𝒬             )
  have hfO_inj : 𝓈                  fO := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hr_mk : Ideal.Quotient.mk P₁ (ι (𝒬              r)) = 0 := by
      change Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (𝒥                  Ltilde (𝒬              r))) = 0
      rw [𝒶                   ]
      exact hr
    have hr_P₁ : ι (𝒬              r) ∈ P₁ := Ideal.Quotient.eq_zero_iff_mem.mp hr_mk
    have hrq : 𝒬              r ∈ q₁ := by
      rw [hP₁_over.over]
      exact hr_P₁
    have hrq' : evc (𝒬              r) = 0 := hrq
    change 𝒩                 (fun j => embedC e (c j)) (𝒬              r) = 0 at hrq'
    rw [𝓒                  ] at hrq'
    exact hrq'
  have hD₁_int : ∀ d : D₁, ∃ p : O[X], p.Monic ∧ Polynomial.eval₂ fO d p = 0 := by
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨p, hpm, hpr⟩ := Algebra.IsIntegral.isIntegral (R := R) a
    refine ⟨p.map evc, hpm.map evc, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : fO.comp evc = (Ideal.Quotient.mk P₁).comp ι := by
      apply RingHom.ext
      intro F
      have hsub : F - 𝒬              (evc F) ∈ q₁ := by
        rw [RingHom.mem_ker, map_sub]
        change evc F - 𝒩                 (fun j => embedC e (c j)) (𝒬              (evc F)) = 0
        rw [𝓒                  , sub_self]
      have hsub' : ι (F - 𝒬              (evc F)) ∈ P₁ := by
        rw [hP₁_over.over] at hsub
        exact hsub
      have hmk : Ideal.Quotient.mk P₁ (ι F) = Ideal.Quotient.mk P₁ (ι (𝒬              (evc F))) :=
        sub_eq_zero.mp (by rw [← map_sub, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub')
      have hC : Ideal.Quotient.mk P₁ (ι (𝒬              (evc F))) = fO (evc F) := by
        change Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (𝒥                  Ltilde (𝒬              (evc F)))) =
          fO (evc F)
        rw [𝒶                   ]; rfl
      exact (hmk.trans hC).symm
    change Polynomial.eval₂ (fO.comp evc) (Ideal.Quotient.mk P₁ a) p = 0
    rw [hcomp]
    have h0 := congr_arg (Ideal.Quotient.mk P₁) hpr
    rw [map_zero, Polynomial.hom_eval₂] at h0
    exact h0
  have hex_wO : ∀ i : Fin (n + 1), ∃ r : O,
      Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (𝒯              i)) = fO r := fun i =>
    exists_mem_of_integral_over_valuationSubring O fO hfO_inj
      (hD₁_int (Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (𝒯              i))))
  choose wO hwO using hex_wO
  let w : Fin (n + 1) → (AlgebraicClosure H) := fun i => (wO i : (AlgebraicClosure H))
  let ψbar : D₁ →+* ℂ := Ideal.Quotient.lift P₁ ψ (fun a ha => hP₁_le ha)
  have hwO_st : ∀ i, stHom e (wO i) = z i := by
    intro i
    have h1 := congr_arg ψbar (hwO i)
    have hlhs : ψbar (Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO (𝒯              i))) = z i := by
      change ψ (Ideal.Quotient.mk PO (𝒯              i)) = z i
      change Φz (𝒯              i) = z i
      simp [Φz]
    have hrhs : ψbar (fO (wO i)) = stHom e (wO i) := by
      change ψ (Ideal.Quotient.mk PO (𝒬              (wO i))) = stHom e (wO i)
      change Φz (𝒬              (wO i)) = stHom e (wO i)
      simp [Φz]
    rw [hlhs, hrhs] at h1
    exact h1.symm
  have hw : w ≠ 0 := by
    intro hw0
    apply hz
    ext i
    have hwi0 : wO i = 0 := Subtype.ext (congr_fun hw0 i)
    rw [← hwO_st i, hwi0, map_zero, Pi.zero_apply]
  refine ⟨w, hw, ?_, fun i => (infinitesimallyClose_iff e (z i) (w i)).mpr ⟨(wO i).2, hwO_st i⟩⟩
  intro g hgP
  exact eval_eq_zero_of_mem_prime_lift O P fO hfO_inj
    ((Ideal.Quotient.mk P₁).comp (Ideal.Quotient.mk PO))
    (fun q hq => by
      have hqPO : q ∈ PO := hq
      change Ideal.Quotient.mk P₁ (Ideal.Quotient.mk PO q) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hqPO, map_zero])
    (fun _ => rfl) wO hwO hgP

theorem shadow_isProjectiveZeroLocus (e : ℝ →+*o H) (n : ℕ)
    (V : Set (ProjectiveSpace (AlgebraicClosure H) n)) (hV : IsProjectiveZeroLocus V) :
    IsProjectiveZeroLocus (shadow e V) := by
  let O := finiteVal e
  let IV := projectiveVanishingIdeal V
  have hIV_hom : IsHomogeneousIdeal IV := projectiveVanishingIdeal_isHomogeneous V
  have hIV_rad : IV.IsRadical := projectiveVanishingIdeal_isRadical V
  let IVal : Ideal (MvPolynomial (Fin (n + 1)) O) := IV.comap (𝒦                O.subtype)
  have hIVal_hom : IsHomogeneousIdeal IVal := isHomogeneousIdeal_comap O.subtype hIV_hom
  let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := IVal.map (𝒦                (stHom e))
  have hJ_hom : IsHomogeneousIdeal J := isHomogeneousIdeal_map_of_surjective (stHom_surjective e) hIVal_hom
  have hJ_fg : J.FG := IsNoetherian.noetherian J
  obtain ⟨Sgen, hSgen⟩ := hJ_fg
  classical
  let Hgen : Finset (MvPolynomial (Fin (n + 1)) ℂ) :=
    Sgen.biUnion fun g => (𝒲            (g.totalDegree + 1)).image
      fun d => 𝒜                                 d g
  have hHgen_sub : (Hgen : Set (MvPolynomial (Fin (n + 1)) ℂ)) ⊆ J := by
    intro f hf
    rw [𝔈             , 𝓩                 ] at hf
    rcases hf with ⟨g, hgS, hfg⟩
    rw [𝓖               ] at hfg
    rcases hfg with ⟨d, _, rfl⟩
    exact hJ_hom g (hSgen ▸ Ideal.subset_span hgS) d
  have hHgen_span : Ideal.span (Hgen : Set (MvPolynomial (Fin (n + 1)) ℂ)) = J := by
    apply le_antisymm (Ideal.span_le.mpr hHgen_sub)
    rw [← hSgen, Ideal.span_le]
    intro g hgS
    rw [← 𝒱                                     g]
    refine Ideal.sum_mem _ fun d hd => Ideal.subset_span ?_
    rw [𝔈             , 𝓩                 ]
    exact ⟨g, hgS, 𝓖.mpr                ⟨d, hd, rfl⟩⟩
  let eqv := Hgen.equivFin
  let h : Fin Hgen.card → MvPolynomial (Fin (n + 1)) ℂ := fun j => (eqv.symm j).1
  refine ⟨Hgen.card, h, ?_, ?_⟩
  · intro j
    have hmem := (eqv.symm j).2
    rw [𝓩                 ] at hmem
    rcases hmem with ⟨g, _, hfg⟩
    rw [𝓖               ] at hfg
    rcases hfg with ⟨d, _, hd⟩
    refine ⟨d, ?_⟩
    change (eqv.symm j).1.IsHomogeneous d
    rw [← hd]
    exact 𝒪                                               d g
  · intro p
    constructor
    · rintro ⟨z, hz, rfl, w, hw, hwV, hclose⟩ j
      have hhj : h j ∈ J := hHgen_sub (eqv.symm j).2
      have hsurj : 𝓆                   (𝒦                (σ := Fin (n + 1)) (stHom e)) :=
        𝓎                           _ (stHom_surjective e)
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at hhj
      rcases hhj with ⟨g, hgIVal, hgst⟩
      choose hw_mem hw_st using fun i => (infinitesimallyClose_iff e (z i) (w i)).mp (hclose i)
      let wO : Fin (n + 1) → O := fun i => ⟨w i, hw_mem i⟩
      have hev_O : 𝒩                 wO g = 0 := by
        apply Subtype.val_injective
        change O.subtype (𝒩                 wO g) = 0
        have hev_map : ∀ q : MvPolynomial (Fin (n + 1)) O,
            O.subtype (𝒩                 wO q) = 𝒩                 w (𝒦                O.subtype q) := by
          intro q
          induction q using 𝒾                         with
          | C r => simp
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
          | mul_X p i ihp =>
            rw [map_mul, map_mul, map_mul, map_mul, ihp, 𝓂                  ,
              𝓣                 , 𝓂                  ]
            rfl
        rw [hev_map g]
        exact hgIVal w hw hwV
      have hev_z : 𝒩                 z (h j) = 0 := by
        rw [← hgst]
        have hev_map : ∀ q : MvPolynomial (Fin (n + 1)) O,
            𝒩                 z (𝒦                (stHom e) q) =
              stHom e (𝒩                 wO q) := by
          intro q
          induction q using 𝒾                         with
          | C r => simp
          | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
          | mul_X p i ihp =>
            rw [map_mul, map_mul, map_mul, map_mul, ihp, 𝓣                 ,
              𝓂                  , 𝓂                  , hw_st i]
        rw [hev_map g, hev_O, map_zero]
      have hhom : ∃ d, (h j).IsHomogeneous d := by
        have hmem := (eqv.symm j).2
        rw [𝓩                 ] at hmem
        rcases hmem with ⟨g', _, hfg'⟩
        rw [𝓖               ] at hfg'
        rcases hfg' with ⟨d, _, hd⟩
        refine ⟨d, ?_⟩
        change (eqv.symm j).1.IsHomogeneous d
        rw [← hd]
        exact 𝒪                                               d g'
      rcases hhom with ⟨d, hd⟩
      exact (eval_rep_eq_zero_iff hd hz).mpr hev_z
    · intro hp_van
      set z : Fin (n + 1) → ℂ := p.rep
      have hz : z ≠ 0 := Projectivization.rep_nonzero p
      have hJ_van : ∀ f ∈ J, 𝒩                 z f = 0 := by
        intro f hf
        rw [← hHgen_span] at hf
        have hle : Ideal.span (Hgen : Set (MvPolynomial (Fin (n + 1)) ℂ)) ≤
            RingHom.ker (𝒩                 z) := by
          rw [Ideal.span_le]
          intro g hg
          change 𝒩                 z g = 0
          have := hp_van (eqv ⟨g, hg⟩)
          simpa [h, z] using this
        exact hle hf
      let Φz : MvPolynomial (Fin (n + 1)) O →+* ℂ :=
        (𝒩                 z).comp (𝒦                (stHom e))
      have hIVal_le_ker : IVal ≤ RingHom.ker Φz := fun f hf =>
        hJ_van _ (Ideal.mem_map_of_mem _ hf)
      have hIV_ne_top : IV ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial (Fin (n + 1)) O) ∈ IVal := by
          change 𝒦                O.subtype 1 ∈ IV
          rw [map_one, htop]; exact Submodule.mem_top
        have h0 : Φz 1 = 0 := hIVal_le_ker h1
        rw [map_one] at h0
        exact one_ne_zero h0
      have hmin_fin : IV.minimalPrimes.Finite := IV.finite_minimalPrimes_of_isNoetherianRing
      have hIV_eq_sInf : IV = sInf IV.minimalPrimes := by
        rw [Ideal.sInf_minimalPrimes, hIV_rad.radical]
      have hex_P : ∃ P ∈ IV.minimalPrimes, P.comap (𝒦                O.subtype) ≤ RingHom.ker Φz := by
        have hker_prime : (RingHom.ker Φz).IsPrime := by
          have : 𝓆                   Φz := fun c => ⟨𝒬              (embedC e c), by
            simp only [Φz, RingHom.comp_apply, 𝔓                 , 𝓒                  ]
            exact stHom_embedC e c⟩
          exact (RingHom.ker_isMaximal_of_surjective Φz this).isPrime
        have hinf_le : ⨅ P ∈ hmin_fin.toFinset, P.comap (𝒦                O.subtype) ≤
            RingHom.ker Φz := by
          intro f hf
          apply hIVal_le_ker
          change 𝒦                O.subtype f ∈ IV
          rw [hIV_eq_sInf, Ideal.mem_sInf]
          intro P hP
          have hf' := Ideal.mem_iInf.mp hf P
          exact Ideal.mem_iInf.mp hf' (hmin_fin.mem_toFinset.mpr hP)
        have hrec : ∀ (S : Finset (Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure H)))),
            S.Nonempty →
            (⨅ P ∈ S, P.comap (𝒦                O.subtype)) ≤ RingHom.ker Φz →
            ∃ P ∈ S, P.comap (𝒦                O.subtype) ≤ RingHom.ker Φz := by
          intro S
          induction S using 𝓍                   with
          | empty => intro hne; exact absurd hne 𝔎                        
          | insert Q S hQ ihS =>
            intro _ hle
            by_cases hS : S.Nonempty
            · rw [𝖕                 ] at hle
              rcases hker_prime.inf_le.mp hle with h1 | h2
              · exact ⟨Q, 𝓏                      Q S, h1⟩
              · obtain ⟨P, hPS, hPle⟩ := ihS hS h2
                exact ⟨P, 𝓋                        hPS, hPle⟩
            · rw [𝓿                               ] at hS
              subst hS
              refine ⟨Q, 𝔏                         Q, fun f hf => hle ?_⟩
              exact Ideal.mem_iInf.mpr fun P => Ideal.mem_iInf.mpr fun hP => by
                rcases 𝔣.mp                    hP with rfl
                exact hf
        have hne : hmin_fin.toFinset.Nonempty := by
          obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hIV_ne_top
          exact ⟨P, hmin_fin.mem_toFinset.mpr hP⟩
        obtain ⟨P, hPmem, hPle⟩ := hrec hmin_fin.toFinset hne hinf_le
        exact ⟨P, hmin_fin.mem_toFinset.mp hPmem, hPle⟩
      obtain ⟨P, hP_min, hPO_le_ker⟩ := hex_P
      have hP_prime : P.IsPrime := hP_min.1.1
      have hIV_le_P : IV ≤ P := hP_min.1.2
      have hP_hom : IsHomogeneousIdeal P := isHomogeneousIdeal_of_mem_minimalPrimes hIV_hom hP_min
      obtain ⟨w, hw, hwP, hclose⟩ := exists_shadow_lift_of_prime e z hz P hP_prime hP_hom hPO_le_ker
      have hwV : Projectivization.mk (AlgebraicClosure H) w hw ∈ V := by
        rcases hV with ⟨mV, fV, hfV_hom, hfV_iff⟩
        rw [hfV_iff]
        intro j
        rcases hfV_hom j with ⟨dj, hdj⟩
        rw [eval_rep_eq_zero_iff hdj hw]
        have hfV_IV : fV j ∈ IV := fun u hu huV =>
          (eval_rep_eq_zero_iff hdj hu).mp ((hfV_iff _).mp huV j)
        exact hwP (fV j) (hIV_le_P hfV_IV)
      exact ⟨z, hz, Projectivization.mk_rep p, w, hw, hwV, hclose⟩

end MainProof

end Mo81205Proof

theorem OMA.solution : type_of% @OMA.S_mo_81205.main := by
  intro H _ _ _ _ e _ n V hV
  exact Mo81205Proof.shadow_isProjectiveZeroLocus e n V hV

