import OMAStatements.S_mo_419491
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
open Complex renaming I_mul_I → 𝓀,star_def → 𝓆,conj_I → 𝓔,conj_ofReal → 𝓚,ofReal_mul → 𝓨,ofReal_natCast → 𝓴,exp_nat_mul → 𝔍,exp_conj → 𝔓,exp_add → 𝔗,exp → 𝔥,normSq → 𝕀,arg → 𝕆,ofReal_one → 𝕜,ofReal_injective → 𝕝,norm_mul_exp_arg_mul_I → 𝕞,normSq_eq_norm_sq → 𝕟,mul_conj → 𝕠,exp_two_pi_mul_I → 𝕡,exp_pi_div_two_mul_I → 𝕢,exp_neg → 𝕣,exp_ne_zero → 𝕤,exp_eq_one_iff → 𝕥,conj_conj → 𝕦
open Finset renaming mem_erase → 𝒞,mem_univ → 𝒢,univ → 𝒩,sum_congr → 𝒬,add_sum_erase → 𝒯,mem_filter → 𝒰,sum_eq_zero → 𝒴,sum_eq_single → 𝒿,mul_sum → 𝓇,sum_sub_distrib → 𝓌,mem_image → 𝓎,sum_mul → 𝓖,sum_comm → 𝓙,sum_const → 𝓧,mem_product → 𝓩,sum_add_distrib → 𝓪,mem_cons_of_mem → 𝓫,smul_sum → 𝓲,sum_ite_eq' → 𝓳,sum_smul → 𝔇,mem_cons_self → 𝔊,mem_sdiff → 𝔖,mem_cons → 𝔘,card_image_of_injOn → 𝔜,sum_const_zero → 𝔨,mul_prod_erase → 𝔩,card_le_univ → 𝔱,mem_insert → 𝔲,card_univ → 𝔶,sum_cons → 𝔹,card_pos → 𝔾,sum_nonneg → 𝕺,sum_neg_distrib → 𝕻,sum_ite_eq → 𝕼,sum_image → 𝕽,sum_filter_add_sum_filter_not → 𝕾,sum_boole → 𝕿,sum_attach → 𝖀,subset_univ → 𝖁,ssubset_univ_iff → 𝖂,prod_eq_single → 𝖃,prod_eq_one → 𝖄,notMem_empty → 𝖅,mem_union → 𝖆,mem_image_of_mem → 𝖇,exists_min_image → 𝖈,exists_max_image → 𝖉,eq_univ_of_card → 𝖊,disjoint_right → 𝖋,cons_induction → 𝖌,cons → 𝖍,card_union_of_disjoint → 𝖎,card_sdiff_of_subset → 𝖏,card_product → 𝖐,card_lt_card → 𝖑,card_insert_of_notMem → 𝖒,card_image_of_injective → 𝖓,card_fin → 𝖔
open Fintype renaming linearIndependent_iff → 𝓈,card_fin → 𝓉,sum_equiv → 𝓘,card → 𝓜,sum_prod_type → 𝓵,card_prod → 𝔂,card_sum → 𝔒,card_subtype_compl → 𝔙,card_subtype → 𝔧,card_congr → 𝔰,sum_sum_type → 𝕕,equivOfCardEq → 𝕖,equivFinOfCardEq → 𝕗,card_unique → 𝕘,card_subtype_le → 𝕙,card_option → 𝕚,card_coe → 𝕛
open Function renaming comp_apply → 𝓦,Injective → 𝔎
open Int renaming cast_sub → 𝔬,toNat_of_nonneg → 𝔵,cast_one → 𝕒,cast_add → 𝕓
open Matrix renaming specialUnitaryGroup → 𝒜,mem_unitaryGroup_iff → 𝒥,single → 𝒦,conjTranspose_apply → 𝒪,one_apply → 𝒱,mul_assoc → 𝒲,mul_apply → 𝒳,smul_mul → 𝒵,star_eq_conjTranspose → 𝒶,mem_specialUnitaryGroup_iff → 𝒷,conjTranspose_smul → 𝒸,specialUnitaryGroup_le_unitaryGroup → 𝒻,of_apply → 𝒾,diagonal → 𝓁,mul_smul → 𝓂,diagonal_apply → 𝓃,diagonal_mul_diagonal → 𝓅,unitaryGroup → 𝓊,sub_apply → 𝓋,one_mul → 𝓍,smul_apply → 𝓐,diagonal_mul → 𝓑,cons_val_zero → 𝓗,cons_val_one → 𝓛,submatrix_apply → 𝓠,mul_one → 𝓢,conjTranspose_one → 𝓥,trace_smul → 𝓭,mul_diagonal → 𝓰,det_submatrix_equiv_self → 𝓶,single_mul_single_same → 𝓸,mem_unitaryGroup_iff' → 𝓺,trace → 𝓼,det_mul → 𝓿,det_fin_two → 𝔀,trace_conjTranspose → 𝔁,diag → 𝔃,diagonal_apply_ne → 𝔅,det_one → 𝔉,conjTranspose_conjTranspose → 𝔏,trace_sum → 𝔔,mul_sub → 𝔛,diagonal_apply_eq → 𝔟,det_conjTranspose → 𝔡,conjTranspose_mul → 𝔢,trace_mul_cycle → 𝔤,trace_diagonal → 𝔦,one_apply_eq → 𝔮,det_diagonal → 𝔯,trace_sub → 𝔴,zero_mul → 𝔷,mul_zero → 𝔸,sub_mul → 𝕂,zero_apply → 𝕧,trace_single_eq_of_ne → 𝕨,trace_one → 𝕩,trace_mul_comm → 𝕪,sum_apply → 𝕫,one_apply_ne → 𝕬,mulVec_zero → 𝕭,mulVec_sum → 𝕮,mulVec_smul → 𝕯,mulVec_single → 𝕰,mulVec_mulVec → 𝕱,kroneckerMap → 𝕲,fromBlocks → 𝕳,det_transpose → 𝕴,det_smul → 𝕵,det_permute → 𝕶,det_kronecker → 𝕷,cons_val' → 𝕸,GeneralLinearGroup → 𝕹
open Nat renaming cast_add → 𝓒,mod_lt → 𝓯,cast_mul → 𝓱,cast_one → 𝓷,mod_eq_of_lt → 𝓹,add_mod → 𝓻,div_add_mod → 𝓽,sub_add_cancel → 𝔄,cast_sub → 𝔈,le_of_dvd → 𝔑,mod_mod → 𝔚,le_mul_self → 𝔞,Prime → 𝔪,strong_induction_on → 𝔫,even_mul_succ_self → 𝔭,mul_div_cancel' → 𝔳,add_mod_right → 𝕁,cast_ne_zero → 𝕃,cast_zero → 𝕎,cast_two → 𝕐
open Real renaming sqrt → 𝒹,mul_self_sqrt → 𝓬,sqrt_ne_zero' → 𝖗
open ZMod renaming val_natCast → 𝓏,natCast_zmod_val → 𝓓,natCast_mod → 𝓣,natCast_self → 𝓮,val_add → 𝓾,val → 𝕄,val_zero → 𝕊,val_one → 𝕌,val_mul → 𝕍,val_lt → 𝕏,card → 𝕔,val_eq_zero → 𝖕,natCast_eq_zero_iff → 𝖖


open scoped Matrix ComplexConjugate

namespace OMA.P_mo_419491

open OMA.S_mo_419491

/-! ### Helper Lemmas -/

private lemma conjTranspose_diagonal_eq {n : ℕ} (d : Fin n → ℂ) :
    (𝓁               d)ᴴ = 𝓁               (fun i => star (d i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [𝒪                         , hij, Ne.symm hij]

private lemma card_fin_lt (n m : ℕ) (hm : m ≤ n) :
    (𝒩.filter           (fun j : Fin n => j.val < m)).card = m := by
  let e : Fin m ≃ {j : Fin n // j.val < m} :=
    { toFun := fun x => ⟨⟨x.val, by omega⟩, x.isLt⟩
      invFun := fun y => ⟨y.1.val, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← 𝔧                   ]
  simpa using 𝔰                  e.symm

/-! ### Part 1: Explicit faithful adjoint realization `PSU n ↪ SU (n^2 - 1)` -/

private abbrev SLIdx (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2} ⊕ Fin (n - 1)

private lemma card_slIdx (n : ℕ) (hn : 2 ≤ n) : 𝓜            (SLIdx n) = n ^ 2 - 1 := by
  have h1 : 𝓜            {p : Fin n × Fin n // p.1 ≠ p.2} = n * n - n := by
    have hcomp :
        𝓜            {p : Fin n × Fin n // p.1 ≠ p.2} +
          𝓜            {p : Fin n × Fin n // p.1 = p.2} = n * n := by
      have h := 𝔙                          (fun p : Fin n × Fin n => p.1 = p.2)
      simp only [𝔂                , 𝓉               ] at h
      have hle : 𝓜            {p : Fin n × Fin n // p.1 = p.2} ≤ n * n := by
        simpa [𝔂                , 𝓉               ] using
          𝕙                       (fun p : Fin n × Fin n => p.1 = p.2)
      exact (congrArg (· + 𝓜            {p : Fin n × Fin n // p.1 = p.2}) h).trans
        (𝔄                  hle)
    have hdiag : 𝓜            {p : Fin n × Fin n // p.1 = p.2} = n := by
      let e : Fin n ≃ {p : Fin n × Fin n // p.1 = p.2} :=
        { toFun := fun i => ⟨(i, i), rfl⟩
          invFun := fun p => p.1.1
          left_inv := fun _ => rfl
          right_inv := fun p => by
            rcases p with ⟨⟨i, j⟩, hij⟩
            exact Subtype.ext (Prod.ext rfl hij) }
      simpa using 𝔰                  e.symm
    omega
  simp only [SLIdx, 𝔒               , 𝓉               , h1]
  have hsq : n ^ 2 = n * n := sq n
  have hge : n ≤ n * n := 𝔞               n
  omega

private noncomputable def diagNorm (m : ℕ) : ℂ :=
  ((𝒹         (((m + 1) * (m + 2) : ℕ) : ℝ)) : ℂ)⁻¹

private lemma diagNorm_conj (m : ℕ) : star (diagNorm m) = diagNorm m := by
  simp [diagNorm]

private lemma diagNorm_sq (m : ℕ) :
    diagNorm m * diagNorm m = (((m + 1) * (m + 2) : ℕ) : ℂ)⁻¹ := by
  unfold diagNorm
  rw [← mul_inv, ← 𝓨                 , 𝓬                  (by positivity)]
  simp

private noncomputable def diagVec (n : ℕ) (m : Fin (n - 1)) (j : Fin n) : ℂ :=
  if j.val < m.val + 1 then diagNorm m.val
  else if j.val = m.val + 1 then -(((m.val + 1 : ℕ) : ℂ) * diagNorm m.val)
  else 0

private lemma diagVec_conj (n : ℕ) (m : Fin (n - 1)) (j : Fin n) :
    star (diagVec n m j) = diagVec n m j := by
  unfold diagVec
  split_ifs
  · exact diagNorm_conj m.val
  · simp [star_neg, star_mul', diagNorm_conj]
  · simp

private lemma sum_diagVec_mul (n : ℕ) (m : Fin (n - 1)) (f : Fin n → ℂ) :
    (∑ j : Fin n, diagVec n m j * f j) =
      diagNorm m.val * (∑ j ∈ 𝒩.filter           (fun j : Fin n => j.val < m.val + 1), f j) -
        ((m.val + 1 : ℕ) : ℂ) * diagNorm m.val * f ⟨m.val + 1, by omega⟩ := by
  have hm : m.val + 1 < n := by omega
  let j0 : Fin n := ⟨m.val + 1, hm⟩
  rw [← 𝕾                                    𝒩           (fun j : Fin n => j.val < m.val + 1)]
  have h1 : (∑ j ∈ 𝒩.filter           (fun j : Fin n => j.val < m.val + 1), diagVec n m j * f j) =
      diagNorm m.val * ∑ j ∈ 𝒩.filter           (fun j : Fin n => j.val < m.val + 1), f j := by
    rw [𝓇             ]
    apply 𝒬                rfl
    intro j hj
    have hlt : j.val < m.val + 1 := (𝒰.mp                 hj).2
    simp [diagVec, hlt]
  have h2 : (∑ j ∈ 𝒩.filter           (fun j : Fin n => ¬ j.val < m.val + 1), diagVec n m j * f j) =
      -(((m.val + 1 : ℕ) : ℂ) * diagNorm m.val * f j0) := by
    rw [𝒿                    j0]
    · simp only [diagVec, j0, lt_irrefl, ↓reduceIte]; ring
    · intro j hj hne
      have hge : ¬ j.val < m.val + 1 := (𝒰.mp                 hj).2
      have hne' : j.val ≠ m.val + 1 := fun h => hne (Fin.ext h)
      simp [diagVec, hge, hne']
    · intro hnot
      exfalso
      apply hnot
      simp [j0]
  rw [h1, h2, sub_eq_add_neg]

private noncomputable def slBasis (n : ℕ) : SLIdx n → Matrix (Fin n) (Fin n) ℂ
  | Sum.inl ⟨(i, j), _⟩ => 𝒦             i j (1 : ℂ)
  | Sum.inr m => 𝓁               (diagVec n m)

private lemma slBasis_trace (n : ℕ) (a : SLIdx n) : (slBasis n a).trace = 0 := by
  cases a with
  | inl p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    simp [slBasis, 𝕨                            i j (1 : ℂ) hij]
  | inr m =>
    simp only [slBasis, 𝔦                    ]
    have h := sum_diagVec_mul n m (fun _ => 1)
    simp only [mul_one, 𝓧               , nsmul_eq_mul, card_fin_lt n (m.val + 1) (by omega)] at h
    rw [h]; ring

private lemma trace_conjTranspose_mul_single {n : ℕ} (i j : Fin n) (X : Matrix (Fin n) (Fin n) ℂ) :
    ((𝒦             i j (1 : ℂ))ᴴ * X).trace = X i j := by
  simp only [𝓼           , 𝔃          , 𝒳               , 𝒪                         ,
    𝒦            , 𝒾              ]
  rw [𝒿                    j]
  · rw [𝒿                    i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact absurd (𝒢               i) hi
  · intro l _ hlj
    apply 𝒴                 
    intro k _
    simp [hlj.symm]
  · intro hj; exact absurd (𝒢               j) hj

private lemma slBasis_orthonormal (n : ℕ) (a b : SLIdx n) :
    ((slBasis n a)ᴴ * slBasis n b).trace = if a = b then 1 else 0 := by
  cases a with
  | inl pa =>
    rcases pa with ⟨⟨i, j⟩, hij⟩
    simp only [slBasis, trace_conjTranspose_mul_single]
    cases b with
    | inl pb =>
      rcases pb with ⟨⟨i', j'⟩, hij'⟩
      by_cases h : (i, j) = (i', j')
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [𝒦            ]
      · have hne : (Sum.inl ⟨(i, j), hij⟩ : SLIdx n) ≠ Sum.inl ⟨(i', j'), hij'⟩ := by
          intro heq
          apply h
          injection heq with hsub
          exact congrArg Subtype.val hsub
        rw [if_neg hne]
        simp only [𝒦            , 𝒾              ]
        split_ifs with h1
        · exact absurd (Prod.ext h1.1.symm h1.2.symm) h
        · rfl
    | inr mb =>
      simp [𝔅                        _ hij]
  | inr ma =>
    cases b with
    | inl pb =>
      rcases pb with ⟨⟨i, j⟩, hij⟩
      have hne : (Sum.inr ma : SLIdx n) ≠ Sum.inl ⟨(i, j), hij⟩ := Sum.inr_ne_inl
      rw [if_neg hne]
      simp only [slBasis, conjTranspose_diagonal_eq, 𝓼           , 𝔃          , 𝒳               ,
        𝓃                    , 𝒦            , 𝒾              ]
      apply 𝒴                 
      intro k _
      apply 𝒴                 
      intro l _
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceIte]
        split_ifs with h1
        · exact absurd (h1.1.trans h1.2.symm) hij
        · simp
      · simp [hkl]
    | inr mb =>
      simp only [slBasis, conjTranspose_diagonal_eq, 𝓅                           ,
        𝔦                    , diagVec_conj]
      by_cases hab : ma = mb
      · subst hab
        rw [if_pos rfl, sum_diagVec_mul]
        have hsum : (∑ j ∈ 𝒩.filter           (fun j : Fin n => j.val < ma.val + 1),
            diagVec n ma j) = ((ma.val + 1 : ℕ) : ℂ) * diagNorm ma.val := by
          trans ∑ _j ∈ 𝒩.filter           (fun j : Fin n => j.val < ma.val + 1), diagNorm ma.val
          · apply 𝒬                rfl
            intro j hj
            simp [diagVec, (𝒰.mp                 hj).2]
          · simp only [𝓧               , nsmul_eq_mul, card_fin_lt n (ma.val + 1) (by omega)]
        rw [hsum]
        have hj0 : diagVec n ma ⟨ma.val + 1, by omega⟩ =
            -(((ma.val + 1 : ℕ) : ℂ) * diagNorm ma.val) := by
          simp [diagVec]
        rw [hj0]
        have hcalc : diagNorm ma.val * (((ma.val + 1 : ℕ) : ℂ) * diagNorm ma.val) -
            ((ma.val + 1 : ℕ) : ℂ) * diagNorm ma.val * -(((ma.val + 1 : ℕ) : ℂ) * diagNorm ma.val) =
            (((ma.val + 1) * (ma.val + 2) : ℕ) : ℂ) * (diagNorm ma.val * diagNorm ma.val) := by
          push_cast; ring
        rw [hcalc, diagNorm_sq]
        exact mul_inv_cancel₀ (𝕃.mpr                (by positivity))
      · have hne : (Sum.inr ma : SLIdx n) ≠ Sum.inr mb := fun h => hab (Sum.inr.inj h)
        rw [if_neg hne]
        have hval_ne : ma.val ≠ mb.val := fun h => hab (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · rw [sum_diagVec_mul]
          have hsum : (∑ j ∈ 𝒩.filter           (fun j : Fin n => j.val < ma.val + 1),
              diagVec n mb j) = ((ma.val + 1 : ℕ) : ℂ) * diagNorm mb.val := by
            trans ∑ _j ∈ 𝒩.filter           (fun j : Fin n => j.val < ma.val + 1), diagNorm mb.val
            · apply 𝒬                rfl
              intro j hj
              have : j.val < mb.val + 1 := by have := (𝒰.mp                 hj).2; omega
              simp [diagVec, this]
            · simp only [𝓧               , nsmul_eq_mul, card_fin_lt n (ma.val + 1) (by omega)]
          have hj0 : diagVec n mb ⟨ma.val + 1, by omega⟩ = diagNorm mb.val := by
            simp [diagVec, show ma.val + 1 < mb.val + 1 by omega]
          rw [hsum, hj0]; ring
        · have hcomm : (∑ j : Fin n, diagVec n ma j * diagVec n mb j) =
              ∑ j : Fin n, diagVec n mb j * diagVec n ma j := by
            apply 𝒬                rfl; intro j _; ring
          rw [hcomm, sum_diagVec_mul]
          have hsum : (∑ j ∈ 𝒩.filter           (fun j : Fin n => j.val < mb.val + 1),
              diagVec n ma j) = ((mb.val + 1 : ℕ) : ℂ) * diagNorm ma.val := by
            trans ∑ _j ∈ 𝒩.filter           (fun j : Fin n => j.val < mb.val + 1), diagNorm ma.val
            · apply 𝒬                rfl
              intro j hj
              have : j.val < ma.val + 1 := by have := (𝒰.mp                 hj).2; omega
              simp [diagVec, this]
            · simp only [𝓧               , nsmul_eq_mul, card_fin_lt n (mb.val + 1) (by omega)]
          have hj0 : diagVec n ma ⟨mb.val + 1, by omega⟩ = diagNorm ma.val := by
            simp [diagVec, show mb.val + 1 < ma.val + 1 by omega]
          rw [hsum, hj0]; ring

private lemma slBasis_expand (n : ℕ) (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℂ)
    (htr : X.trace = 0) :
    X = ∑ a : SLIdx n, (((slBasis n a)ᴴ * X).trace) • slBasis n a := by
  set Y : Matrix (Fin n) (Fin n) ℂ :=
    X - ∑ a : SLIdx n, (((slBasis n a)ᴴ * X).trace) • slBasis n a
  suffices hY : Y = 0 by exact sub_eq_zero.mp hY
  have hYtr : Y.trace = 0 := by
    simp only [Y, 𝔴               , htr, 𝔔               , 𝓭                , slBasis_trace,
      smul_zero, 𝔨                    , sub_self]
  have hYorth : ∀ a : SLIdx n, ((slBasis n a)ᴴ * Y).trace = 0 := by
    intro a
    simp only [Y, 𝔛             , 𝔴               , 𝓇             , 𝓂              ,
      𝔔               , 𝓭                , slBasis_orthonormal, smul_eq_mul, mul_ite, mul_one,
      mul_zero, 𝕼                , 𝒢              , ↓reduceIte, sub_self]
  have hoff : ∀ i j : Fin n, i ≠ j → Y i j = 0 := by
    intro i j hij
    have h := hYorth (Sum.inl ⟨(i, j), hij⟩)
    rw [slBasis, trace_conjTranspose_mul_single] at h
    exact h
  have hdiag_eq : ∀ k : ℕ, (hk : k < n) → Y ⟨k, hk⟩ ⟨k, hk⟩ = Y ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    intro k
    induction k using 𝔫                       with
    | h k ih =>
      intro hk
      cases k with
      | zero => rfl
      | succ m =>
        have hm : m < n - 1 := by omega
        have h := hYorth (Sum.inr ⟨m, hm⟩)
        simp only [slBasis, conjTranspose_diagonal_eq, 𝓑                  , 𝓼           ,
          𝔃          , diagVec_conj] at h
        rw [sum_diagVec_mul] at h
        have hsum : (∑ j ∈ 𝒩.filter           (fun j : Fin n => j.val < m + 1), Y j j) =
            ((m + 1 : ℕ) : ℂ) * Y ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          trans ∑ _j ∈ 𝒩.filter           (fun j : Fin n => j.val < m + 1),
              Y ⟨0, by omega⟩ ⟨0, by omega⟩
          · apply 𝒬                rfl
            intro j hj
            exact ih j.val (𝒰.mp                 hj).2 j.isLt
          · simp only [𝓧               , nsmul_eq_mul, card_fin_lt n (m + 1) (by omega)]
        rw [hsum] at h
        have hdn : diagNorm m ≠ 0 := by
          unfold diagNorm
          exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (𝖗.mpr                  (by positivity)))
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := 𝕃.mpr                (by positivity)
        have hfac : ((m + 1 : ℕ) : ℂ) * diagNorm m *
            (Y ⟨0, by omega⟩ ⟨0, by omega⟩ - Y ⟨m + 1, hk⟩ ⟨m + 1, hk⟩) = 0 := by
          linear_combination h
        rcases mul_eq_zero.mp hfac with h0 | hsub
        · exact absurd h0 (mul_ne_zero hm1 hdn)
        · exact (sub_eq_zero.mp hsub).symm
  have hY00 : Y ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
    have hsum : Y.trace = (n : ℂ) * Y ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      simp only [𝓼           , 𝔃          ]
      have : ∀ j : Fin n, Y j j = Y ⟨0, by omega⟩ ⟨0, by omega⟩ :=
        fun j => hdiag_eq j.val j.isLt
      simp [this]
    rw [hYtr] at hsum
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact (mul_eq_zero.mp hsum.symm).resolve_left hn0
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hdiag_eq i.val i.isLt, hY00]
    rfl
  · exact hoff i j hij

private noncomputable def adMatRaw (n : ℕ) (U : 𝒜                          (Fin n) ℂ) :
    Matrix (SLIdx n) (SLIdx n) ℂ :=
  fun a b => ((slBasis n a)ᴴ * (U.1 * slBasis n b * U.1ᴴ)).trace

private lemma adMatRaw_mul_vec (n : ℕ) (hn : 2 ≤ n) (U : 𝒜                          (Fin n) ℂ)
    (b : SLIdx n) :
    U.1 * slBasis n b * U.1ᴴ = ∑ a : SLIdx n, adMatRaw n U a b • slBasis n a := by
  have htr : (U.1 * slBasis n b * U.1ᴴ).trace = 0 := by
    have hU : U.1ᴴ * U.1 = 1 :=
      𝓺.mp                            (𝒻                                          U.2)
    rw [𝔤                     , hU, 𝓍             , slBasis_trace]
  exact slBasis_expand n hn _ htr

private lemma adMatRaw_one (n : ℕ) : adMatRaw n 1 = 1 := by
  ext a b
  simp only [adMatRaw, OneMemClass.coe_one, 𝓥                       , 𝓍             ,
    𝓢             , slBasis_orthonormal, 𝒱               ]

private lemma adMatRaw_mul (n : ℕ) (hn : 2 ≤ n)
    (U V : 𝒜                          (Fin n) ℂ) :
    adMatRaw n (U * V) = adMatRaw n U * adMatRaw n V := by
  ext a b
  have hV := adMatRaw_mul_vec n hn V b
  have hUV : (U * V).1 * slBasis n b * (U * V).1ᴴ =
      U.1 * (V.1 * slBasis n b * V.1ᴴ) * U.1ᴴ := by
    simp only [Submonoid.coe_mul, 𝔢                       , 𝒲               ]
  dsimp only [adMatRaw]
  rw [hUV, hV]
  simp only [𝓇             , 𝓖             , 𝓂              , 𝒵              ,
    𝔔               , 𝓭                , 𝒳               , smul_eq_mul]
  apply 𝒬                rfl
  intro c _
  dsimp only [adMatRaw]
  ring

private lemma adMatRaw_conjTranspose (n : ℕ) (U : 𝒜                          (Fin n) ℂ) :
    (adMatRaw n U)ᴴ = adMatRaw n U⁻¹ := by
  ext a b
  simp only [𝒪                         , adMatRaw]
  have hinv : (U⁻¹).1 = U.1ᴴ := rfl
  rw [hinv, 𝔏                                 ]
  have h1 : star (((slBasis n b)ᴴ * (U.1 * slBasis n a * U.1ᴴ)).trace) =
      (((slBasis n b)ᴴ * (U.1 * slBasis n a * U.1ᴴ))ᴴ).trace :=
    (𝔁                          _).symm
  rw [h1]
  simp only [𝔢                       , 𝔏                                 ]
  rw [𝒲               , 𝒲               , 𝕪                    ]
  simp only [𝒲               ]

private lemma adMatRaw_unitary (n : ℕ) (hn : 2 ≤ n)
    (U : 𝒜                          (Fin n) ℂ) :
    adMatRaw n U ∈ 𝓊                   (SLIdx n) ℂ := by
  rw [𝒥                          ]
  change adMatRaw n U * (adMatRaw n U)ᴴ = 1
  rw [adMatRaw_conjTranspose, ← adMatRaw_mul n hn, mul_inv_cancel, adMatRaw_one]

private noncomputable def fullBasis (n : ℕ) : Option (SLIdx n) → Matrix (Fin n) (Fin n) ℂ
  | none => ((𝒹         (n : ℝ)) : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
  | some a => slBasis n a

private lemma fullBasis_orthonormal (n : ℕ) (hn : 2 ≤ n) (a b : Option (SLIdx n)) :
    ((fullBasis n a)ᴴ * fullBasis n b).trace = if a = b then 1 else 0 := by
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [fullBasis, 𝒸                        , 𝓥                       ,
        𝒵              , 𝓂              , 𝓍             , 𝓭                , 𝕩               ,
        𝓉               , ↓reduceIte, smul_eq_mul, 𝓆               , map_inv₀, 𝓚                  ]
      have hsq : (((𝒹         (n : ℝ)) : ℂ)⁻¹) * (((𝒹         (n : ℝ)) : ℂ)⁻¹) = ((n : ℂ))⁻¹ := by
        rw [← mul_inv, ← 𝓨                 , 𝓬                  (by positivity), 𝓴                     ]
      rw [← mul_assoc, hsq]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact inv_mul_cancel₀ hn0
    | some b =>
      simp [fullBasis, slBasis_trace]
  | some a =>
    cases b with
    | none =>
      simp [fullBasis, 𝔁                         , slBasis_trace]
    | some b =>
      simp [fullBasis, slBasis_orthonormal]

private lemma adMatRaw_det (n : ℕ) (hn : 2 ≤ n) (U : 𝒜                          (Fin n) ℂ) :
    (adMatRaw n U).det = 1 := by
  have hcard : 𝓜            (Option (SLIdx n)) = 𝓜            (Fin n × Fin n) := by
    simp only [𝕚                  , card_slIdx n hn, 𝔂                , 𝓉               ]
    have hsq : n ^ 2 = n * n := sq n
    have hpos : 1 ≤ n * n := by nlinarith
    omega
  let e : Option (SLIdx n) ≃ Fin n × Fin n := 𝕖                     hcard
  let P : Matrix (Fin n × Fin n) (Option (SLIdx n)) ℂ :=
    fun p a => fullBasis n a p.1 p.2
  let K : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
    𝕲                   (· * ·) U.1 (U.1ᴴ)ᵀ
  have hPP : Pᴴ * P = 1 := by
    ext a b
    have htr : ((fullBasis n a)ᴴ * fullBasis n b).trace =
        ∑ p : Fin n × Fin n, star (fullBasis n a p.1 p.2) * fullBasis n b p.1 p.2 := by
      simp only [𝓼           , 𝔃          , 𝒳               , 𝒪                         ,
        𝓵                    ]
      rw [𝓙              ]
    change (∑ p : Fin n × Fin n, star (fullBasis n a p.1 p.2) * fullBasis n b p.1 p.2) =
      if a = b then 1 else 0
    rw [← htr, fullBasis_orthonormal n hn]
  have hPKP : Pᴴ * K * P = fun a b =>
      ((fullBasis n a)ᴴ * (U.1 * fullBasis n b * U.1ᴴ)).trace := by
    ext a b
    dsimp only [P, K]
    have hKP : ∀ p : Fin n × Fin n,
        ∑ q : Fin n × Fin n, (U.1 p.1 q.1 * U.1ᴴ q.2 p.2) * fullBasis n b q.1 q.2 =
          (U.1 * fullBasis n b * U.1ᴴ) p.1 p.2 := by
      intro ⟨i, j⟩
      simp only [𝓵                    , 𝒳               ]
      trans ∑ k : Fin n, ∑ l : Fin n, U.1 i k * fullBasis n b k l * U.1ᴴ l j
      · apply 𝒬                rfl; intro k _
        apply 𝒬                rfl; intro l _
        ring
      · rw [𝓙              ]
        apply 𝒬                rfl; intro l _
        rw [𝓖             ]
    have hsum :
        (∑ q : Fin n × Fin n,
          (∑ p : Fin n × Fin n, star (fullBasis n a p.1 p.2) *
            (U.1 p.1 q.1 * U.1ᴴ q.2 p.2)) * fullBasis n b q.1 q.2) =
        ∑ p : Fin n × Fin n, star (fullBasis n a p.1 p.2) *
          (U.1 * fullBasis n b * U.1ᴴ) p.1 p.2 := by
      simp_rw [𝓖             ]
      rw [𝓙              ]
      apply 𝒬                rfl; intro p _
      rw [← hKP p, 𝓇             ]
      apply 𝒬                rfl; intro q _
      ring
    change (∑ q : Fin n × Fin n,
      (∑ p : Fin n × Fin n, star (fullBasis n a p.1 p.2) *
        (U.1 p.1 q.1 * U.1ᴴ q.2 p.2)) * fullBasis n b q.1 q.2) = _
    rw [hsum]
    simp only [𝓼           , 𝔃          , 𝒳               , 𝒪                         ,
      𝓵                    ]
    rw [𝓙              ]
  let Psq : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := P.submatrix id e.symm
  have hPsq : Psqᴴ * Psq = 1 := by
    ext p q
    have h := congrFun (congrFun hPP (e.symm p)) (e.symm q)
    simpa [Psq, 𝒳               , 𝒪                         , 𝒱               ,
      e.symm.injective.eq_iff] using h
  have hdetK : K.det = 1 := by
    have hUdet : U.1.det = 1 := (𝒷.mp                                  U.2).2
    have hUhdet : (U.1ᴴ)ᵀ.det = 1 := by
      rw [𝕴                   , 𝔡                       , hUdet, star_one]
    simp [K, 𝕷                   , hUdet, hUhdet]
  have hdetPKP : (Pᴴ * K * P).det = 1 := by
    have hre : (Pᴴ * K * P).submatrix e.symm e.symm = Psqᴴ * K * Psq := by
      ext p q
      simp [Psq, 𝒳               , 𝒪                         ]
    have h1 : (Pᴴ * K * P).det = (Psqᴴ * K * Psq).det := by
      rw [← hre, 𝓶                               e.symm]
    rw [h1, 𝓿             , 𝓿             , hdetK, mul_one, ← 𝓿             , hPsq, 𝔉             ]
  let eOpt : Option (SLIdx n) ≃ Unit ⊕ SLIdx n :=
    { toFun := fun o => match o with | none => Sum.inl () | some a => Sum.inr a
      invFun := fun s => match s with | Sum.inl () => none | Sum.inr a => some a
      left_inv := fun o => by cases o <;> rfl
      right_inv := fun s => by rcases s with ⟨⟩ | a <;> rfl }
  have hblk : (Pᴴ * K * P).submatrix eOpt.symm eOpt.symm =
      𝕳                 (1 : Matrix Unit Unit ℂ) 0 0 (adMatRaw n U) := by
    rw [hPKP]
    ext s t
    rcases s with ⟨⟩ | a <;> rcases t with ⟨⟩ | b
    · change ((fullBasis n none)ᴴ * (U.1 * fullBasis n none * U.1ᴴ)).trace = 1
      dsimp only [fullBasis]
      have hU : U.1 * U.1ᴴ = 1 := 𝒥.mp                          
        (𝒻                                          U.2)
      have h1 : U.1 * (((𝒹         (n : ℝ)) : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * U.1ᴴ =
          ((𝒹         (n : ℝ)) : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simp [hU]
      rw [h1]
      simpa [fullBasis] using fullBasis_orthonormal n hn none none
    · change ((fullBasis n none)ᴴ * (U.1 * fullBasis n (some b) * U.1ᴴ)).trace = 0
      dsimp only [fullBasis]
      simp only [𝒸                        , 𝓥                       ,
        𝒵              , 𝓍             , 𝓭                ]
      have htr : (U.1 * slBasis n b * U.1ᴴ).trace = 0 := by
        have hU : U.1ᴴ * U.1 = 1 :=
          𝓺.mp                            (𝒻                                          U.2)
        rw [𝔤                     , hU, 𝓍             , slBasis_trace]
      rw [htr, smul_zero]
    · change ((fullBasis n (some a))ᴴ * (U.1 * fullBasis n none * U.1ᴴ)).trace = 0
      dsimp only [fullBasis]
      have hU : U.1 * U.1ᴴ = 1 := 𝒥.mp                          
        (𝒻                                          U.2)
      have h1 : U.1 * (((𝒹         (n : ℝ)) : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) * U.1ᴴ =
          ((𝒹         (n : ℝ)) : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simp [hU]
      rw [h1]
      simp [𝓭                , 𝔁                         , slBasis_trace]
    · rfl
  have hdet2 : (Pᴴ * K * P).det = (adMatRaw n U).det := by
    rw [← 𝓶                               eOpt.symm (Pᴴ * K * P), hblk,
      Matrix.det_fromBlocks_zero₂₁, 𝔉             , one_mul]
  rw [← hdet2, hdetPKP]

private lemma mem_center_su_iff_scalar (n : ℕ) (hn : 2 ≤ n)
    (U : 𝒜                          (Fin n) ℂ) :
    U ∈ Subgroup.center (𝒜                          (Fin n) ℂ) ↔
      ∃ c : ℂ, U.1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro hU
    rw [Subgroup.mem_center_iff] at hU
    have hoff : ∀ i j : Fin n, i ≠ j → U.1 i j = 0 := by
      intro i j hij
      let Dmat : Matrix (Fin n) (Fin n) ℂ :=
        𝓁               fun k => if k = i then Complex.I else if k = j then -Complex.I else 1
      have hDunit : Dmat ∈ 𝓊                   (Fin n) ℂ := by
        rw [𝒥                          ]
        ext a b
        simp only [Dmat, 𝒶                           , conjTranspose_diagonal_eq,
          𝓅                           , 𝓃                    , 𝒱               ]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          split_ifs <;> simp
        · simp [hab]
      have hDdet : Dmat.det = 1 := by
        simp only [Dmat, 𝔯                  ]
        rw [← 𝔩                     _ _ (𝒢               i)]
        have hjmem : j ∈ 𝒩.erase           i := 𝒞.mpr                ⟨hij.symm, 𝒢               j⟩
        rw [← 𝔩                     _ _ hjmem]
        have hrest : ∏ x ∈ (𝒩.erase           i).erase j,
            (if x = i then Complex.I else if x = j then -Complex.I else (1 : ℂ)) = 1 := by
          apply 𝖄                 
          intro x hx
          have hx1 : x ≠ j := (𝒞.mp                hx).1
          have hx2 : x ≠ i := (𝒞.mp                (𝒞.mp                hx).2).1
          simp [hx1, hx2]
        rw [hrest]
        simp [hij.symm]
      let D : 𝒜                          (Fin n) ℂ :=
        ⟨Dmat, 𝒷.mpr                                  ⟨hDunit, hDdet⟩⟩
      have hcomm := congrArg (fun M : 𝒜                          (Fin n) ℂ => M.1 i j) (hU D)
      simp only [Submonoid.coe_mul, D, Dmat, 𝓑                  , 𝓰                  ,
        ↓reduceIte, hij.symm] at hcomm
      have h2 : (2 : ℂ) * Complex.I * U.1 i j = 0 := by linear_combination hcomm
      rcases mul_eq_zero.mp h2 with h2i | h0
      · exact absurd h2i (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      · exact h0
    have hdiag : ∀ i j : Fin n, U.1 i i = U.1 j j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · let Dneg : Matrix (Fin n) (Fin n) ℂ := 𝓁               fun k => if k = j then -1 else 1
        let Psw : Matrix (Fin n) (Fin n) ℂ :=
          (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (Equiv.swap i j) id
        let Smat : Matrix (Fin n) (Fin n) ℂ := Dneg * Psw
        have hSunit : Smat ∈ 𝓊                   (Fin n) ℂ := by
          have hD : Dneg ∈ 𝓊                   (Fin n) ℂ := by
            rw [𝒥                          ]
            ext a b
            simp only [Dneg, 𝒶                           , conjTranspose_diagonal_eq,
              𝓅                           , 𝓃                    , 𝒱               ]
            by_cases hab : a = b
            · subst hab; simp only [↓reduceIte]; split_ifs <;> simp
            · simp [hab]
          have hP : Psw ∈ 𝓊                   (Fin n) ℂ := by
            rw [𝒥                          ]
            ext a b
            simp only [Psw, 𝒳               , 𝒶                           , 𝒪                         ,
              𝓠                     , id_eq, 𝒱               ]
            rw [𝒿                    ((Equiv.swap i j) a)]
            · by_cases hab : a = b
              · subst hab; simp
              · have hne : (Equiv.swap i j) b ≠ (Equiv.swap i j) a :=
                  fun h => hab ((Equiv.swap i j).injective h.symm)
                simp [hab, hne]
            · intro k _ hka; simp [Ne.symm hka]
            · intro h; exact absurd (𝒢               _) h
          exact Submonoid.mul_mem _ hD hP
        have hSdet : Smat.det = 1 := by
          rw [show Smat = Dneg * Psw from rfl, 𝓿             , 𝔯                  ]
          have hPdet : Psw.det = -1 := by
            change ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix (Equiv.swap i j) id).det = -1
            rw [𝕶                 , 𝔉             , mul_one, Equiv.Perm.sign_swap hij]
            simp
          have hprod : ∏ k : Fin n, (if k = j then (-1 : ℂ) else 1) = -1 := by
            rw [𝖃                     j]
            · simp
            · intro k _ hkj; simp [hkj]
            · intro hj; exact absurd (𝒢               j) hj
          rw [hprod, hPdet]; ring
        let S : 𝒜                          (Fin n) ℂ :=
          ⟨Smat, 𝒷.mpr                                  ⟨hSunit, hSdet⟩⟩
        have hcomm := congrArg (fun M : 𝒜                          (Fin n) ℂ => M.1 i j) (hU S)
        simp only [Submonoid.coe_mul, S, Smat, 𝒲               ] at hcomm
        have hS_i : ∀ k : Fin n, Smat i k = if k = j then 1 else 0 := by
          intro k
          simp [Smat, Dneg, Psw, 𝓑                  , 𝓠                     , 𝒱               ,
            hij, eq_comm]
        have hS_j : ∀ k : Fin n, Smat k j = if k = i then 1 else 0 := by
          intro k
          simp only [Smat, Dneg, Psw, 𝓑                  , 𝓠                     , id_eq,
            𝒱               ]
          by_cases hki : k = i
          · subst hki; simp [hij]
          · have : Equiv.swap i j k ≠ j := by
              intro h; apply hki; exact (Equiv.swap i j).injective (by simpa using h)
            simp [hki, this]
        have hL : (Smat * U.1) i j = U.1 j j := by
          simp only [𝒳               , hS_i, ite_mul, one_mul, zero_mul, 𝓳                 ,
            𝒢              , ↓reduceIte]
        have hR : (U.1 * Smat) i j = U.1 i i := by
          simp only [𝒳               , hS_j, mul_ite, mul_one, mul_zero, 𝓳                 ,
            𝒢              , ↓reduceIte]
        have hcomm' : (Smat * U.1) i j = (U.1 * Smat) i j := by simpa [Smat, 𝒲               ] using hcomm
        rw [hL, hR] at hcomm'
        exact hcomm'.symm
    refine ⟨U.1 ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [hdiag i ⟨0, by omega⟩]
    · simp [hij, hoff i j hij]
  · rintro ⟨c, hc⟩
    rw [Subgroup.mem_center_iff]
    intro V
    apply Subtype.ext
    simp [Submonoid.coe_mul, hc]

private theorem part1_adjoint_embedding (n : ℕ) (hn : 2 ≤ n) :
    ∃ φ : PSU n →* 𝒜                          (Fin (n ^ 2 - 1)) ℂ, 𝔎                  φ := by
  let e : SLIdx n ≃ Fin (n ^ 2 - 1) := 𝕗                        (card_slIdx n hn)
  let adHom : 𝒜                          (Fin n) ℂ →*
      𝒜                          (Fin (n ^ 2 - 1)) ℂ :=
    { toFun := fun U =>
        ⟨(adMatRaw n U).submatrix e.symm e.symm, by
          rw [𝒷                                 ]
          constructor
          · rw [𝒥                          ]
            ext i j
            have h := congrFun (congrFun (𝒥.mp                           (adMatRaw_unitary n hn U))
              (e.symm i)) (e.symm j)
            simp only [𝒳               , 𝒶                           , 𝒪                         ,
              𝓠                     , 𝒱               , e.symm.injective.eq_iff] at h ⊢
            exact (e.symm.sum_comp (fun x => adMatRaw n U (e.symm i) x *
              star (adMatRaw n U (e.symm j) x))).trans h
          · rw [𝓶                               e.symm, adMatRaw_det n hn U]⟩
      map_one' := by
        apply Subtype.ext
        ext i j
        simp [adMatRaw_one, 𝒱               , e.symm.injective.eq_iff]
      map_mul' := fun U V => by
        apply Subtype.ext
        ext i j
        simp only [Submonoid.coe_mul, 𝓠                     , adMatRaw_mul n hn, 𝒳               ]
        exact (e.symm.sum_comp _).symm }
  have hker : Subgroup.center (𝒜                          (Fin n) ℂ) ≤ adHom.ker := by
    intro U hU
    rw [MonoidHom.mem_ker]
    rcases (mem_center_su_iff_scalar n hn U).mp hU with ⟨c, hc⟩
    have hc1 : c * star c = 1 := by
      have h := 𝒥.mp                           (𝒻                                          U.2)
      have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
      have h1 : star c * c = 1 := by
        simpa [hc, 𝒶                           , 𝒸                        , 𝓥                       ,
          𝒵              , 𝓂              , 𝓍             , smul_smul] using h0
      rw [mul_comm]; exact h1
    apply Subtype.ext
    ext i j
    simp only [adHom, MonoidHom.coe_mk, OneHom.coe_mk, 𝓠                     , adMatRaw, hc,
      𝒸                        , 𝓥                       , 𝒵              , 𝓂              ,
      𝓍             , 𝓢             , smul_smul, mul_comm (star c) c, hc1, one_smul,
      slBasis_orthonormal, OneMemClass.coe_one, 𝒱               , e.symm.injective.eq_iff]
  refine ⟨QuotientGroup.lift _ adHom hker, ?_⟩
  rw [injective_iff_map_eq_one]
  intro q hq
  induction q using QuotientGroup.induction_on with
  | H U =>
    change adHom U = 1 at hq
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    have hraw : adMatRaw n U = 1 := by
      ext a b
      have h := congrArg (fun M : 𝒜                          (Fin (n ^ 2 - 1)) ℂ => M.1 (e a) (e b)) hq
      simpa [adHom, 𝒱               , e.injective.eq_iff] using h
    have hfix_sl : ∀ X : Matrix (Fin n) (Fin n) ℂ, X.trace = 0 → U.1 * X * U.1ᴴ = X := by
      intro X hX
      conv_lhs => rw [slBasis_expand n hn X hX]
      simp only [𝓇             , 𝓖             , 𝓂              , 𝒵              ]
      have hbasis : ∀ b : SLIdx n, U.1 * slBasis n b * U.1ᴴ = slBasis n b := by
        intro b
        rw [adMatRaw_mul_vec n hn U b, hraw]
        simp [𝒱               ]
      simp_rw [hbasis]
      exact (slBasis_expand n hn X hX).symm
    have hfix_all : ∀ X : Matrix (Fin n) (Fin n) ℂ, U.1 * X * U.1ᴴ = X := by
      intro X
      let c : ℂ := X.trace / (n : ℂ)
      have htr : (X - c • (1 : Matrix (Fin n) (Fin n) ℂ)).trace = 0 := by
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        simp [c, hn0]
      have h1 := hfix_sl (X - c • 1) htr
      have hU : U.1 * U.1ᴴ = 1 := 𝒥.mp                          
        (𝒻                                          U.2)
      have h2 : U.1 * (c • (1 : Matrix (Fin n) (Fin n) ℂ)) * U.1ᴴ = c • 1 := by
        simp [hU]
      have h3 : U.1 * X * U.1ᴴ - U.1 * (c • 1) * U.1ᴴ = X - c • 1 := by
        simpa [𝔛             , 𝕂             ] using h1
      rw [h2] at h3
      exact sub_left_inj.mp h3
    intro V
    apply Subtype.ext
    have h1 := hfix_all V.1
    have hU : U.1ᴴ * U.1 = 1 := 𝓺.mp                           
      (𝒻                                          U.2)
    have h2 : U.1 * V.1 = V.1 * U.1 := by
      calc U.1 * V.1 = U.1 * V.1 * (U.1ᴴ * U.1) := by rw [hU, 𝓢             ]
        _ = (U.1 * V.1 * U.1ᴴ) * U.1 := by simp only [𝒲               ]
        _ = V.1 * U.1 := by rw [h1]
    exact h2.symm

/-! ### Part 2: Sharp Lower Bound `n^2 - 1 ≤ k` for Root-Lattice `sl_n(ℂ)`-Representations -/

section Part2

private def eMat {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    LieAlgebra.SpecialLinear.sl (Fin n) ℂ :=
  LieAlgebra.SpecialLinear.single i j hij (1 : ℂ)

private def hMat {n : ℕ} (i j : Fin n) :
    LieAlgebra.SpecialLinear.sl (Fin n) ℂ :=
  LieAlgebra.SpecialLinear.singleSubSingle i j (1 : ℂ)

private lemma hMat_val_eq_diagonal {n : ℕ} (i j : Fin n) :
    (hMat i j).1 = 𝓁               (fun a : Fin n =>
      (if a = i then (1 : ℂ) else 0) - (if a = j then (1 : ℂ) else 0)) := by
  ext a b
  simp only [hMat, LieAlgebra.SpecialLinear.val_singleSubSingle, 𝓋               ,
    𝒦            , 𝒾              , 𝓃                    ]
  by_cases hab : a = b
  · subst hab; simp [eq_comm]
  · have h1 : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
    have h2 : ¬ (j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
    simp [hab, h1, h2]

private lemma lie_eMat_eMat_symm {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ⁅eMat i j hij, eMat j i hij.symm⁆ = hMat i j := by
  apply Subtype.ext
  ext a b
  change (𝒦             i j (1 : ℂ) * 𝒦             j i (1 : ℂ) -
    𝒦             j i (1 : ℂ) * 𝒦             i j (1 : ℂ)) a b =
    (𝒦             i i (1 : ℂ) - 𝒦             j j (1 : ℂ)) a b
  rw [𝓋               , 𝓸                            , 𝓸                            , mul_one,
    𝓋               ]

private lemma single_mul_single_eq {n : ℕ} (a b c d : Fin n) (x y : ℂ) :
    𝒦             a b x * 𝒦             c d y =
      if b = c then 𝒦             a d (x * y) else 0 := by
  by_cases h : b = c
  · subst h; simp [𝓸                            ]
  · rw [if_neg h]; ext r s
    simp only [𝒳               , 𝒦            , 𝒾              , 𝕧                ]
    exact 𝒴                  fun k _ => by
      by_cases hbk : b = k
      · subst hbk; simp [Ne.symm h]
      · simp [hbk]

private lemma lie_hMat_eMat {n : ℕ} (a b i j : Fin n) (hij : i ≠ j) :
    ⁅hMat a b, eMat i j hij⁆ =
      (((if a = i then (1 : ℂ) else 0) - (if b = i then 1 else 0) -
        (if a = j then 1 else 0) + (if b = j then 1 else 0))) • eMat i j hij := by
  apply Subtype.ext
  ext r s
  change ((𝒦             a a (1 : ℂ) - 𝒦             b b (1 : ℂ)) * 𝒦             i j (1 : ℂ) -
    𝒦             i j (1 : ℂ) * (𝒦             a a (1 : ℂ) - 𝒦             b b (1 : ℂ))) r s =
    _ * 𝒦             i j (1 : ℂ) r s
  have hL : ∀ p : Fin n, (𝒦             p p (1 : ℂ) * 𝒦             i j (1 : ℂ)) r s =
      if p = i ∧ i = r ∧ j = s then 1 else 0 := by
    intro p
    rw [single_mul_single_eq]
    by_cases hpi : p = i
    · subst hpi; simp [𝒦            , 𝒾              ]
    · simp [hpi]
  have hR : ∀ p : Fin n, (𝒦             i j (1 : ℂ) * 𝒦             p p (1 : ℂ)) r s =
      if j = p ∧ i = r ∧ j = s then 1 else 0 := by
    intro p
    rw [single_mul_single_eq]
    by_cases hjp : j = p
    · subst hjp; simp [𝒦            , 𝒾              ]
    · simp [hjp]
  rw [𝕂             , 𝔛             , 𝓋               , 𝓋               , 𝓋               ,
    hL a, hL b, hR a, hR b]
  simp only [𝒦            , 𝒾              ]
  by_cases hrs : i = r ∧ j = s
  · rcases hrs with ⟨rfl, rfl⟩
    simp only [and_self, and_true, ↓reduceIte, mul_one]
    by_cases hai : a = i <;> by_cases hbi : b = i <;> by_cases haj : a = j <;> by_cases hbj : b = j <;>
      simp [hai, hbi, haj, hbj, eq_comm] <;> ring
  · simp only [hrs, and_false, ↓reduceIte, mul_zero, sub_self]

private lemma lie_eMat_eMat_ne {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d)
    (had : a ≠ d) :
    ⁅eMat a b hab, eMat c d hcd⁆ =
      if b = c then eMat a d had else 0 := by
  apply Subtype.ext
  ext r s
  change (𝒦             a b (1 : ℂ) * 𝒦             c d (1 : ℂ) -
    𝒦             c d (1 : ℂ) * 𝒦             a b (1 : ℂ)) r s = _
  simp only [𝓋               , single_mul_single_eq]
  have hda : d ≠ a := had.symm
  by_cases hbc : b = c
  · subst hbc
    simp [hda, eMat, LieAlgebra.SpecialLinear.val_single]
  · simp [hda, hbc]

private lemma lie_eMat_eMat_ne_left {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d)
    (hbc : b ≠ c) :
    ⁅eMat a b hab, eMat c d hcd⁆ =
      if a = d then -eMat c b (Ne.symm hbc) else 0 := by
  apply Subtype.ext
  ext r s
  change (𝒦             a b (1 : ℂ) * 𝒦             c d (1 : ℂ) -
    𝒦             c d (1 : ℂ) * 𝒦             a b (1 : ℂ)) r s = _
  simp only [𝓋               , single_mul_single_eq]
  by_cases had : a = d
  · subst had
    simp [hbc, eMat, LieAlgebra.SpecialLinear.val_single]
  · simp [hbc, had, Ne.symm had]

private lemma sl_eq_sum_eMat_hMat {n : ℕ} (hn : 2 ≤ n)
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) :
    X = (∑ i : Fin n, ∑ j : Fin n, if hij : i ≠ j then X.1 i j • eMat i j hij else 0) +
        (∑ i : Fin n, X.1 i i • hMat i ⟨0, by omega⟩) := by
  apply Subtype.ext
  ext a b
  have htr : ∑ i : Fin n, X.1 i i = 0 := X.2
  change X.1 a b =
    ((∑ i : Fin n, ∑ j : Fin n, if hij : i ≠ j then X.1 i j • eMat i j hij else 0 :
        LieAlgebra.SpecialLinear.sl (Fin n) ℂ).1 a b) +
      ((∑ i : Fin n, X.1 i i • hMat i ⟨0, by omega⟩ :
        LieAlgebra.SpecialLinear.sl (Fin n) ℂ).1 a b)
  simp only [AddSubmonoidClass.coe_finsetSum, 𝕫               ]
  by_cases hab : a = b
  · subst hab
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        (if hij : i ≠ j then X.1 i j • eMat i j hij else 0).1 a a) = 0 := by
      apply 𝒴                 ; intro i _
      apply 𝒴                 ; intro j _
      split_ifs with hij
      · simp only [SetLike.val_smul, 𝓐                , smul_eq_mul, eMat,
          LieAlgebra.SpecialLinear.val_single, 𝒦            , 𝒾              ]
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hij
        · ring
      · rfl
    rw [h1, zero_add]
    by_cases ha0 : a = ⟨0, by omega⟩
    · subst ha0
      have h2 : ∑ i : Fin n, (X.1 i i • hMat i ⟨0, by omega⟩).1 ⟨0, by omega⟩ ⟨0, by omega⟩ =
          X.1 ⟨0, by omega⟩ ⟨0, by omega⟩ - ∑ i : Fin n, X.1 i i := by
        simp only [SetLike.val_smul, 𝓐                , smul_eq_mul, hMat,
          LieAlgebra.SpecialLinear.val_singleSubSingle, 𝓋               , 𝒦            ,
          𝒾              , and_self, ↓reduceIte, mul_sub, mul_one, 𝓌                     ]
        congr 1
        rw [𝒿                    ⟨0, by omega⟩]
        · simp
        · intro i _ hi; simp [hi]
        · intro h0; exact absurd (𝒢               _) h0
      rw [h2, htr, sub_zero]
    · rw [𝒿                    a]
      · simp [SetLike.val_smul, hMat, LieAlgebra.SpecialLinear.val_singleSubSingle, 𝒦            , Ne.symm ha0]
      · intro i _ hia
        simp [SetLike.val_smul, hMat, LieAlgebra.SpecialLinear.val_singleSubSingle, 𝒦            , hia, Ne.symm ha0]
      · intro ha; exact absurd (𝒢               a) ha
  · have h2 : ∑ i : Fin n, (X.1 i i • hMat i ⟨0, by omega⟩).1 a b = 0 := by
      apply 𝒴                 ; intro i _
      simp only [SetLike.val_smul, 𝓐                , smul_eq_mul, hMat,
        LieAlgebra.SpecialLinear.val_singleSubSingle, 𝓋               , 𝒦            , 𝒾              ]
      have h1 : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
      have h2 : ¬ (⟨0, by omega⟩ = a ∧ ⟨0, by omega⟩ = b) := fun h => hab (h.1.symm.trans h.2)
      simp [h1, h2]
    rw [h2, add_zero]
    rw [𝒿                    a]
    · rw [𝒿                    b]
      · simp [hab, eMat, LieAlgebra.SpecialLinear.val_single, 𝒦            ]
      · intro j _ hjb
        split_ifs with haj
        · simp [eMat, LieAlgebra.SpecialLinear.val_single, 𝒦            , hjb]
        · rfl
      · intro hb; exact absurd (𝒢               b) hb
    · intro i _ hia
      apply 𝒴                 ; intro j _
      split_ifs with hij
      · simp [eMat, LieAlgebra.SpecialLinear.val_single, 𝒦            , hia]
      · rfl
    · intro ha; exact absurd (𝒢               a) ha

private def weightSpace (n k : ℕ)
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (lam : Fin n → ℤ) : Submodule ℂ (Fin k → ℂ) where
  carrier := {v | ∀ (H : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (d : Fin n → ℂ),
    H.1 = 𝓁               d → ⁅H, v⁆ = (∑ i : Fin n, (lam i : ℂ) * d i) • v}
  add_mem' := fun hx hy H d hd => by rw [lie_add, hx H d hd, hy H d hd, smul_add]
  zero_mem' := fun H d _ => by simp
  smul_mem' := fun c _ hx H d hd => by rw [lie_smul, hx H d hd, smul_comm]

private def IsWeight (n k : ℕ)
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (lam : Fin n → ℤ) : Prop :=
  (∑ i : Fin n, lam i = 0) ∧ ∃ v : Fin k → ℂ, v ≠ 0 ∧ v ∈ weightSpace n k lam

private def rootVec {n : ℕ} (i j : Fin n) : Fin n → ℤ :=
  fun a => (if a = i then 1 else 0) - (if a = j then 1 else 0)

private lemma rootVec_sum {n : ℕ} (i j : Fin n) : ∑ a : Fin n, rootVec i j a = 0 := by
  simp [rootVec, 𝓌                     ]

private lemma rootVec_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : rootVec i j ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [rootVec, hij] at hi

private lemma rootVec_inj {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h1 : i₁ ≠ j₁) (_h2 : i₂ ≠ j₂)
    (heq : rootVec i₁ j₁ = rootVec i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi := congrFun heq i₁
  have hj := congrFun heq j₁
  simp only [rootVec, ↓reduceIte, h1, h1.symm, sub_zero, zero_sub] at hi hj
  constructor
  · by_contra hne
    have : (if i₁ = i₂ then (1 : ℤ) else 0) = 0 := if_neg hne
    rw [this] at hi
    split_ifs at hi <;> omega
  · by_contra hne
    have : (if j₁ = j₂ then (1 : ℤ) else 0) = 0 := if_neg hne
    rw [this] at hj
    split_ifs at hj <;> omega

private lemma weightSpace_hMat {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    {lam : Fin n → ℤ} {v : Fin k → ℂ} (hv : v ∈ weightSpace n k lam) (i j : Fin n) :
    ⁅hMat i j, v⁆ = (((lam i - lam j : ℤ) : ℂ)) • v := by
  have h := hv (hMat i j) (fun a => (if a = i then (1 : ℂ) else 0) - (if a = j then 1 else 0))
    (hMat_val_eq_diagonal i j)
  rw [h]
  congr 1
  simp only [mul_sub, mul_ite, mul_one, mul_zero, 𝓌                     ,
    𝓳                 , 𝒢              , ↓reduceIte, 𝔬           ]

private lemma lie_eMat_mem_weightSpace {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    {lam : Fin n → ℤ} {v : Fin k → ℂ} (hv : v ∈ weightSpace n k lam)
    (i j : Fin n) (hij : i ≠ j) :
    ⁅eMat i j hij, v⁆ ∈ weightSpace n k (lam + rootVec i j) := by
  intro H d hd
  have hH_e : ⁅H, eMat i j hij⁆ = (d i - d j) • eMat i j hij := by
    apply Subtype.ext
    ext r s
    change (H.1 * 𝒦             i j (1 : ℂ) - 𝒦             i j (1 : ℂ) * H.1) r s =
      (d i - d j) * 𝒦             i j (1 : ℂ) r s
    rw [hd, 𝓋               , 𝓑                  , 𝓰                  ]
    simp only [𝒦            , 𝒾              ]
    by_cases h : i = r ∧ j = s
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  have hjac : ⁅H, ⁅eMat i j hij, v⁆⁆ = ⁅⁅H, eMat i j hij⁆, v⁆ + ⁅eMat i j hij, ⁅H, v⁆⁆ := by
    rw [leibniz_lie]
  rw [hjac, hH_e, smul_lie, hv H d hd, lie_smul, ← add_smul]
  congr 1
  simp only [Pi.add_apply, rootVec, 𝕓           , 𝔬           , Int.cast_ite, 𝕒           ,
    Int.cast_zero, add_mul, sub_mul, ite_mul, one_mul, zero_mul, 𝓪                     ,
    𝓌                     , 𝓳                 , 𝒢              , ↓reduceIte]
  ring

private lemma weightSpace_sum_eq_zero {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (S : Finset (Fin n → ℤ)) :
    ∀ (f : (Fin n → ℤ) → (Fin k → ℂ)),
      (∀ lam ∈ S, ∑ i : Fin n, lam i = 0) →
      (∀ lam ∈ S, f lam ∈ weightSpace n k lam) →
      (∑ lam ∈ S, f lam = 0) →
      ∀ lam ∈ S, f lam = 0 := by
  induction S using 𝖌                     with
  | empty => intro _ _ _ _ lam hlam; exact absurd hlam (𝖅                   _)
  | cons a s ha ih =>
    intro f hS hf hsum lam hlam
    have hsum' : f a + ∑ b ∈ s, f b = 0 := by rwa [𝔹              ] at hsum
    have ha_sum : ∑ i : Fin n, a i = 0 := hS a (𝔊                    a s)
    -- Apply (H i j - c_a) to eliminate a and deduce f b = 0 for every b ∈ s!
    have hfb_zero : ∀ b ∈ s, f b = 0 := by
      intro b hb
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      have hb_sum : ∑ i : Fin n, b i = 0 := hS b (𝓫                      hb)
      have hsep : ∃ i j : Fin n, (a i - a j : ℤ) ≠ b i - b j := by
        by_contra hno
        push Not at hno
        have hconst : ∀ i j : Fin n, a i - b i = a j - b j := by
          intro i j; have := hno i j; omega
        have hne : ∃ i : Fin n, a i ≠ b i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        rcases hne with ⟨i0, hi0⟩
        have htot : ∑ i : Fin n, (a i - b i) = 0 := by
          rw [𝓌                     , ha_sum, hb_sum, sub_self]
        have htot2 : ∑ i : Fin n, (a i - b i) = (n : ℤ) * (a i0 - b i0) := by
          trans ∑ _i : Fin n, (a i0 - b i0)
          · apply 𝒬                rfl; intro i _; exact hconst i i0
          · simp [𝓧               ]; ring
        rw [htot2] at htot
        have hn0 : (n : ℤ) ≠ 0 := by have := i0.isLt; omega
        have := (mul_eq_zero.mp htot).resolve_left hn0
        omega
      rcases hsep with ⟨i, j, hij⟩
      let ca : ℂ := ((a i - a j : ℤ) : ℂ)
      let g : (Fin n → ℤ) → (Fin k → ℂ) := fun c => (((((c i - c j : ℤ) : ℂ)) - ca) • f c)
      have hg_wt : ∀ c ∈ s, g c ∈ weightSpace n k c :=
        fun c hc => (weightSpace n k c).smul_mem _ (hf c (𝓫                      hc))
      have hg_sum : ∑ c ∈ s, g c = 0 := by
        have hact : ⁅hMat i j, f a + ∑ c ∈ s, f c⁆ - ca • (f a + ∑ c ∈ s, f c) = 0 := by
          rw [hsum', lie_zero, smul_zero, sub_self]
        rw [lie_add, lie_sum, smul_add, 𝓲              ,
          weightSpace_hMat (hf a (𝔊                    a s)) i j] at hact
        have hcancel : (ca • f a + ∑ c ∈ s, ⁅hMat i j, f c⁆) - (ca • f a + ∑ c ∈ s, ca • f c) =
            ∑ c ∈ s, g c := by
          have : ∑ c ∈ s, ⁅hMat i j, f c⁆ - ∑ c ∈ s, ca • f c = ∑ c ∈ s, g c := by
            rw [← 𝓌                     ]
            apply 𝒬                rfl
            intro c hc
            rw [weightSpace_hMat (hf c (𝓫                      hc)) i j, ← sub_smul]
          rw [← this]; abel
        rw [← hcancel]; exact hact
      have hgb0 : g b = 0 :=
        ih g (fun c hc => hS c (𝓫                      hc)) hg_wt hg_sum b hb
      have hcb_ne : (((b i - b j : ℤ) : ℂ)) - ca ≠ 0 := by
        intro h0
        have h1 : (((b i - b j : ℤ) : ℂ)) = (((a i - a j : ℤ) : ℂ)) := sub_eq_zero.mp h0
        have : (b i - b j : ℤ) = a i - a j := Int.cast_injective h1
        exact hij this.symm
      exact (smul_eq_zero.mp hgb0).resolve_left hcb_ne
    rcases 𝔘.mp               hlam with rfl | hmem
    · have hs0 : ∑ b ∈ s, f b = 0 := 𝒴                  hfb_zero
      rw [hs0, add_zero] at hsum'
      exact hsum'
    · exact hfb_zero lam hmem

private lemma card_weights_add_zero_le {n k r : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (S : Finset (Fin n → ℤ))
    (hS : ∀ lam ∈ S, lam ≠ 0 ∧ IsWeight n k lam)
    (w : Fin r → (Fin k → ℂ))
    (hw_mem : ∀ j, w j ∈ weightSpace n k 0)
    (hw_li : LinearIndependent ℂ w) :
    S.card + r ≤ k := by
  classical
  let v : (a : {lam // lam ∈ S} ⊕ Fin r) → (Fin k → ℂ) := fun a =>
    match a with
    | Sum.inl ⟨lam, hlam⟩ => (hS lam hlam).2.2.choose
    | Sum.inr j => w j
  have hv_li : LinearIndependent ℂ v := by
    rw [𝓈                            ]
    intro c hc
    -- Group sum by weight: nonzero weights in S, and weight 0
    have hsplit : (∑ lam ∈ S, (if h : lam ∈ S then c (Sum.inl ⟨lam, h⟩) • (hS lam h).2.2.choose else 0)) +
        (∑ j : Fin r, c (Sum.inr j) • w j) = 0 := by
      rw [𝕕                   ] at hc
      have h1 : (∑ lam ∈ S, (if h : lam ∈ S then c (Sum.inl ⟨lam, h⟩) • (hS lam h).2.2.choose else 0)) =
          ∑ x : {lam // lam ∈ S}, c (Sum.inl x) • v (Sum.inl x) := by
        rw [← 𝖀                 S]
        apply 𝒬                rfl
        intro ⟨lam, hlam⟩ _
        simp [v, hlam]
      rw [h1]
      exact hc
    have h0not : (0 : Fin n → ℤ) ∉ S := fun h0 => (hS 0 h0).1 rfl
    let S' : Finset (Fin n → ℤ) := 𝖍           0 S h0not
    let f : (Fin n → ℤ) → (Fin k → ℂ) := fun lam =>
      if h : lam ∈ S then c (Sum.inl ⟨lam, h⟩) • (hS lam h).2.2.choose
      else if lam = 0 then ∑ j : Fin r, c (Sum.inr j) • w j
      else 0
    have hS' : ∀ lam ∈ S', ∑ i : Fin n, lam i = 0 := by
      intro lam hlam
      rcases 𝔘.mp               hlam with rfl | hm
      · simp
      · exact (hS lam hm).2.1
    have hf_wt : ∀ lam ∈ S', f lam ∈ weightSpace n k lam := by
      intro lam hlam
      rcases 𝔘.mp               hlam with rfl | hm
      · simp only [f, h0not, ↓reduceDIte, ↓reduceIte]
        exact (weightSpace n k 0).sum_mem fun j _ => (weightSpace n k 0).smul_mem _ (hw_mem j)
      · simp only [f, hm, ↓reduceDIte]
        exact (weightSpace n k lam).smul_mem _ (hS lam hm).2.2.choose_spec.2
    have hf_sum : ∑ lam ∈ S', f lam = 0 := by
      rw [𝔹              ]
      have h0eq : f 0 = ∑ j : Fin r, c (Sum.inr j) • w j := by simp [f, h0not]
      rw [h0eq, add_comm]
      convert hsplit using 2
      apply 𝒬                rfl
      intro lam hlam
      simp [f, hlam]
    have hall0 := weightSpace_sum_eq_zero S' f hS' hf_wt hf_sum
    intro a
    cases a with
    | inl p =>
      have h := hall0 p.1 (𝓫                      p.2)
      simp only [f, p.2, ↓reduceDIte] at h
      exact (smul_eq_zero.mp h).resolve_right (hS p.1 p.2).2.2.choose_spec.1
    | inr j =>
      have h := hall0 0 (𝔊                    0 S)
      simp only [f, h0not, ↓reduceDIte, ↓reduceIte] at h
      exact 𝓈.mp                             hw_li (fun j => c (Sum.inr j)) h j
  have hle := hv_li.fintype_card_le_finrank
  simpa [𝔒               , 𝕛               , 𝓉               , Module.finrank_fin_fun] using hle

private lemma exists_nonzero_weight {n k : ℕ} (hn : 2 ≤ n)
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (hroot : IsRootLatticeRep n k)
    (hnt : ∃ (X : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (v : Fin k → ℂ), ⁅X, v⁆ ≠ 0) :
    ∃ lam : Fin n → ℤ, lam ≠ 0 ∧ IsWeight n k lam := by
  by_contra hno
  push Not at hno
  have hall0 : ∀ v : Fin k → ℂ, v ∈ weightSpace n k 0 := by
    intro v
    have hmem : v ∈ (⊤ : Submodule ℂ (Fin k → ℂ)) := Submodule.mem_top
    rw [← hroot] at hmem
    refine Submodule.span_induction ?_ (weightSpace n k 0).zero_mem
      (fun _ _ _ _ hx hy => (weightSpace n k 0).add_mem hx hy)
      (fun c _ _ hx => (weightSpace n k 0).smul_mem c hx) hmem
    rintro w ⟨lam, hsum, hw⟩
    by_cases hw0 : w = 0
    · subst hw0; exact (weightSpace n k 0).zero_mem
    · by_cases hlam : lam = 0
      · subst hlam; exact hw
      · exact absurd ⟨hsum, w, hw0, hw⟩ (hno lam hlam)
  have hh0 : ∀ (i j : Fin n) (v : Fin k → ℂ), ⁅hMat i j, v⁆ = 0 := by
    intro i j v
    rw [weightSpace_hMat (hall0 v) i j]
    simp
  have he0 : ∀ (i j : Fin n) (hij : i ≠ j) (v : Fin k → ℂ), ⁅eMat i j hij, v⁆ = 0 := by
    intro i j hij v
    have h2 : ⁅hMat i j, eMat i j hij⁆ = (2 : ℂ) • eMat i j hij := by
      rw [lie_hMat_eMat]; simp [hij, hij.symm]; norm_num
    have hjac : (2 : ℂ) • ⁅eMat i j hij, v⁆ = 0 := by
      calc (2 : ℂ) • ⁅eMat i j hij, v⁆ = ⁅(2 : ℂ) • eMat i j hij, v⁆ := (smul_lie _ _ _).symm
        _ = ⁅⁅hMat i j, eMat i j hij⁆, v⁆ := by rw [h2]
        _ = ⁅hMat i j, ⁅eMat i j hij, v⁆⁆ - ⁅eMat i j hij, ⁅hMat i j, v⁆⁆ := by
            rw [leibniz_lie]; abel
        _ = 0 := by rw [hh0, hh0, lie_zero, sub_self]
    exact (smul_eq_zero.mp hjac).resolve_left two_ne_zero
  rcases hnt with ⟨X, v, hXv⟩
  apply hXv
  rw [sl_eq_sum_eMat_hMat hn X, add_lie, sum_lie, sum_lie]
  have hs1 : ∑ i : Fin n, ⁅∑ j : Fin n, if hij : i ≠ j then X.1 i j • eMat i j hij else 0, v⁆ = 0 := by
    apply 𝒴                 ; intro i _
    rw [sum_lie]
    apply 𝒴                 ; intro j _
    split_ifs with hij
    · rw [smul_lie, he0 i j hij v, smul_zero]
    · simp
  have hs2 : ∑ i : Fin n, ⁅X.1 i i • hMat i ⟨0, by omega⟩, v⁆ = 0 := by
    apply 𝒴                 ; intro i _
    rw [smul_lie, hh0, smul_zero]
  rw [hs1, hs2, add_zero]

private def iterLie {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (X : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) : ℕ → (Fin k → ℂ) → (Fin k → ℂ)
  | 0, v => v
  | m + 1, v => ⁅X, iterLie X m v⁆

private lemma iterLie_eMat_mem_weightSpace {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    {lam : Fin n → ℤ} {v : Fin k → ℂ} (hv : v ∈ weightSpace n k lam)
    (i j : Fin n) (hij : i ≠ j) (m : ℕ) :
    iterLie (eMat i j hij) m v ∈ weightSpace n k (lam + (m : ℤ) • rootVec i j) := by
  induction m with
  | zero => simpa [iterLie] using hv
  | succ m ih =>
    have h := lie_eMat_mem_weightSpace ih i j hij
    have heq : lam + (m : ℤ) • rootVec i j + rootVec i j = lam + ((m + 1 : ℕ) : ℤ) • rootVec i j := by
      ext a; simp [add_assoc, add_mul, one_mul]
    rwa [heq] at h

private lemma sl2_e_iterF {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    {lam : Fin n → ℤ} {u : Fin k → ℂ} (hu : u ∈ weightSpace n k lam)
    (i j : Fin n) (hij : i ≠ j) (hkill : ⁅eMat i j hij, u⁆ = 0) (m : ℕ) :
    ⁅eMat i j hij, iterLie (eMat j i hij.symm) (m + 1) u⁆ =
      ((((m + 1 : ℤ) * ((lam i - lam j) - m)) : ℤ) : ℂ) •
        iterLie (eMat j i hij.symm) m u := by
  induction m with
  | zero =>
    simp only [iterLie, 𝕎            , zero_add, sub_zero, one_mul]
    rw [← sub_add_cancel ⁅eMat i j hij, ⁅eMat j i hij.symm, u⁆⁆ ⁅eMat j i hij.symm, ⁅eMat i j hij, u⁆⁆]
    have hjac : ⁅eMat i j hij, ⁅eMat j i hij.symm, u⁆⁆ - ⁅eMat j i hij.symm, ⁅eMat i j hij, u⁆⁆ =
        ⁅⁅eMat i j hij, eMat j i hij.symm⁆, u⁆ := by
      rw [leibniz_lie]; abel
    rw [hjac, lie_eMat_eMat_symm, weightSpace_hMat hu i j, hkill, lie_zero, add_zero]
  | succ m ih =>
    change ⁅eMat i j hij, ⁅eMat j i hij.symm, iterLie (eMat j i hij.symm) (m + 1) u⁆⁆ = _
    have hjac : ⁅eMat i j hij, ⁅eMat j i hij.symm, iterLie (eMat j i hij.symm) (m + 1) u⁆⁆ =
        ⁅⁅eMat i j hij, eMat j i hij.symm⁆, iterLie (eMat j i hij.symm) (m + 1) u⁆ +
        ⁅eMat j i hij.symm, ⁅eMat i j hij, iterLie (eMat j i hij.symm) (m + 1) u⁆⁆ := by
      rw [leibniz_lie]
    rw [hjac, lie_eMat_eMat_symm, ih, lie_smul]
    have hwt := iterLie_eMat_mem_weightSpace hu j i hij.symm (m + 1)
    rw [weightSpace_hMat hwt i j]
    change _ • iterLie (eMat j i hij.symm) (m + 1) u +
        _ • iterLie (eMat j i hij.symm) (m + 1) u = _
    rw [← add_smul]
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rootVec, hij, hij.symm, ↓reduceIte,
      sub_zero, zero_sub, mul_neg, mul_one, 𝓒           , 𝓷           , 𝕓           ,
      𝔬           , Int.cast_mul, Int.cast_neg, Int.cast_natCast, 𝕒           ]
    ring

private lemma sl2_string_step {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    {lam : Fin n → ℤ} (hwt : IsWeight n k lam) (i j : Fin n) (hij : i ≠ j)
    (hd : 1 ≤ lam i - lam j) :
    IsWeight n k (lam - rootVec i j) ∧ IsWeight n k (lam ∘ Equiv.swap i j) := by
  rcases hwt with ⟨hsum, v, hv0, hv_wt⟩
  -- Exists r : ℕ with iterLie (eMat i j) r v ≠ 0 and iterLie (eMat i j) (r + 1) v = 0
  have hex_r : ∃ r : ℕ, iterLie (eMat i j hij) r v ≠ 0 ∧ iterLie (eMat i j hij) (r + 1) v = 0 := by
    by_contra hno
    push Not at hno
    have hall : ∀ m : ℕ, iterLie (eMat i j hij) m v ≠ 0 := by
      intro m
      induction m with
      | zero => exact hv0
      | succ m ih => exact hno m ih
    -- k + 1 distinct weights give a contradiction with finrank = k
    let f : Fin (k + 1) → (Fin n → ℤ) := fun m => lam + (m.val : ℤ) • rootVec i j
    have hf_inj : 𝔎                  f := by
      intro a b hab
      have hi := congrFun hab i
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rootVec, hij, ↓reduceIte,
        sub_zero, mul_one] at hi
      have hval : (a.val : ℤ) = (b.val : ℤ) := by omega
      exact Fin.ext (by exact_mod_cast hval)
    let S : Finset (Fin n → ℤ) := 𝒩.image           f
    have hScard : S.card = k + 1 := by
      rw [𝖓                              _ hf_inj, 𝖔              ]
    have hv_li : LinearIndependent ℂ (fun m : Fin (k + 1) => iterLie (eMat i j hij) m.val v) := by
      rw [𝓈                            ]
      intro c hc
      let g : (Fin n → ℤ) → (Fin k → ℂ) := fun mu =>
        if h : ∃ m : Fin (k + 1), f m = mu then c h.choose • iterLie (eMat i j hij) h.choose.val v else 0
      have hS_sum : ∀ mu ∈ S, ∑ a : Fin n, mu a = 0 := by
        intro mu hmu
        rcases 𝓎.mp                hmu with ⟨m, _, rfl⟩
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, 𝓪                     ,
          ← 𝓇             , hsum, rootVec_sum, mul_zero, add_zero]
      have hg_wt : ∀ mu ∈ S, g mu ∈ weightSpace n k mu := by
        intro mu hmu
        rcases 𝓎.mp                hmu with ⟨m, _, rfl⟩
        have hex : ∃ m' : Fin (k + 1), f m' = f m := ⟨m, rfl⟩
        simp only [g, hex, ↓reduceDIte]
        have hm : hex.choose = m := hf_inj hex.choose_spec
        rw [hm]
        exact (weightSpace n k (f m)).smul_mem _ (iterLie_eMat_mem_weightSpace hv_wt i j hij m.val)
      have hg_sum : ∑ mu ∈ S, g mu = 0 := by
        rw [𝕽                (fun _ _ _ _ h => hf_inj h)]
        rw [← hc]
        apply 𝒬                rfl
        intro m _
        have hex : ∃ m' : Fin (k + 1), f m' = f m := ⟨m, rfl⟩
        simp only [g, hex, ↓reduceDIte]
        rw [hf_inj hex.choose_spec]
      have hall0 := weightSpace_sum_eq_zero S g hS_sum hg_wt hg_sum
      intro m
      have h := hall0 (f m) (𝖇                       f (𝒢               m))
      have hex : ∃ m' : Fin (k + 1), f m' = f m := ⟨m, rfl⟩
      simp only [g, hex, ↓reduceDIte] at h
      rw [hf_inj hex.choose_spec] at h
      exact (smul_eq_zero.mp h).resolve_right (hall m.val)
    have hle := hv_li.fintype_card_le_finrank
    simp only [𝓉               , Module.finrank_fin_fun] at hle
    omega
  rcases hex_r with ⟨r, hr_ne, hr_kill⟩
  let u := iterLie (eMat i j hij) r v
  let mu := lam + (r : ℤ) • rootVec i j
  have hu_wt : u ∈ weightSpace n k mu := iterLie_eMat_mem_weightSpace hv_wt i j hij r
  have hmu_diff : mu i - mu j = (lam i - lam j) + 2 * (r : ℤ) := by
    simp only [mu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rootVec, hij, hij.symm, ↓reduceIte,
      sub_zero, zero_sub, mul_neg, mul_one]
    ring
  have hiterF_ne : ∀ m : ℕ, (m : ℤ) ≤ mu i - mu j → iterLie (eMat j i hij.symm) m u ≠ 0 := by
    intro m
    induction m with
    | zero => intro _; exact hr_ne
    | succ m ih =>
      intro hm hzero
      have hprev := sl2_e_iterF hu_wt i j hij hr_kill m
      rw [hzero, lie_zero] at hprev
      have hcoeff : ((((m + 1 : ℤ) * ((mu i - mu j) - m)) : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (by omega) (by omega)
      exact ih (by omega) ((smul_eq_zero.mp hprev.symm).resolve_left hcoeff)
  constructor
  · -- m = r + 1 gives lam - rootVec i j
    have hm1 : ((r + 1 : ℕ) : ℤ) ≤ mu i - mu j := by omega
    refine ⟨?_, iterLie (eMat j i hij.symm) (r + 1) u, hiterF_ne (r + 1) hm1, ?_⟩
    · simp only [Pi.sub_apply, 𝓌                     , hsum, rootVec_sum, sub_self]
    · have h := iterLie_eMat_mem_weightSpace hu_wt j i hij.symm (r + 1)
      have heq : mu + ((r + 1 : ℕ) : ℤ) • rootVec j i = lam - rootVec i j := by
        ext a
        simp only [mu, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, rootVec,
          𝓒           , 𝓷           ]
        ring
      rwa [heq] at h
  · -- m = r + (lam i - lam j).toNat gives lam ∘ Equiv.swap i j
    let d : ℕ := (lam i - lam j).toNat
    have hd_eq : (d : ℤ) = lam i - lam j := 𝔵                   (by omega)
    have hm2 : ((r + d : ℕ) : ℤ) ≤ mu i - mu j := by omega
    refine ⟨?_, iterLie (eMat j i hij.symm) (r + d) u, hiterF_ne (r + d) hm2, ?_⟩
    · simpa [𝓦                  ] using (Equiv.sum_comp (Equiv.swap i j) lam).trans hsum
    · have h := iterLie_eMat_mem_weightSpace hu_wt j i hij.symm (r + d)
      have heq : mu + ((r + d : ℕ) : ℤ) • rootVec j i = lam ∘ Equiv.swap i j := by
        ext a
        simp only [mu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rootVec, 𝓒           , hd_eq,
          𝓦                  ]
        by_cases hai : a = i
        · subst hai; simp [hij]; try ring
        · by_cases haj : a = j
          · subst haj; simp [hij.symm]; try ring
          · simp [hai, haj, Equiv.swap_apply_of_ne_of_ne hai haj]
      rwa [heq] at h

private lemma weight_perm_invariant' {n k : ℕ}
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (σ : Equiv.Perm (Fin n)) :
    ∀ {lam : Fin n → ℤ}, IsWeight n k lam → IsWeight n k (lam ∘ σ) := by
  have hswap : ∀ {mu : Fin n → ℤ}, IsWeight n k mu → ∀ (i j : Fin n),
      IsWeight n k (mu ∘ Equiv.swap i j) := by
    intro mu hmu i j
    by_cases hij : i = j
    · subst hij; simpa using hmu
    · rcases lt_trichotomy (mu i) (mu j) with hlt | heq | hgt
      · have := (sl2_string_step hmu j i (Ne.symm hij) (by omega)).2
        rwa [Equiv.swap_comm] at this
      · have hfix : mu ∘ Equiv.swap i j = mu := by
          ext a
          by_cases hai : a = i
          · subst hai; simp [heq]
          · by_cases haj : a = j
            · subst haj; simp [heq]
            · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
        rwa [hfix]
      · exact (sl2_string_step hmu i j hij (by omega)).2
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro lam hwt; simpa using hwt
  | swap_mul σ x y _ ih =>
    intro lam hwt
    have h1 : IsWeight n k (lam ∘ Equiv.swap x y) := hswap hwt x y
    have h2 : IsWeight n k ((lam ∘ Equiv.swap x y) ∘ σ) := ih h1
    have hcomp : (lam ∘ Equiv.swap x y) ∘ σ = lam ∘ (Equiv.swap x y * σ) := by
      ext a; simp
    rwa [hcomp] at h2

private lemma weight_spread_ge_two {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℤ)
    (hsum : ∑ i : Fin n, lam i = 0) (hne : lam ≠ 0) :
    ∃ i j : Fin n, 2 ≤ lam i - lam j := by
  have hne_univ : (𝒩           : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, 𝒢               _⟩
  obtain ⟨i, _, hi_max⟩ := 𝖉                       𝒩           lam hne_univ
  obtain ⟨j, _, hj_min⟩ := 𝖈                       𝒩           lam hne_univ
  refine ⟨i, j, ?_⟩
  by_contra hlt
  push Not at hlt
  have hle1 : lam i - lam j ≤ 1 := by omega
  have h01 : ∀ a : Fin n, lam a = lam j ∨ lam a = lam j + 1 := by
    intro a
    have h1 := hi_max a (𝒢               a)
    have h2 := hj_min a (𝒢               a)
    omega
  let A := 𝒩.filter           (fun a : Fin n => lam a = lam j + 1)
  have hsum_eq : ∑ a : Fin n, lam a = (n : ℤ) * lam j + (A.card : ℤ) := by
    have hstep : ∀ a : Fin n, lam a = lam j + if lam a = lam j + 1 then 1 else 0 := by
      intro a
      rcases h01 a with h | h <;> simp [h]
    calc ∑ a : Fin n, lam a
        = ∑ a : Fin n, (lam j + if lam a = lam j + 1 then 1 else 0) :=
            𝒬                rfl fun a _ => hstep a
      _ = (∑ _a : Fin n, lam j) + ∑ a : Fin n, (if lam a = lam j + 1 then (1 : ℤ) else 0) :=
            𝓪                     
      _ = (n : ℤ) * lam j + (A.card : ℤ) := by
            simp [A, 𝕿               ]
  rw [hsum] at hsum_eq
  have hAc_le : A.card ≤ n := by simpa using 𝔱                   A
  by_cases hA0 : A.card = 0
  · rw [hA0, 𝕎            , add_zero] at hsum_eq
    have hn0 : (n : ℤ) ≠ 0 := by omega
    have hlj : lam j = 0 := (mul_eq_zero.mp hsum_eq.symm).resolve_left hn0
    apply hne; ext a
    rcases h01 a with h | h
    · rw [h, hlj]; rfl
    · exfalso
      have : a ∈ A := 𝒰.mpr                 ⟨𝒢               a, h⟩
      have : 0 < A.card := 𝔾.mpr               ⟨a, this⟩
      omega
  · by_cases hAn : A.card = n
    · rw [hAn] at hsum_eq
      have hlj : lam j + 1 = 0 := by
        have : (n : ℤ) * (lam j + 1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (by omega)
      have hAall : A = 𝒩           := 𝖊                      A (by simpa using hAn)
      apply hne; ext a
      have ha : a ∈ A := by rw [hAall]; exact 𝒢               a
      rw [(𝒰.mp                 ha).2, hlj]; rfl
    · -- 0 < A.card < n, contradicting (n : ℤ) * lam j + A.card = 0
      have hdiv : (n : ℤ) ∣ (A.card : ℤ) := ⟨-lam j, by linarith⟩
      have hdivN : n ∣ A.card := Int.ofNat_dvd.mp hdiv
      have hge := 𝔑             (by omega) hdivN
      omega

private lemma all_roots_and_zero_weights {n k : ℕ} (hn : 2 ≤ n)
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    {lam0 : Fin n → ℤ} (hne0 : lam0 ≠ 0) (hwt0 : IsWeight n k lam0) :
    (∀ i j : Fin n, i ≠ j → IsWeight n k (rootVec i j)) ∧ IsWeight n k 0 := by
  have hex_root : ∃ i j : Fin n, i ≠ j ∧ IsWeight n k (rootVec i j) := by
    suffices hdesc : ∀ (N : ℕ) (lam : Fin n → ℤ),
        (∑ a : Fin n, (lam a) ^ 2).toNat = N → lam ≠ 0 → IsWeight n k lam →
        ∃ i j : Fin n, i ≠ j ∧ IsWeight n k (rootVec i j) by
      exact hdesc (∑ a : Fin n, (lam0 a) ^ 2).toNat lam0 rfl hne0 hwt0
    intro N
    induction N using 𝔫                       with
    | h N ih =>
      intro lam hN hne hwt
      obtain ⟨i, j, hge2⟩ := weight_spread_ge_two hn lam hwt.1 hne
      have hij : i ≠ j := by intro h; subst h; omega
      have hwt' := (sl2_string_step hwt i j hij (by omega)).1
      by_cases hzero : lam - rootVec i j = 0
      · exact ⟨i, j, hij, by rwa [sub_eq_zero.mp hzero] at hwt⟩
      · have hnorm_lt : (∑ a : Fin n, ((lam - rootVec i j) a) ^ 2) < ∑ a : Fin n, (lam a) ^ 2 := by
          have hdiff : (∑ a : Fin n, ((lam - rootVec i j) a) ^ 2) - ∑ a : Fin n, (lam a) ^ 2 =
              2 - 2 * (lam i - lam j) := by
            rw [← 𝓌                     ]
            have hterm : ∀ a : Fin n, ((lam - rootVec i j) a) ^ 2 - (lam a) ^ 2 =
                if a = i then 1 - 2 * lam i else if a = j then 1 + 2 * lam j else 0 := by
              intro a
              simp only [Pi.sub_apply, rootVec]
              by_cases hai : a = i
              · subst hai; simp [hij]; ring
              · by_cases haj : a = j
                · subst haj; simp [hij.symm]; ring
                · simp [hai, haj]
            simp_rw [hterm]
            rw [← 𝒯                    _ _ (𝒢               i)]
            have hjmem : j ∈ 𝒩.erase           i := 𝒞.mpr                ⟨hij.symm, 𝒢               j⟩
            rw [← 𝒯                    _ _ hjmem]
            have hrest : ∑ x ∈ (𝒩.erase           i).erase j,
                (if x = i then 1 - 2 * lam i else if x = j then 1 + 2 * lam j else 0) = 0 := by
              apply 𝒴                 ; intro x hx
              have hx1 : x ≠ j := (𝒞.mp                hx).1
              have hx2 : x ≠ i := (𝒞.mp                (𝒞.mp                hx).2).1
              simp [hx1, hx2]
            rw [hrest]
            simp [hij.symm]; ring
          omega
        have hnn : 0 ≤ ∑ a : Fin n, ((lam - rootVec i j) a) ^ 2 :=
          𝕺                 fun a _ => sq_nonneg _
        have hltN : (∑ a : Fin n, ((lam - rootVec i j) a) ^ 2).toNat < N := by omega
        exact ih _ hltN (lam - rootVec i j) rfl hzero hwt'
  rcases hex_root with ⟨i0, j0, hij0, hroot0⟩
  have hall_roots : ∀ i j : Fin n, i ≠ j → IsWeight n k (rootVec i j) := by
    intro i j hij
    -- Find σ : Perm (Fin n) with σ i = i0 and σ j = j0
    let σ1 : Equiv.Perm (Fin n) := Equiv.swap i i0
    let σ2 : Equiv.Perm (Fin n) := Equiv.swap (σ1 j) j0
    have hσ1_i : σ1 i = i0 := Equiv.swap_apply_left i i0
    have hσ1_j_ne : σ1 j ≠ i0 := by
      intro h; apply hij; exact σ1.injective (h.trans hσ1_i.symm).symm
    let σ : Equiv.Perm (Fin n) := σ2 * σ1
    have hσi : σ i = i0 := by
      simp only [σ, Equiv.Perm.mul_apply, hσ1_i, σ2]
      exact Equiv.swap_apply_of_ne_of_ne hσ1_j_ne.symm hij0
    have hσj : σ j = j0 := by
      simp only [σ, Equiv.Perm.mul_apply, σ2, Equiv.swap_apply_left]
    have hcomp : rootVec i0 j0 ∘ σ = rootVec i j := by
      ext a
      simp only [𝓦                  , rootVec]
      have h1 : σ a = i0 ↔ a = i := by rw [← hσi, σ.injective.eq_iff]
      have h2 : σ a = j0 ↔ a = j := by rw [← hσj, σ.injective.eq_iff]
      simp [h1, h2]
    rw [← hcomp]
    exact weight_perm_invariant' σ hroot0
  refine ⟨hall_roots, ?_⟩
  have hstep := (sl2_string_step hroot0 i0 j0 hij0 (by simp [rootVec, hij0, hij0.symm])).1
  have hsub : rootVec i0 j0 - rootVec i0 j0 = 0 := sub_self _
  rwa [hsub] at hstep

private theorem part2_root_lattice_lower_bound (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (Fin k → ℂ)]
    (hroot : IsRootLatticeRep n k)
    (hnt : ∃ (X : LieAlgebra.SpecialLinear.sl (Fin n) ℂ) (v : Fin k → ℂ), ⁅X, v⁆ ≠ 0) :
    n ^ 2 - 1 ≤ k := by
  classical
  obtain ⟨lam0, hne0, hwt0⟩ := exists_nonzero_weight hn hroot hnt
  obtain ⟨hall_roots, hzero_wt⟩ := all_roots_and_zero_weights hn hne0 hwt0
  let Rset : Finset (Fin n → ℤ) :=
    (𝒩.filter           (fun p : Fin n × Fin n => p.1 ≠ p.2)).image (fun p => rootVec p.1 p.2)
  have hRcard : Rset.card = n * n - n := by
    rw [𝔜                         ]
    · have h := card_slIdx n hn
      simp only [SLIdx, 𝔒               , 𝓉               ] at h
      rw [← 𝔧                   ]
      have hsq : n ^ 2 = n * n := sq n
      have hle : n ≤ n * n := 𝔞               n
      omega
    · intro p hp q hq heq
      have hp' : p.1 ≠ p.2 := (𝒰.mp                 hp).2
      have hq' : q.1 ≠ q.2 := (𝒰.mp                 hq).2
      rcases rootVec_inj hp' hq' heq with ⟨h1, h2⟩
      exact Prod.ext h1 h2
  have hR_wt : ∀ mu ∈ Rset, mu ≠ 0 ∧ IsWeight n k mu := by
    intro mu hmu
    rcases 𝓎.mp                hmu with ⟨⟨i, j⟩, hij, rfl⟩
    have hij' : i ≠ j := (𝒰.mp                 hij).2
    exact ⟨rootVec_ne_zero hij', hall_roots i j hij'⟩
  -- Case split: is there a nonzero weight outside Rset?
  by_cases hex_extra : ∃ lam : Fin n → ℤ, lam ≠ 0 ∧ IsWeight n k lam ∧ lam ∉ Rset
  · -- Case B: S_n-orbit of lam has size ≥ n and is disjoint from Rset!
    rcases hex_extra with ⟨lam, hlam_ne, hlam_wt, hlam_notR⟩
    -- Find i0, j0 with lam i0 ≠ lam j0
    obtain ⟨i0, j0, hij_val⟩ := weight_spread_ge_two hn lam hlam_wt.1 hlam_ne
    let A : Finset (Fin n) := 𝒩.filter           (fun x => lam x = lam i0)
    have hi0A : i0 ∈ A := 𝒰.mpr                 ⟨𝒢               _, rfl⟩
    have hj0A : j0 ∉ A := by
      intro h; have := (𝒰.mp                 h).2; omega
    have hApos : 1 ≤ A.card := 𝔾.mpr               ⟨i0, hi0A⟩
    have hAlt : A.card < n := by
      have : A ⊂ 𝒩           := 𝖂.mpr                       (fun h => hj0A (h ▸ 𝒢               j0))
      simpa using 𝖑                   this
    let Pset : Finset (Fin n × Fin n) := A ×ˢ (𝒩           \ A)
    let Oset : Finset (Fin n → ℤ) :=
      insert lam (Pset.image (fun p => lam ∘ Equiv.swap p.1 p.2))
    have hO_notR : ∀ mu ∈ Oset, mu ∉ Rset := by
      intro mu hmu hmemR
      rcases 𝓎.mp                hmemR with ⟨⟨a, b⟩, hab, hmu_eq⟩
      have hab' : a ≠ b := (𝒰.mp                 hab).2
      rcases 𝔲.mp                 hmu with rfl | hmemI
      · exact hlam_notR hmemR
      · rcases 𝓎.mp                hmemI with ⟨⟨x, y⟩, _, rfl⟩
        apply hlam_notR
        have hlam_eq : lam = rootVec (Equiv.swap x y a) (Equiv.swap x y b) := by
          ext t
          have := congrFun hmu_eq (Equiv.swap x y t)
          simp only [𝓦                  , Equiv.swap_apply_self, rootVec] at this ⊢
          have h1 : Equiv.swap x y t = a ↔ t = Equiv.swap x y a := by
            constructor
            · intro h; rw [← h, Equiv.swap_apply_self]
            · intro h; rw [h, Equiv.swap_apply_self]
          have h2 : Equiv.swap x y t = b ↔ t = Equiv.swap x y b := by
            constructor
            · intro h; rw [← h, Equiv.swap_apply_self]
            · intro h; rw [h, Equiv.swap_apply_self]
          simpa [h1, h2] using this.symm
        rw [hlam_eq]
        exact 𝓎.mpr                ⟨(Equiv.swap x y a, Equiv.swap x y b),
          𝒰.mpr                 ⟨𝒢               _, fun h => hab' ((Equiv.swap x y).injective h)⟩, rfl⟩
    have hO_wt : ∀ mu ∈ Oset, mu ≠ 0 ∧ IsWeight n k mu := by
      intro mu hmu
      rcases 𝔲.mp                 hmu with rfl | hmemI
      · exact ⟨hlam_ne, hlam_wt⟩
      · rcases 𝓎.mp                hmemI with ⟨⟨x, y⟩, _, rfl⟩
        refine ⟨?_, weight_perm_invariant' (Equiv.swap x y) hlam_wt⟩
        intro h0
        apply hlam_ne
        ext t
        have := congrFun h0 (Equiv.swap x y t)
        simpa using this
    have hO_card : n ≤ Oset.card := by
      have hlam_not_img : lam ∉ Pset.image (fun p => lam ∘ Equiv.swap p.1 p.2) := by
        intro hmem
        rcases 𝓎.mp                hmem with ⟨⟨a, b⟩, hab, heq⟩
        have haA : a ∈ A := (𝓩.mp                  hab).1
        have hbNA : b ∉ A := (𝔖.mp                (𝓩.mp                  hab).2).2
        have h1 := congrFun heq a
        simp only [𝓦                  , Equiv.swap_apply_left] at h1
        have ha_val : lam a = lam i0 := (𝒰.mp                 haA).2
        apply hbNA
        exact 𝒰.mpr                 ⟨𝒢               b, h1.trans ha_val⟩
      have hinj : Set.InjOn (fun p : Fin n × Fin n => lam ∘ Equiv.swap p.1 p.2) (Pset : Set _) := by
        intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        have ha1 : a₁ ∈ A := (𝓩.mp                  h1).1
        have hb1 : b₁ ∉ A := (𝔖.mp                (𝓩.mp                  h1).2).2
        have ha2 : a₂ ∈ A := (𝓩.mp                  h2).1
        have hb2 : b₂ ∉ A := (𝔖.mp                (𝓩.mp                  h2).2).2
        have hset : ∀ t : Fin n, lam (Equiv.swap a₁ b₁ t) = lam i0 ↔ lam (Equiv.swap a₂ b₂ t) = lam i0 := by
          intro t; have ht := congrFun heq t; simp only [𝓦                  ] at ht; rw [ht]
        have hb_eq : b₁ = b₂ := by
          have hb1_in : lam (Equiv.swap a₁ b₁ b₁) = lam i0 := by
            simpa using (𝒰.mp                 ha1).2
          have hb1_in2 : lam (Equiv.swap a₂ b₂ b₁) = lam i0 := (hset b₁).mp hb1_in
          by_contra hne
          have hne_a2 : b₁ ≠ a₂ := fun h => hb1 (h ▸ ha2)
          rw [Equiv.swap_apply_of_ne_of_ne hne_a2 hne] at hb1_in2
          exact hb1 (𝒰.mpr                 ⟨𝒢               _, hb1_in2⟩)
        subst hb_eq
        have ha_eq : a₁ = a₂ := by
          have ha1_out : lam (Equiv.swap a₁ b₁ a₁) ≠ lam i0 := by
            simp only [Equiv.swap_apply_left]
            intro h; exact hb1 (𝒰.mpr                 ⟨𝒢               _, h⟩)
          have ha1_out2 : lam (Equiv.swap a₂ b₁ a₁) ≠ lam i0 := fun h => ha1_out ((hset a₁).mpr h)
          by_contra hne
          have hne_b1 : a₁ ≠ b₁ := fun h => hb1 (h ▸ ha1)
          rw [Equiv.swap_apply_of_ne_of_ne hne hne_b1] at ha1_out2
          exact ha1_out2 (𝒰.mp                 ha1).2
        exact Prod.ext ha_eq rfl
      rw [𝖒                            hlam_not_img, 𝔜                          hinj,
        𝖐                  , 𝖏                           (𝖁                  A), 𝔶               ,
        𝓉               ]
      have hAle : A.card ≤ n := by
        simpa [𝓉               ] using 𝔱                   A
      zify [hAle]
      nlinarith
    have hdisj : Disjoint Rset Oset := by
      rw [𝖋                    ]
      exact hO_notR
    have hle := card_weights_add_zero_le (Rset ∪ Oset)
      (fun mu hmu => by
        rcases 𝖆.mp                hmu with h | h
        · exact hR_wt mu h
        · exact hO_wt mu h)
      (fun _ : Fin 1 => hzero_wt.2.choose)
      (fun _ => hzero_wt.2.choose_spec.2)
      (𝓈.mpr                             fun c hc j => by
        fin_cases j
        simpa using (smul_eq_zero.mp (by simpa using hc)).resolve_right hzero_wt.2.choose_spec.1)
    rw [𝖎                             hdisj, hRcard] at hle
    have hsq : n ^ 2 = n * n := sq n
    omega
  · -- Case A: every nonzero weight is a root!
    push Not at hex_extra
    by_cases hn2 : n = 2
    · subst hn2
      have hle := card_weights_add_zero_le Rset hR_wt
        (fun _ : Fin 1 => hzero_wt.2.choose)
        (fun _ => hzero_wt.2.choose_spec.2)
        (𝓈.mpr                             fun c hc j => by
          fin_cases j
          simpa using (smul_eq_zero.mp (by simpa using hc)).resolve_right hzero_wt.2.choose_spec.1)
      rw [hRcard] at hle
      omega
    · have hn3 : 3 ≤ n := by omega
      -- Construct n - 1 linearly independent vectors in weightSpace n k 0
      let i0 : Fin n := ⟨0, by omega⟩
      let ilast : Fin n := ⟨n - 1, by omega⟩
      have h0last : i0 ≠ ilast := by intro h; have := congrArg Fin.val h; dsimp [i0, ilast] at this; omega
      obtain ⟨v, hv0, hv_wt⟩ := (hall_roots i0 ilast h0last).2
      have hkill_not_root : ∀ (lam : Fin n → ℤ) (w : Fin k → ℂ),
          (∑ a : Fin n, lam a = 0) → lam ≠ 0 → lam ∉ Rset → w ∈ weightSpace n k lam → w = 0 := by
        intro lam w hsum hne hnotR hw
        by_contra hw0
        exact hnotR (hex_extra lam hne ⟨hsum, w, hw0, hw⟩)
      have hmemR : ∀ a b : Fin n, a ≠ b → rootVec a b ∈ Rset := fun a b hab =>
        𝓎.mpr                ⟨(a, b), 𝒰.mpr                 ⟨𝒢               _, hab⟩, rfl⟩
      have hnotR_sum : ∀ (a b : Fin n), a ≠ ilast → b ≠ i0 → a ≠ b →
          rootVec i0 ilast + rootVec a b ∉ Rset := by
        intro a b ha hb hab hmem
        rcases 𝓎.mp                hmem with ⟨⟨c, d⟩, hcd, heq⟩
        have hcd' : c ≠ d := (𝒰.mp                 hcd).2
        -- Sum of positive entries of rootVec i0 ilast + rootVec a b is 2 (or 1 if cancelled, impossible)
        have hsum_abs : ∑ t : Fin n, |rootVec c d t| = 2 := by
          rw [← 𝒯                    _ _ (𝒢               c)]
          have hdmem : d ∈ 𝒩.erase           c := 𝒞.mpr                ⟨hcd'.symm, 𝒢               d⟩
          rw [← 𝒯                    _ _ hdmem]
          have hrest : ∑ t ∈ (𝒩.erase           c).erase d, |rootVec c d t| = 0 := by
            apply 𝒴                 ; intro t ht
            have ht1 : t ≠ d := (𝒞.mp                ht).1
            have ht2 : t ≠ c := (𝒞.mp                (𝒞.mp                ht).2).1
            simp [rootVec, ht1, ht2]
          rw [hrest]; simp [rootVec, hcd', hcd'.symm]
        have hsum_abs2 : ∑ t : Fin n, |(rootVec i0 ilast + rootVec a b) t| = 4 := by
          by_cases ha0 : a = i0
          · subst ha0
            by_cases hbl : b = ilast
            · subst hbl
              rw [← 𝒯                    _ _ (𝒢               i0)]
              have hlmem : ilast ∈ 𝒩.erase           i0 := 𝒞.mpr                ⟨h0last.symm, 𝒢               _⟩
              rw [← 𝒯                    _ _ hlmem]
              have hr : ∑ t ∈ (𝒩.erase           i0).erase ilast, |(rootVec i0 ilast + rootVec i0 ilast) t| = 0 := by
                apply 𝒴                 ; intro t ht
                have h1 : t ≠ ilast := (𝒞.mp                ht).1
                have h2 : t ≠ i0 := (𝒞.mp                (𝒞.mp                ht).2).1
                simp [rootVec, h1, h2]
              rw [hr]; simp [rootVec, h0last, h0last.symm]
            · rw [← 𝒯                    _ _ (𝒢               i0)]
              have hlmem : ilast ∈ 𝒩.erase           i0 := 𝒞.mpr                ⟨h0last.symm, 𝒢               _⟩
              rw [← 𝒯                    _ _ hlmem]
              have hbmem : b ∈ (𝒩.erase           i0).erase ilast :=
                𝒞.mpr                ⟨hbl, 𝒞.mpr                ⟨hb, 𝒢               _⟩⟩
              rw [← 𝒯                    _ _ hbmem]
              have hr : ∑ t ∈ ((𝒩.erase           i0).erase ilast).erase b,
                  |(rootVec i0 ilast + rootVec i0 b) t| = 0 := by
                apply 𝒴                 ; intro t ht
                have h1 : t ≠ b := (𝒞.mp                ht).1
                have h2 : t ≠ ilast := (𝒞.mp                (𝒞.mp                ht).2).1
                have h3 : t ≠ i0 := (𝒞.mp                (𝒞.mp                (𝒞.mp                ht).2).2).1
                simp [rootVec, h1, h2, h3]
              rw [hr]; simp [rootVec, h0last, h0last.symm, hb, hb.symm, hbl, Ne.symm hbl]
          · by_cases hbl : b = ilast
            · subst hbl
              rw [← 𝒯                    _ _ (𝒢               i0)]
              have hlmem : ilast ∈ 𝒩.erase           i0 := 𝒞.mpr                ⟨h0last.symm, 𝒢               _⟩
              rw [← 𝒯                    _ _ hlmem]
              have hamem : a ∈ (𝒩.erase           i0).erase ilast :=
                𝒞.mpr                ⟨ha, 𝒞.mpr                ⟨ha0, 𝒢               _⟩⟩
              rw [← 𝒯                    _ _ hamem]
              have hr : ∑ t ∈ ((𝒩.erase           i0).erase ilast).erase a,
                  |(rootVec i0 ilast + rootVec a ilast) t| = 0 := by
                apply 𝒴                 ; intro t ht
                have h1 : t ≠ a := (𝒞.mp                ht).1
                have h2 : t ≠ ilast := (𝒞.mp                (𝒞.mp                ht).2).1
                have h3 : t ≠ i0 := (𝒞.mp                (𝒞.mp                (𝒞.mp                ht).2).2).1
                simp [rootVec, h1, h2, h3]
              rw [hr]; simp [rootVec, h0last, h0last.symm, ha, ha.symm, ha0, Ne.symm ha0]
            · rw [← 𝒯                    _ _ (𝒢               i0)]
              have hlmem : ilast ∈ 𝒩.erase           i0 := 𝒞.mpr                ⟨h0last.symm, 𝒢               _⟩
              rw [← 𝒯                    _ _ hlmem]
              have hamem : a ∈ (𝒩.erase           i0).erase ilast :=
                𝒞.mpr                ⟨ha, 𝒞.mpr                ⟨ha0, 𝒢               _⟩⟩
              rw [← 𝒯                    _ _ hamem]
              have hbmem : b ∈ ((𝒩.erase           i0).erase ilast).erase a :=
                𝒞.mpr                ⟨hab.symm, 𝒞.mpr                ⟨hbl, 𝒞.mpr                ⟨hb, 𝒢               _⟩⟩⟩
              rw [← 𝒯                    _ _ hbmem]
              have hr : ∑ t ∈ (((𝒩.erase           i0).erase ilast).erase a).erase b,
                  |(rootVec i0 ilast + rootVec a b) t| = 0 := by
                apply 𝒴                 ; intro t ht
                have h1 : t ≠ b := (𝒞.mp                ht).1
                have h2 : t ≠ a := (𝒞.mp                (𝒞.mp                ht).2).1
                have h3 : t ≠ ilast := (𝒞.mp                (𝒞.mp                (𝒞.mp                ht).2).2).1
                have h4 : t ≠ i0 := (𝒞.mp                (𝒞.mp                (𝒞.mp                (𝒞.mp                ht).2).2).2).1
                simp [rootVec, h1, h2, h3, h4]
              rw [hr]
              simp [rootVec, h0last, h0last.symm, ha, ha.symm, hb, hb.symm, ha0,
                Ne.symm ha0, hbl, Ne.symm hbl, hab, hab.symm]
        rw [heq] at hsum_abs
        omega
      have hkill_e : ∀ (a b : Fin n) (hab : a ≠ b), a ≠ ilast → b ≠ i0 →
          ⁅eMat a b hab, v⁆ = 0 := by
        intro a b hab ha hb
        apply hkill_not_root (rootVec i0 ilast + rootVec a b)
        · simp [𝓪                     , rootVec_sum]
        · intro h0
          have hi := congrFun h0 i0
          simp only [Pi.add_apply, Pi.zero_apply, rootVec, ↓reduceIte, h0last, hb.symm, sub_zero] at hi
          split_ifs at hi <;> omega
        · exact hnotR_sum a b ha hb hab
        · exact lie_eMat_mem_weightSpace hv_wt a b hab
      -- Define w : Fin (n - 1) → (Fin k → ℂ) in weightSpace n k 0
      -- For m : Fin (n - 1), idx m = ⟨m.val + 1, _⟩ ∈ {1, ..., n - 1}.
      let idx : Fin (n - 1) → Fin n := fun m => ⟨m.val + 1, by omega⟩
      have hidx_ne0 : ∀ m : Fin (n - 1), idx m ≠ i0 := by
        intro m h; have := congrArg Fin.val h; dsimp [idx, i0] at this; omega
      let w : Fin (n - 1) → (Fin k → ℂ) := fun m =>
        if hml : idx m = ilast then -⁅eMat ilast i0 h0last.symm, v⁆
        else ⁅eMat (idx m) i0 (hidx_ne0 m), ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆
      have hw_mem : ∀ m : Fin (n - 1), w m ∈ weightSpace n k 0 := by
        intro m
        dsimp [w]
        split_ifs with hml
        · apply (weightSpace n k 0).neg_mem
          have h := lie_eMat_mem_weightSpace hv_wt ilast i0 h0last.symm
          have heq : rootVec i0 ilast + rootVec ilast i0 = 0 := by
            ext t; simp [rootVec]
          rwa [heq] at h
        · have h1 := lie_eMat_mem_weightSpace hv_wt ilast (idx m) (Ne.symm hml)
          have h2 := lie_eMat_mem_weightSpace h1 (idx m) i0 (hidx_ne0 m)
          have heq : rootVec i0 ilast + rootVec ilast (idx m) + rootVec (idx m) i0 = 0 := by
            ext t; simp [rootVec]
          rwa [heq] at h2
      -- Key action: ⁅eMat i0 (idx j) _, w m⁆
      have hact_last : ∀ m : Fin (n - 1),
          ⁅eMat i0 ilast h0last, w m⁆ =
            (if idx m = ilast then (-2 : ℂ) else (-1 : ℂ)) • v := by
        intro m
        dsimp [w]
        split_ifs with hml
        · rw [lie_neg]
          have hjac : ⁅eMat i0 ilast h0last, ⁅eMat ilast i0 h0last.symm, v⁆⁆ =
              ⁅⁅eMat i0 ilast h0last, eMat ilast i0 h0last.symm⁆, v⁆ +
              ⁅eMat ilast i0 h0last.symm, ⁅eMat i0 ilast h0last, v⁆⁆ := by rw [leibniz_lie]
          rw [hjac, lie_eMat_eMat_symm, weightSpace_hMat hv_wt i0 ilast,
            hkill_e i0 ilast h0last h0last h0last.symm, lie_zero, add_zero]
          simp only [rootVec, ↓reduceIte, h0last, h0last.symm, sub_zero, zero_sub, sub_neg_eq_add]
          rw [← neg_smul]; congr 1
        · have hjac1 : ⁅eMat i0 ilast h0last, ⁅eMat (idx m) i0 (hidx_ne0 m),
              ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆⁆ =
            ⁅⁅eMat i0 ilast h0last, eMat (idx m) i0 (hidx_ne0 m)⁆,
              ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ +
            ⁅eMat (idx m) i0 (hidx_ne0 m),
              ⁅eMat i0 ilast h0last, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆⁆ := by rw [leibniz_lie]
          rw [hjac1, lie_eMat_eMat_ne_left i0 ilast (idx m) i0 h0last (hidx_ne0 m) (Ne.symm hml)]
          simp only [↓reduceIte, neg_lie]
          -- Second term: ⁅eMat i0 ilast, ⁅eMat ilast (idx m), v⁆⁆ = ⁅eMat i0 (idx m), v⁆ = 0
          have hterm2 : ⁅eMat i0 ilast h0last, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ = 0 := by
            have hjac2 : ⁅eMat i0 ilast h0last, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ =
                ⁅⁅eMat i0 ilast h0last, eMat ilast (idx m) (Ne.symm hml)⁆, v⁆ +
                ⁅eMat ilast (idx m) (Ne.symm hml), ⁅eMat i0 ilast h0last, v⁆⁆ := by rw [leibniz_lie]
            rw [hjac2, lie_eMat_eMat_ne i0 ilast ilast (idx m) h0last (Ne.symm hml) (hidx_ne0 m).symm,
              hkill_e i0 ilast h0last h0last h0last.symm, lie_zero, add_zero]
            simp only [↓reduceIte]
            exact hkill_e i0 (idx m) (hidx_ne0 m).symm h0last (hidx_ne0 m)
          rw [hterm2, lie_zero, add_zero]
          -- First term: -⁅eMat (idx m) ilast, ⁅eMat ilast (idx m), v⁆⁆ = -v
          have hjac3 : ⁅eMat (idx m) ilast hml, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ =
              ⁅⁅eMat (idx m) ilast hml, eMat ilast (idx m) (Ne.symm hml)⁆, v⁆ +
              ⁅eMat ilast (idx m) (Ne.symm hml), ⁅eMat (idx m) ilast hml, v⁆⁆ := by rw [leibniz_lie]
          rw [hjac3, lie_eMat_eMat_symm, weightSpace_hMat hv_wt (idx m) ilast,
            hkill_e (idx m) ilast hml hml h0last.symm, lie_zero, add_zero]
          simp [rootVec, hidx_ne0 m, hml, h0last.symm]
      have hact_mid : ∀ (j m : Fin (n - 1)) (hjl : idx j ≠ ilast),
          ⁅eMat i0 (idx j) (hidx_ne0 j).symm, w m⁆ =
            (if m = j then (2 : ℂ) else (1 : ℂ)) • ⁅eMat ilast (idx j) (Ne.symm hjl), v⁆ := by
        intro j m hjl
        have h0j : i0 ≠ idx j := (hidx_ne0 j).symm
        dsimp [w]
        by_cases hml : idx m = ilast <;> by_cases hmj : m = j <;> simp only [hml, hmj, ↓reduceIte, ↓reduceDIte]
        · exfalso; subst hmj; exact hjl hml
        · -- idx m = ilast, m ≠ j: ⁅eMat i0 (idx j), -⁅eMat ilast i0, v⁆⁆ = ⁅eMat ilast (idx j), v⁆
          rw [lie_neg]
          have hjac : ⁅eMat i0 (idx j) h0j, ⁅eMat ilast i0 h0last.symm, v⁆⁆ =
              ⁅⁅eMat i0 (idx j) h0j, eMat ilast i0 h0last.symm⁆, v⁆ +
              ⁅eMat ilast i0 h0last.symm, ⁅eMat i0 (idx j) h0j, v⁆⁆ := by rw [leibniz_lie]
          rw [hjac, lie_eMat_eMat_ne_left i0 (idx j) ilast i0 h0j h0last.symm hjl,
            hkill_e i0 (idx j) h0j h0last (hidx_ne0 j), lie_zero, add_zero]
          simp only [↓reduceIte, neg_lie, neg_neg, one_smul]
        · -- m = j, idx j ≠ ilast
          subst hmj
          rw [dif_neg hml]
          have hjac : ⁅eMat i0 (idx m) h0j, ⁅eMat (idx m) i0 (hidx_ne0 m),
              ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆⁆ =
            ⁅⁅eMat i0 (idx m) h0j, eMat (idx m) i0 (hidx_ne0 m)⁆,
              ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ +
            ⁅eMat (idx m) i0 (hidx_ne0 m),
              ⁅eMat i0 (idx m) h0j, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆⁆ := by rw [leibniz_lie]
          rw [hjac, lie_eMat_eMat_symm]
          have hterm2 : ⁅eMat i0 (idx m) h0j, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ = 0 := by
            have hjac2 : ⁅eMat i0 (idx m) h0j, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ =
                ⁅⁅eMat i0 (idx m) h0j, eMat ilast (idx m) (Ne.symm hml)⁆, v⁆ +
                ⁅eMat ilast (idx m) (Ne.symm hml), ⁅eMat i0 (idx m) h0j, v⁆⁆ := by rw [leibniz_lie]
            rw [hjac2, lie_eMat_eMat_ne i0 (idx m) ilast (idx m) h0j (Ne.symm hml) h0j,
              hkill_e i0 (idx m) h0j h0last (hidx_ne0 m), lie_zero, add_zero]
            simp [hml]
          rw [hterm2, lie_zero, add_zero]
          have hwt1 := lie_eMat_mem_weightSpace hv_wt ilast (idx m) (Ne.symm hml)
          rw [weightSpace_hMat hwt1 i0 (idx m)]
          congr 1
          simp only [Pi.add_apply, rootVec, ↓reduceIte, h0last, h0j, h0j.symm, hml]
          norm_num
        · -- m ≠ j, idx m ≠ ilast, idx j ≠ ilast
          have hmj_val : idx m ≠ idx j := fun h => hmj (Fin.ext (by
            have := congrArg Fin.val h; dsimp [idx] at this; omega))
          have hjac : ⁅eMat i0 (idx j) h0j, ⁅eMat (idx m) i0 (hidx_ne0 m),
              ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆⁆ =
            ⁅⁅eMat i0 (idx j) h0j, eMat (idx m) i0 (hidx_ne0 m)⁆,
              ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ +
            ⁅eMat (idx m) i0 (hidx_ne0 m),
              ⁅eMat i0 (idx j) h0j, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆⁆ := by rw [leibniz_lie]
          rw [hjac, lie_eMat_eMat_ne_left i0 (idx j) (idx m) i0 h0j (hidx_ne0 m) (Ne.symm hmj_val)]
          simp only [↓reduceIte, neg_lie]
          have hterm2 : ⁅eMat i0 (idx j) h0j, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ = 0 := by
            have hjac2 : ⁅eMat i0 (idx j) h0j, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ =
                ⁅⁅eMat i0 (idx j) h0j, eMat ilast (idx m) (Ne.symm hml)⁆, v⁆ +
                ⁅eMat ilast (idx m) (Ne.symm hml), ⁅eMat i0 (idx j) h0j, v⁆⁆ := by rw [leibniz_lie]
            rw [hjac2, lie_eMat_eMat_ne i0 (idx j) ilast (idx m) h0j (Ne.symm hml) (hidx_ne0 m).symm,
              hkill_e i0 (idx j) h0j h0last (hidx_ne0 j), lie_zero, add_zero]
            simp [hjl]
          rw [hterm2, lie_zero, add_zero]
          have hjac3 : ⁅eMat (idx m) (idx j) hmj_val, ⁅eMat ilast (idx m) (Ne.symm hml), v⁆⁆ =
              ⁅⁅eMat (idx m) (idx j) hmj_val, eMat ilast (idx m) (Ne.symm hml)⁆, v⁆ +
              ⁅eMat ilast (idx m) (Ne.symm hml), ⁅eMat (idx m) (idx j) hmj_val, v⁆⁆ := by rw [leibniz_lie]
          rw [hjac3, lie_eMat_eMat_ne_left (idx m) (idx j) ilast (idx m) hmj_val (Ne.symm hml) hjl,
            hkill_e (idx m) (idx j) hmj_val hml (hidx_ne0 j), lie_zero, add_zero]
          simp only [↓reduceIte, neg_lie, neg_neg, one_smul]
      have hmid_ne : ∀ (j : Fin (n - 1)) (hjl : idx j ≠ ilast),
          ⁅eMat ilast (idx j) (Ne.symm hjl), v⁆ ≠ 0 := by
        intro j hjl h0
        have h1 : ⁅eMat (idx j) ilast hjl, ⁅eMat ilast (idx j) (Ne.symm hjl), v⁆⁆ = 0 := by
          rw [h0, lie_zero]
        have hjac : ⁅eMat (idx j) ilast hjl, ⁅eMat ilast (idx j) (Ne.symm hjl), v⁆⁆ =
            ⁅⁅eMat (idx j) ilast hjl, eMat ilast (idx j) (Ne.symm hjl)⁆, v⁆ +
            ⁅eMat ilast (idx j) (Ne.symm hjl), ⁅eMat (idx j) ilast hjl, v⁆⁆ := by rw [leibniz_lie]
        rw [hjac, lie_eMat_eMat_symm, weightSpace_hMat hv_wt (idx j) ilast,
          hkill_e (idx j) ilast hjl hjl h0last.symm, lie_zero, add_zero] at h1
        simp [rootVec, hidx_ne0 j, hjl, h0last.symm] at h1
        exact hv0 h1
      have hw_li : LinearIndependent ℂ w := by
        rw [𝓈                            ]
        intro c hc
        have heq_row : ∀ j : Fin (n - 1), c j + ∑ m : Fin (n - 1), c m = 0 := by
          intro j
          by_cases hjl : idx j = ilast
          · have hact : ⁅eMat i0 ilast h0last, ∑ m : Fin (n - 1), c m • w m⁆ = 0 := by
              rw [hc, lie_zero]
            rw [lie_sum] at hact
            have hsum : (∑ m : Fin (n - 1), ⁅eMat i0 ilast h0last, c m • w m⁆) =
                (-(c j + ∑ m : Fin (n - 1), c m)) • v := by
              have hstep : ∀ m : Fin (n - 1), ⁅eMat i0 ilast h0last, c m • w m⁆ =
                  (c m * if idx m = ilast then (-2 : ℂ) else -1) • v := by
                intro m; rw [lie_smul, hact_last m, smul_smul]
              simp_rw [hstep, ← 𝔇              ]
              congr 1
              have hidx_eq : ∀ m : Fin (n - 1), (idx m = ilast) ↔ m = j := by
                intro m
                rw [← hjl]
                constructor
                · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [idx] at this; omega)
                · intro h; subst h; rfl
              simp_rw [hidx_eq]
              rw [← 𝒯                    _ _ (𝒢               j),
                ← 𝒯                    𝒩           c (𝒢               j)]
              have hrest : ∑ m ∈ 𝒩.erase           j, c m * (if m = j then (-2 : ℂ) else -1) =
                  -(∑ m ∈ 𝒩.erase           j, c m) := by
                rw [← 𝕻                     ]
                apply 𝒬                rfl
                intro m hm; simp [(𝒞.mp                hm).1]
              rw [hrest]; simp; ring
            rw [hsum] at hact
            exact neg_eq_zero.mp ((smul_eq_zero.mp hact).resolve_right hv0)
          · have hact : ⁅eMat i0 (idx j) (hidx_ne0 j).symm, ∑ m : Fin (n - 1), c m • w m⁆ = 0 := by
              rw [hc, lie_zero]
            rw [lie_sum] at hact
            have hsum : (∑ m : Fin (n - 1), ⁅eMat i0 (idx j) (hidx_ne0 j).symm, c m • w m⁆) =
                (c j + ∑ m : Fin (n - 1), c m) • ⁅eMat ilast (idx j) (Ne.symm hjl), v⁆ := by
              have hstep : ∀ m : Fin (n - 1), ⁅eMat i0 (idx j) (hidx_ne0 j).symm, c m • w m⁆ =
                  (c m * if m = j then (2 : ℂ) else 1) • ⁅eMat ilast (idx j) (Ne.symm hjl), v⁆ := by
                intro m; rw [lie_smul, hact_mid j m hjl, smul_smul]
              simp_rw [hstep, ← 𝔇              ]
              congr 1
              rw [← 𝒯                    _ _ (𝒢               j),
                ← 𝒯                    𝒩           c (𝒢               j)]
              have hrest : ∑ m ∈ 𝒩.erase           j, c m * (if m = j then (2 : ℂ) else 1) =
                  ∑ m ∈ 𝒩.erase           j, c m := by
                apply 𝒬                rfl
                intro m hm; simp [(𝒞.mp                hm).1]
              rw [hrest]; simp; ring
            rw [hsum] at hact
            exact (smul_eq_zero.mp hact).resolve_right (hmid_ne j hjl)
        have hsum_all : (n : ℂ) * ∑ m : Fin (n - 1), c m = 0 := by
          have h := 𝒬                rfl (fun j (_ : j ∈ 𝒩          ) => heq_row j)
          simp only [𝔨                    , 𝓪                     , 𝓧               ,
            𝔶               , 𝓉               , nsmul_eq_mul] at h
          have hn1 : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
            have : n - 1 + 1 = n := by omega
            exact_mod_cast this
          linear_combination h - (∑ m : Fin (n - 1), c m) * hn1
        have hS0 : ∑ m : Fin (n - 1), c m = 0 :=
          (mul_eq_zero.mp hsum_all).resolve_left (by exact_mod_cast (show n ≠ 0 by omega))
        intro j
        have := heq_row j
        rw [hS0, add_zero] at this
        exact this
      have hle := card_weights_add_zero_le Rset hR_wt w hw_mem hw_li
      rw [hRcard] at hle
      have hsq : n ^ 2 = n * n := sq n
      have hge : n ≤ n * n := 𝔞               n
      omega

end Part2

/-! ### Part 3: Sharp Lower Bound `p^2 - 1 ≤ k` for Arbitrary Injective `PSU p ↪ GL_k(ℂ)` -/

section Part3

private noncomputable def zeta (p : ℕ) : ℂ :=
  𝔥           (2 * Real.pi * Complex.I / (p : ℂ))

private lemma zeta_pow_p {p : ℕ} (hp : p ≠ 0) : zeta p ^ p = 1 := by
  unfold zeta
  rw [← 𝔍                  ]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hpC]
  rw [this, 𝕡                       ]

private lemma zeta_pow_eq_one_iff {p : ℕ} (hp : 0 < p) (m : ℕ) :
    zeta p ^ m = 1 ↔ p ∣ m := by
  unfold zeta
  rw [← 𝔍                  , 𝕥                     ]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have h1 : ((m : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      convert hk using 1; ring
    have h2 : (m : ℂ) / (p : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi h1
    have h3 : (m : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp h2
    have h4 : (m : ℤ) = k * (p : ℤ) := by exact_mod_cast h3
    have hk0 : 0 ≤ k := by nlinarith
    exact ⟨k.toNat, by zify; rw [𝔵                   hk0]; linarith⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    push_cast
    field_simp [hpC]

private lemma zeta_ne_zero (p : ℕ) : zeta p ≠ 0 := 𝕤                   _

private lemma zeta_star (p : ℕ) : star (zeta p) = (zeta p)⁻¹ := by
  unfold zeta
  rw [𝓆               , ← 𝔓               , ← 𝕣              ]
  congr 1
  simp [map_div₀, map_mul, map_ofNat, 𝓚                  , 𝓔             ]
  ring

private lemma sum_zeta_zmod {p : ℕ} (hp : 0 < p) [NeZero p] (a : ZMod p) :
    (∑ r : ZMod p, zeta p ^ (r * a).val) = if a = 0 then (p : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [𝕔        ]
  · rw [if_neg ha]
    have hz1 : zeta p ^ a.val ≠ 1 := by
      rw [ne_eq, zeta_pow_eq_one_iff hp]
      intro hdvd
      have hlt : a.val < p := 𝕏           a
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((𝖕                a).mp h0))
      have := 𝔑             hpos hdvd
      omega
    have hmul : zeta p ^ a.val * (∑ r : ZMod p, zeta p ^ (r * a).val) =
        ∑ r : ZMod p, zeta p ^ (r * a).val := by
      rw [𝓇             ]
      refine 𝓘                 (Equiv.addLeft (1 : ZMod p)) _ _ fun r => ?_
      rw [Equiv.coe_addLeft, ← pow_add, add_mul, one_mul]
      have hmod : (a.val + (r * a).val) % p = (a + r * a).val := by
        rw [𝓾           ]
      have hpow : ∀ t : ℕ, zeta p ^ t = zeta p ^ (t % p) := by
        intro t
        conv_lhs => rw [← 𝓽               t p, pow_add, pow_mul, zeta_pow_p (by omega), one_pow, one_mul]
      rw [hpow (a.val + (r * a).val), hmod]
    have hsub : (zeta p ^ a.val - 1) * (∑ r : ZMod p, zeta p ^ (r * a).val) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hz1)

private lemma exists_unit_root (p : ℕ) (hp : 0 < p) (z : ℂ) (hz : z * star z = 1) :
    ∃ α : ℂ, α * star α = 1 ∧ α ^ p = z := by
  let θ : ℝ := 𝕆           z / (p : ℝ)
  refine ⟨𝔥           ((θ : ℂ) * Complex.I), ?_, ?_⟩
  · rw [𝓆               , ← 𝔓               , ← 𝔗              ]
    simp [map_mul, 𝓚                  , 𝓔             ]
  · rw [← 𝔍                  ]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    have hmul : (p : ℂ) * ((θ : ℂ) * Complex.I) = (𝕆           z : ℂ) * Complex.I := by
      dsimp [θ]
      push_cast
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      field_simp [hpC]
    rw [hmul]
    have hnorm : ‖z‖ = 1 := by
      have hnsq : (‖z‖ : ℝ) ^ 2 = 1 := by
        have h1 := 𝕠                z
        rw [← 𝓆               , hz] at h1
        have h2 : ((𝕀              z : ℝ) : ℂ) = (1 : ℂ) := h1.symm
        have h3 : 𝕀              z = 1 := 𝕝                        h2
        rw [← 𝕟                        , h3]
      nlinarith [norm_nonneg z]
    have hpolar := 𝕞                              z
    rw [hnorm, 𝕜                 , one_mul] at hpolar
    exact hpolar

private lemma abstract_char_lower_bound {p k : ℕ} (hp : 𝔪         p)
    (X Y S F : Matrix (Fin k) (Fin k) ℂ)
    (hX_ne : X ≠ 1)
    (hXY : X * Y = Y * X)
    (hXp : X ^ p = 1) (hYp : Y ^ p = 1)
    (hS_inv : ∃ S', S * S' = 1 ∧ S' * S = 1 ∧ S * X * S' = X ∧ S * Y * S' = X * Y)
    (hF_inv : ∃ F', F * F' = 1 ∧ F' * F = 1 ∧ F * X * F' = Y ∧ F * Y * F' = X ^ (p - 1)) :
    p ^ 2 - 1 ≤ k := by
  have : Fact (𝔪         p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp0 : 0 < p := hp.pos
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  -- Power mod p helpers
  have hX_mod : ∀ m : ℕ, X ^ m = X ^ (m % p) := by
    intro m
    conv_lhs => rw [← 𝓽               m p, pow_add, pow_mul, hXp, one_pow, one_mul]
  have hY_mod : ∀ m : ℕ, Y ^ m = Y ^ (m % p) := by
    intro m
    conv_lhs => rw [← 𝓽               m p, pow_add, pow_mul, hYp, one_pow, one_mul]
  have hzeta_mod : ∀ m : ℕ, zeta p ^ m = zeta p ^ (m % p) := by
    intro m
    conv_lhs => rw [← 𝓽               m p, pow_add, pow_mul, zeta_pow_p hp.ne_zero, one_pow, one_mul]
  have hzeta_add : ∀ x y : ZMod p, zeta p ^ x.val * zeta p ^ y.val = zeta p ^ (x + y).val := by
    intro x y; rw [← pow_add, hzeta_mod, 𝓾           ]
  have hX_add : ∀ r₁ r₂ : ZMod p, X ^ r₁.val * X ^ r₂.val = X ^ (r₁ + r₂).val := by
    intro r₁ r₂; rw [← pow_add, hX_mod, 𝓾           ]
  have hY_add : ∀ s₁ s₂ : ZMod p, Y ^ s₁.val * Y ^ s₂.val = Y ^ (s₁ + s₂).val := by
    intro s₁ s₂; rw [← pow_add, hY_mod, 𝓾           ]
  have hXY_pow : ∀ (a b : ℕ), X ^ a * Y ^ b = Y ^ b * X ^ a :=
    fun a b => Commute.pow_pow hXY a b
  -- Joint character projection P (a, b)
  let P : ZMod p × ZMod p → Matrix (Fin k) (Fin k) ℂ := fun ab =>
    ((p : ℂ) ^ 2)⁻¹ • ∑ r : ZMod p, ∑ s : ZMod p,
      (zeta p ^ (-(r * ab.1 + s * ab.2)).val) • (X ^ r.val * Y ^ s.val)
  -- 1. Sum of all P(a,b) is 1
  have hP_sum : ∑ ab : ZMod p × ZMod p, P ab = 1 := by
    simp only [P, ← 𝓲              ]
    have hswap : (∑ ab : ZMod p × ZMod p, ∑ r : ZMod p, ∑ s : ZMod p,
        (zeta p ^ (-(r * ab.1 + s * ab.2)).val) • (X ^ r.val * Y ^ s.val)) =
      ∑ r : ZMod p, ∑ s : ZMod p,
        (∑ a : ZMod p, ∑ b : ZMod p, zeta p ^ (-(r * a + s * b)).val) • (X ^ r.val * Y ^ s.val) := by
      rw [𝓙              ]
      apply 𝒬                rfl; intro r _
      rw [𝓙              ]
      apply 𝒬                rfl; intro s _
      rw [𝓵                    ]
      simp_rw [𝔇              ]
    rw [hswap]
    have hinner : ∀ r s : ZMod p,
        (∑ a : ZMod p, ∑ b : ZMod p, zeta p ^ (-(r * a + s * b)).val) =
          if r = 0 ∧ s = 0 then (p : ℂ) ^ 2 else 0 := by
      intro r s
      have hfac : ∀ a b : ZMod p,
          zeta p ^ (-(r * a + s * b)).val = zeta p ^ (a * (-r)).val * zeta p ^ (b * (-s)).val := by
        intro a b
        rw [hzeta_add]
        congr 2; ring
      simp_rw [hfac, ← 𝓇             , ← 𝓖             , sum_zeta_zmod hp0]
      by_cases hr : r = 0
      · by_cases hs : s = 0
        · simp [hr, hs, sq]
        · simp [hr, hs]
      · simp [hr]
    simp_rw [hinner]
    rw [𝒿                    (0 : ZMod p)]
    · rw [𝒿                    (0 : ZMod p)]
      · simp only [and_self, ↓reduceIte, 𝕊            , pow_zero, 𝓢             , smul_smul,
          inv_mul_cancel₀ (pow_ne_zero 2 hpC), one_smul]
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (𝒢               _) h
    · intro r _ hr
      apply 𝒴                 ; intro s _; simp [hr]
    · intro h; exact absurd (𝒢               _) h
  -- 2. P(a, b) * X = zeta^a • P(a, b) and P(a, b) * Y = zeta^b • P(a, b)
  have hPX : ∀ ab : ZMod p × ZMod p, P ab * X = (zeta p ^ ab.1.val) • P ab := by
    intro ⟨a, b⟩
    simp only [P, 𝒵              , 𝓖             , smul_smul]
    rw [mul_comm (zeta p ^ a.val) (((p : ℂ) ^ 2)⁻¹), ← smul_smul]
    congr 1
    rw [𝓲              ]
    refine 𝓘                 (Equiv.addRight (1 : ZMod p)) _ _ fun r => ?_
    rw [𝓲              ]
    apply 𝒬                rfl; intro s _
    simp only [Equiv.coe_addRight, 𝒲               , smul_smul]
    have hY_X : Y ^ s.val * X = X * Y ^ s.val := by
      simpa using (hXY_pow 1 s.val).symm
    rw [hY_X, ← 𝒲               , show X ^ r.val * X = X ^ (r + 1).val by
      simpa [𝕌           ] using hX_add r 1]
    congr 1
    rw [hzeta_add]
    congr 2; ring
  have hPY : ∀ ab : ZMod p × ZMod p, P ab * Y = (zeta p ^ ab.2.val) • P ab := by
    intro ⟨a, b⟩
    simp only [P, 𝒵              , 𝓖             , smul_smul]
    rw [mul_comm (zeta p ^ b.val) (((p : ℂ) ^ 2)⁻¹), ← smul_smul]
    congr 1
    rw [𝓲              ]
    apply 𝒬                rfl; intro r _
    rw [𝓲              ]
    refine 𝓘                 (Equiv.addRight (1 : ZMod p)) _ _ fun s => ?_
    simp only [Equiv.coe_addRight, 𝒲               , smul_smul]
    rw [show Y ^ s.val * Y = Y ^ (s + 1).val by
      simpa [𝕌           ] using hY_add s 1]
    congr 1
    rw [hzeta_add]
    congr 2; ring
  -- 3. Orthogonality: P ab * P cd = if ab = cd then P ab else 0
  have hP_mul : ∀ ab cd : ZMod p × ZMod p, P ab * P cd = if ab = cd then P ab else 0 := by
    intro ab cd
    have hP_XY : ∀ (r s : ZMod p), P ab * (X ^ r.val * Y ^ s.val) =
        (zeta p ^ (r * ab.1 + s * ab.2).val) • P ab := by
      intro r s
      have hXr : ∀ m : ℕ, P ab * X ^ m = (zeta p ^ (m * ab.1.val)) • P ab := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ← 𝒲               , ih, 𝒵              , hPX, smul_smul, ← pow_add]
          congr 2; ring
      have hYs : ∀ m : ℕ, P ab * Y ^ m = (zeta p ^ (m * ab.2.val)) • P ab := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ← 𝒲               , ih, 𝒵              , hPY, smul_smul, ← pow_add]
          congr 2; ring
      rw [← 𝒲               , hXr r.val, 𝒵              , hYs s.val, smul_smul, ← pow_add,
        hzeta_mod]
      congr 2
      rw [𝓾           , 𝕍           , 𝕍           ]
      simp [𝓻          ]
    conv_lhs => rhs; unfold P
    simp only [𝓂              , 𝓇             , hP_XY, smul_smul]
    simp_rw [← 𝔇              ]
    have hsum_coeff : (∑ r : ZMod p, ∑ s : ZMod p,
        zeta p ^ (-(r * cd.1 + s * cd.2)).val * zeta p ^ (r * ab.1 + s * ab.2).val) =
        if ab = cd then (p : ℂ) ^ 2 else 0 := by
      have hfac : ∀ r s : ZMod p,
          zeta p ^ (-(r * cd.1 + s * cd.2)).val * zeta p ^ (r * ab.1 + s * ab.2).val =
            zeta p ^ (r * (ab.1 - cd.1)).val * zeta p ^ (s * (ab.2 - cd.2)).val := by
        intro r s
        rw [hzeta_add, hzeta_add]
        congr 2; ring
      simp_rw [hfac, ← 𝓇             , ← 𝓖             , sum_zeta_zmod hp0]
      by_cases h1 : ab.1 = cd.1
      · by_cases h2 : ab.2 = cd.2
        · have heq : ab = cd := Prod.ext h1 h2
          simp [heq, sq]
        · have hne : ab ≠ cd := fun h => h2 (congrArg Prod.snd h)
          simp [hne, h1, sub_eq_zero.not.mpr h2]
      · have hne : ab ≠ cd := fun h => h1 (congrArg Prod.fst h)
        simp [hne, sub_eq_zero.not.mpr h1]
    rw [hsum_coeff]
    split_ifs
    · rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hpC), one_smul]
    · simp
  -- 4. Exists (a0, b0) ≠ (0, 0) with P(a0, b0) ≠ 0
  have hex_ne : ∃ ab : ZMod p × ZMod p, ab ≠ (0, 0) ∧ P ab ≠ 0 := by
    by_contra hno
    push Not at hno
    have hP00 : P (0, 0) = 1 := by
      rw [← hP_sum, 𝒿                    ((0 : ZMod p), (0 : ZMod p))]
      · intro ab _ hab; exact hno ab hab
      · intro h; exact absurd (𝒢               _) h
    have hX1 := hPX (0, 0)
    rw [hP00, 𝓍             ] at hX1
    simp only [𝕊            , pow_zero, one_smul] at hX1
    exact hX_ne hX1
  -- 5. Conjugation by S and F permutes the P(a, b)
  rcases hS_inv with ⟨S', hSS', hS'S, hSX, hSY⟩
  rcases hF_inv with ⟨F', hFF', hF'F, hFX, hFY⟩
  have hconj_pow : ∀ (M M' Z : Matrix (Fin k) (Fin k) ℂ), M * M' = 1 → M' * M = 1 →
      ∀ m : ℕ, M * Z ^ m * M' = (M * Z * M') ^ m := by
    intro M M' Z hMM' _ m
    induction m with
    | zero => simp [hMM']
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc M * (Z ^ m * Z) * M' = M * Z ^ m * (M' * M) * Z * M' := by
            rw [‹M' * M = 1›, 𝓢             ]; simp only [𝒲               ]
        _ = (M * Z ^ m * M') * (M * Z * M') := by simp only [𝒲               ]
  have hS_conj : ∀ a b : ZMod p, S * P (a, b) * S' = P (a, b - a) := by
    intro a b
    simp only [P, 𝓂              , 𝒵              , 𝓇             , 𝓖             ]
    congr 1
    have hterm : ∀ r s : ZMod p,
        S * (X ^ r.val * Y ^ s.val) * S' = X ^ (r + s).val * Y ^ s.val := by
      intro r s
      calc S * (X ^ r.val * Y ^ s.val) * S'
          = (S * X ^ r.val * S') * (S * Y ^ s.val * S') := by
            simp only [𝒲               ]; rw [← 𝒲                S' S, hS'S, 𝓍             ]
        _ = (S * X * S') ^ r.val * (S * Y * S') ^ s.val := by
            rw [hconj_pow S S' X hSS' hS'S, hconj_pow S S' Y hSS' hS'S]
        _ = X ^ r.val * (X * Y) ^ s.val := by rw [hSX, hSY]
        _ = X ^ r.val * (X ^ s.val * Y ^ s.val) := by rw [Commute.mul_pow hXY]
        _ = (X ^ r.val * X ^ s.val) * Y ^ s.val := by simp only [𝒲               ]
        _ = X ^ (r + s).val * Y ^ s.val := by rw [hX_add]
    simp_rw [hterm]
    rw [𝓙              ]
    conv_rhs => rw [𝓙              ]
    apply 𝒬                rfl; intro s _
    refine 𝓘                 (Equiv.addRight s) _ _ fun r => ?_
    rw [Equiv.coe_addRight]
    congr 1; congr 1; congr 1; ring
  have hF_conj : ∀ a b : ZMod p, F * P (a, b) * F' = P (-b, a) := by
    intro a b
    simp only [P, 𝓂              , 𝒵              , 𝓇             , 𝓖             ]
    congr 1
    have hterm : ∀ r s : ZMod p,
        F * (X ^ r.val * Y ^ s.val) * F' = X ^ (-s).val * Y ^ r.val := by
      intro r s
      have hXp1 : (X ^ (p - 1)) ^ s.val = X ^ (-s).val := by
        rw [← pow_mul, hX_mod]
        congr 1
        have h1 : ((p - 1) * s.val : ℕ) % p = (-s).val := by
          have : (((p - 1) * s.val : ℕ) : ZMod p) = -s := by
            push_cast
            have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
              have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
                have : p - 1 + 1 = p := by omega
                exact_mod_cast (by rw [this]; exact 𝓮                 p)
              linear_combination this
            rw [hp1, 𝓓                    ]; ring
          rw [← 𝓏               , this]
        exact h1
      calc F * (X ^ r.val * Y ^ s.val) * F'
          = (F * X ^ r.val * F') * (F * Y ^ s.val * F') := by
            simp only [𝒲               ]; rw [← 𝒲                F' F, hF'F, 𝓍             ]
        _ = (F * X * F') ^ r.val * (F * Y * F') ^ s.val := by
            rw [hconj_pow F F' X hFF' hF'F, hconj_pow F F' Y hFF' hF'F]
        _ = Y ^ r.val * (X ^ (p - 1)) ^ s.val := by rw [hFX, hFY]
        _ = Y ^ r.val * X ^ (-s).val := by rw [hXp1]
        _ = X ^ (-s).val * Y ^ r.val := (hXY_pow (-s).val r.val).symm
    simp_rw [hterm]
    rw [𝓙              ]
    refine 𝓘                 (Equiv.neg (ZMod p)) _ _ fun s => ?_
    apply 𝒬                rfl; intro r _
    simp only [Equiv.neg_apply]
    congr 2; ring
  have hP_S_ne : ∀ a b : ZMod p, P (a, b) ≠ 0 → P (a, b - a) ≠ 0 := by
    intro a b hne h0
    apply hne
    have h1 := hS_conj a b
    rw [h0] at h1
    have h2 : S' * (S * P (a, b) * S') * S = 0 := by rw [h1]; simp
    have h3 : S' * (S * P (a, b) * S') * S = P (a, b) := by
      calc S' * (S * P (a, b) * S') * S = (S' * S) * P (a, b) * (S' * S) := by simp only [𝒲               ]
        _ = P (a, b) := by rw [hS'S, 𝓍             , 𝓢             ]
    exact h3.symm.trans h2
  have hP_S_inv_ne : ∀ a b : ZMod p, P (a, b) ≠ 0 → P (a, b + a) ≠ 0 := by
    intro a b hne h0
    have h1 := hS_conj a (b + a)
    simp only [add_sub_cancel_right] at h1
    rw [h0, 𝔸              , 𝔷              ] at h1
    exact hne h1.symm
  have hP_S_pow_ne : ∀ (m : ℕ) (a b : ZMod p), P (a, b) ≠ 0 → P (a, b + (m : ZMod p) * a) ≠ 0 := by
    intro m
    induction m with
    | zero => intro a b h; simpa using h
    | succ m ih =>
      intro a b h
      have h1 := hP_S_inv_ne a (b + (m : ZMod p) * a) (ih a b h)
      have heq : b + (m : ZMod p) * a + a = b + ((m + 1 : ℕ) : ZMod p) * a := by push_cast; ring
      rwa [heq] at h1
  have hP_F_ne : ∀ a b : ZMod p, P (a, b) ≠ 0 → P (-b, a) ≠ 0 := by
    intro a b hne h0
    apply hne
    have h1 := hF_conj a b
    rw [h0] at h1
    have h2 : F' * (F * P (a, b) * F') * F = 0 := by rw [h1]; simp
    have h3 : F' * (F * P (a, b) * F') * F = P (a, b) := by
      calc F' * (F * P (a, b) * F') * F = (F' * F) * P (a, b) * (F' * F) := by simp only [𝒲               ]
        _ = P (a, b) := by rw [hF'F, 𝓍             , 𝓢             ]
    exact h3.symm.trans h2
  have hP_F_inv_ne : ∀ a b : ZMod p, P (a, b) ≠ 0 → P (b, -a) ≠ 0 := by
    intro a b hne h0
    have h1 := hF_conj b (-a)
    simp only [neg_neg] at h1
    rw [h0, 𝔸              , 𝔷              ] at h1
    exact hne h1.symm
  -- Transitivity: first reach P(1, 0) from any (a0, b0) ≠ (0, 0), then reach all (a, b) ≠ (0, 0)
  have hreach_10 : ∀ a b : ZMod p, (a, b) ≠ (0, 0) → P (a, b) ≠ 0 → P (1, 0) ≠ 0 := by
    intro a b hab hne
    have hfrom_a : ∀ a' b' : ZMod p, a' ≠ 0 → P (a', b') ≠ 0 → P (1, 0) ≠ 0 := by
      intro a' b' ha' hne'
      -- Step 1: move to (a', 1)
      let t1 : ZMod p := (1 - b') * a'⁻¹
      have h1 := hP_S_pow_ne t1.val a' b' hne'
      have ht1 : b' + (t1.val : ZMod p) * a' = 1 := by
        rw [𝓓                    ]; dsimp [t1]; rw [mul_assoc, inv_mul_cancel₀ ha', mul_one]; ring
      rw [ht1] at h1
      -- Step 2: apply F⁻¹ to get (1, -a')
      have h2 := hP_F_inv_ne a' 1 h1
      -- Step 3: move to (1, 0)
      have h3 := hP_S_pow_ne a'.val 1 (-a') h2
      have ht3 : -a' + (a'.val : ZMod p) * 1 = 0 := by rw [𝓓                    ]; ring
      rwa [ht3] at h3
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun h => hab (Prod.ext rfl h)
      exact hfrom_a b 0 hb (by simpa using hP_F_inv_ne 0 b hne)
    · exact hfrom_a a b ha hne
  rcases hex_ne with ⟨⟨a0, b0⟩, hab0, hP0⟩
  have hP10 : P (1, 0) ≠ 0 := hreach_10 a0 b0 hab0 hP0
  have hP_all : ∀ ab : ZMod p × ZMod p, ab ≠ (0, 0) → P ab ≠ 0 := by
    intro ⟨a, b⟩ hab
    -- Reverse of hreach_10: from (1, 0) reach (a, b)
    have hto_a : ∀ a' b' : ZMod p, a' ≠ 0 → P (a', b') ≠ 0 := by
      intro a' b' ha'
      -- From (1, 0) -> (1, -a') via S^((-a').val)
      have h1 := hP_S_pow_ne (-a').val 1 0 hP10
      have ht1 : (0 : ZMod p) + ((-a').val : ZMod p) * 1 = -a' := by rw [𝓓                    ]; ring
      rw [ht1] at h1
      -- Apply F: (-(-a'), 1) = (a', 1)
      have h2 := hP_F_ne 1 (-a') h1
      rw [neg_neg] at h2
      -- Apply S^(( (b' - 1) * a'⁻¹ ).val) to get (a', b')
      let t2 : ZMod p := (b' - 1) * a'⁻¹
      have h3 := hP_S_pow_ne t2.val a' 1 h2
      have ht2 : (1 : ZMod p) + (t2.val : ZMod p) * a' = b' := by
        rw [𝓓                    ]; dsimp [t2]; rw [mul_assoc, inv_mul_cancel₀ ha', mul_one]; ring
      rwa [ht2] at h3
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun h => hab (Prod.ext rfl h)
      have h1 := hto_a b 0 hb
      simpa using hP_F_ne b 0 h1
    · exact hto_a a b ha
  -- 6. Extract p^2 - 1 linearly independent vectors from the ranges of P ab (ab ≠ 0)
  let Nz := {ab : ZMod p × ZMod p // ab ≠ (0, 0)}
  have hvec : ∀ ab : Nz, ∃ v : Fin k → ℂ, (P ab.1).mulVec v ≠ 0 := by
    intro ⟨ab, hab⟩
    by_contra hno
    push Not at hno
    apply hP_all ab hab
    ext i j
    have h := congrFun (hno (Pi.single j 1)) i
    simpa [𝕰                   ] using h
  let u : Nz → (Fin k → ℂ) := fun ab => (P ab.1).mulVec (hvec ab).choose
  have hu_li : LinearIndependent ℂ u := by
    rw [𝓈                            ]
    intro c hc ab0
    have hmul : (P ab0.1).mulVec (∑ ab : Nz, c ab • u ab) = 0 := by
      rw [hc, 𝕭                 ]
    rw [𝕮                ] at hmul
    have hterm : ∀ ab : Nz, (P ab0.1).mulVec (c ab • u ab) =
        if ab = ab0 then c ab0 • u ab0 else 0 := by
      intro ab
      rw [𝕯                 ]
      dsimp [u]
      rw [𝕱                   , hP_mul]
      by_cases heq : ab = ab0
      · subst heq; simp
      · have hne : ab0.1 ≠ ab.1 := fun h => heq (Subtype.ext h.symm)
        simp [heq, hne]
    simp only [hterm, 𝓳                 , 𝒢              , ↓reduceIte] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (hvec ab0).choose_spec
  have hle := hu_li.fintype_card_le_finrank
  have hcard : 𝓜            Nz = p ^ 2 - 1 := by
    have h := 𝔙                          (fun ab : ZMod p × ZMod p => ab = (0, 0))
    have h1 : 𝓜            {ab : ZMod p × ZMod p // ab = (0, 0)} = 1 :=
      𝕘                  
    simp only [𝔂                , 𝕔        , h1] at h
    have hsq : p ^ 2 = p * p := sq p
    exact h.trans (by rw [hsq])
  simpa [hcard, Module.finrank_fin_fun] using hle

private theorem part3_prime_abstract_lower_bound (p : ℕ) (hp : 𝔪         p) (k : ℕ)
    (φ : PSU p →* 𝕹                         (Fin k) ℂ) (hinj : 𝔎                  φ) :
    p ^ 2 - 1 ≤ k := by
  have : Fact (𝔪         p) := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  -- Construct A, B, S, F in SU(p)
  suffices hex : ∃ (A B S F : 𝒜                          (Fin p) ℂ),
      A ∉ Subgroup.center (𝒜                          (Fin p) ℂ) ∧
      A * B * A⁻¹ * B⁻¹ ∈ Subgroup.center (𝒜                          (Fin p) ℂ) ∧
      A ^ p ∈ Subgroup.center (𝒜                          (Fin p) ℂ) ∧
      B ^ p ∈ Subgroup.center (𝒜                          (Fin p) ℂ) ∧
      (S * A * S⁻¹) * A⁻¹ ∈ Subgroup.center (𝒜                          (Fin p) ℂ) ∧
      (S * B * S⁻¹) * (A * B)⁻¹ ∈ Subgroup.center (𝒜                          (Fin p) ℂ) ∧
      (F * A * F⁻¹) * B⁻¹ ∈ Subgroup.center (𝒜                          (Fin p) ℂ) ∧
      (F * B * F⁻¹) * (A ^ (p - 1))⁻¹ ∈ Subgroup.center (𝒜                          (Fin p) ℂ) by
    rcases hex with ⟨A, B, S, F, hA_nc, hAB_c, hAp_c, hBp_c, hSA_c, hSB_c, hFA_c, hFB_c⟩
    let q : 𝒜                          (Fin p) ℂ →* PSU p := QuotientGroup.mk' _
    let X : Matrix (Fin k) (Fin k) ℂ := (φ (q A)).1
    let Y : Matrix (Fin k) (Fin k) ℂ := (φ (q B)).1
    let Sm : Matrix (Fin k) (Fin k) ℂ := (φ (q S)).1
    let Fm : Matrix (Fin k) (Fin k) ℂ := (φ (q F)).1
    have hq_eq : ∀ U V : 𝒜                          (Fin p) ℂ,
        U * V⁻¹ ∈ Subgroup.center (𝒜                          (Fin p) ℂ) → q U = q V := by
      intro U V hUV
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr hUV
    have hqA_ne : q A ≠ 1 := fun h => hA_nc ((QuotientGroup.eq_one_iff _).mp h)
    have hX_ne : X ≠ 1 := by
      intro h1
      apply hqA_ne
      apply hinj
      rw [map_one]
      exact Units.ext h1
    have hXY : X * Y = Y * X := by
      have hqAB : q A * q B = q B * q A := by
        have h1 : q (A * B * A⁻¹ * B⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hAB_c
        simp only [map_mul, map_inv] at h1
        calc q A * q B = (q A * q B * (q A)⁻¹ * (q B)⁻¹) * (q B * q A) := by group
          _ = 1 * (q B * q A) := by rw [h1]
          _ = q B * q A := one_mul _
      have := congrArg (fun g => (φ g).1) hqAB
      simpa [X, Y, map_mul] using this
    have hXp : X ^ p = 1 := by
      have h1 : q A ^ p = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hAp_c
      have := congrArg (fun g => (φ g).1) h1
      simpa [X, map_pow] using this
    have hYp : Y ^ p = 1 := by
      have h1 : q B ^ p = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hBp_c
      have := congrArg (fun g => (φ g).1) h1
      simpa [Y, map_pow] using this
    have hSA : Sm * X * (φ (q S)⁻¹).1 = X := by
      have h1 := hq_eq (S * A * S⁻¹) A hSA_c
      have := congrArg (fun g => (φ g).1) h1
      simpa [Sm, X, map_mul, map_inv] using this
    have hSB : Sm * Y * (φ (q S)⁻¹).1 = X * Y := by
      have h1 := hq_eq (S * B * S⁻¹) (A * B) hSB_c
      have := congrArg (fun g => (φ g).1) h1
      simpa [Sm, X, Y, map_mul, map_inv] using this
    have hFA : Fm * X * (φ (q F)⁻¹).1 = Y := by
      have h1 := hq_eq (F * A * F⁻¹) B hFA_c
      have := congrArg (fun g => (φ g).1) h1
      simpa [Fm, X, Y, map_mul, map_inv] using this
    have hFB : Fm * Y * (φ (q F)⁻¹).1 = X ^ (p - 1) := by
      have h1 := hq_eq (F * B * F⁻¹) (A ^ (p - 1)) hFB_c
      have := congrArg (fun g => (φ g).1) h1
      simpa [Fm, X, Y, map_mul, map_inv, map_pow] using this
    exact abstract_char_lower_bound hp X Y Sm Fm hX_ne hXY hXp hYp
      ⟨(φ (q S)⁻¹).1, by simp [Sm], by simp [Sm], hSA, hSB⟩
      ⟨(φ (q F)⁻¹).1, by simp [Fm], by simp [Fm], hFA, hFB⟩
  -- Helper: lift any unitary matrix M to SU(p) by multiplying by a scalar α with |α|=1, α^p = (det M)⁻¹
  have lift_su : ∀ M : Matrix (Fin p) (Fin p) ℂ, M ∈ 𝓊                   (Fin p) ℂ →
      ∃ (U : 𝒜                          (Fin p) ℂ) (α : ℂ), α * star α = 1 ∧ U.1 = α • M := by
    intro M hM
    have hMu : M * Mᴴ = 1 := 𝒥.mp                           hM
    have hdet_u : M.det * star M.det = 1 := by
      rw [← 𝔡                       , ← 𝓿             , hMu, 𝔉             ]
    have hdet_inv : (M.det)⁻¹ * star (M.det)⁻¹ = 1 := by
      rw [star_inv₀, ← mul_inv, hdet_u, inv_one]
    obtain ⟨α, hα1, hαp⟩ := exists_unit_root p hp.pos (M.det)⁻¹ hdet_inv
    have hU_mem : α • M ∈ 𝒜                          (Fin p) ℂ := by
      rw [𝒷                                 ]
      constructor
      · rw [𝒥                          ]
        change (α • M) * (α • M)ᴴ = 1
        rw [𝒸                        , 𝒵              , 𝓂              , smul_smul,
          hα1, one_smul, hMu]
      · rw [𝕵              , 𝓉               , hαp]
        have hdet_ne : M.det ≠ 0 := fun h => by simp [h] at hdet_u
        exact inv_mul_cancel₀ hdet_ne
    exact ⟨⟨α • M, hU_mem⟩, α, hα1, rfl⟩
  -- Now construct A0, B0, S0, F0 ∈ U(p) cleanly (split p = 2 vs odd p)
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
    let B0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let e4 : ℂ := 𝔥           (Real.pi / 4 * Complex.I)
    let S0 : Matrix (Fin 2) (Fin 2) ℂ := !![e4, 0; 0, star e4]
    let r2 : ℂ := ((𝒹         2 : ℝ) : ℂ)⁻¹
    let F0 : Matrix (Fin 2) (Fin 2) ℂ := !![r2, r2 * Complex.I; r2 * Complex.I, r2]
    have he4_star : e4 * (starRingEnd ℂ) e4 = 1 := by
      dsimp [e4]
      rw [← 𝔓               , ← 𝔗              ]
      simp [map_mul, map_div₀, map_ofNat, 𝓚                  , 𝓔             ]
    have he4_star' : (starRingEnd ℂ) e4 * e4 = 1 := by rw [mul_comm, he4_star]
    have he4_sq : e4 * e4 = Complex.I := by
      dsimp [e4]
      rw [← 𝔗              ]
      have : (Real.pi : ℂ) / 4 * Complex.I + Real.pi / 4 * Complex.I = Real.pi / 2 * Complex.I := by ring
      rw [this, 𝕢                           ]
    have he4_star_sq : (starRingEnd ℂ) e4 * (starRingEnd ℂ) e4 = -Complex.I := by
      rw [← map_mul, he4_sq, 𝓔             ]
    have hr2_conj : (starRingEnd ℂ) r2 = r2 := by simp [r2]
    have hr2_sq : r2 * r2 = (2 : ℂ)⁻¹ := by
      dsimp [r2]; rw [← mul_inv, ← 𝓨                 , 𝓬                  (by norm_num)]; norm_num
    have hA0 : A0 ∈ 𝒜                          (Fin 2) ℂ := by
      rw [𝒷                                 , 𝒥                          ]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [A0, 𝒳               , 𝒶                           , 𝒪                         ]
      · simp [A0, 𝔀                 ]
    have hB0 : B0 ∈ 𝒜                          (Fin 2) ℂ := by
      rw [𝒷                                 , 𝒥                          ]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [B0, 𝒳               , 𝒶                           , 𝒪                         ]
      · simp [B0, 𝔀                 ]
    have hS0 : S0 ∈ 𝒜                          (Fin 2) ℂ := by
      rw [𝒷                                 , 𝒥                          ]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [S0, 𝒳               , 𝒶                           , 𝒪                         ,
            he4_star, he4_star']
      · simp [S0, 𝔀                 , he4_star]
    have hF0 : F0 ∈ 𝒜                          (Fin 2) ℂ := by
      rw [𝒷                                 , 𝒥                          ]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp only [F0, 𝒳               , 𝒶                           , 𝒪                         ,
            𝒱               , Fin.sum_univ_two, Fin.isValue, 𝒾              , 𝓗                   ,
            𝓛                  , 𝓆               ,
            map_mul, 𝓔             , hr2_conj, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
            Fin.reduceEq]
        · linear_combination 2 * hr2_sq - r2 * r2 * 𝓀              
        · ring
        · ring
        · linear_combination 2 * hr2_sq - r2 * r2 * 𝓀              
      · simp only [F0, 𝔀                 , 𝒾              , 𝕸               , 𝓗                   ,
          𝓛                  ]
        linear_combination 2 * hr2_sq - r2 * r2 * 𝓀              
    let A : 𝒜                          (Fin 2) ℂ := ⟨A0, hA0⟩
    let B : 𝒜                          (Fin 2) ℂ := ⟨B0, hB0⟩
    let S : 𝒜                          (Fin 2) ℂ := ⟨S0, hS0⟩
    let F : 𝒜                          (Fin 2) ℂ := ⟨F0, hF0⟩
    refine ⟨A, B, S, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      rintro ⟨c, hc⟩
      have h0 := congrFun (congrFun hc 0) 0
      have h1 := congrFun (congrFun hc 1) 1
      simp [A, A0] at h0 h1
      have : (2 : ℂ) * Complex.I = 0 := by linear_combination h0 - h1
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero this
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      refine ⟨-1, ?_⟩
      change A0 * B0 * A0ᴴ * B0ᴴ = (-1 : ℂ) • 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [A0, B0, 𝒳               , 𝒪                         , 𝓐                ,
          𝒱               , Fin.sum_univ_two, Fin.isValue, 𝒾              , 𝓗                   ,
          𝓛                  , 𝓆               ,
          map_neg, map_zero, map_one, 𝓔             , smul_eq_mul, ↓reduceIte, Fin.zero_eta,
          Fin.mk_one, Fin.reduceEq]
      · linear_combination 𝓀              
      · ring
      · ring
      · linear_combination 𝓀              
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      refine ⟨-1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, A0, pow_two]
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      refine ⟨-1, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, B0, pow_two]
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      refine ⟨1, ?_⟩
      change S0 * A0 * S0ᴴ * A0ᴴ = (1 : ℂ) • 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [S0, A0, 𝒳               , 𝒪                         , 𝓐                ,
          𝒱               , Fin.sum_univ_two, Fin.isValue, 𝒾              , 𝓗                   ,
          𝓛                  , 𝓆               ,
          map_neg, map_zero, 𝓔             , RingHomCompTriple.comp_apply,
          RingHom.id_apply, smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · linear_combination -Complex.I * Complex.I * he4_star - 𝓀              
      · ring
      · ring
      · linear_combination -Complex.I * Complex.I * he4_star' - 𝓀              
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      refine ⟨1, ?_⟩
      change S0 * B0 * S0ᴴ * (A0 * B0)ᴴ = (1 : ℂ) • 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [S0, A0, B0, 𝒳               , 𝒪                         , 𝓐                ,
          𝒱               , Fin.sum_univ_two, Fin.isValue, 𝒾              , 𝓗                   ,
          𝓛                  , 𝓆               ,
          map_add, map_mul, map_neg, map_zero, map_one, 𝓔             , smul_eq_mul, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · rw [𝕦                ]; linear_combination -Complex.I * he4_sq - 𝓀              
      · ring
      · ring
      · linear_combination Complex.I * he4_star_sq - 𝓀              
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      refine ⟨1, ?_⟩
      change F0 * A0 * F0ᴴ * B0ᴴ = (1 : ℂ) • 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [F0, A0, B0, 𝒳               , 𝒪                         , 𝓐                ,
          𝒱               , Fin.sum_univ_two, Fin.isValue, 𝒾              , 𝓗                   ,
          𝓛                  , 𝓆               ,
          map_mul, map_neg, map_zero, map_one, 𝓔             , hr2_conj, smul_eq_mul, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · linear_combination 2 * hr2_sq - 2 * r2 * r2 * 𝓀              
      · linear_combination -r2 * r2 * Complex.I * 𝓀              
      · linear_combination -r2 * r2 * Complex.I * 𝓀              
      · linear_combination 2 * hr2_sq - 2 * r2 * r2 * 𝓀              
    · rw [mem_center_su_iff_scalar 2 (by norm_num)]
      refine ⟨-1, ?_⟩
      change F0 * B0 * F0ᴴ * ((A ^ (2 - 1)).1)ᴴ = (-1 : ℂ) • 1
      have hA1 : (A ^ (2 - 1)).1 = A0 := by simp [A]
      rw [hA1]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [F0, A0, B0, 𝒳               , 𝒪                         , 𝓐                ,
          𝒱               , Fin.sum_univ_two, Fin.isValue, 𝒾              , 𝓗                   ,
          𝓛                  , 𝓆               ,
          map_mul, map_neg, map_zero, 𝓔             , hr2_conj, smul_eq_mul, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · linear_combination -2 * hr2_sq + 2 * r2 * r2 * 𝓀              
      · linear_combination r2 * r2 * Complex.I * 𝓀              
      · linear_combination r2 * r2 * Complex.I * 𝓀              
      · linear_combination -2 * hr2_sq + 2 * r2 * r2 * 𝓀              
  · -- Odd prime p ≥ 3
    have hp_odd : Odd p := hp.odd_of_ne_two hp_eq2
    have hzeta_mod : ∀ m : ℕ, zeta p ^ m = zeta p ^ (m % p) := by
      intro m
      conv_lhs => rw [← 𝓽               m p, pow_add, pow_mul, zeta_pow_p hp.ne_zero, one_pow, one_mul]
    have hzeta_zmod : ∀ a b : ZMod p, zeta p ^ a.val * zeta p ^ b.val = zeta p ^ (a + b).val := by
      intro a b; rw [← pow_add, hzeta_mod, 𝓾           ]
    let eFin : Fin p ≃ ZMod p :=
      { toFun := fun j => (j.val : ZMod p)
        invFun := fun x => ⟨x.val, 𝕏           x⟩
        left_inv := fun j => Fin.ext (by simp [𝓏               , 𝓹                j.isLt])
        right_inv := fun x => 𝓓                     x }
    -- Define A0, B0, S0, F0 on Fin p using Fin.val
    let A0 : Matrix (Fin p) (Fin p) ℂ := 𝓁               fun j => zeta p ^ j.val
    let σB : Equiv.Perm (Fin p) :=
      { toFun := fun j => ⟨(j.val + 1) % p, 𝓯          _ hp.pos⟩
        invFun := fun j => ⟨(j.val + (p - 1)) % p, 𝓯          _ hp.pos⟩
        left_inv := fun j => Fin.ext (by
          dsimp
          have h1 : ((j.val + 1) % p + (p - 1)) % p = (j.val + 1 + (p - 1)) % p := by
            rw [𝓻          , 𝔚          , ← 𝓻          ]
          rw [h1, show j.val + 1 + (p - 1) = j.val + p by omega, 𝕁                ,
            𝓹                j.isLt])
        right_inv := fun j => Fin.ext (by
          dsimp
          have h1 : ((j.val + (p - 1)) % p + 1) % p = (j.val + (p - 1) + 1) % p := by
            rw [𝓻          , 𝔚          , ← 𝓻          ]
          rw [h1, show j.val + (p - 1) + 1 = j.val + p by omega, 𝕁                ,
            𝓹                j.isLt]) }
    let B0 : Matrix (Fin p) (Fin p) ℂ := fun i j => if i = σB j then 1 else 0
    let S0 : Matrix (Fin p) (Fin p) ℂ := 𝓁               fun j => zeta p ^ (j.val * (j.val + 1) / 2)
    let F0 : Matrix (Fin p) (Fin p) ℂ := fun i j =>
      ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - (i.val * j.val) % p)
    have hA0_u : A0 ∈ 𝓊                   (Fin p) ℂ := by
      rw [𝒥                          ]
      ext i j
      simp only [A0, 𝒶                           , conjTranspose_diagonal_eq,
        𝓅                           , 𝓃                    , 𝒱               ]
      by_cases hij : i = j
      · subst hij; simp [star_pow, zeta_star, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero p))]
      · simp [hij]
    have hB0_u : B0 ∈ 𝓊                   (Fin p) ℂ := by
      rw [𝒥                          ]
      ext i j
      change (∑ l : Fin p, B0 i l * star (B0 j l)) = if i = j then 1 else 0
      dsimp only [B0]
      rw [𝒿                    (σB.symm i)]
      · by_cases hij : i = j
        · subst hij; simp
        · have hne : j ≠ σB (σB.symm i) := by simpa using Ne.symm hij
          simp [hij, Ne.symm hij]
      · intro l _ hl
        have : i ≠ σB l := fun h => hl (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (𝒢               _) h
    have hS0_u : S0 ∈ 𝓊                   (Fin p) ℂ := by
      rw [𝒥                          ]
      ext i j
      simp only [S0, 𝒶                           , conjTranspose_diagonal_eq,
        𝓅                           , 𝓃                    , 𝒱               ]
      by_cases hij : i = j
      · subst hij; simp [star_pow, zeta_star, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero p))]
      · simp [hij]
    have hF0_u : F0 ∈ 𝓊                   (Fin p) ℂ := by
      rw [𝒥                          ]
      ext i j
      change (∑ l : Fin p, F0 i l * star (F0 j l)) = if i = j then 1 else 0
      have hterm : ∀ l : Fin p,
          ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * l.val % p) *
            (((zeta p)⁻¹) ^ (p - j.val * l.val % p) * ((𝒹         (p : ℝ)) : ℂ)⁻¹) =
          (p : ℂ)⁻¹ * zeta p ^ ((eFin l * (eFin j - eFin i)).val) := by
        intro l
        have hr : ((𝒹         (p : ℝ)) : ℂ)⁻¹ * ((𝒹         (p : ℝ)) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
          rw [← mul_inv, ← 𝓨                 , 𝓬                  (by positivity), 𝓴                     ]
        have hzp : ∀ m : ℕ, ((zeta p)⁻¹) ^ (p - m % p) = zeta p ^ (m % p) := by
          intro m
          have hlt : m % p < p := 𝓯          m hp.pos
          have h1 : zeta p ^ (p - m % p) * zeta p ^ (m % p) = 1 := by
            rw [← pow_add, 𝔄                  (le_of_lt hlt), zeta_pow_p hp.ne_zero]
          rw [inv_pow]
          exact inv_eq_of_mul_eq_one_right h1
        rw [hzp (j.val * l.val)]
        have hmul : zeta p ^ (p - i.val * l.val % p) * zeta p ^ (j.val * l.val % p) =
            zeta p ^ (eFin l * (eFin j - eFin i)).val := by
          rw [← pow_add, hzeta_mod]
          congr 1
          have hEq : (((p - i.val * l.val % p + j.val * l.val % p) : ℕ) : ZMod p) =
              eFin l * (eFin j - eFin i) := by
            have hlt : i.val * l.val % p ≤ p := le_of_lt (𝓯          _ hp.pos)
            rw [𝓒           , 𝔈            hlt, 𝓮                , zero_sub]
            simp only [eFin, Equiv.coe_fn_mk, 𝓣               , 𝓱           ]
            ring
          rw [← 𝓏               , hEq]
        calc ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * l.val % p) *
              (zeta p ^ (j.val * l.val % p) * ((𝒹         (p : ℝ)) : ℂ)⁻¹)
            = (((𝒹         (p : ℝ)) : ℂ)⁻¹ * ((𝒹         (p : ℝ)) : ℂ)⁻¹) *
                (zeta p ^ (p - i.val * l.val % p) * zeta p ^ (j.val * l.val % p)) := by ring
          _ = (p : ℂ)⁻¹ * zeta p ^ (eFin l * (eFin j - eFin i)).val := by rw [hr, hmul]
      have hsum_eq : (∑ l : Fin p, F0 i l * star (F0 j l)) =
          (p : ℂ)⁻¹ * ∑ l : Fin p, zeta p ^ (eFin l * (eFin j - eFin i)).val := by
        rw [𝓇             ]
        apply 𝒬                rfl; intro l _
        simp only [F0, star_mul', star_inv₀, star_pow, zeta_star, 𝓆               ,
          𝓚                  ]
        rw [← hterm l]; ring
      rw [hsum_eq]
      have hsum : (∑ l : Fin p, zeta p ^ (eFin l * (eFin j - eFin i)).val) =
          if eFin j - eFin i = 0 then (p : ℂ) else 0 := by
        rw [← sum_zeta_zmod hp.pos (eFin j - eFin i)]
        exact 𝓘                 eFin _ _ (fun _ => rfl)
      rw [hsum]
      by_cases hij : i = j
      · subst hij
        simp [inv_mul_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)]
      · have hne : eFin j - eFin i ≠ 0 := by
          intro h; apply hij; exact eFin.injective (sub_eq_zero.mp h).symm
        simp [hij, hne]
    obtain ⟨A, αA, hαA, hA_eq⟩ := lift_su A0 hA0_u
    obtain ⟨B, αB, hαB, hB_eq⟩ := lift_su B0 hB0_u
    obtain ⟨S, αS, hαS, hS_eq⟩ := lift_su S0 hS0_u
    obtain ⟨F, αF, hαF, hF_eq⟩ := lift_su F0 hF0_u
    have hconj_lift : ∀ (U : 𝒜                          (Fin p) ℂ) (M : Matrix (Fin p) (Fin p) ℂ)
        (α : ℂ), α * star α = 1 → U.1 = α • M →
        ∀ X : Matrix (Fin p) (Fin p) ℂ, U.1 * X * U.1ᴴ = M * X * Mᴴ := by
      intro U M α hα hU X
      rw [hU, 𝒸                        , 𝒵              , 𝓂              , 𝒵              ,
        smul_smul, mul_comm (star α) α, hα, one_smul]
    have hAB_rel : A0 * B0 = zeta p • (B0 * A0) := by
      ext i j
      change (𝓁               (fun j : Fin p => zeta p ^ j.val) * B0) i j =
        zeta p * (B0 * 𝓁               (fun j : Fin p => zeta p ^ j.val)) i j
      rw [𝓑                  , 𝓰                  ]
      dsimp only [B0]
      by_cases hij : i = σB j
      · subst hij
        simp only [↓reduceIte, mul_one, one_mul, σB, Equiv.coe_fn_mk, ← pow_succ']
        rw [hzeta_mod (j.val + 1)]
      · simp [hij]
    have hA0_p : A0 ^ p = 1 := by
      have hpow : ∀ m : ℕ, A0 ^ m = 𝓁               fun j => zeta p ^ (j.val * m) := by
        intro m
        induction m with
        | zero => ext i j; simp [A0, 𝒱               , 𝓃                    ]
        | succ m ih =>
          rw [pow_succ, ih, 𝓅                           ]
          ext i j; simp only [𝓃                    , ← pow_add, mul_add, mul_one]
      rw [hpow p]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [𝔟                       , 𝔮                  ]
        rw [mul_comm i.val p, pow_mul, zeta_pow_p hp.ne_zero, one_pow]
      · simp [𝔅                        _ hij, 𝕬                   hij]
    have hB0_p : B0 ^ p = 1 := by
      have hpow : ∀ m : ℕ, B0 ^ m = fun i j => if i = (σB ^ m) j then 1 else 0 := by
        intro m
        induction m with
        | zero => ext i j; simp [𝒱               ]
        | succ m ih =>
          rw [pow_succ, ih]
          ext i j
          change (∑ l : Fin p, (if i = (σB ^ m) l then (1 : ℂ) else 0) * (if l = σB j then 1 else 0)) =
            if i = (σB ^ (m + 1)) j then 1 else 0
          rw [𝒿                    (σB j)]
          · simp [pow_succ, Equiv.Perm.mul_apply]
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (𝒢               _) h
      have hσp : σB ^ p = 1 := by
        ext j
        have hstep : ∀ m : ℕ, ((σB ^ m) j).val = (j.val + m) % p := by
          intro m
          induction m with
          | zero => simp [𝓹                j.isLt]
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            have h1 : (σB ((σB ^ m) j)).val = (((σB ^ m) j).val + 1) % p := rfl
            rw [h1, ih, 𝓻          , 𝔚          , ← 𝓻          , add_assoc]
        simp [hstep p, 𝓹                j.isLt]
      rw [hpow p, hσp]
      ext i j; simp only [Equiv.Perm.one_apply, 𝒱               ]; rfl
    have hS0A0 : S0 * A0 * S0ᴴ = A0 := by
      have hS0_inv : S0 * S0ᴴ = 1 := 𝒥.mp                           hS0_u
      have hcomm : S0 * A0 = A0 * S0 := by
        simp only [S0, A0, 𝓅                           ]
        congr 1; ext j; ring
      rw [hcomm, 𝒲               , hS0_inv, 𝓢             ]
    have hS0B0 : S0 * B0 * S0ᴴ = A0 * B0 := by
      ext i j
      change (𝓁               (fun j : Fin p => zeta p ^ (j.val * (j.val + 1) / 2)) * B0 *
          (𝓁               (fun j : Fin p => zeta p ^ (j.val * (j.val + 1) / 2)))ᴴ) i j =
        (𝓁               (fun j : Fin p => zeta p ^ j.val) * B0) i j
      rw [conjTranspose_diagonal_eq, 𝓰                  , 𝓑                  , 𝓑                  ]
      dsimp only [B0]
      by_cases hij : i = σB j
      · subst hij
        simp only [↓reduceIte, mul_one, star_pow, zeta_star, inv_pow]
        have hdiv : ∀ k : ℕ, (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
          intro k
          have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
        have htri_mod : ∀ a b : ℕ, a % p = b % p →
            zeta p ^ (a * (a + 1) / 2) = zeta p ^ (b * (b + 1) / 2) := by
          intro a b hab
          have hcong : ((a * (a + 1) / 2 : ℕ) : ZMod p) = ((b * (b + 1) / 2 : ℕ) : ZMod p) := by
            have h2ne : (2 : ZMod p) ≠ 0 := by
              intro h
              have hdvd : p ∣ 2 := (𝖖                        2 p).mp h
              have hle : p ≤ 2 := 𝔑             (by norm_num) hdvd
              omega
            apply mul_left_cancel₀ h2ne
            have hda : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
              𝔳                   (𝔭                      a).two_dvd
            have hdb : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
              𝔳                   (𝔭                      b).two_dvd
            have ha' : (a : ZMod p) = (b : ZMod p) := by
              rw [← 𝓣                a p, ← 𝓣                b p, hab]
            have hL : (2 : ZMod p) * ((a * (a + 1) / 2 : ℕ) : ZMod p) = (a : ZMod p) * ((a : ZMod p) + 1) := by
              rw [← 𝕐           , ← 𝓱           , hda, 𝓱           , 𝓒           , 𝓷           ]
            have hR : (2 : ZMod p) * ((b * (b + 1) / 2 : ℕ) : ZMod p) = (b : ZMod p) * ((b : ZMod p) + 1) := by
              rw [← 𝕐           , ← 𝓱           , hdb, 𝓱           , 𝓒           , 𝓷           ]
            rw [hL, hR, ha']
          rw [hzeta_mod (a * (a + 1) / 2), hzeta_mod (b * (b + 1) / 2)]
          congr 1
          have hL := 𝓏                (n := p) (a * (a + 1) / 2)
          have hR := 𝓏                (n := p) (b * (b + 1) / 2)
          exact hL.symm.trans ((congrArg 𝕄        hcong).trans hR)
        have hstep := htri_mod ((j.val + 1) % p) (j.val + 1) (𝔚           _ _)
        dsimp only [σB, Equiv.coe_fn_mk]
        rw [hstep, hdiv j.val, pow_add, mul_comm (zeta p ^ (j.val * (j.val + 1) / 2)) _,
          mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (zeta_ne_zero p)), mul_one, hzeta_mod]
      · simp [hij]
    have hF0A0 : F0 * A0 * F0ᴴ = B0 := by
      ext i j
      change (∑ l : Fin p, (F0 * A0) i l * star (F0 j l)) = if i = σB j then 1 else 0
      have hterm : ∀ l : Fin p,
          ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * l.val % p) * zeta p ^ l.val *
            (((zeta p)⁻¹) ^ (p - j.val * l.val % p) * ((𝒹         (p : ℝ)) : ℂ)⁻¹) =
          (p : ℂ)⁻¹ * zeta p ^ ((eFin l * (eFin j + 1 - eFin i)).val) := by
        intro l
        have hr : ((𝒹         (p : ℝ)) : ℂ)⁻¹ * ((𝒹         (p : ℝ)) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
          rw [← mul_inv, ← 𝓨                 , 𝓬                  (by positivity), 𝓴                     ]
        have hzp : ∀ m : ℕ, ((zeta p)⁻¹) ^ (p - m % p) = zeta p ^ (m % p) := by
          intro m
          have hlt : m % p < p := 𝓯          m hp.pos
          have h1 : zeta p ^ (p - m % p) * zeta p ^ (m % p) = 1 := by
            rw [← pow_add, 𝔄                  (le_of_lt hlt), zeta_pow_p hp.ne_zero]
          rw [inv_pow]; exact inv_eq_of_mul_eq_one_right h1
        rw [hzp (j.val * l.val)]
        have hmul : zeta p ^ (p - i.val * l.val % p) * zeta p ^ l.val * zeta p ^ (j.val * l.val % p) =
            zeta p ^ (eFin l * (eFin j + 1 - eFin i)).val := by
          rw [← pow_add, ← pow_add, hzeta_mod]
          congr 1
          have hEq : (((p - i.val * l.val % p + l.val + j.val * l.val % p) : ℕ) : ZMod p) =
              eFin l * (eFin j + 1 - eFin i) := by
            have hlt : i.val * l.val % p ≤ p := le_of_lt (𝓯          _ hp.pos)
            rw [𝓒           , 𝓒           , 𝔈            hlt, 𝓮                , zero_sub]
            simp only [eFin, Equiv.coe_fn_mk, 𝓣               , 𝓱           ]
            ring
          rw [← 𝓏               , hEq]
        calc ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * l.val % p) * zeta p ^ l.val *
              (zeta p ^ (j.val * l.val % p) * ((𝒹         (p : ℝ)) : ℂ)⁻¹)
            = (((𝒹         (p : ℝ)) : ℂ)⁻¹ * ((𝒹         (p : ℝ)) : ℂ)⁻¹) *
                (zeta p ^ (p - i.val * l.val % p) * zeta p ^ l.val * zeta p ^ (j.val * l.val % p)) := by ring
          _ = (p : ℂ)⁻¹ * zeta p ^ (eFin l * (eFin j + 1 - eFin i)).val := by rw [hr, hmul]
      have hsum_eq : (∑ l : Fin p, (F0 * A0) i l * star (F0 j l)) =
          (p : ℂ)⁻¹ * ∑ l : Fin p, zeta p ^ (eFin l * (eFin j + 1 - eFin i)).val := by
        rw [𝓇             ]
        apply 𝒬                rfl; intro l _
        have hFA : (F0 * A0) i l = F0 i l * zeta p ^ l.val := by
          dsimp only [A0]; rw [𝓰                  ]
        rw [hFA]
        simp only [F0, star_mul', star_inv₀, star_pow, zeta_star, 𝓆               ,
          𝓚                  ]
        rw [← hterm l]; ring
      rw [hsum_eq]
      have hsum : (∑ l : Fin p, zeta p ^ (eFin l * (eFin j + 1 - eFin i)).val) =
          if eFin j + 1 - eFin i = 0 then (p : ℂ) else 0 := by
        rw [← sum_zeta_zmod hp.pos (eFin j + 1 - eFin i)]
        exact 𝓘                 eFin _ _ (fun _ => rfl)
      rw [hsum]
      have heq_iff : eFin j + 1 - eFin i = 0 ↔ i = σB j := by
        rw [sub_eq_zero]
        constructor
        · intro h
          apply eFin.injective
          rw [← h]
          simp only [eFin, σB, Equiv.coe_fn_mk, 𝓣               , 𝓒           , 𝓷           ]
        · intro h
          subst h
          simp only [eFin, σB, Equiv.coe_fn_mk, 𝓣               , 𝓒           , 𝓷           ]
      by_cases hij : i = σB j
      · rw [if_pos (heq_iff.mpr hij), if_pos hij,
          inv_mul_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)]
      · rw [if_neg (fun h => hij (heq_iff.mp h)), if_neg hij, mul_zero]
    have hF0B0 : F0 * B0 * F0ᴴ = A0 ^ (p - 1) := by
      have hA0_pow : A0 ^ (p - 1) = 𝓁               fun i => zeta p ^ (p - i.val % p) := by
        have hpow : ∀ m : ℕ, A0 ^ m = 𝓁               fun i => zeta p ^ (i.val * m) := by
          intro m
          induction m with
          | zero => ext i j; simp [A0, 𝒱               , 𝓃                    ]
          | succ m ih =>
            rw [pow_succ, ih, 𝓅                           ]
            ext i j; simp only [𝓃                    , ← pow_add, mul_add, mul_one]
        rw [hpow (p - 1)]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [𝓃                    , ↓reduceIte]
          rw [hzeta_mod (i.val * (p - 1)), hzeta_mod (p - i.val % p)]
          congr 1
          have hEq : ((i.val * (p - 1) : ℕ) : ZMod p) = ((p - i.val % p : ℕ) : ZMod p) := by
            have hlt : i.val % p ≤ p := le_of_lt (𝓯          _ hp.pos)
            rw [𝔈            hlt, 𝓮                , zero_sub, 𝓣               ]
            have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
              have : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
                have : p - 1 + 1 = p := by omega
                exact_mod_cast (by rw [this]; exact 𝓮                 p)
              linear_combination this
            rw [𝓱           , hp1]; ring
          have hL := 𝓏                (n := p) (i.val * (p - 1))
          have hR := 𝓏                (n := p) (p - i.val % p)
          exact hL.symm.trans ((congrArg 𝕄        hEq).trans hR)
        · simp [𝔅                        _ hij]
      rw [hA0_pow]
      ext i j
      change (∑ l : Fin p, (F0 * B0) i l * star (F0 j l)) = if i = j then zeta p ^ (p - i.val % p) else 0
      have hFB_entry : ∀ l : Fin p,
          (∑ k : Fin p, ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * k.val % p) *
            if k = σB l then 1 else 0) =
          ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * (σB l).val % p) := by
        intro l
        rw [𝒿                    (σB l)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (𝒢               _) h
      have hterm : ∀ l : Fin p,
          ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * (σB l).val % p) *
            (((zeta p)⁻¹) ^ (p - j.val * l.val % p) * ((𝒹         (p : ℝ)) : ℂ)⁻¹) =
          (p : ℂ)⁻¹ * zeta p ^ (p - i.val % p) * zeta p ^ ((eFin l * (eFin j - eFin i)).val) := by
        intro l
        have hr : ((𝒹         (p : ℝ)) : ℂ)⁻¹ * ((𝒹         (p : ℝ)) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
          rw [← mul_inv, ← 𝓨                 , 𝓬                  (by positivity), 𝓴                     ]
        have hzp : ∀ m : ℕ, ((zeta p)⁻¹) ^ (p - m % p) = zeta p ^ (m % p) := by
          intro m
          have hlt : m % p < p := 𝓯          m hp.pos
          have h1 : zeta p ^ (p - m % p) * zeta p ^ (m % p) = 1 := by
            rw [← pow_add, 𝔄                  (le_of_lt hlt), zeta_pow_p hp.ne_zero]
          rw [inv_pow]; exact inv_eq_of_mul_eq_one_right h1
        rw [hzp (j.val * l.val)]
        have hmul : zeta p ^ (p - i.val * (σB l).val % p) * zeta p ^ (j.val * l.val % p) =
            zeta p ^ (p - i.val % p) * zeta p ^ (eFin l * (eFin j - eFin i)).val := by
          rw [← pow_add, ← pow_add, hzeta_mod (p - i.val * (σB l).val % p + j.val * l.val % p),
            hzeta_mod (p - i.val % p + (eFin l * (eFin j - eFin i)).val)]
          congr 1
          have hEq : (((p - i.val * (σB l).val % p + j.val * l.val % p) : ℕ) : ZMod p) =
              (((p - i.val % p + (eFin l * (eFin j - eFin i)).val) : ℕ) : ZMod p) := by
            have hlt1 : i.val * (σB l).val % p ≤ p := le_of_lt (𝓯          _ hp.pos)
            have hlt2 : i.val % p ≤ p := le_of_lt (𝓯          _ hp.pos)
            rw [𝓒           , 𝓒           , 𝔈            hlt1, 𝔈            hlt2,
              𝓮                , zero_sub, zero_sub, 𝓓                    ]
            simp only [eFin, σB, Equiv.coe_fn_mk, 𝓣               ,
              𝓱           , 𝓒           , 𝓷           ]
            ring
          have hL := 𝓏                (n := p) (p - i.val * (σB l).val % p + j.val * l.val % p)
          have hR := 𝓏                (n := p) (p - i.val % p + (eFin l * (eFin j - eFin i)).val)
          exact hL.symm.trans ((congrArg 𝕄        hEq).trans hR)
        calc ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * (σB l).val % p) *
              (zeta p ^ (j.val * l.val % p) * ((𝒹         (p : ℝ)) : ℂ)⁻¹)
            = (((𝒹         (p : ℝ)) : ℂ)⁻¹ * ((𝒹         (p : ℝ)) : ℂ)⁻¹) *
                (zeta p ^ (p - i.val * (σB l).val % p) * zeta p ^ (j.val * l.val % p)) := by ring
          _ = (p : ℂ)⁻¹ * zeta p ^ (p - i.val % p) * zeta p ^ (eFin l * (eFin j - eFin i)).val := by
                rw [hr, hmul]; ring
      have hsum_eq : (∑ l : Fin p, (F0 * B0) i l * star (F0 j l)) =
          (p : ℂ)⁻¹ * zeta p ^ (p - i.val % p) *
            ∑ l : Fin p, zeta p ^ (eFin l * (eFin j - eFin i)).val := by
        rw [𝓇             ]
        apply 𝒬                rfl; intro l _
        have hFB : (F0 * B0) i l = ((𝒹         (p : ℝ)) : ℂ)⁻¹ * zeta p ^ (p - i.val * (σB l).val % p) :=
          hFB_entry l
        rw [hFB]
        simp only [F0, star_mul', star_inv₀, star_pow, zeta_star, 𝓆               ,
          𝓚                  ]
        rw [← hterm l]; ring
      rw [hsum_eq]
      have hsum : (∑ l : Fin p, zeta p ^ (eFin l * (eFin j - eFin i)).val) =
          if eFin j - eFin i = 0 then (p : ℂ) else 0 := by
        rw [← sum_zeta_zmod hp.pos (eFin j - eFin i)]
        exact 𝓘                 eFin _ _ (fun _ => rfl)
      rw [hsum]
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, ↓reduceIte]
        rw [mul_comm ((p : ℂ)⁻¹) (zeta p ^ (p - i.val % p)), mul_assoc,
          inv_mul_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero), mul_one]
      · have hne : eFin j - eFin i ≠ 0 := fun h => hij (eFin.injective (sub_eq_zero.mp h).symm)
        simp [hij, hne]
    -- Now verify all 8 center conditions for A, B, S, F
    have hscalar_center : ∀ U : 𝒜                          (Fin p) ℂ,
        (∃ c : ℂ, U.1 = c • (1 : Matrix (Fin p) (Fin p) ℂ)) →
        U ∈ Subgroup.center (𝒜                          (Fin p) ℂ) :=
      fun U h => (mem_center_su_iff_scalar p hp2 U).mpr h
    refine ⟨A, B, S, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_center_su_iff_scalar p hp2]
      rintro ⟨c, hc⟩
      have h0 := congrFun (congrFun hc ⟨0, hp.pos⟩) ⟨0, hp.pos⟩
      have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
      simp only [hA_eq, A0, 𝓐                , 𝔟                       , 𝔮                  ,
        smul_eq_mul, pow_zero, pow_one, mul_one] at h0 h1
      have hαne : αA ≠ 0 := fun h => by simp [h] at hαA
      have hz1 : zeta p = 1 := mul_left_cancel₀ hαne (by rw [h1, ← h0, mul_one])
      have hdvd := (zeta_pow_eq_one_iff hp.pos 1).mp (by simpa using hz1)
      have := 𝔑             one_pos hdvd
      omega
    · apply hscalar_center
      refine ⟨zeta p, ?_⟩
      change A.1 * B.1 * A.1ᴴ * B.1ᴴ = zeta p • 1
      have hA_inv : A0 * A0ᴴ = 1 := 𝒥.mp                           hA0_u
      have hB_inv : B0 * B0ᴴ = 1 := 𝒥.mp                           hB0_u
      rw [hA_eq, hB_eq, 𝒸                        , 𝒸                        ]
      simp only [𝒵              , 𝓂              , smul_smul]
      have hscal : star αB * (star αA * (αB * αA)) = 1 := by
        calc star αB * (star αA * (αB * αA)) = (αA * star αA) * (αB * star αB) := by ring
          _ = 1 * 1 := by rw [hαA, hαB]
          _ = 1 := one_mul 1
      rw [hscal, one_smul, hAB_rel, 𝒵              , 𝒵              ,
        𝒲                B0 A0 A0ᴴ, hA_inv, 𝓢             , hB_inv]
    · apply hscalar_center
      refine ⟨αA ^ p, ?_⟩
      have hpow : (A ^ p).1 = A.1 ^ p := SubmonoidClass.coe_pow A p
      rw [hpow, hA_eq, smul_pow, hA0_p]
    · apply hscalar_center
      refine ⟨αB ^ p, ?_⟩
      have hpow : (B ^ p).1 = B.1 ^ p := SubmonoidClass.coe_pow B p
      rw [hpow, hB_eq, smul_pow, hB0_p]
    · apply hscalar_center
      refine ⟨1, ?_⟩
      change (S.1 * A.1 * S.1ᴴ) * A.1ᴴ = 1 • 1
      have hA_inv : A0 * A0ᴴ = 1 := 𝒥.mp                           hA0_u
      rw [hconj_lift S S0 αS hαS hS_eq, hA_eq, 𝒸                        ]
      simp only [𝓂              , 𝒵              , smul_smul, hS0A0, hA_inv]
      rw [mul_comm (star αA) αA, hαA]
    · apply hscalar_center
      refine ⟨star αA, ?_⟩
      change (S.1 * B.1 * S.1ᴴ) * (A.1 * B.1)ᴴ = star αA • 1
      rw [hconj_lift S S0 αS hαS hS_eq, hA_eq, hB_eq]
      simp only [𝓂              , 𝒵              , 𝒸                        , smul_smul, hS0B0]
      have hAB_u : (A0 * B0) * (A0 * B0)ᴴ = 1 :=
        𝒥.mp                           (Submonoid.mul_mem _ hA0_u hB0_u)
      rw [hAB_u]
      congr 1
      rw [star_mul]; linear_combination star αA * hαB
    · apply hscalar_center
      refine ⟨αA * star αB, ?_⟩
      change (F.1 * A.1 * F.1ᴴ) * B.1ᴴ = (αA * star αB) • 1
      have hB_inv : B0 * B0ᴴ = 1 := 𝒥.mp                           hB0_u
      rw [hconj_lift F F0 αF hαF hF_eq, hA_eq, hB_eq, 𝒸                        ]
      simp only [𝓂              , 𝒵              , smul_smul, hF0A0, hB_inv]
      rw [mul_comm (star αB) αA]
    · apply hscalar_center
      refine ⟨αB * star (αA ^ (p - 1)), ?_⟩
      change (F.1 * B.1 * F.1ᴴ) * ((A ^ (p - 1)).1)ᴴ = (αB * star (αA ^ (p - 1))) • 1
      have hAp1 : (A ^ (p - 1)).1 = (αA ^ (p - 1)) • (A0 ^ (p - 1)) := by
        rw [SubmonoidClass.coe_pow, hA_eq, smul_pow]
      rw [hconj_lift F F0 αF hαF hF_eq, hB_eq, hAp1, 𝒸                        ]
      simp only [𝓂              , 𝒵              , smul_smul, hF0B0]
      have hA0p1_u : (A0 ^ (p - 1)) * (A0 ^ (p - 1))ᴴ = 1 :=
        𝒥.mp                           (Submonoid.pow_mem _ hA0_u (p - 1))
      rw [hA0p1_u, mul_comm (star (αA ^ (p - 1))) αB]

end Part3

end OMA.P_mo_419491

theorem OMA.solution : type_of% @OMA.S_mo_419491.main := by
  intro n hn
  refine ⟨OMA.P_mo_419491.part1_adjoint_embedding n hn, ?_, ?_⟩
  · intro k _ _ hroot hnt
    exact OMA.P_mo_419491.part2_root_lattice_lower_bound n hn k hroot hnt
  · intro hp k φ hinj
    exact OMA.P_mo_419491.part3_prime_abstract_lower_bound n hp k φ hinj
