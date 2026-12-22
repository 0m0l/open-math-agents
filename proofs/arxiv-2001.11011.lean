import OMAStatements.S_arxiv_2001_11011
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open Filter renaming inter_mem → 𝓧,Tendsto → 𝓪,atTop → 𝓬,mem_of_superset → 𝔯,eventually_gt_atTop → 𝔰
open Finset renaming univ → 𝒥,mem_univ → 𝒯,sum_sub_distrib → 𝒱,sum_add_distrib → 𝒸,sum_congr → 𝒾,mul_sum → 𝒿,sum_ite_eq' → 𝓃,card_erase_of_mem → 𝓊,prod_mul_distrib → 𝓖,card_fin → 𝓗,mul_prod_erase → 𝓘,sum_const → 𝓦,ne_of_mem_erase → 𝓰,sum_eq_single → 𝓷,prod_eq_one → 𝓺,prod_const → 𝓽,prod_congr → 𝓾,mem_filter → 𝓿,mem_erase → 𝔁,univ_unique → 𝔛,sum_singleton → 𝔜,sum_neg_distrib → 𝔞,sum_mul → 𝔟,sum_insert → 𝔡,sum_eq_zero → 𝔢,sum_empty → 𝔣,sum_comm → 𝔤,sum_bij → 𝔥,sum_apply → 𝔦,prod_insert → 𝔧,prod_apply → 𝔨,mem_insert_self → 𝔩,mem_insert_of_mem → 𝔪,mem_insert → 𝔫,induction → 𝔬,card_univ → 𝔭,add_sum_erase → 𝔮
open Fintype renaming card → 𝓆,card_pos → 𝓼
open Function renaming update → 𝒳,update_of_ne → 𝓈,update_eq_self → 𝓫,update_self → 𝓯,Injective → 𝓶,Surjective → 𝔅
open Matrix renaming adjugate → 𝒢,mulVecLin → 𝒦,mulVec_mulVec → 𝒩,mulVec_smul → 𝒪,mulVec → 𝒰,of_apply → 𝒵,mul_assoc → 𝒶,transpose_apply → 𝒷,diagonal → 𝒹,mul_apply → 𝒽,mulVecLin_apply → 𝓂,mulVec_zero → 𝓇,mulVec_add → 𝓉,det → 𝓋,one_mulVec → 𝓌,diagonal_mul → 𝓎,of → 𝓏,det_mul → 𝓑,smul_apply → 𝓒,mulVec_sub → 𝓓,adjugate_fin_two → 𝓔,transpose_mul → 𝓚,det_transpose → 𝓛,mul_adjugate → 𝓜,adjugate_mul → 𝓠,zero_mulVec → 𝓢,det_fin_two → 𝓣,add_apply → 𝓥,smul_mul → 𝓨,adjugate_mul_distrib → 𝓩,submatrix_apply → 𝓭,mulVec_diagonal → 𝓮,updateRow_self → 𝓱,adjugate_apply → 𝓲,det_fin_three → 𝓵,smul_mulVec → 𝓹,det_apply → 𝔀,updateRow_ne → 𝔇,transpose_transpose → 𝔈,one_apply_eq → 𝔉,one_apply → 𝔊,nonsing_inv_mul → 𝔍,mul_smul → 𝔎,mul_one → 𝔏,mul_diagonal → 𝔐,mulVec_transpose → 𝔑,dotProduct_mulVec → 𝔒,diagonal_apply_ne → 𝔓,diagonal_apply_eq → 𝔔,det_smul → 𝔖,det_one_add_mul_comm → 𝔗,det_fin_one → 𝔘,det_diagonal → 𝔙,adjugate_fin_succ_eq_det_submatrix → 𝔚
open Nat renaming mod_eq_of_lt → 𝓅,mod_self → 𝓸,add_mod_right → 𝔃,cast_ne_zero → 𝔄
open Real renaming cos → 𝒜,sin → 𝒞,cos_add_int_mul_two_pi → 𝒬,sin_add_int_mul_two_pi → 𝒲,cos_pos_of_mem_Ioo → 𝒴,sin_pos_of_pos_of_lt_pi → 𝒻,cos_nonneg_of_mem_Icc → 𝓀,pi_pos → 𝓁,cos_neg → 𝓍,sin_neg → 𝓐,cos_sub_pi → 𝓙,sin_add → 𝓳,cos_add → 𝓴,hasDerivAt_sin → 𝓻,contDiff_sin → 𝔂,sin_sub_pi → 𝔱,sin_sub → 𝔲,sin_pi → 𝔳,dist_eq → 𝔴,cos_add_pi → 𝔵,contDiff_cos → 𝔶


/-!
# Proof of the three open conjectures of Ferguson (arXiv:2001.11011)

Proves all three parts of `OMA.S_arxiv_2001_11011.main`:
1. Unconditional local subcritical saddle-node bifurcation and isolatedness of `V` modulo `ℝ • 1`
   at every point of `BifLocus n P` (via the `C¹` Inverse Function Theorem on the hyperplane slice).
2. Non-vanishing of `ℓ_I(θ) = lim_{τ → ∞} (1/τ) det(R_τ(θ)_I)` for every `n ≥ 3` and every nonempty
   `I ⊆ Fin n`, witnessed uniformly by `θ*(j) = j * π / n`.
3. Sharpness of Ferguson's Theorem 5 for `n ∈ {3, 4}`: whenever `γ > 0`, `det_Red(J(θ, γ)) = 0`,
   and `J(θ, γ) ⪰ 0`, we have `0 ≤ δ(θ, γ)`.
-/

namespace OMAProof_arxiv_2001_11011

open OMA.S_arxiv_2001_11011

-- ============================================================================
-- Part 1: Local subcritical saddle-node bifurcation and isolatedness of V
-- ============================================================================

-- === 1. Index helpers & Linear Algebra ===

lemma prevIdx_nextIdx {n : ℕ} (i : Fin n) : prevIdx (nextIdx i) = i := by
  ext; simp only [prevIdx, nextIdx]
  by_cases h : i.val + 1 < n
  · rw [𝓅                h]
    have : i.val + 1 + n - 1 = i.val + n := by omega
    rw [this, 𝔃                , 𝓅                i.isLt]
  · have heq : i.val + 1 = n := by omega
    rw [heq, 𝓸           , zero_add, 𝓅                (by omega : n - 1 < n)]; omega

lemma nextIdx_prevIdx {n : ℕ} (i : Fin n) : nextIdx (prevIdx i) = i := by
  ext; simp only [prevIdx, nextIdx]
  by_cases h : i.val = 0
  · rw [h, zero_add, 𝓅                (by omega : n - 1 < n)]
    have : n - 1 + 1 = n := by omega
    rw [this, 𝓸           ]
  · have : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [this, 𝔃                , 𝓅                (by omega : i.val - 1 < n)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, 𝓅                i.isLt]

lemma sum_prevIdx {n : ℕ} (f : Fin n → ℝ) : ∑ i : Fin n, f (prevIdx i) = ∑ i : Fin n, f i := by
  refine 𝔥              (fun i _ => prevIdx i) (fun _ _ => 𝒯               _) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    have := congrArg nextIdx h
    rwa [nextIdx_prevIdx, nextIdx_prevIdx] at this
  · intro b _
    exact ⟨nextIdx b, 𝒯               _, prevIdx_nextIdx b⟩

lemma sum_gVec_eq_zero {n : ℕ} (θ γ : Fin n → ℝ) : ∑ i : Fin n, gVec θ γ i = 0 := by
  unfold gVec
  rw [𝒸                     , 𝔞                     ,
      sum_prevIdx (fun x => γ x * 𝒞        (eta θ x))]
  ring

lemma sum_P_transpose_mulVec {n : ℕ} {P : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hP : IsOrthoProj n P) (y : Fin (n - 1) → ℝ) :
    ∑ i : Fin n, P.transpose.mulVec y i = 0 := by
  simp only [𝒰            , dotProduct, 𝒷                     ]
  rw [𝔤              ]
  apply 𝔢                 
  intro j _
  have hj := congrFun hP.2 j
  simp only [𝒰            , dotProduct, mul_one, Pi.zero_apply] at hj
  rw [← 𝔟             , hj, zero_mul]

lemma P_transpose_mul_P_of_sum_zero {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin (n - 1)) (Fin n) ℝ} (hP : IsOrthoProj n P)
    {w : Fin n → ℝ} (hw : ∑ i, w i = 0) :
    P.transpose.mulVec (P.mulVec w) = w := by
  let sumLin : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ i, v i
      map_add' := fun u v => by simp [𝒸                     ]
      map_smul' := fun c v => by simp [← 𝒿             ] }
  let W : Submodule ℝ (Fin n → ℝ) := LinearMap.ker sumLin
  have hsurj : 𝔅                   sumLin := by
    intro r
    refine ⟨Pi.single ⟨0, by omega⟩ r, ?_⟩
    simp [sumLin]
  have hfinW : Module.finrank ℝ W = n - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker sumLin
    have hrange : LinearMap.range sumLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hfin1 : Module.finrank ℝ (LinearMap.range sumLin) = 1 := by
      rw [hrange, finrank_top, Module.finrank_self]
    rw [hfin1, Module.finrank_fin_fun] at h1
    change Module.finrank ℝ (LinearMap.ker sumLin) = n - 1
    omega
  have hinj : 𝓶                  (𝒦                P.transpose) := by
    intro y₁ y₂ h
    have h' := congrArg P.mulVec h
    simp only [𝓂                     , 𝒩                   , hP.1, 𝓌                ] at h'
    exact h'
  have hle : LinearMap.range (𝒦                P.transpose) ≤ W := by
    rintro v ⟨y, rfl⟩
    exact sum_P_transpose_mulVec hP y
  have hfinR : Module.finrank ℝ (LinearMap.range (𝒦                P.transpose)) = n - 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have heq : LinearMap.range (𝒦                P.transpose) = W :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hw_mem : w ∈ LinearMap.range (𝒦                P.transpose) := by
    rw [heq]; exact hw
  rcases hw_mem with ⟨y, hy⟩
  simp only [𝓂                     ] at hy
  rw [← hy]
  have h1 : P.mulVec (P.transpose.mulVec y) = y := by
    rw [𝒩                   , hP.1, 𝓌                ]
  rw [h1]

lemma ker_eq_span_of_det_zero_adj_ne_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hdet : M.det = 0) {y x : Fin m → ℝ}
    (hw : (𝒢               M).mulVec y ≠ 0) (hx : M.mulVec x = 0) :
    ∃ c : ℝ, x = c • (𝒢               M).mulVec y := by
  let w := (𝒢               M).mulVec y
  have hadj_ne : 𝒢               M ≠ 0 := by
    intro h; apply hw; simp [h]
  have hex : ∃ i j : Fin m, 𝒢               M i j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hadj_ne; ext i j; exact hall i j
  rcases hex with ⟨i, j, hij⟩
  let M' : Matrix (Fin m) (Fin m) ℝ := M.updateRow j (Pi.single i 1)
  have hdetM' : M'.det ≠ 0 := by
    rwa [← 𝓲                    ]
  have hM'_inj : ∀ v : Fin m → ℝ, M.mulVec v = 0 → v i = 0 → v = 0 := by
    intro v hv hvi
    have hM'v : M'.mulVec v = 0 := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        simp only [M', 𝒰            , dotProduct, 𝓱                    , Pi.zero_apply]
        rw [𝓷                    i]
        · simp [hvi]
        · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
        · intro hi; exact absurd (𝒯               i) hi
      · have hvk := congrFun hv k
        simpa [M', 𝒰            , dotProduct, 𝔇                   hkj] using hvk
    have hunit : IsUnit M'.det := isUnit_iff_ne_zero.mpr hdetM'
    have hinv := congrArg (M'⁻¹.mulVec) hM'v
    rw [𝒩                   , 𝔍                      _ hunit, 𝓌                ,
        𝓇                 ] at hinv
    exact hinv
  have hMw : M.mulVec w = 0 := by
    simp only [w, 𝒩                   , 𝓜                  , hdet, zero_smul, 𝓢                 ]
  have hwi : w i ≠ 0 := fun h => hw (hM'_inj w hMw h)
  refine ⟨x i / w i, ?_⟩
  have hdiff_ker : M.mulVec (x - (x i / w i) • w) = 0 := by
    rw [𝓓                , 𝒪                 , hx, hMw, smul_zero, sub_zero]
  have hdiff_i : (x - (x i / w i) • w) i = 0 := by
    simp [div_mul_cancel₀ _ hwi]
  exact sub_eq_zero.mp (hM'_inj _ hdiff_ker hdiff_i)

-- === 2. Smoothness & Fréchet derivatives of gVec and detRed ===

lemma jacMat_mulVec_apply {n : ℕ} (θ γ h : Fin n → ℝ) (i : Fin n) :
    (jacMat θ γ).mulVec h i =
      -(γ i * 𝒜        (eta θ i) * (h (nextIdx i) - h i)) +
      γ (prevIdx i) * 𝒜        (eta θ (prevIdx i)) * (h i - h (prevIdx i)) := by
  have hBT : (incidenceB n).transpose.mulVec h = fun k => h (nextIdx k) - h k := by
    ext k
    simp only [𝒰            , dotProduct, 𝒷                     , incidenceB, 𝒵              ]
    have h1 : ∀ x : Fin n,
        ((if x = nextIdx k then (1 : ℝ) else 0) - (if x = k then (1 : ℝ) else 0)) * h x =
        (if x = nextIdx k then h x else 0) - (if x = k then h x else 0) := by
      intro x; split_ifs <;> ring
    simp only [h1, 𝒱                     , 𝓃                 , 𝒯              , ↓reduceIte]
  have hstep : (jacMat θ γ).mulVec h =
      (incidenceB n).mulVec (fun k => γ k * 𝒜        (eta θ k) * (h (nextIdx k) - h k)) := by
    unfold jacMat
    rw [𝒶               , ← 𝒩                   , ← 𝒩                   , hBT]
    congr 1; ext k; exact 𝓮                      _ _ k
  rw [hstep]
  simp only [𝒰            , dotProduct, incidenceB, 𝒵              ]
  have h2 : ∀ x : Fin n,
      ((if i = nextIdx x then (1 : ℝ) else 0) - (if i = x then (1 : ℝ) else 0)) *
        (γ x * 𝒜        (eta θ x) * (h (nextIdx x) - h x)) =
      (if x = prevIdx i then γ x * 𝒜        (eta θ x) * (h (nextIdx x) - h x) else 0) -
      (if x = i then γ x * 𝒜        (eta θ x) * (h (nextIdx x) - h x) else 0) := by
    intro x
    have hiff : (i = nextIdx x) ↔ (x = prevIdx i) := by
      constructor
      · intro h; rw [h, prevIdx_nextIdx]
      · intro h; rw [h, nextIdx_prevIdx]
    have hiff2 : (i = x) ↔ (x = i) := eq_comm
    simp only [hiff, hiff2]
    split_ifs <;> ring
  simp only [h2, 𝒱                     , 𝓃                 , 𝒯              , ↓reduceIte,
             nextIdx_prevIdx]
  ring

lemma contDiff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] {s : Finset ι} {f : ι → E → ℝ} {k : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiff ℝ k (f i)) :
    ContDiff ℝ k (fun x => ∏ i ∈ s, f i x) := by
  induction s using 𝔬                with
  | empty => simpa using contDiff_const
  | insert a t hat ih =>
    have hfun : (fun x => ∏ i ∈ insert a t, f i x) =
        fun x => f a x * ∏ i ∈ t, f i x := by
      ext x; exact 𝔧                  hat
    rw [hfun]
    exact (hf a (𝔩                      a t)).mul
      (ih fun i hi => hf i (𝔪                        hi))

lemma contDiff_eta {n : ℕ} (k : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : Fin n → ℝ => eta θ k) := by
  unfold eta
  exact (contDiff_apply ℝ ℝ (nextIdx k)).sub (contDiff_apply ℝ ℝ k)

lemma contDiff_gVec {n : ℕ} (γ : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : Fin n → ℝ => gVec θ γ) := by
  rw [contDiff_pi]
  intro i
  unfold gVec
  exact ((contDiff_const.mul (𝔂.comp                 (contDiff_eta i))).neg).add
    (contDiff_const.mul (𝔂.comp                 (contDiff_eta (prevIdx i))))

lemma hasFDerivAt_gVec {n : ℕ} (θ γ : Fin n → ℝ) :
    HasFDerivAt (fun θ' : Fin n → ℝ => gVec θ' γ)
      (𝒦                (jacMat θ γ)).toContinuousLinearMap θ := by
  have hpi : (𝒦                (jacMat θ γ)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin n =>
        (ContinuousLinearMap.proj (R := ℝ) i).comp
          (𝒦                (jacMat θ γ)).toContinuousLinearMap := by
    ext h i; simp
  rw [hpi, hasFDerivAt_pi]
  intro i
  have h1 : HasFDerivAt (fun θ' : Fin n → ℝ => eta θ' i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (nextIdx i) -
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) θ := by
    unfold eta
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (nextIdx i)).hasFDerivAt.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  have h2 : HasFDerivAt (fun θ' : Fin n → ℝ => eta θ' (prevIdx i))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (prevIdx i)) θ := by
    have hfn : (fun θ' : Fin n → ℝ => eta θ' (prevIdx i)) =
        fun θ' => θ' i - θ' (prevIdx i) := by
      ext θ'; unfold eta; rw [nextIdx_prevIdx]
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (prevIdx i)).hasFDerivAt
  have hs1 := (𝓻                   (eta θ i)).comp_hasFDerivAt θ h1
  have hs2 := (𝓻                   (eta θ (prevIdx i))).comp_hasFDerivAt θ h2
  have hg := ((hs1.const_mul (γ i)).neg).add (hs2.const_mul (γ (prevIdx i)))
  have hlin :
      ((-(γ i • (𝒜        (eta θ i) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (nextIdx i) -
           ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)))) +
       γ (prevIdx i) • (𝒜        (eta θ (prevIdx i)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
           ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (prevIdx i)))) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (𝒦                (jacMat θ γ)).toContinuousLinearMap := by
    ext h
    simp only [add_apply, neg_apply, smul_apply, sub_apply,
               ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
               LinearMap.coe_toContinuousLinearMap', 𝓂                     ,
               smul_eq_mul, jacMat_mulVec_apply]
    ring
  rw [hlin] at hg
  exact hg

lemma contDiff_Jr_entry {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ) (γ : Fin n → ℝ)
    (r c : Fin (n - 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : Fin n → ℝ => (P * jacMat θ γ * P.transpose) r c) := by
  have hfn : (fun θ : Fin n → ℝ => (P * jacMat θ γ * P.transpose) r c) =
      fun θ => ∑ x : Fin n, (∑ y : Fin n, P r y *
        (∑ z : Fin n, (∑ w : Fin n, incidenceB n y w *
          𝒹               (fun k => γ k * 𝒜        (eta θ k)) w z) *
            (incidenceB n).transpose z x)) * P.transpose x c := by
    ext θ; simp [jacMat, 𝒽               ]
  rw [hfn]
  refine ContDiff.sum fun x _ => (ContDiff.sum fun y _ => contDiff_const.mul ?_).mul contDiff_const
  refine ContDiff.sum fun z _ => (ContDiff.sum fun w _ => contDiff_const.mul ?_).mul contDiff_const
  by_cases hwz : w = z
  · subst hwz
    simp only [𝔔                       ]
    exact contDiff_const.mul (𝔶.comp                 (contDiff_eta w))
  · simp only [𝔓                        _ hwz]
    exact contDiff_const

lemma contDiff_detRed {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ) (γ : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : Fin n → ℝ => detRed P θ γ) := by
  unfold detRed
  have hdet_fn : (fun θ : Fin n → ℝ => 𝓋          (P * jacMat θ γ * P.transpose)) =
      fun θ => ∑ σ : Equiv.Perm (Fin (n - 1)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (n - 1), (P * jacMat θ γ * P.transpose) (σ i) i := by
    ext θ; simp [𝔀               , Units.smul_def, zsmul_eq_mul]
  rw [hdet_fn]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_finset_prod fun i _ => ?_)
  exact contDiff_Jr_entry P γ (σ i) i

lemma hasFDerivAt_detRed_apply {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (θ γ : Fin n → ℝ) :
    HasFDerivAt (fun θ' : Fin n → ℝ => detRed P θ' γ)
      ({ toFun := fun h => ∑ j, nVec P θ γ j * h j
         map_add' := fun u v => by simp [mul_add, 𝒸                     ]
         map_smul' := fun c u => by simp [𝒿             ]; congr; ext j; ring } :
        (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap θ := by
  have hdiff : DifferentiableAt ℝ (fun θ' : Fin n → ℝ => detRed P θ' γ) θ :=
    (contDiff_detRed P γ).differentiable (by simp) θ
  have hf := hdiff.hasFDerivAt
  have hlin : fderiv ℝ (fun θ' : Fin n → ℝ => detRed P θ' γ) θ =
      ({ toFun := fun h => ∑ j, nVec P θ γ j * h j
         map_add' := fun u v => by simp [mul_add, 𝒸                     ]
         map_smul' := fun c u => by simp [𝒿             ]; congr; ext j; ring } :
        (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap := by
    ext h
    have hbasis : h = ∑ j : Fin n, h j • Pi.single j (1 : ℝ) := by
      ext k; simp [𝔦               , Pi.single_apply]
    conv_lhs => rw [hbasis]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
               AddHom.coe_mk]
    apply 𝒾                rfl
    intro j _
    rw [mul_comm]
    congr 1
    have hupd_eq : (fun t : ℝ => 𝒳               θ j t) =
        fun t => θ + (t - θ j) • Pi.single j (1 : ℝ) := by
      ext t k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [𝓈                     hkj, Pi.single_eq_of_ne hkj]
    have hline : HasDerivAt (fun t : ℝ => 𝒳               θ j t) (Pi.single j (1 : ℝ)) (θ j) := by
      rw [hupd_eq]
      have h1 : HasDerivAt (fun t : ℝ => t - θ j) 1 (θ j) := (hasDerivAt_id (θ j)).sub_const (θ j)
      have h2 := (h1.smul_const (Pi.single j (1 : ℝ))).const_add θ
      simpa using h2
    have hf' : HasFDerivAt (fun θ' : Fin n → ℝ => detRed P θ' γ)
        (fderiv ℝ (fun θ' : Fin n → ℝ => detRed P θ' γ) θ) (𝒳               θ j (θ j)) := by
      simpa [𝓫                      ] using hf
    have hcomp := hf'.comp_hasDerivAt (θ j) hline
    exact hcomp.deriv.symm
  rw [← hlin]
  exact hf

lemma continuous_nVec {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ) (γ : Fin n → ℝ) (j : Fin n) :
    Continuous (fun θ : Fin n → ℝ => nVec P θ γ j) := by
  have hcont : Continuous (fun θ : Fin n → ℝ =>
      fderiv ℝ (fun θ' : Fin n → ℝ => detRed P θ' γ) θ (Pi.single j (1 : ℝ))) :=
    ((contDiff_detRed P γ).continuous_fderiv (by simp)).clm_apply continuous_const
  have heq : (fun θ : Fin n → ℝ => nVec P θ γ j) =
      fun θ => fderiv ℝ (fun θ' : Fin n → ℝ => detRed P θ' γ) θ (Pi.single j (1 : ℝ)) := by
    ext θ
    rw [(hasFDerivAt_detRed_apply P θ γ).fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [𝓷                    j]
    · simp
    · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
    · intro hj; exact absurd (𝒯               j) hj
  rw [heq]
  exact hcont

lemma continuous_vVec {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ) (γ : Fin n → ℝ) (j : Fin n) :
    Continuous (fun θ : Fin n → ℝ => vVec P θ γ j) := by
  have hadj : ∀ r c : Fin (n - 1),
      Continuous (fun θ : Fin n → ℝ => 𝒢               (P * jacMat θ γ * P.transpose) r c) := by
    intro r c
    have hfn : (fun θ : Fin n → ℝ => 𝒢               (P * jacMat θ γ * P.transpose) r c) =
        fun θ => ∑ σ : Equiv.Perm (Fin (n - 1)), (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin (n - 1),
            ((P * jacMat θ γ * P.transpose).updateRow c (Pi.single r 1)) (σ k) k := by
      ext θ; simp [𝓲                    , 𝔀               , Units.smul_def, zsmul_eq_mul]
    rw [hfn]
    refine continuous_finsetSum _ fun σ _ => continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
    by_cases hkc : σ k = c
    · simp [hkc, 𝓱                    ]; exact continuous_const
    · simp [hkc]
      exact (contDiff_Jr_entry P γ (σ k) k).continuous
  have hg : ∀ k : Fin n, Continuous (fun θ : Fin n → ℝ => gVec θ γ k) :=
    fun k => (continuous_apply k).comp (contDiff_gVec γ).continuous
  unfold vVec
  simp only [Pi.neg_apply, 𝒰            , dotProduct]
  refine Continuous.neg (continuous_finsetSum _ fun r _ => continuous_const.mul ?_)
  refine continuous_finsetSum _ fun c _ => (hadj r c).mul ?_
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (hg k)

lemma continuous_delta {n : ℕ} (P : Matrix (Fin (n - 1)) (Fin n) ℝ) (γ : Fin n → ℝ) :
    Continuous (fun θ : Fin n → ℝ => delta P θ γ) :=
  continuous_finsetSum _ fun i _ => (continuous_nVec P γ i).mul (continuous_vVec P γ i)

-- === 3. Main Unconditional Local Subcritical & Isolatedness Theorem ===

theorem local_subcritical_and_isolated_of_mem_bifLocus
    {n : ℕ} (hn : 3 ≤ n) (P : Matrix (Fin (n - 1)) (Fin n) ℝ) (hP : IsOrthoProj n P)
    (θ₀ γ : Fin n → ℝ) (σ₀ : ℝ)
    (hσ₀ : 0 < σ₀) (hdet₀ : detRed P θ₀ γ = 0) (hδ₀ : delta P θ₀ γ < 0) :
    IsLocalSubcriticalAndIsolated P θ₀ γ σ₀ := by
  let ω : Fin n → ℝ := fun i => σ₀ * gVec θ₀ γ i
  let φ₀ : Fin (n - 1) → ℝ := P.mulVec θ₀
  let ι : (Fin (n - 1) → ℝ) → (Fin n → ℝ) :=
    fun φ => θ₀ + P.transpose.mulVec (φ - φ₀)
  have hι_zero : ι φ₀ = θ₀ := by simp [ι]
  have hPι : ∀ φ, P.mulVec (ι φ) = φ := by
    intro φ
    simp only [ι, 𝓉                , 𝒩                   , hP.1, 𝓌                , φ₀]
    ext i; simp
  have hsum_ι : ∀ φ, ∑ i, ι φ i = ∑ i, θ₀ i := by
    intro φ
    simp only [ι, Pi.add_apply, 𝒸                     , sum_P_transpose_mulVec hP, add_zero]
  have hι_P : ∀ θ : Fin n → ℝ, ∑ i, θ i = ∑ i, θ₀ i → ι (P.mulVec θ) = θ := by
    intro θ hsum
    have hdiff : ∑ i, (θ - θ₀) i = 0 := by
      simp [𝒱                     , hsum]
    have hrec := P_transpose_mul_P_of_sum_zero (by omega) hP hdiff
    simp only [ι, φ₀, ← 𝓓                , hrec]
    ext i; simp
  have hω_iff : ∀ (θ : Fin n → ℝ) (σ : ℝ),
      (∀ i, σ * gVec θ γ i = ω i) ↔
        σ • P.mulVec (gVec θ γ) - P.mulVec ω = 0 := by
    intro θ σ
    constructor
    · intro h
      have heq : σ • gVec θ γ = ω := funext h
      rw [← 𝒪                 , heq, sub_self]
    · intro h
      have hsum_diff : ∑ i, (σ • gVec θ γ - ω) i = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, 𝒱                     ,
                   ← 𝒿             , ω, sum_gVec_eq_zero, mul_zero, sub_self]
      have hP0 : P.mulVec (σ • gVec θ γ - ω) = 0 := by
        rwa [𝓓                , 𝒪                 ]
      have hrec := P_transpose_mul_P_of_sum_zero (by omega) hP hsum_diff
      rw [hP0, 𝓇                 ] at hrec
      intro i
      have hi := congrFun hrec.symm i
      simpa [sub_eq_zero] using hi
  let E := (Fin (n - 1) → ℝ) × ℝ
  let F : E → E := fun p => (p.2 • P.mulVec (gVec (ι p.1) γ) - P.mulVec ω, detRed P (ι p.1) γ)
  have hF0 : F (φ₀, σ₀) = (0, 0) :=
    Prod.ext (by simp only [F, hι_zero]; exact (hω_iff θ₀ σ₀).mp (fun _ => rfl))
      (by simp only [F, hι_zero, hdet₀])
  -- Smoothness of ι and F
  have hι_cd : ContDiff ℝ (⊤ : ℕ∞) ι := by
    refine contDiff_const.add ?_
    exact (𝒦                P.transpose).toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := by
    refine ContDiff.prodMk ?_ ?_
    · refine (contDiff_snd.smul ?_).sub contDiff_const
      exact (𝒦                P).toContinuousLinearMap.contDiff.comp
        ((contDiff_gVec γ).comp (hι_cd.comp contDiff_fst))
    · exact (contDiff_detRed P γ).comp (hι_cd.comp contDiff_fst)
  have hι_fd : ∀ φ : Fin (n - 1) → ℝ,
      HasFDerivAt ι (𝒦                P.transpose).toContinuousLinearMap φ := by
    intro φ
    have hι_alt : ι = fun x => (θ₀ - P.transpose.mulVec φ₀) + P.transpose.mulVec x := by
      ext x i
      simp only [ι, 𝓓                , Pi.add_apply, Pi.sub_apply]
      ring
    rw [hι_alt]
    have h := (hasFDerivAt_const (θ₀ - P.transpose.mulVec φ₀) φ).add
      ((𝒦                P.transpose).toContinuousLinearMap.hasFDerivAt (x := φ))
    rwa [zero_add] at h
  -- Fréchet derivative of F at any (φ, σ)
  let DF_lin : ((Fin (n - 1) → ℝ) × ℝ) → (((Fin (n - 1) → ℝ) × ℝ) →ₗ[ℝ] ((Fin (n - 1) → ℝ) × ℝ)) := fun p =>
    { toFun := fun dp =>
        (dp.2 • P.mulVec (gVec (ι p.1) γ) +
          p.2 • (P * jacMat (ι p.1) γ * P.transpose).mulVec dp.1,
         ∑ j, nVec P (ι p.1) γ j * (P.transpose.mulVec dp.1) j)
      map_add' := fun u v => by
        rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
        apply Prod.ext
        · ext i
          simp only [Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, 𝓉                ]
          ring
        · simp only [Prod.mk_add_mk, 𝓉                , Pi.add_apply, mul_add,
                     𝒸                     ]
      map_smul' := fun c u => by
        rcases u with ⟨u1, u2⟩
        apply Prod.ext
        · ext i
          simp only [Prod.smul_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                     𝒪                 , RingHom.id_apply]
          ring
        · simp only [Prod.smul_mk, 𝒪                 , Pi.smul_apply, smul_eq_mul,
                     RingHom.id_apply, 𝒿             ]
          apply 𝒾                rfl; intro j _; ring }
  have hDF : ∀ p : E, HasFDerivAt F (DF_lin p).toContinuousLinearMap p := by
    intro p
    have hι_fst : HasFDerivAt (fun q : E => ι q.1)
        ((𝒦                P.transpose).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _))
        p :=
      (hι_fd p.1).comp p (ContinuousLinearMap.fst ℝ (Fin (n - 1) → ℝ) ℝ).hasFDerivAt
    have hg_comp : HasFDerivAt (fun q : E => gVec (ι q.1) γ)
        ((𝒦                (jacMat (ι p.1) γ)).toContinuousLinearMap.comp
          ((𝒦                P.transpose).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ _ _))) p := by
      change HasFDerivAt ((fun θ' => gVec θ' γ) ∘ fun q : E => ι q.1) _ p
      exact (hasFDerivAt_gVec (ι p.1) γ).comp p hι_fst
    have hPg : HasFDerivAt (fun q : E => P.mulVec (gVec (ι q.1) γ))
        ((𝒦                P).toContinuousLinearMap.comp
          ((𝒦                (jacMat (ι p.1) γ)).toContinuousLinearMap.comp
            ((𝒦                P.transpose).toContinuousLinearMap.comp
              (ContinuousLinearMap.fst ℝ _ _)))) p := by
      change HasFDerivAt (P.mulVec ∘ fun q : E => gVec (ι q.1) γ) _ p
      exact (𝒦                P).toContinuousLinearMap.hasFDerivAt.comp p hg_comp
    have hF1 := (((ContinuousLinearMap.snd ℝ (Fin (n - 1) → ℝ) ℝ).hasFDerivAt (x := p)).smul hPg).sub
      (hasFDerivAt_const (P.mulVec ω) p)
    have hF2 := (hasFDerivAt_detRed_apply P (ι p.1) γ).comp p hι_fst
    have hpair := hF1.prodMk hF2
    have hlin_eq :
        ((p.2 • ((𝒦                P).toContinuousLinearMap.comp
            ((𝒦                (jacMat (ι p.1) γ)).toContinuousLinearMap.comp
              ((𝒦                P.transpose).toContinuousLinearMap.comp
                (ContinuousLinearMap.fst ℝ (Fin (n - 1) → ℝ) ℝ)))) +
          (ContinuousLinearMap.snd ℝ (Fin (n - 1) → ℝ) ℝ).smulRight (P.mulVec (gVec (ι p.1) γ)) - 0).prod
          ((({ toFun := fun h => ∑ j, nVec P (ι p.1) γ j * h j
               map_add' := fun u v => by simp [mul_add, 𝒸                     ]
               map_smul' := fun c u => by simp [𝒿             ]; congr; ext j; ring } :
             (Fin n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap).comp
            ((𝒦                P.transpose).toContinuousLinearMap.comp
              (ContinuousLinearMap.fst ℝ (Fin (n - 1) → ℝ) ℝ)))) =
        (DF_lin p).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      rintro ⟨dφ, dσ⟩
      apply Prod.ext
      · ext i
        simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.prod_apply,
                   sub_zero, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
                   ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
                   ContinuousLinearMap.coe_snd', DF_lin, LinearMap.coe_mk, AddHom.coe_mk,
                   𝓂                     , 𝒩                   , 𝒶               ,
                   Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.prod_apply,
                   ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
                   DF_lin, LinearMap.coe_mk, AddHom.coe_mk, 𝓂                     ]
    rw [← hlin_eq]
    exact hpair
  -- Invertibility of DF_lin (φ₀, σ₀)
  have hDF0_inj : 𝓶                  (DF_lin (φ₀, σ₀)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dφ, dσ⟩ hzero
    have h1 : dσ • P.mulVec (gVec θ₀ γ) +
        σ₀ • (P * jacMat θ₀ γ * P.transpose).mulVec dφ = 0 := by
      have := congrArg Prod.fst hzero
      simpa [DF_lin, hι_zero] using this
    have h2 : ∑ j, nVec P θ₀ γ j * (P.transpose.mulVec dφ) j = 0 := by
      have := congrArg Prod.snd hzero
      simpa [DF_lin, hι_zero] using this
    let Jr := P * jacMat θ₀ γ * P.transpose
    let gr := P.mulVec (gVec θ₀ γ)
    let w₀ := (𝒢               Jr).mulVec gr
    have hw₀_ne : w₀ ≠ 0 := by
      intro hw0
      have hv0 : vVec P θ₀ γ = 0 := by
        unfold vVec; change -(P.transpose.mulVec w₀) = 0; rw [hw0, 𝓇                 , neg_zero]
      have hd0 : delta P θ₀ γ = 0 := by simp [delta, hv0]
      linarith
    have hmul_adj := congrArg (𝒢               Jr).mulVec h1
    have hkill : (𝒢               Jr).mulVec (Jr.mulVec dφ) = 0 := by
      rw [𝒩                   , 𝓠                  , show Jr.det = 0 from hdet₀,
          zero_smul, 𝓢                 ]
    rw [𝓉                , 𝒪                 , 𝒪                 , hkill,
        smul_zero, add_zero, 𝓇                 ] at hmul_adj
    have hdσ : dσ = 0 := (smul_eq_zero.mp hmul_adj).resolve_right hw₀_ne
    rw [hdσ, zero_smul, zero_add] at h1
    have hJrdφ : Jr.mulVec dφ = 0 := (smul_eq_zero.mp h1).resolve_left (ne_of_gt hσ₀)
    obtain ⟨c, hc⟩ := ker_eq_span_of_det_zero_adj_ne_zero Jr hdet₀ hw₀_ne hJrdφ
    have hc_eq : -c * delta P θ₀ γ = 0 := by
      have : ∑ j, nVec P θ₀ γ j * (P.transpose.mulVec (c • w₀)) j = -c * delta P θ₀ γ := by
        simp only [delta, vVec, 𝒪                 , Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
                   𝒿             ]
        apply 𝒾                rfl
        intro j _; ring
      rw [← this, ← hc]; exact h2
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hc_eq with hneg | hd
      · linarith
      · linarith
    exact Prod.ext (by simp [hc, hc0]) hdσ
  let DF0_equiv : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (DF_lin (φ₀, σ₀)) hDF0_inj).toContinuousLinearEquiv
  have hF_cdAt : ContDiffAt ℝ (1 : ℕ∞) F (φ₀, σ₀) :=
    (hF_cd.of_le (by simp)).contDiffAt
  have hDF0_eq : HasFDerivAt F (DF0_equiv : E →L[ℝ] E) (φ₀, σ₀) := by
    have heq : (DF0_equiv : E →L[ℝ] E) = (DF_lin (φ₀, σ₀)).toContinuousLinearMap := by
      apply ContinuousLinearMap.ext; intro x; rfl
    rw [heq]; exact hDF (φ₀, σ₀)
  -- Apply the C¹ Inverse Function Theorem!
  let e : OpenPartialHomeomorph E E :=
    hF_cdAt.toOpenPartialHomeomorph F hDF0_eq (by simp)
  have hmem_src : (φ₀, σ₀) ∈ e.source :=
    hF_cdAt.mem_toOpenPartialHomeomorph_source hDF0_eq (by simp)
  have hmem_tgt : (0, 0) ∈ e.target := by
    rw [← hF0]
    exact hF_cdAt.image_mem_toOpenPartialHomeomorph_target hDF0_eq (by simp)
  have he_symm_cdAt : ContDiffAt ℝ (1 : ℕ∞) e.symm (0, 0) := by
    have h := hF_cdAt.to_localInverse hDF0_eq (by simp)
    rw [hF0] at h
    exact h
  -- PART (a): Isolatedness of (θ₀, σ₀) in V modulo ℝ • 1
  have hPartA :
      ∃ U : Set ((Fin n → ℝ) × ℝ), IsOpen U ∧ (θ₀, σ₀) ∈ U ∧
        ∀ p ∈ U, (∑ i, p.1 i = ∑ i, θ₀ i) → (∀ i, p.2 * gVec p.1 γ i = ω i) →
          detRed P p.1 γ = 0 → p = (θ₀, σ₀) := by
    let proj : ((Fin n → ℝ) × ℝ) → E := fun p => (P.mulVec p.1, p.2)
    have hproj_cont : Continuous proj :=
      ((𝒦                P).toContinuousLinearMap.continuous.comp continuous_fst).prodMk
        continuous_snd
    refine ⟨proj ⁻¹' e.source, e.open_source.preimage hproj_cont, hmem_src, ?_⟩
    rintro ⟨θ, σ⟩ hmem hsum hg hdet
    have hιθ : ι (P.mulVec θ) = θ := hι_P θ hsum
    have hFp : F (P.mulVec θ, σ) = F (φ₀, σ₀) := by
      rw [hF0]
      exact Prod.ext (by simp only [F, hιθ]; exact (hω_iff θ σ).mp hg)
        (by simp only [F, hιθ, hdet])
    have hinj : (P.mulVec θ, σ) = (φ₀, σ₀) := e.injOn hmem hmem_src hFp
    have h1 : P.mulVec θ = φ₀ := congrArg Prod.fst hinj
    have h2 : σ = σ₀ := congrArg Prod.snd hinj
    exact Prod.ext (by rw [← hιθ, h1, hι_zero]) h2
  -- PART (b): Local subcritical saddle-node curve
  have hPartB :
      ∃ (η : ℝ) (U : Set ((Fin n → ℝ) × ℝ)) (θc : ℝ → Fin n → ℝ) (σc : ℝ → ℝ)
        (v₀ : Fin n → ℝ),
      0 < η ∧ IsOpen U ∧ (θ₀, σ₀) ∈ U ∧
      θc 0 = θ₀ ∧ σc 0 = σ₀ ∧ v₀ ≠ 0 ∧
      (∀ p ∈ U, ((∑ i, p.1 i = ∑ i, θ₀ i) ∧ ∀ i, p.2 * gVec p.1 γ i = ω i) ↔
        ∃ τ ∈ Set.Ioo (-η) η, p = (θc τ, σc τ)) ∧
      (∀ τ ∈ Set.Ioo (-η) 0, detRed P (θc τ) γ < 0) ∧
      (∀ τ ∈ Set.Ioo 0 η, 0 < detRed P (θc τ) γ) ∧
      HasDerivAt σc 0 0 ∧
      HasDerivAt θc v₀ 0 ∧
      (∀ τ₁ τ₂, -η < τ₁ → τ₁ < τ₂ → τ₂ ≤ 0 → σc τ₁ < σc τ₂) ∧
      (∀ τ₁ τ₂, 0 ≤ τ₁ → τ₁ < τ₂ → τ₂ < η → σc τ₂ < σc τ₁) := by
    let ψ : ℝ → E := fun τ => e.symm (0, τ)
    let θc : ℝ → Fin n → ℝ := fun τ => ι (ψ τ).1
    let σc : ℝ → ℝ := fun τ => (ψ τ).2
    have hψ0 : ψ 0 = (φ₀, σ₀) := by
      change e.symm (0, 0) = (φ₀, σ₀)
      rw [← hF0]
      exact e.left_inv hmem_src
    have hθc0 : θc 0 = θ₀ := by simp [θc, hψ0, hι_zero]
    have hσc0 : σc 0 = σ₀ := by simp [σc, hψ0]
    obtain ⟨s₁, hs₁_nhds, hs₁_cd⟩ := he_symm_cdAt.contDiffOn (m := 1) le_rfl (by simp)
    obtain ⟨s₂, hs₂_sub, hs₂_open, hs₂_mem⟩ := mem_nhds_iff.mp hs₁_nhds
    let S_open : Set E :=
      e.target ∩ s₂ ∩ {y : E | 0 < (e.symm y).2} ∩ {y : E | delta P (ι (e.symm y).1) γ < 0}
    have hS_nhds : S_open ∈ nhds (0, 0) := by
      have h1 : e.target ∈ nhds (0, 0) := e.open_target.mem_nhds hmem_tgt
      have h2 : s₂ ∈ nhds (0, 0) := hs₂_open.mem_nhds hs₂_mem
      have hcont_at : ContinuousAt e.symm (0, 0) := e.continuousAt_symm hmem_tgt
      have hσ_at0 : 0 < (e.symm (0, 0)).2 := by
        have : e.symm (0, 0) = (φ₀, σ₀) := hψ0
        rw [this]; exact hσ₀
      have h3 : {y : E | 0 < (e.symm y).2} ∈ nhds (0, 0) :=
        (continuous_snd.continuousAt.comp hcont_at).eventually (Ioi_mem_nhds hσ_at0)
      have hδ_at0 : delta P (ι (e.symm (0, 0)).1) γ < 0 := by
        have : e.symm (0, 0) = (φ₀, σ₀) := hψ0
        rw [this, hι_zero]; exact hδ₀
      have h4 : {y : E | delta P (ι (e.symm y).1) γ < 0} ∈ nhds (0, 0) := by
        have hc4 : ContinuousAt (fun y : E => delta P (ι (e.symm y).1) γ) (0, 0) :=
          (continuous_delta P γ).continuousAt.comp
            (hι_cd.continuous.continuousAt.comp (continuous_fst.continuousAt.comp hcont_at))
        exact hc4.eventually (Iio_mem_nhds hδ_at0)
      exact 𝓧                (𝓧                (𝓧                h1 h2) h3) h4
    have hline_cont : Continuous (fun τ : ℝ => ((0 : Fin (n - 1) → ℝ), τ)) :=
      continuous_const.prodMk continuous_id
    have hpre_nhds : (fun τ : ℝ => ((0 : Fin (n - 1) → ℝ), τ)) ⁻¹' S_open ∈ nhds (0 : ℝ) :=
      hline_cont.continuousAt.preimage_mem_nhds hS_nhds
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp hpre_nhds
    have hτ_in : ∀ τ ∈ Set.Ioo (-η) η, ((0 : Fin (n - 1) → ℝ), τ) ∈ S_open := by
      intro τ hτ
      apply hη_ball
      rw [Metric.mem_ball, 𝔴           , sub_zero, abs_lt]
      exact hτ
    have hψ_diff : ∀ τ ∈ Set.Ioo (-η) η, DifferentiableAt ℝ ψ τ := by
      intro τ hτ
      have hy_s2 : ((0 : Fin (n - 1) → ℝ), τ) ∈ s₂ := (hτ_in τ hτ).1.1.2
      have hdiff_symm : DifferentiableAt ℝ e.symm ((0 : Fin (n - 1) → ℝ), τ) :=
        (hs₁_cd.differentiableOn (by simp)).differentiableAt
          (𝔯                      (hs₂_open.mem_nhds hy_s2) hs₂_sub)
      exact hdiff_symm.comp τ ((differentiableAt_const _).prodMk differentiableAt_id)
    have hσc_diff : ∀ τ ∈ Set.Ioo (-η) η, DifferentiableAt ℝ σc τ :=
      fun τ hτ => differentiableAt_snd.comp τ (hψ_diff τ hτ)
    have hφc_diff : ∀ τ ∈ Set.Ioo (-η) η, DifferentiableAt ℝ (fun t => (ψ t).1) τ :=
      fun τ hτ => differentiableAt_fst.comp τ (hψ_diff τ hτ)
    have hFψ : ∀ τ ∈ Set.Ioo (-η) η, F (ψ τ) = (0, τ) := by
      intro τ hτ
      exact e.right_inv (hτ_in τ hτ).1.1.1
    have hdet_τ : ∀ τ ∈ Set.Ioo (-η) η, detRed P (θc τ) γ = τ :=
      fun τ hτ => congrArg Prod.snd (hFψ τ hτ)
    -- Compute deriv σc τ = (τ * σc τ) / delta P (θc τ) γ for all τ ∈ Ioo (-η) η
    have hderiv_σc : ∀ τ ∈ Set.Ioo (-η) η,
        deriv σc τ = (τ * σc τ) / delta P (θc τ) γ := by
      intro τ hτ
      have hFψ_ev : (fun t => ((0 : Fin (n - 1) → ℝ), t)) =ᶠ[nhds τ] (fun t => F (ψ t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with t ht using (hFψ t ht).symm
      have hcomp_deriv : HasDerivAt (fun t => F (ψ t))
          ((DF_lin (ψ τ)) (deriv (fun t => (ψ t).1) τ, deriv σc τ)) τ := by
        have hψd : HasDerivAt ψ (deriv (fun t => (ψ t).1) τ, deriv σc τ) τ :=
          (hφc_diff τ hτ).hasDerivAt.prodMk (hσc_diff τ hτ).hasDerivAt
        exact (hDF (ψ τ)).comp_hasDerivAt τ hψd
      have hconst_deriv : HasDerivAt (fun t => ((0 : Fin (n - 1) → ℝ), t))
          ((0 : Fin (n - 1) → ℝ), (1 : ℝ)) τ :=
        (hasDerivAt_const τ (0 : Fin (n - 1) → ℝ)).prodMk (hasDerivAt_id τ)
      have heq_deriv :
          (DF_lin (ψ τ)) (deriv (fun t => (ψ t).1) τ, deriv σc τ) = (0, 1) :=
        (hcomp_deriv.congr_of_eventuallyEq hFψ_ev).unique hconst_deriv
      have heq1 : deriv σc τ • P.mulVec (gVec (θc τ) γ) +
          σc τ • (P * jacMat (θc τ) γ * P.transpose).mulVec (deriv (fun t => (ψ t).1) τ) = 0 :=
        congrArg Prod.fst heq_deriv
      have heq2 : ∑ j, nVec P (θc τ) γ j * P.transpose.mulVec (deriv (fun t => (ψ t).1) τ) j = 1 :=
        congrArg Prod.snd heq_deriv
      let Jr := P * jacMat (θc τ) γ * P.transpose
      let gr := P.mulVec (gVec (θc τ) γ)
      have hmul := congrArg (𝒢               Jr).mulVec heq1
      have hkill : (𝒢               Jr).mulVec (Jr.mulVec (deriv (fun t => (ψ t).1) τ)) =
          τ • deriv (fun t => (ψ t).1) τ := by
        rw [𝒩                   , 𝓠                  , show Jr.det = τ from hdet_τ τ hτ,
            𝓹                 , 𝓌                ]
      rw [𝓉                , 𝒪                 , 𝒪                 , hkill,
          𝓇                 ] at hmul
      have hmulP := congrArg P.transpose.mulVec hmul
      rw [𝓉                , 𝒪                 , 𝒪                 , 𝒪                 ,
          𝓇                 ] at hmulP
      have hdot : ∑ j, nVec P (θc τ) γ j *
          (deriv σc τ • P.transpose.mulVec ((𝒢               Jr).mulVec gr) +
           σc τ • (τ • P.transpose.mulVec (deriv (fun t => (ψ t).1) τ))) j = 0 := by
        rw [hmulP]; simp
      have hdot_eval :
          ∑ j, nVec P (θc τ) γ j *
            (deriv σc τ • P.transpose.mulVec ((𝒢               Jr).mulVec gr) +
             σc τ • (τ • P.transpose.mulVec (deriv (fun t => (ψ t).1) τ))) j =
          -(deriv σc τ) * delta P (θc τ) γ + (σc τ * τ) * 1 := by
        have hsplit : ∀ j,
            nVec P (θc τ) γ j *
              (deriv σc τ • P.transpose.mulVec ((𝒢               Jr).mulVec gr) +
               σc τ • (τ • P.transpose.mulVec (deriv (fun t => (ψ t).1) τ))) j =
            -(deriv σc τ) * (nVec P (θc τ) γ j * vVec P (θc τ) γ j) +
            (σc τ * τ) * (nVec P (θc τ) γ j * P.transpose.mulVec (deriv (fun t => (ψ t).1) τ) j) := by
          intro j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vVec, Pi.neg_apply, Jr, gr, θc]
          ring
        simp only [hsplit, 𝒸                     , ← 𝒿             , heq2]
        rfl
      have hδ_neg : delta P (θc τ) γ < 0 := (hτ_in τ hτ).2
      have hδ_ne : delta P (θc τ) γ ≠ 0 := ne_of_lt hδ_neg
      rw [hdot_eval] at hdot
      rw [eq_div_iff hδ_ne]
      linarith
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-η) η := ⟨by linarith, hη_pos⟩
    have hσc_deriv0 : HasDerivAt σc 0 0 := by
      have h := (hσc_diff 0 h0_in).hasDerivAt
      rw [hderiv_σc 0 h0_in] at h
      simpa using h
    let v₀ : Fin n → ℝ := (1 / delta P θ₀ γ) • vVec P θ₀ γ
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      have hv_eq : vVec P θ₀ γ = 0 := by
        rcases smul_eq_zero.mp hv0 with hc | hv
        · exact absurd hc (one_div_ne_zero (ne_of_lt hδ₀))
        · exact hv
      have : delta P θ₀ γ = 0 := by simp [delta, hv_eq]
      linarith
    have hθc_deriv0 : HasDerivAt θc v₀ 0 := by
      have hφ_d0 : HasDerivAt (fun t => (ψ t).1) (deriv (fun t => (ψ t).1) 0) 0 :=
        (hφc_diff 0 h0_in).hasDerivAt
      have hψ_d0 : HasDerivAt ψ (deriv (fun t => (ψ t).1) 0, (0 : ℝ)) 0 :=
        hφ_d0.prodMk hσc_deriv0
      have hFψ_ev : (fun t => ((0 : Fin (n - 1) → ℝ), t)) =ᶠ[nhds (0 : ℝ)] (fun t => F (ψ t)) := by
        filter_upwards [isOpen_Ioo.mem_nhds h0_in] with t ht using (hFψ t ht).symm
      have hcomp := (hDF (ψ 0)).comp_hasDerivAt 0 hψ_d0
      have hconst : HasDerivAt (fun t : ℝ => ((0 : Fin (n - 1) → ℝ), t))
          ((0 : Fin (n - 1) → ℝ), (1 : ℝ)) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (0 : Fin (n - 1) → ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
      have heq0 : (DF_lin (φ₀, σ₀)) (deriv (fun t => (ψ t).1) 0, 0) = (0, 1) := by
        have h := (hcomp.congr_of_eventuallyEq hFψ_ev).unique hconst
        rwa [hψ0] at h
      let Jr := P * jacMat θ₀ γ * P.transpose
      let gr := P.mulVec (gVec θ₀ γ)
      let dφ_cand : Fin (n - 1) → ℝ := -(1 / delta P θ₀ γ) • (𝒢               Jr).mulVec gr
      have hcand : (DF_lin (φ₀, σ₀)) (dφ_cand, 0) = (0, 1) := by
        apply Prod.ext
        · simp only [DF_lin, LinearMap.coe_mk, AddHom.coe_mk, hι_zero, zero_smul, zero_add]
          change σ₀ • Jr.mulVec dφ_cand = 0
          rw [show dφ_cand = -(1 / delta P θ₀ γ) • (𝒢               Jr).mulVec gr from rfl,
              𝒪                 , 𝒩                   , 𝓜                  ,
              show Jr.det = 0 from hdet₀, zero_smul, 𝓢                 , smul_zero, smul_zero]
        · simp only [DF_lin, LinearMap.coe_mk, AddHom.coe_mk, hι_zero]
          have : ∑ j, nVec P θ₀ γ j * (P.transpose.mulVec dφ_cand) j =
              (1 / delta P θ₀ γ) * delta P θ₀ γ := by
            simp only [dφ_cand, delta, vVec, 𝒪                 , Pi.neg_apply, Pi.smul_apply,
                       smul_eq_mul, 𝒿             ]
            apply 𝒾                rfl; intro j _; ring
          rw [this, one_div_mul_cancel (ne_of_lt hδ₀)]
      have huniq : deriv (fun t => (ψ t).1) 0 = dφ_cand :=
        congrArg Prod.fst (hDF0_inj (heq0.trans hcand.symm))
      have hι_fd0 : HasFDerivAt ι (𝒦                P.transpose).toContinuousLinearMap (ψ 0).1 := by
        rw [hψ0]; exact hι_fd φ₀
      have hθ_d0 : HasDerivAt θc
          ((𝒦                P.transpose).toContinuousLinearMap (deriv (fun t => (ψ t).1) 0)) 0 := by
        change HasDerivAt (ι ∘ fun t => (ψ t).1) _ 0
        exact hι_fd0.comp_hasDerivAt 0 hφ_d0
      rw [huniq] at hθ_d0
      have hv₀_eq : (𝒦                P.transpose).toContinuousLinearMap dφ_cand = v₀ := by
        simp only [LinearMap.coe_toContinuousLinearMap', 𝓂                     , dφ_cand,
                   𝒪                 , v₀, vVec, Jr, gr]
        ext i; simp
      rwa [hv₀_eq] at hθ_d0
    have hσc_contOn : ContinuousOn σc (Set.Ioo (-η) η) :=
      fun τ hτ => (hσc_diff τ hτ).continuousAt.continuousWithinAt
    have hmono : StrictMonoOn σc (Set.Ioc (-η) 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc (-η) 0)
      · exact hσc_contOn.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hη_pos⟩)
      · intro τ hτ
        rw [interior_Ioc] at hτ
        have hτ_in' : τ ∈ Set.Ioo (-η) η := ⟨hτ.1, lt_trans hτ.2 hη_pos⟩
        rw [hderiv_σc τ hτ_in']
        have hσp : 0 < σc τ := (hτ_in τ hτ_in').1.2
        have hδn : delta P (θc τ) γ < 0 := (hτ_in τ hτ_in').2
        exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hτ.2 hσp) hδn
    have hanti : StrictAntiOn σc (Set.Ico 0 η) := by
      apply strictAntiOn_of_deriv_neg (convex_Ico 0 η)
      · exact hσc_contOn.mono (fun τ hτ => ⟨lt_of_lt_of_le (by linarith) hτ.1, hτ.2⟩)
      · intro τ hτ
        rw [interior_Ico] at hτ
        have hτ_in' : τ ∈ Set.Ioo (-η) η := ⟨lt_trans (by linarith) hτ.1, hτ.2⟩
        rw [hderiv_σc τ hτ_in']
        have hσp : 0 < σc τ := (hτ_in τ hτ_in').1.2
        have hδn : delta P (θc τ) γ < 0 := (hτ_in τ hτ_in').2
        exact div_neg_of_pos_of_neg (mul_pos hτ.1 hσp) hδn
    let proj : ((Fin n → ℝ) × ℝ) → E := fun p => (P.mulVec p.1, p.2)
    have hproj_cont : Continuous proj :=
      ((𝒦                P).toContinuousLinearMap.continuous.comp continuous_fst).prodMk
        continuous_snd
    let U : Set ((Fin n → ℝ) × ℝ) :=
      {p | proj p ∈ e.source ∧ (F (proj p)).2 ∈ Set.Ioo (-η) η}
    have hU_open : IsOpen U :=
      (e.open_source.preimage hproj_cont).inter
        (isOpen_Ioo.preimage (continuous_snd.comp (hF_cd.continuous.comp hproj_cont)))
    have hU_mem : (θ₀, σ₀) ∈ U := ⟨hmem_src, by simpa [proj, φ₀, hF0] using h0_in⟩
    refine ⟨η, U, θc, σc, v₀, hη_pos, hU_open, hU_mem, hθc0, hσc0, hv₀_ne, ?_, ?_, ?_,
            hσc_deriv0, hθc_deriv0, ?_, ?_⟩
    · rintro ⟨θ, σ⟩ hpU
      constructor
      · rintro ⟨hsum, hg⟩
        have hιθ : ι (P.mulVec θ) = θ := hι_P θ hsum
        have hF1 : (F (P.mulVec θ, σ)).1 = 0 := by
          simp only [F, hιθ]; exact (hω_iff θ σ).mp hg
        let τ := (F (P.mulVec θ, σ)).2
        have hτ : τ ∈ Set.Ioo (-η) η := hpU.2
        refine ⟨τ, hτ, ?_⟩
        have hFeq : F (P.mulVec θ, σ) = (0, τ) := Prod.ext hF1 rfl
        have hinv : (P.mulVec θ, σ) = ψ τ := by
          change (P.mulVec θ, σ) = e.symm (0, τ)
          rw [← hFeq]
          exact (e.left_inv hpU.1).symm
        have h1 : P.mulVec θ = (ψ τ).1 := congrArg Prod.fst hinv
        have h2 : σ = (ψ τ).2 := congrArg Prod.snd hinv
        exact Prod.ext (by rw [← hιθ, h1]) h2
      · rintro ⟨τ, hτ, hp⟩
        rcases Prod.mk.injEq .. |>.mp hp with ⟨rfl, rfl⟩
        exact ⟨hsum_ι _, (hω_iff _ _).mpr (congrArg Prod.fst (hFψ τ hτ))⟩
    · intro τ hτ
      rw [hdet_τ τ ⟨hτ.1, lt_trans hτ.2 hη_pos⟩]; exact hτ.2
    · intro τ hτ
      rw [hdet_τ τ ⟨lt_trans (by linarith) hτ.1, hτ.2⟩]; exact hτ.1
    · intro τ₁ τ₂ h1 h12 h2
      exact hmono ⟨h1, le_trans (le_of_lt h12) h2⟩ ⟨lt_trans h1 h12, h2⟩ h12
    · intro τ₁ τ₂ h1 h12 h2
      exact hanti ⟨h1, lt_trans h12 h2⟩ ⟨le_trans h1 (le_of_lt h12), h2⟩ h12
  exact ⟨hPartA, hPartB⟩

theorem part1_generic_local_subcritical :
    ∀ (n : ℕ), 3 ≤ n → ∀ (P : Matrix (Fin (n - 1)) (Fin n) ℝ), IsOrthoProj n P →
      ∃ W : Set (BifLocus n P), IsOpen W ∧ Dense W ∧
        ∀ p ∈ W, IsLocalSubcriticalAndIsolated P p.1.1 p.1.2.1 p.1.2.2 := by
  intro n hn P hP
  refine ⟨Set.univ, isOpen_univ, dense_univ, ?_⟩
  rintro ⟨⟨θ₀, γ, σ₀⟩, _, hσ₀, hdet₀, hδ₀⟩ _
  exact local_subcritical_and_isolated_of_mem_bifLocus hn P hP θ₀ γ σ₀ hσ₀ hdet₀ hδ₀

-- ============================================================================
-- Part 2: Non-vanishing of ℓ_I for all n ≥ 3 and nonempty I ⊆ Fin n
-- ============================================================================

lemma nextIdx_val_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (nextIdx i).val = i.val + 1 :=
  𝓅                hi

lemma nextIdx_val_last {n : ℕ} {i : Fin n} (hi : i.val + 1 = n) :
    (nextIdx i).val = 0 := by
  simp [nextIdx, hi]

lemma nextIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextIdx i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIdx] at hv
  by_cases hlt : i.val + 1 < n
  · rw [𝓅                hlt] at hv; omega
  · have : i.val + 1 = n := by omega
    rw [this, 𝓸           ] at hv; omega

lemma prevIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : prevIdx i ≠ i := by
  intro h
  have := congrArg nextIdx h
  rw [nextIdx_prevIdx] at this
  exact nextIdx_ne_self hn i this.symm

lemma nextIdx_eq_iff {n : ℕ} (i j : Fin n) : nextIdx i = j ↔ i = prevIdx j := by
  constructor
  · rintro rfl; exact (prevIdx_nextIdx i).symm
  · rintro rfl; exact nextIdx_prevIdx j

-- === Witness configuration θ*(j) = j * π / n ===

noncomputable def thetaStar (n : ℕ) (j : Fin n) : ℝ :=
  (j.val : ℝ) * Real.pi / (n : ℝ)

def epsSign {n : ℕ} (i : Fin n) : ℝ :=
  if i.val + 1 = n then -1 else 1

lemma epsSign_sq {n : ℕ} (i : Fin n) : epsSign i * epsSign i = 1 := by
  unfold epsSign
  split_ifs <;> norm_num

lemma eta_thetaStar {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    eta (thetaStar n) i =
      if i.val + 1 = n then Real.pi / (n : ℝ) - Real.pi else Real.pi / (n : ℝ) := by
  unfold eta thetaStar
  have hn0 : (n : ℝ) ≠ 0 := 𝔄.mpr                (by omega)
  split_ifs with h
  · rw [nextIdx_val_last h]
    have hi : (i.val : ℝ) = (n : ℝ) - 1 := by
      have : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
      linarith
    rw [hi]
    field_simp [hn0]
    ring
  · have hlt : i.val + 1 < n := by omega
    rw [nextIdx_val_lt hlt]
    push_cast
    field_simp [hn0]
    ring

lemma cos_eta_thetaStar {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    𝒜        (eta (thetaStar n) i) = epsSign i * 𝒜        (Real.pi / (n : ℝ)) := by
  rw [eta_thetaStar hn i]
  unfold epsSign
  split_ifs with h
  · rw [𝓙              ]; ring
  · ring

lemma sin_eta_thetaStar {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    𝒞        (eta (thetaStar n) i) = epsSign i * 𝒞        (Real.pi / (n : ℝ)) := by
  rw [eta_thetaStar hn i]
  unfold epsSign
  split_ifs with h
  · rw [𝔱              ]; ring
  · ring

lemma sin_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < 𝒞        (Real.pi / (n : ℝ)) := by
  apply 𝒻                           
  · positivity
  · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact div_lt_self 𝓁           hn1

lemma cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < 𝒜        (Real.pi / (n : ℝ)) := by
  apply 𝒴                      
  have hn2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
  constructor
  · linarith [div_pos 𝓁           (by linarith : (0 : ℝ) < (n : ℝ)), 𝓁          ]
  · exact div_lt_div_of_pos_left 𝓁           (by norm_num) hn2

lemma prod_epsSign {n : ℕ} (hn : 1 ≤ n) : ∏ k : Fin n, epsSign k = -1 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [← 𝓘                     𝒥           epsSign (𝒯               last)]
  have h1 : epsSign last = -1 := by
    unfold epsSign
    have : last.val + 1 = n := by simp [last]; omega
    simp [this]
  have h2 : ∏ x ∈ 𝒥.erase           last, epsSign x = 1 := by
    apply 𝓺                 
    intro x hx
    unfold epsSign
    have hne : x ≠ last := 𝓰                      hx
    have : x.val + 1 ≠ n := by
      intro heq
      apply hne
      ext
      simp [last]
      omega
    simp [this]
  rw [h1, h2, mul_one]

lemma prod_erase_epsSign {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∏ k ∈ 𝒥.erase           i, epsSign k = -epsSign i := by
  have h := 𝓘                     𝒥           epsSign (𝒯               i)
  rw [prod_epsSign hn] at h
  have hsq := epsSign_sq i
  calc ∏ k ∈ 𝒥.erase           i, epsSign k
      = epsSign i * (epsSign i * ∏ k ∈ 𝒥.erase           i, epsSign k) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = epsSign i * (-1) := by rw [h]
    _ = -epsSign i := by ring

lemma prod_erase_erase_epsSign {n : ℕ} (hn : 1 ≤ n) {i k : Fin n} (hki : k ≠ i) :
    ∏ m ∈ (𝒥.erase           i).erase k, epsSign m = -(epsSign i * epsSign k) := by
  have hk_mem : k ∈ 𝒥.erase           i := 𝔁.mpr                ⟨hki, 𝒯               k⟩
  have h := 𝓘                     (𝒥.erase           i) epsSign hk_mem
  rw [prod_erase_epsSign hn i] at h
  have hsq := epsSign_sq k
  calc ∏ m ∈ (𝒥.erase           i).erase k, epsSign m
      = epsSign k * (epsSign k * ∏ m ∈ (𝒥.erase           i).erase k, epsSign m) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = epsSign k * (-epsSign i) := by rw [h]
    _ = -(epsSign i * epsSign k) := by ring

lemma hVec_cos_thetaStar {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    hVec (fun k => 𝒜        (eta (thetaStar n) k)) i =
      -epsSign i * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 1) := by
  unfold hVec
  have hfn : ∀ k ∈ 𝒥.erase           i,
      𝒜        (eta (thetaStar n) k) = epsSign k * 𝒜        (Real.pi / (n : ℝ)) :=
    fun k _ => cos_eta_thetaStar hn k
  rw [𝓾                 rfl hfn, 𝓖                      , prod_erase_epsSign hn i,
      𝓽                ]
  have hcard : (𝒥.erase           i).card = n - 1 := by
    rw [𝓊                        (𝒯               i), 𝓗              ]
  rw [hcard]

-- === Exact entries of matS, matC, matA at thetaStar ===

lemma matS_thetaStar {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    matS (thetaStar n) i j =
      (n : ℝ) ^ 2 * 𝒜        (Real.pi / (n : ℝ)) ^ (2 * (n - 1)) * epsSign i * epsSign j := by
  simp only [matS, 𝒵              , hVec_cos_thetaStar hn]
  ring

lemma matC_thetaStar {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    matC (thetaStar n) i j =
      -(n : ℝ) * 𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) *
        ((if i = j then (n : ℝ) else 0) - 1) * epsSign j := by
  have hc : 𝒜        (Real.pi / (n : ℝ)) ≠ 0 := ne_of_gt (cos_pi_div_pos hn)
  have htan : ∀ k : Fin n,
      𝒞        (eta (thetaStar n) k) / 𝒜        (eta (thetaStar n) k) =
        𝒞        (Real.pi / (n : ℝ)) / 𝒜        (Real.pi / (n : ℝ)) := by
    intro k
    rw [sin_eta_thetaStar (by omega) k, cos_eta_thetaStar (by omega) k]
    have he : epsSign k ≠ 0 := by unfold epsSign; split_ifs <;> norm_num
    exact mul_div_mul_left _ _ he
  have hpow : 𝒜        (Real.pi / (n : ℝ)) ^ (n - 1) =
      𝒜        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
  have hn1le : 1 ≤ n := by omega
  simp only [matC, 𝒵              , htan, hVec_cos_thetaStar hn1le]
  split_ifs with hij
  · rw [𝓦               , 𝓊                        (𝒯               i), 𝓗              ,
        nsmul_eq_mul, hpow]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1le]; simp
    rw [hn1]
    field_simp [hc]
  · rw [hpow]
    field_simp [hc]
    ring

lemma hasDerivAt_cos_eta_update {n : ℕ} (hn : 3 ≤ n) (θ : Fin n → ℝ) (j k : Fin n) :
    HasDerivAt (fun t => 𝒜        (eta (𝒳               θ j t) k))
      ((if k = j then 𝒞        (eta θ k) else 0) -
       (if k = prevIdx j then 𝒞        (eta θ k) else 0)) (θ j) := by
  have hne : nextIdx j ≠ j := nextIdx_ne_self (by omega) j
  have hpne : prevIdx j ≠ j := prevIdx_ne_self (by omega) j
  by_cases hkj : k = j
  · subst hkj
    have hneq : k ≠ prevIdx k := hpne.symm
    simp only [↓reduceIte, hneq, sub_zero]
    have hfn : (fun t => 𝒜        (eta (𝒳               θ k t) k)) =
        (fun t => 𝒜        (θ (nextIdx k) - t)) := by
      ext t
      unfold eta
      rw [𝓯                   , 𝓈                     hne]
    rw [hfn]
    have hlin : HasDerivAt (fun t : ℝ => θ (nextIdx k) - t) (-1) (θ k) :=
      (hasDerivAt_id (θ k)).const_sub (θ (nextIdx k))
    have hcos := hlin.cos
    simpa [eta] using hcos
  · by_cases hkp : k = prevIdx j
    · subst hkp
      simp only [hkj, ↓reduceIte, zero_sub]
      have hfn : (fun t => 𝒜        (eta (𝒳               θ j t) (prevIdx j))) =
          (fun t => 𝒜        (t - θ (prevIdx j))) := by
        ext t
        unfold eta
        rw [nextIdx_prevIdx, 𝓯                   , 𝓈                     hpne]
      rw [hfn]
      have hlin : HasDerivAt (fun t : ℝ => t - θ (prevIdx j)) 1 (θ j) :=
        (hasDerivAt_id (θ j)).sub_const (θ (prevIdx j))
      have hcos := hlin.cos
      have heta : θ j - θ (prevIdx j) = eta θ (prevIdx j) := by
        unfold eta; rw [nextIdx_prevIdx]
      simpa [heta] using hcos
    · simp only [hkj, hkp, ↓reduceIte, sub_self]
      have hnext_ne : nextIdx k ≠ j := by
        intro h; exact hkp ((nextIdx_eq_iff k j).mp h)
      have hfn : (fun t => 𝒜        (eta (𝒳               θ j t) k)) =
          fun _ => 𝒜        (eta θ k) := by
        ext t
        unfold eta
        rw [𝓈                     hnext_ne, 𝓈                     hkj]
      rw [hfn]
      exact hasDerivAt_const (θ j) _

lemma matA_thetaStar {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    matA (thetaStar n) i j =
      -(n : ℝ) * 𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) *
        epsSign i * (incidenceB n).transpose i j := by
  have hprod :
      HasDerivAt
        (fun t => ∏ k ∈ 𝒥.erase           i,
          𝒜        (eta (𝒳               (thetaStar n) j t) k))
        (∑ k ∈ 𝒥.erase           i,
          (∏ m ∈ (𝒥.erase           i).erase k, 𝒜        (eta (thetaStar n) m)) *
            ((if k = j then 𝒞        (eta (thetaStar n) k) else 0) -
             (if k = prevIdx j then 𝒞        (eta (thetaStar n) k) else 0)))
        (thetaStar n j) := by
    have h := HasDerivAt.finsetProd (u := 𝒥.erase           i)
      (fun k _ => hasDerivAt_cos_eta_update hn (thetaStar n) j k)
    have hfun : (∏ k ∈ 𝒥.erase           i,
        fun t => 𝒜        (eta (𝒳               (thetaStar n) j t) k)) =
        (fun t => ∏ k ∈ 𝒥.erase           i,
          𝒜        (eta (𝒳               (thetaStar n) j t) k)) := by
      ext t; simp [𝔨                ]
    rw [hfun] at h
    have hval :
        (∑ k ∈ 𝒥.erase           i,
          (∏ m ∈ (𝒥.erase           i).erase k,
            𝒜        (eta (𝒳               (thetaStar n) j (thetaStar n j)) m)) •
            ((if k = j then 𝒞        (eta (thetaStar n) k) else 0) -
             (if k = prevIdx j then 𝒞        (eta (thetaStar n) k) else 0))) =
        (∑ k ∈ 𝒥.erase           i,
          (∏ m ∈ (𝒥.erase           i).erase k, 𝒜        (eta (thetaStar n) m)) *
            ((if k = j then 𝒞        (eta (thetaStar n) k) else 0) -
             (if k = prevIdx j then 𝒞        (eta (thetaStar n) k) else 0))) := by
      apply 𝒾                rfl
      intro k _
      simp only [𝓫                      , smul_eq_mul]
    rw [hval] at h
    exact h
  have hderiv :
      deriv (fun t => hVec (fun k => 𝒜        (eta (𝒳               (thetaStar n) j t) k)) i)
        (thetaStar n j) =
      ∑ k ∈ 𝒥.erase           i,
        (∏ m ∈ (𝒥.erase           i).erase k, 𝒜        (eta (thetaStar n) m)) *
          ((if k = j then 𝒞        (eta (thetaStar n) k) else 0) -
           (if k = prevIdx j then 𝒞        (eta (thetaStar n) k) else 0)) :=
    hprod.deriv
  -- Simplify each summand for k ∈ univ.erase i
  have hterm : ∀ k ∈ 𝒥.erase           i,
      (∏ m ∈ (𝒥.erase           i).erase k, 𝒜        (eta (thetaStar n) m)) *
        𝒞        (eta (thetaStar n) k) =
      -epsSign i * 𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) := by
    intro k hk
    have hki : k ≠ i := 𝓰                      hk
    have hfn : ∀ m ∈ (𝒥.erase           i).erase k,
        𝒜        (eta (thetaStar n) m) = epsSign m * 𝒜        (Real.pi / (n : ℝ)) :=
      fun m _ => cos_eta_thetaStar (by omega) m
    rw [𝓾                 rfl hfn, 𝓖                      ,
        prod_erase_erase_epsSign (by omega) hki, 𝓽                ,
        sin_eta_thetaStar (by omega) k]
    have hcard : ((𝒥.erase           i).erase k).card = n - 2 := by
      rw [𝓊                        hk, 𝓊                        (𝒯               i),
          𝓗              ]
      omega
    rw [hcard]
    have hsq := epsSign_sq k
    calc -(epsSign i * epsSign k) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) *
          (epsSign k * 𝒞        (Real.pi / (n : ℝ)))
        = -epsSign i * (epsSign k * epsSign k) *
          𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) := by ring
      _ = -epsSign i * 𝒞        (Real.pi / (n : ℝ)) *
          𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) := by rw [hsq, mul_one]
  -- Evaluate the sum over k ∈ univ.erase i
  have hsum :
      ∑ k ∈ 𝒥.erase           i,
        (∏ m ∈ (𝒥.erase           i).erase k, 𝒜        (eta (thetaStar n) m)) *
          ((if k = j then 𝒞        (eta (thetaStar n) k) else 0) -
           (if k = prevIdx j then 𝒞        (eta (thetaStar n) k) else 0)) =
      (-epsSign i * 𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2)) *
        ((if j = nextIdx i then (1 : ℝ) else 0) - (if j = i then (1 : ℝ) else 0)) := by
    have hsplit : ∀ k ∈ 𝒥.erase           i,
        (∏ m ∈ (𝒥.erase           i).erase k, 𝒜        (eta (thetaStar n) m)) *
          ((if k = j then 𝒞        (eta (thetaStar n) k) else 0) -
           (if k = prevIdx j then 𝒞        (eta (thetaStar n) k) else 0)) =
        (-epsSign i * 𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2)) *
          ((if k = j then (1 : ℝ) else 0) - (if k = prevIdx j then (1 : ℝ) else 0)) := by
      intro k hk
      rw [← hterm k hk]
      split_ifs <;> ring
    rw [𝒾                rfl hsplit, ← 𝒿             , 𝒱                     ]
    congr 1
    have hs1 : ∑ k ∈ 𝒥.erase           i, (if k = j then (1 : ℝ) else 0) =
        if j = i then 0 else 1 := by
      rw [𝓃                 ]
      by_cases hji : j = i
      · simp [hji]
      · simp [hji]
    have hs2 : ∑ k ∈ 𝒥.erase           i, (if k = prevIdx j then (1 : ℝ) else 0) =
        if j = nextIdx i then 0 else 1 := by
      rw [𝓃                 ]
      by_cases hji : j = nextIdx i
      · simp [hji, prevIdx_nextIdx]
      · have : prevIdx j ≠ i := by
          intro h; apply hji; rw [← h, nextIdx_prevIdx]
        simp [hji, this]
    rw [hs1, hs2]
    split_ifs <;> ring
  simp only [matA, 𝒵              , hderiv, hsum, 𝒷                     , incidenceB]
  ring

-- === Moore-Penrose cancellation: Bᵀ * X * C = C when columns of C sum to 0 ===

lemma incidenceB_transpose_mul_preimage {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hsum : ∀ j : Fin n, ∑ k : Fin n, M k j = 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, (incidenceB n).transpose * U = M := by
  refine ⟨𝓏         fun i j => ∑ k : Fin n with k.val < i.val, M k j, ?_⟩
  ext i j
  simp only [𝒽               , 𝒷                     , incidenceB, 𝒵              ]
  have h1 : ∀ x : Fin n,
      ((if x = nextIdx i then (1 : ℝ) else 0) - (if x = i then (1 : ℝ) else 0)) *
        (∑ k ∈ 𝒥.filter           (fun k : Fin n => k.val < x.val), M k j) =
      (if x = nextIdx i then ∑ k ∈ 𝒥.filter           (fun k : Fin n => k.val < x.val), M k j else 0) -
      (if x = i then ∑ k ∈ 𝒥.filter           (fun k : Fin n => k.val < x.val), M k j else 0) := by
    intro x; split_ifs <;> ring
  simp only [h1, 𝒱                     , 𝓃                 , 𝒯              , ↓reduceIte]
  by_cases hlast : i.val + 1 = n
  · have h0 : (nextIdx i).val = 0 := nextIdx_val_last hlast
    have hfilt0 : 𝒥.filter           (fun k : Fin n => k.val < (nextIdx i).val) = ∅ := by
      ext k; simp [h0]
    have hfilti : 𝒥.filter           (fun k : Fin n => k.val < i.val) = 𝒥.erase           i := by
      ext k
      simp only [𝓿                , 𝒯              , true_and, 𝔁               , and_true]
      constructor
      · intro hlt heq; subst heq; omega
      · intro hne
        have : k.val ≠ i.val := fun hv => hne (Fin.ext hv)
        omega
    rw [hfilt0, 𝔣               , hfilti]
    have htot := hsum j
    rw [← 𝔮                    𝒥           (fun k => M k j) (𝒯               i)] at htot
    linarith
  · have hlt : i.val + 1 < n := by omega
    have hnx : (nextIdx i).val = i.val + 1 := nextIdx_val_lt hlt
    have hfilt : 𝒥.filter           (fun k : Fin n => k.val < (nextIdx i).val) =
        insert i (𝒥.filter           (fun k : Fin n => k.val < i.val)) := by
      ext k
      simp only [𝓿                , 𝒯              , true_and, 𝔫                , hnx]
      constructor
      · intro h
        by_cases heq : k.val = i.val
        · left; exact Fin.ext heq
        · right; omega
      · rintro (rfl | h) <;> omega
    have hni : i ∉ 𝒥.filter           (fun k : Fin n => k.val < i.val) := by simp
    rw [hfilt, 𝔡                 hni]
    ring

lemma matT_thetaStar {n : ℕ} (hn : 3 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : IsMoorePenrose (incidenceB n).transpose X) (i j : Fin n) :
    matT X (thetaStar n) i j =
      (n : ℝ) ^ 2 * 𝒞        (Real.pi / (n : ℝ)) ^ 2 * 𝒜        (Real.pi / (n : ℝ)) ^ (2 * (n - 2)) *
        epsSign i * epsSign j * ((if i = j then (n : ℝ) else 0) - 1) := by
  have hcolsum : ∀ j : Fin n, ∑ k : Fin n, matC (thetaStar n) k j = 0 := by
    intro j
    have h1 : ∀ k : Fin n, matC (thetaStar n) k j =
        (-(n : ℝ) * 𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2) *
          epsSign j) * ((if k = j then (n : ℝ) else 0) - 1) := by
      intro k; rw [matC_thetaStar hn k j]; ring
    simp only [h1, ← 𝒿             , 𝒱                     , 𝓃                 ,
             𝒯              , ↓reduceIte, 𝓦               , 𝓗              , nsmul_eq_mul,
             mul_one, sub_self, mul_zero]
  obtain ⟨U, hU⟩ := incidenceB_transpose_mul_preimage (matC (thetaStar n)) hcolsum
  have hBXC : (incidenceB n).transpose * X * matC (thetaStar n) = matC (thetaStar n) := by
    calc (incidenceB n).transpose * X * matC (thetaStar n)
        = (incidenceB n).transpose * X * ((incidenceB n).transpose * U) := by rw [hU]
      _ = ((incidenceB n).transpose * X * (incidenceB n).transpose) * U := by
            simp only [𝒶               ]
      _ = (incidenceB n).transpose * U := by rw [hX.1]
      _ = matC (thetaStar n) := hU
  let α : ℝ := -(n : ℝ) * 𝒞        (Real.pi / (n : ℝ)) * 𝒜        (Real.pi / (n : ℝ)) ^ (n - 2)
  have hA : matA (thetaStar n) = α • (𝒹               epsSign * (incidenceB n).transpose) := by
    ext r c
    simp only [matA_thetaStar hn, 𝓒                , 𝓎                  , smul_eq_mul, α]
    ring
  have hT : matT X (thetaStar n) = α • (𝒹               epsSign * matC (thetaStar n)) := by
    unfold matT
    rw [hA, 𝓨              , 𝓨              ]
    congr 1
    calc 𝒹               epsSign * (incidenceB n).transpose * X * matC (thetaStar n)
        = 𝒹               epsSign * ((incidenceB n).transpose * X * matC (thetaStar n)) := by
            simp only [𝒶               ]
      _ = 𝒹               epsSign * matC (thetaStar n) := by rw [hBXC]
  rw [hT]
  simp only [𝓒                , 𝓎                  , smul_eq_mul, matC_thetaStar hn, α]
  ring

lemma matR_thetaStar {n : ℕ} (hn : 3 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : IsMoorePenrose (incidenceB n).transpose X) (τ : ℝ) (i j : Fin n) :
    matR X τ (thetaStar n) i j =
      epsSign i * epsSign j *
        ((if i = j then
            (n : ℝ) ^ 3 * 𝒞        (Real.pi / (n : ℝ)) ^ 2 *
              𝒜        (Real.pi / (n : ℝ)) ^ (2 * (n - 2))
          else 0) +
         (τ * (n : ℝ) ^ 2 * 𝒜        (Real.pi / (n : ℝ)) ^ (2 * (n - 1)) -
          (n : ℝ) ^ 2 * 𝒞        (Real.pi / (n : ℝ)) ^ 2 *
            𝒜        (Real.pi / (n : ℝ)) ^ (2 * (n - 2)))) := by
  have hTsym : (matT X (thetaStar n)).transpose i j = matT X (thetaStar n) i j := by
    rw [𝒷                     , matT_thetaStar hn X hX j i, matT_thetaStar hn X hX i j]
    by_cases h : i = j
    · subst h; ring
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']; ring
  have hn1le : 1 ≤ n := by omega
  simp only [matR, 𝓥               , 𝓒                , smul_eq_mul, hTsym,
             matS_thetaStar hn1le, matT_thetaStar hn X hX]
  split_ifs <;> ring

-- === Determinant of a * I + b * 1 * 1ᵀ ===

lemma det_diag_add_const {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (a b : ℝ) (ha : a ≠ 0) :
    𝓋          (𝓏         fun i j : α => (if i = j then a else 0) + b) =
      a ^ (𝓆            α - 1) * (a + (𝓆            α : ℝ) * b) := by
  let u : Matrix α (Fin 1) ℝ := 𝓏         fun _ _ => 1
  let v : Matrix (Fin 1) α ℝ := 𝓏         fun _ _ => b / a
  have hM : (𝓏         fun i j : α => (if i = j then a else 0) + b) =
      a • ((1 : Matrix α α ℝ) + u * v) := by
    ext i j
    simp only [𝒵              , 𝓒                , 𝓥               , 𝔊               ,
               𝒽               , 𝔛                 , Fin.default_eq_zero, 𝔜                   ,
               smul_eq_mul, u, v]
    split_ifs
    · field_simp [ha]
    · field_simp [ha]; ring
  rw [hM, 𝔖              , 𝔗                           u v]
  have hvu : (1 : Matrix (Fin 1) (Fin 1) ℝ) + v * u =
      𝓏         fun _ _ => 1 + (𝓆            α : ℝ) * (b / a) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [𝓥               , 𝔉                  , 𝒽               , 𝒵              ,
               mul_one, 𝓦               , 𝔭               , nsmul_eq_mul, u, v]
  rw [hvu, 𝔘                 ]
  simp only [𝒵              ]
  have hcard : 1 ≤ 𝓆            α := 𝓼               
  have hpow : a ^ 𝓆            α = a ^ (𝓆            α - 1) * a := by
    conv_lhs => rw [show 𝓆            α = (𝓆            α - 1) + 1 by omega, pow_succ]
  rw [hpow]
  field_simp [ha]

-- === Main Part 2 Theorem ===

theorem part2_ell_ne_zero :
    ∀ (n : ℕ), 3 ≤ n → ∀ (X : Matrix (Fin n) (Fin n) ℝ),
      IsMoorePenrose (incidenceB n).transpose X →
      ∀ (I : Finset (Fin n)), I.Nonempty →
        ∃ (θ : Fin n → ℝ) (c : ℝ), c ≠ 0 ∧
          𝓪             
            (fun τ : ℝ =>
              (1 / τ) * 𝓋          ((matR X τ θ).submatrix (Subtype.val : I → Fin n) Subtype.val))
            𝓬            (nhds c) := by
  intro n hn X hX I hI
  have : Nonempty I := hI.coe_sort
  let s := 𝒞        (Real.pi / (n : ℝ))
  let c := 𝒜        (Real.pi / (n : ℝ))
  have hs : 0 < s := sin_pi_div_pos hn
  have hc : 0 < c := cos_pi_div_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let a : ℝ := (n : ℝ) ^ 3 * s ^ 2 * c ^ (2 * (n - 2))
  let β₁ : ℝ := (n : ℝ) ^ 2 * c ^ (2 * (n - 1))
  let β₀ : ℝ := -((n : ℝ) ^ 2 * s ^ 2 * c ^ (2 * (n - 2)))
  have ha_pos : 0 < a := by positivity
  have hβ₁_pos : 0 < β₁ := by positivity
  let k : ℕ := 𝓆            I
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast 𝓼                (α := I)
  let L : ℝ := a ^ (k - 1) * ((k : ℝ) * β₁)
  have hL_pos : 0 < L := by positivity
  refine ⟨thetaStar n, L, ne_of_gt hL_pos, ?_⟩
  -- Compute det((matR X τ (thetaStar n))_I) = L * τ + C0
  let C₀ : ℝ := a ^ (k - 1) * (a + (k : ℝ) * β₀)
  have hdet : ∀ τ : ℝ,
      𝓋          ((matR X τ (thetaStar n)).submatrix (Subtype.val : I → Fin n) Subtype.val) =
        L * τ + C₀ := by
    intro τ
    let D : Matrix I I ℝ := 𝒹               (fun i : I => epsSign i.val)
    let M : Matrix I I ℝ := 𝓏         fun i j : I => (if i = j then a else 0) + (τ * β₁ + β₀)
    have hsub : (matR X τ (thetaStar n)).submatrix (Subtype.val : I → Fin n) Subtype.val =
        D * M * D := by
      ext i j
      simp only [𝓭                     , matR_thetaStar hn X hX τ,
                 𝔐                  , 𝓎                  , 𝒵              , D, M, a, β₁, β₀, s, c]
      have hij : (i.val = j.val) ↔ (i = j) := Subtype.ext_iff.symm
      simp only [hij]
      split_ifs <;> ring
    rw [hsub, 𝓑             , 𝓑             , 𝔙                  ]
    have hDsq : (∏ i : I, epsSign i.val) * (∏ i : I, epsSign i.val) = 1 := by
      rw [← 𝓖                      ]
      exact 𝓺                  (fun i _ => epsSign_sq i.val)
    have hdetM : 𝓋          M = a ^ (k - 1) * (a + (k : ℝ) * (τ * β₁ + β₀)) :=
      det_diag_add_const a (τ * β₁ + β₀) (ne_of_gt ha_pos)
    calc (∏ i : I, epsSign i.val) * 𝓋          M * (∏ i : I, epsSign i.val)
        = ((∏ i : I, epsSign i.val) * (∏ i : I, epsSign i.val)) * 𝓋          M := by ring
      _ = 1 * 𝓋          M := by rw [hDsq]
      _ = a ^ (k - 1) * (a + (k : ℝ) * (τ * β₁ + β₀)) := by rw [one_mul, hdetM]
      _ = L * τ + C₀ := by simp only [L, C₀]; ring
  -- Now show (1 / τ) * (L * τ + C₀) → L as τ → ∞
  have htend : 𝓪              (fun τ : ℝ => L + C₀ * τ⁻¹) 𝓬            (nhds L) := by
    have h1 : 𝓪              (fun τ : ℝ => C₀ * τ⁻¹) 𝓬            (nhds (C₀ * 0)) :=
      tendsto_const_nhds.mul tendsto_inv_atTop_zero
    simpa using tendsto_const_nhds.add h1
  refine htend.congr' ?_
  filter_upwards [𝔰                          (0 : ℝ)] with τ hτ
  rw [hdet τ]
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  field_simp [hτ0]

-- ============================================================================
-- Part 3: Sharpness of Theorem 5 for n = 3 and n = 4
-- ============================================================================

def matM0 (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  𝓏         fun i j =>
    (if j.val = i.val + 1 then (1 : ℝ) else 0) - (if j.val = i.val then (1 : ℝ) else 0)

lemma matM0_row_sum_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    ∑ j : Fin n, matM0 n i j = 0 := by
  simp only [matM0, 𝒵              , 𝒱                     ]
  have h1 : ∑ j : Fin n, (if j.val = i.val + 1 then (1 : ℝ) else 0) = 1 := by
    have hiff : ∀ j : Fin n, (j.val = i.val + 1) ↔ (j = ⟨i.val + 1, by omega⟩) :=
      fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [hiff]
  have h2 : ∑ j : Fin n, (if j.val = i.val then (1 : ℝ) else 0) = 1 := by
    have hiff : ∀ j : Fin n, (j.val = i.val) ↔ (j = ⟨i.val, by omega⟩) :=
      fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [hiff]
  rw [h1, h2, sub_self]

lemma matM0_factor_P {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hP : IsOrthoProj n P) :
    (matM0 n * P.transpose) * P = matM0 n := by
  ext i j
  have hrow := P_transpose_mul_P_of_sum_zero (by omega) hP (matM0_row_sum_zero hn i)
  have hrow_j := congrFun hrow j
  rw [← hrow_j]
  simp only [𝒽               , 𝒰            , dotProduct, 𝒷                     ]
  apply 𝒾                rfl
  intro k _
  rw [mul_comm]
  congr 1
  apply 𝒾                rfl
  intro l _
  ring

lemma detRed_and_vVec_via_M0 {n : ℕ} (hn : 2 ≤ n) {P : Matrix (Fin (n - 1)) (Fin n) ℝ}
    (hP : IsOrthoProj n P) (θ γ : Fin n → ℝ)
    (hMM : (matM0 n * (matM0 n).transpose).det = (n : ℝ)) :
    detRed P θ γ = (matM0 n * jacMat θ γ * (matM0 n).transpose).det / (n : ℝ) ∧
    vVec P θ γ = -((1 / (n : ℝ)) •
      ((matM0 n).transpose.mulVec
        ((𝒢               (matM0 n * jacMat θ γ * (matM0 n).transpose)).mulVec
          ((matM0 n).mulVec (gVec θ γ))))) := by
  let R := matM0 n * P.transpose
  have hRP : R * P = matM0 n := matM0_factor_P hn hP
  have hRtPt : P.transpose * R.transpose = (matM0 n).transpose := by
    rw [← 𝓚                   , hRP]
  have hRRt : R * R.transpose = matM0 n * (matM0 n).transpose := by
    calc R * R.transpose
        = matM0 n * P.transpose * (P * (matM0 n).transpose) := by
            simp only [R, 𝓚                   , 𝔈                         ]
      _ = ((matM0 n * P.transpose) * P) * (matM0 n).transpose := by
            simp only [𝒶               ]
      _ = matM0 n * (matM0 n).transpose := by rw [hRP]
  have hRdet_sq : R.det * R.det = (n : ℝ) := by
    have h1 := congrArg 𝓋          hRRt
    rw [𝓑             , 𝓛                   , hMM] at h1
    exact h1
  have hn0 : (n : ℝ) ≠ 0 := 𝔄.mpr                (by omega)
  have hMJM : matM0 n * jacMat θ γ * (matM0 n).transpose =
      R * (P * jacMat θ γ * P.transpose) * R.transpose := by
    rw [← hRtPt, ← hRP]
    simp only [𝒶               ]
  constructor
  · unfold detRed
    rw [hMJM, 𝓑             , 𝓑             , 𝓛                   ]
    have : R.det * (P * jacMat θ γ * P.transpose).det * R.det =
        (R.det * R.det) * (P * jacMat θ γ * P.transpose).det := by ring
    rw [this, hRdet_sq]
    field_simp [hn0]
  · let A := P * jacMat θ γ * P.transpose
    have hMmat : (matM0 n).transpose * 𝒢               (matM0 n * jacMat θ γ * (matM0 n).transpose) *
        matM0 n = (n : ℝ) • (P.transpose * 𝒢               A * P) := by
      have hadj : 𝒢               (R * A * R.transpose) =
          𝒢               R.transpose * 𝒢               A * 𝒢               R := by
        rw [𝓩                          , 𝓩                          , 𝒶               ]
      rw [hMJM, hadj, ← hRtPt, ← hRP]
      calc P.transpose * R.transpose *
            (𝒢               R.transpose * 𝒢               A * 𝒢               R) * (R * P)
          = P.transpose * (R.transpose * 𝒢               R.transpose) * 𝒢               A *
              (𝒢               R * R) * P := by simp only [𝒶               ]
        _ = P.transpose * (R.det • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) *
              𝒢               A * (R.det • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) * P := by
              rw [𝓜                  , 𝓠                  , 𝓛                   ]
        _ = (R.det * R.det) • (P.transpose * 𝒢               A * P) := by
              simp only [𝔎              , 𝓨              , 𝔏             , smul_smul]
        _ = (n : ℝ) • (P.transpose * 𝒢               A * P) := by rw [hRdet_sq]
    unfold vVec
    have hvec : (matM0 n).transpose.mulVec
        ((𝒢               (matM0 n * jacMat θ γ * (matM0 n).transpose)).mulVec
          ((matM0 n).mulVec (gVec θ γ))) =
        (n : ℝ) • P.transpose.mulVec ((𝒢               A).mulVec (P.mulVec (gVec θ γ))) := by
      rw [𝒩                   , 𝒩                   , hMmat, 𝓹                 ,
          ← 𝒩                   , ← 𝒩                   ]
    rw [hvec, smul_smul, one_div_mul_cancel hn0, one_smul]

/-- Fast quadratic form identity for `jacMat`. -/
lemma quadForm_jacMat {n : ℕ} (θ γ x : Fin n → ℝ) :
    ∑ i : Fin n, x i * (jacMat θ γ).mulVec x i =
      ∑ k : Fin n, (γ k * 𝒜        (eta θ k)) * (x (nextIdx k) - x k) ^ 2 := by
  have hBT : ∀ v : Fin n → ℝ,
      (incidenceB n).transpose.mulVec v = fun k => v (nextIdx k) - v k := by
    intro v; ext k
    simp only [𝒰            , dotProduct, 𝒷                     , incidenceB, 𝒵              ]
    have h1 : ∀ y : Fin n,
        ((if y = nextIdx k then (1 : ℝ) else 0) - (if y = k then (1 : ℝ) else 0)) * v y =
        (if y = nextIdx k then v y else 0) - (if y = k then v y else 0) := by
      intro y; split_ifs <;> ring
    simp only [h1, 𝒱                     , 𝓃                 , 𝒯              , ↓reduceIte]
  unfold jacMat
  have hdot : ∑ i : Fin n, x i *
      (incidenceB n * 𝒹               (fun k => γ k * 𝒜        (eta θ k)) * (incidenceB n).transpose).mulVec x i =
      dotProduct ((incidenceB n).transpose.mulVec x)
        ((𝒹               (fun k => γ k * 𝒜        (eta θ k))).mulVec ((incidenceB n).transpose.mulVec x)) := by
    change dotProduct x ((incidenceB n * 𝒹               _ * (incidenceB n).transpose).mulVec x) = _
    rw [𝒶               , ← 𝒩                   , ← 𝒩                   ,
        𝔒                       , ← 𝔑                      ]
  rw [hdot, hBT x]
  simp only [dotProduct, 𝓮                     ]
  apply 𝒾                rfl
  intro k _; ring

/-- Factored `M0 * J * M0ᵀ = (M0 * B) * diag(w) * (M0 * B)ᵀ` for instant entry evaluation! -/
lemma M0_jacMat_M0t_apply {n : ℕ} (θ γ : Fin n → ℝ) (r c : Fin (n - 1)) :
    (matM0 n * jacMat θ γ * (matM0 n).transpose) r c =
      ∑ k : Fin n, (matM0 n * incidenceB n) r k * (γ k * 𝒜        (eta θ k)) *
        (matM0 n * incidenceB n) c k := by
  have hfac : matM0 n * jacMat θ γ * (matM0 n).transpose =
      (matM0 n * incidenceB n) * 𝒹               (fun k => γ k * 𝒜        (eta θ k)) *
        (matM0 n * incidenceB n).transpose := by
    unfold jacMat
    rw [𝓚                   ]
    simp only [𝒶               ]
  rw [hfac, 𝒶               , 𝒽               ]
  apply 𝒾                rfl
  intro k _
  rw [𝓎                  , 𝒷                     ]
  ring

-- === 2. Fast exact algebraic formulas for n = 3 ===

lemma det_M0_n3 : (matM0 3 * (matM0 3).transpose).det = (3 : ℝ) := by
  have hentry : ∀ r c : Fin 2, (matM0 3 * (matM0 3).transpose) r c =
      if r = c then (2 : ℝ) else -1 := by
    intro r c; fin_cases r <;> fin_cases c <;>
      simp [matM0, 𝒽               , Fin.sum_univ_three] <;> norm_num
  rw [𝓣                 , hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  norm_num

lemma M0B_n3 : matM0 3 * incidenceB 3 = !![(2 : ℝ), -1, -1; -1, 2, -1] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [matM0, incidenceB, 𝒽               , Fin.sum_univ_three, nextIdx] <;> norm_num

lemma M0_J_M0t_n3 (θ γ : Fin 3 → ℝ) :
    let w0 := γ 0 * 𝒜        (eta θ 0)
    let w1 := γ 1 * 𝒜        (eta θ 1)
    let w2 := γ 2 * 𝒜        (eta θ 2)
    matM0 3 * jacMat θ γ * (matM0 3).transpose =
      !![4 * w0 + w1 + w2, -2 * w0 - 2 * w1 + w2;
         -2 * w0 - 2 * w1 + w2, w0 + 4 * w1 + w2] := by
  ext r c
  rw [M0_jacMat_M0t_apply, M0B_n3, Fin.sum_univ_three]
  fin_cases r <;> fin_cases c <;> simp <;> ring

lemma detRed_n3 {P : Matrix (Fin 2) (Fin 3) ℝ} (hP : IsOrthoProj 3 P) (θ γ : Fin 3 → ℝ) :
    detRed P θ γ =
      3 * (γ 1 * 𝒜        (eta θ 1) * (γ 2 * 𝒜        (eta θ 2)) +
           γ 0 * 𝒜        (eta θ 0) * (γ 2 * 𝒜        (eta θ 2)) +
           γ 0 * 𝒜        (eta θ 0) * (γ 1 * 𝒜        (eta θ 1))) := by
  rw [(detRed_and_vVec_via_M0 (by omega) hP θ γ det_M0_n3).1, M0_J_M0t_n3, 𝓣                 ]
  simp; ring

lemma delta_n3_formula {P : Matrix (Fin 2) (Fin 3) ℝ} (hP : IsOrthoProj 3 P) (θ γ : Fin 3 → ℝ) :
    let w0 := γ 0 * 𝒜        (eta θ 0)
    let w1 := γ 1 * 𝒜        (eta θ 1)
    let w2 := γ 2 * 𝒜        (eta θ 2)
    let s0 := γ 0 * 𝒞        (eta θ 0)
    let s1 := γ 1 * 𝒞        (eta θ 1)
    let s2 := γ 2 * 𝒞        (eta θ 2)
    delta P θ γ =
      (-3 * s0 * (w1 + w2)) * (-3 * (s0 * w1 + s0 * w2 - s1 * w2 - s2 * w1)) +
      (-3 * s1 * (w0 + w2)) * (3 * (s0 * w2 - s1 * w0 - s1 * w2 + s2 * w0)) +
      (-3 * s2 * (w0 + w1)) * (3 * (s0 * w1 + s1 * w0 - s2 * w0 - s2 * w1)) := by
  let w0 := γ 0 * 𝒜        (eta θ 0)
  let w1 := γ 1 * 𝒜        (eta θ 1)
  let w2 := γ 2 * 𝒜        (eta θ 2)
  let s0 := γ 0 * 𝒞        (eta θ 0)
  let s1 := γ 1 * 𝒞        (eta θ 1)
  let s2 := γ 2 * 𝒞        (eta θ 2)
  have hM0g : (matM0 3).mulVec (gVec θ γ) = ![2 * s0 - s1 - s2, -s0 + 2 * s1 - s2] := by
    ext r; fin_cases r <;>
      simp [matM0, gVec, 𝒰            , dotProduct, Fin.sum_univ_three, prevIdx, s0, s1, s2] <;> ring
  have hv := (detRed_and_vVec_via_M0 (by omega) hP θ γ det_M0_n3).2
  rw [M0_J_M0t_n3, hM0g] at hv
  have hv0 : vVec P θ γ 0 = (1 / 3 : ℝ) *
      (((w0 + 4 * w1 + w2) * (2 * s0 - s1 - s2) + -(-2 * w0 - 2 * w1 + w2) * (-s0 + 2 * s1 - s2))) := by
    rw [hv]; simp [𝓔                      , matM0, 𝒰            , dotProduct, Fin.sum_univ_two]; ring
  have hv1 : vVec P θ γ 1 = -(1 / 3 : ℝ) *
      (((w0 + 4 * w1 + w2) * (2 * s0 - s1 - s2) + -(-2 * w0 - 2 * w1 + w2) * (-s0 + 2 * s1 - s2)) -
       (-(-2 * w0 - 2 * w1 + w2) * (2 * s0 - s1 - s2) + (4 * w0 + w1 + w2) * (-s0 + 2 * s1 - s2))) := by
    rw [hv]; simp [𝓔                      , matM0, 𝒰            , dotProduct, Fin.sum_univ_two]; ring
  have hv2 : vVec P θ γ 2 = -(1 / 3 : ℝ) *
      (-(-2 * w0 - 2 * w1 + w2) * (2 * s0 - s1 - s2) + (4 * w0 + w1 + w2) * (-s0 + 2 * s1 - s2)) := by
    rw [hv]; simp [𝓔                      , matM0, 𝒰            , dotProduct, Fin.sum_univ_two]; ring
  have H := fun j k => (hasDerivAt_cos_eta_update (by norm_num) θ j k).const_mul (γ k)
  have hd := fun j => (((((H j 1).mul (H j 2)).add ((H j 0).mul (H j 2))).add
    ((H j 0).mul (H j 1))).const_mul 3).deriv
  unfold delta nVec
  simp only [detRed_n3 hP]
  erw [Fin.sum_univ_three, hd 0, hd 1, hd 2]
  rw [hv0, hv1, hv2]
  simp [prevIdx]
  ring

-- === 3. Fast exact algebraic formulas for n = 4 ===

lemma det_M0_n4 : (matM0 4 * (matM0 4).transpose).det = (4 : ℝ) := by
  have hM : matM0 4 * (matM0 4).transpose = !![(2 : ℝ), -1, 0; -1, 2, -1; 0, -1, 2] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [matM0, 𝒽               , Fin.sum_univ_four] <;> norm_num
  rw [hM, 𝓵                   ]; simp; norm_num

lemma M0B_n4 : matM0 4 * incidenceB 4 = !![(2 : ℝ), -1, 0, -1; -1, 2, -1, 0; 0, -1, 2, -1] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [matM0, incidenceB, 𝒽               , Fin.sum_univ_four, nextIdx] <;> norm_num

lemma M0_J_M0t_n4 (θ γ : Fin 4 → ℝ) :
    let w0 := γ 0 * 𝒜        (eta θ 0)
    let w1 := γ 1 * 𝒜        (eta θ 1)
    let w2 := γ 2 * 𝒜        (eta θ 2)
    let w3 := γ 3 * 𝒜        (eta θ 3)
    matM0 4 * jacMat θ γ * (matM0 4).transpose =
      !![4 * w0 + w1 + w3, -2 * w0 - 2 * w1, w1 + w3;
         -2 * w0 - 2 * w1, w0 + 4 * w1 + w2, -2 * w1 - 2 * w2;
         w1 + w3, -2 * w1 - 2 * w2, w1 + 4 * w2 + w3] := by
  ext r c
  rw [M0_jacMat_M0t_apply, M0B_n4, Fin.sum_univ_four]
  fin_cases r <;> fin_cases c <;> simp <;> ring

lemma detRed_n4 {P : Matrix (Fin 3) (Fin 4) ℝ} (hP : IsOrthoProj 4 P) (θ γ : Fin 4 → ℝ) :
    detRed P θ γ =
      4 * (γ 1 * 𝒜        (eta θ 1) * (γ 2 * 𝒜        (eta θ 2)) * (γ 3 * 𝒜        (eta θ 3)) +
           γ 0 * 𝒜        (eta θ 0) * (γ 2 * 𝒜        (eta θ 2)) * (γ 3 * 𝒜        (eta θ 3)) +
           γ 0 * 𝒜        (eta θ 0) * (γ 1 * 𝒜        (eta θ 1)) * (γ 3 * 𝒜        (eta θ 3)) +
           γ 0 * 𝒜        (eta θ 0) * (γ 1 * 𝒜        (eta θ 1)) * (γ 2 * 𝒜        (eta θ 2))) := by
  rw [(detRed_and_vVec_via_M0 (by omega) hP θ γ det_M0_n4).1, M0_J_M0t_n4, 𝓵                   ]
  simp; ring

lemma adjugate_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    𝒢               A i j =
      (-1 : ℝ) ^ (j.val + i.val) *
        (A (j.succAbove 0) (i.succAbove 0) * A (j.succAbove 1) (i.succAbove 1) -
         A (j.succAbove 0) (i.succAbove 1) * A (j.succAbove 1) (i.succAbove 0)) := by
  rw [𝔚                                        , 𝓣                 ]
  simp [𝓭                     ]

/-- Pure polynomial lemma: `M0ᵀ adj(M0 J M0ᵀ) (M0 g)` gives exact `(Bᵀ v)_k` for `n = 4`. -/
lemma BTv_n4_poly (w0 w1 w2 w3 s0 s1 s2 s3 : ℝ) :
    let Jm : Matrix (Fin 3) (Fin 3) ℝ :=
      !![4 * w0 + w1 + w3, -2 * w0 - 2 * w1, w1 + w3;
         -2 * w0 - 2 * w1, w0 + 4 * w1 + w2, -2 * w1 - 2 * w2;
         w1 + w3, -2 * w1 - 2 * w2, w1 + 4 * w2 + w3]
    let mg : Fin 3 → ℝ := ![2 * s0 - s1 - s3, -s0 + 2 * s1 - s2, -s1 + 2 * s2 - s3]
    let u : Fin 3 → ℝ := (𝒢               Jm).mulVec mg
    let v : Fin 4 → ℝ := -((1 / 4 : ℝ) • ((matM0 4).transpose.mulVec u))
    v 1 - v 0 = -4 * (s0 * w1 * w2 + s0 * w1 * w3 + s0 * w2 * w3 - s1 * w2 * w3 - s2 * w1 * w3 - s3 * w1 * w2) ∧
    v 2 - v 1 = 4 * (s0 * w2 * w3 - s1 * w0 * w2 - s1 * w0 * w3 - s1 * w2 * w3 + s2 * w0 * w3 + s3 * w0 * w2) ∧
    v 3 - v 2 = 4 * (s0 * w1 * w3 + s1 * w0 * w3 - s2 * w0 * w1 - s2 * w0 * w3 - s2 * w1 * w3 + s3 * w0 * w1) ∧
    v 0 - v 3 = 4 * (s0 * w1 * w2 + s1 * w0 * w2 + s2 * w0 * w1 - s3 * w0 * w1 - s3 * w0 * w2 - s3 * w1 * w2) := by
  intro Jm mg u v
  have hv0 : v 0 = (1 / 4 : ℝ) * u 0 := by
    simp [v, matM0, 𝒰            , dotProduct, Fin.sum_univ_three]
  have hv1 : v 1 = (1 / 4 : ℝ) * (u 1 - u 0) := by
    simp [v, matM0, 𝒰            , dotProduct, Fin.sum_univ_three]; ring
  have hv2 : v 2 = (1 / 4 : ℝ) * (u 2 - u 1) := by
    simp [v, matM0, 𝒰            , dotProduct, Fin.sum_univ_three]; ring
  have hv3 : v 3 = -(1 / 4 : ℝ) * u 2 := by
    simp [v, matM0, 𝒰            , dotProduct, Fin.sum_univ_three]
  have hu0 : u 0 =
      ((w0 + 4 * w1 + w2) * (w1 + 4 * w2 + w3) - (-2 * w1 - 2 * w2) * (-2 * w1 - 2 * w2)) * (2 * s0 - s1 - s3) +
      -((-2 * w0 - 2 * w1) * (w1 + 4 * w2 + w3) - (w1 + w3) * (-2 * w1 - 2 * w2)) * (-s0 + 2 * s1 - s2) +
      ((-2 * w0 - 2 * w1) * (-2 * w1 - 2 * w2) - (w1 + w3) * (w0 + 4 * w1 + w2)) * (-s1 + 2 * s2 - s3) := by
    simp [u, Jm, mg]; ring
  have hu1 : u 1 =
      -((-2 * w0 - 2 * w1) * (w1 + 4 * w2 + w3) - (-2 * w1 - 2 * w2) * (w1 + w3)) * (2 * s0 - s1 - s3) +
      ((4 * w0 + w1 + w3) * (w1 + 4 * w2 + w3) - (w1 + w3) * (w1 + w3)) * (-s0 + 2 * s1 - s2) +
      -((4 * w0 + w1 + w3) * (-2 * w1 - 2 * w2) - (w1 + w3) * (-2 * w0 - 2 * w1)) * (-s1 + 2 * s2 - s3) := by
    simp [u, Jm, mg]; ring
  have hu2 : u 2 =
      ((-2 * w0 - 2 * w1) * (-2 * w1 - 2 * w2) - (w0 + 4 * w1 + w2) * (w1 + w3)) * (2 * s0 - s1 - s3) +
      -((4 * w0 + w1 + w3) * (-2 * w1 - 2 * w2) - (-2 * w0 - 2 * w1) * (w1 + w3)) * (-s0 + 2 * s1 - s2) +
      ((4 * w0 + w1 + w3) * (w0 + 4 * w1 + w2) - (-2 * w0 - 2 * w1) * (-2 * w0 - 2 * w1)) * (-s1 + 2 * s2 - s3) := by
    simp [u, Jm, mg]; ring
  rw [hv0, hv1, hv2, hv3, hu0, hu1, hu2]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma delta_n4_formula {P : Matrix (Fin 3) (Fin 4) ℝ} (hP : IsOrthoProj 4 P) (θ γ : Fin 4 → ℝ) :
    let w0 := γ 0 * 𝒜        (eta θ 0)
    let w1 := γ 1 * 𝒜        (eta θ 1)
    let w2 := γ 2 * 𝒜        (eta θ 2)
    let w3 := γ 3 * 𝒜        (eta θ 3)
    let s0 := γ 0 * 𝒞        (eta θ 0)
    let s1 := γ 1 * 𝒞        (eta θ 1)
    let s2 := γ 2 * 𝒞        (eta θ 2)
    let s3 := γ 3 * 𝒞        (eta θ 3)
    delta P θ γ =
      (-4 * s0 * (w1 * w2 + w1 * w3 + w2 * w3)) *
        (-4 * (s0 * w1 * w2 + s0 * w1 * w3 + s0 * w2 * w3 - s1 * w2 * w3 - s2 * w1 * w3 - s3 * w1 * w2)) +
      (-4 * s1 * (w0 * w2 + w0 * w3 + w2 * w3)) *
        (4 * (s0 * w2 * w3 - s1 * w0 * w2 - s1 * w0 * w3 - s1 * w2 * w3 + s2 * w0 * w3 + s3 * w0 * w2)) +
      (-4 * s2 * (w0 * w1 + w0 * w3 + w1 * w3)) *
        (4 * (s0 * w1 * w3 + s1 * w0 * w3 - s2 * w0 * w1 - s2 * w0 * w3 - s2 * w1 * w3 + s3 * w0 * w1)) +
      (-4 * s3 * (w0 * w1 + w0 * w2 + w1 * w2)) *
        (4 * (s0 * w1 * w2 + s1 * w0 * w2 + s2 * w0 * w1 - s3 * w0 * w1 - s3 * w0 * w2 - s3 * w1 * w2)) := by
  let w0 := γ 0 * 𝒜        (eta θ 0)
  let w1 := γ 1 * 𝒜        (eta θ 1)
  let w2 := γ 2 * 𝒜        (eta θ 2)
  let w3 := γ 3 * 𝒜        (eta θ 3)
  let s0 := γ 0 * 𝒞        (eta θ 0)
  let s1 := γ 1 * 𝒞        (eta θ 1)
  let s2 := γ 2 * 𝒞        (eta θ 2)
  let s3 := γ 3 * 𝒞        (eta θ 3)
  have hM0g : (matM0 4).mulVec (gVec θ γ) = ![2 * s0 - s1 - s3, -s0 + 2 * s1 - s2, -s1 + 2 * s2 - s3] := by
    ext r; fin_cases r <;>
      simp [matM0, gVec, 𝒰            , dotProduct, Fin.sum_univ_four, prevIdx, s0, s1, s2, s3] <;> ring
  have hv := (detRed_and_vVec_via_M0 (by omega) hP θ γ det_M0_n4).2
  rw [M0_J_M0t_n4, hM0g] at hv
  have hv' : vVec P θ γ = -((1 / 4 : ℝ) • ((matM0 4).transpose.mulVec
      ((𝒢               !![4 * w0 + w1 + w3, -2 * w0 - 2 * w1, w1 + w3;
         -2 * w0 - 2 * w1, w0 + 4 * w1 + w2, -2 * w1 - 2 * w2;
         w1 + w3, -2 * w1 - 2 * w2, w1 + 4 * w2 + w3]).mulVec
        ![2 * s0 - s1 - s3, -s0 + 2 * s1 - s2, -s1 + 2 * s2 - s3]))) := by
    simpa [w0, w1, w2, w3] using hv
  obtain ⟨hd0, hd1, hd2, hd3⟩ := BTv_n4_poly w0 w1 w2 w3 s0 s1 s2 s3
  have hsum_parts :
      delta P θ γ =
        (-4 * s0 * (w1 * w2 + w1 * w3 + w2 * w3)) * (vVec P θ γ 1 - vVec P θ γ 0) +
        (-4 * s1 * (w0 * w2 + w0 * w3 + w2 * w3)) * (vVec P θ γ 2 - vVec P θ γ 1) +
        (-4 * s2 * (w0 * w1 + w0 * w3 + w1 * w3)) * (vVec P θ γ 3 - vVec P θ γ 2) +
        (-4 * s3 * (w0 * w1 + w0 * w2 + w1 * w2)) * (vVec P θ γ 0 - vVec P θ γ 3) := by
    have H := fun j k => (hasDerivAt_cos_eta_update (by norm_num) θ j k).const_mul (γ k)
    have hd := fun j => (((((((H j 1).mul (H j 2)).mul (H j 3)).add (((H j 0).mul (H j 2)).mul (H j 3))).add
      (((H j 0).mul (H j 1)).mul (H j 3))).add (((H j 0).mul (H j 1)).mul (H j 2))).const_mul 4).deriv
    unfold delta nVec
    simp only [detRed_n4 hP]
    erw [Fin.sum_univ_four, hd 0, hd 1, hd 2, hd 3]
    simp [prevIdx]
    ring
  rw [hsum_parts, hv', hd0, hd1, hd2, hd3]

-- === 4. Trigonometric normalization & positivity for n = 3 and n = 4 ===

lemma cos_pos_exists_mem_Ioo {α : ℝ} (hcos : 0 < 𝒜        α) :
    ∃ a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∃ k : ℤ, α = a + (k : ℝ) * (2 * Real.pi) := by
  let k : ℤ := ⌊(α + Real.pi) / (2 * Real.pi)⌋
  let a : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk_le : (k : ℝ) ≤ (α + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hk_lt : (α + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have ha_ge : -Real.pi ≤ a := by
    have : (k : ℝ) * (2 * Real.pi) ≤ α + Real.pi := (le_div_iff₀ h2pi).mp hk_le
    linarith [show a = α - (k : ℝ) * (2 * Real.pi) from rfl]
  have ha_lt : a < Real.pi := by
    have : α + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk_lt
    linarith [show a = α - (k : ℝ) * (2 * Real.pi) from rfl]
  have hcosa : 0 < 𝒜        a := by
    have heq : α = a + (k : ℝ) * (2 * Real.pi) := by simp [a]
    rw [heq, 𝒬                          ] at hcos
    exact hcos
  have ha_gt_neg : -(Real.pi / 2) < a := by
    by_contra hle; push Not at hle
    have hneg : 𝒜        a ≤ 0 := by
      have : 𝒜        a = -𝒜        (a + Real.pi) := by rw [𝔵              ]; ring
      rw [this]
      linarith [𝓀                          (x := a + Real.pi) ⟨by linarith, by linarith⟩]
    linarith
  have ha_lt_pos : a < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hneg : 𝒜        a ≤ 0 := by
      have : 𝒜        a = -𝒜        (a - Real.pi) := by rw [𝓙              ]; ring
      rw [this]
      linarith [𝓀                          (x := a - Real.pi) ⟨by linarith, by linarith⟩]
    linarith
  exact ⟨a, ⟨ha_gt_neg, ha_lt_pos⟩, k, by simp [a]⟩

lemma tan_pos_of_mem_Ioo {a : ℝ} (h1 : 0 < a) (h2 : a < Real.pi / 2) :
    0 < 𝒞        a / 𝒜        a :=
  div_pos (𝒻                            h1 (by linarith [𝓁          ]))
    (𝒴                       ⟨by linarith [𝓁          ], h2⟩)

lemma delta3_pos_one_neg {g0 g1 g2 e0 e1 e2 : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg2 : 0 < g2)
    (hsum : e0 + e1 + e2 = 0)
    (hc0 : 𝒜        e0 < 0) (hc1 : 0 < 𝒜        e1) (hc2 : 0 < 𝒜        e2)
    (hdet : g1 * 𝒜        e1 * (g2 * 𝒜        e2) +
            g0 * 𝒜        e0 * (g2 * 𝒜        e2) +
            g0 * 𝒜        e0 * (g1 * 𝒜        e1) = 0) :
    let w0 := g0 * 𝒜        e0; let w1 := g1 * 𝒜        e1; let w2 := g2 * 𝒜        e2
    let s0 := g0 * 𝒞        e0; let s1 := g1 * 𝒞        e1; let s2 := g2 * 𝒞        e2
    0 ≤ (-3 * s0 * (w1 + w2)) * (-3 * (s0 * w1 + s0 * w2 - s1 * w2 - s2 * w1)) +
        (-3 * s1 * (w0 + w2)) * (3 * (s0 * w2 - s1 * w0 - s1 * w2 + s2 * w0)) +
        (-3 * s2 * (w0 + w1)) * (3 * (s0 * w1 + s1 * w0 - s2 * w0 - s2 * w1)) := by
  intro w0 w1 w2 s0 s1 s2
  have hw0 : w0 < 0 := mul_neg_of_pos_of_neg hg0 hc0
  have hw1 : 0 < w1 := mul_pos hg1 hc1
  have hw2 : 0 < w2 := mul_pos hg2 hc2
  have hw0_ne : w0 ≠ 0 := ne_of_lt hw0
  have hw1_ne : w1 ≠ 0 := ne_of_gt hw1
  have hw2_ne : w2 ≠ 0 := ne_of_gt hw2
  have hc0_ne : 𝒜        e0 ≠ 0 := ne_of_lt hc0
  have hc1_ne : 𝒜        e1 ≠ 0 := ne_of_gt hc1
  have hc2_ne : 𝒜        e2 ≠ 0 := ne_of_gt hc2
  let t0 := 𝒞        e0 / 𝒜        e0
  let t1 := 𝒞        e1 / 𝒜        e1
  let t2 := 𝒞        e2 / 𝒜        e2
  have hfactor :
      (-3 * s0 * (w1 + w2)) * (-3 * (s0 * w1 + s0 * w2 - s1 * w2 - s2 * w1)) +
      (-3 * s1 * (w0 + w2)) * (3 * (s0 * w2 - s1 * w0 - s1 * w2 + s2 * w0)) +
      (-3 * s2 * (w0 + w1)) * (3 * (s0 * w1 + s1 * w0 - s2 * w0 - s2 * w1)) =
      9 * (w0 * w1 * w2) ^ 2 * (t0 + t1 + t2) * (t0 / w0 ^ 2 + t1 / w1 ^ 2 + t2 / w2 ^ 2) := by
    have hs0 : s0 = w0 * t0 := by simp only [s0, w0, t0]; field_simp [hc0_ne]
    have hs1 : s1 = w1 * t1 := by simp only [s1, w1, t1]; field_simp [hc1_ne]
    have hs2 : s2 = w2 * t2 := by simp only [s2, w2, t2]; field_simp [hc2_ne]
    have hw0_eq : w0 = -(w1 * w2) / (w1 + w2) := by
      rw [eq_div_iff (by linarith : w1 + w2 ≠ 0)]
      change w1 * w2 + w0 * w2 + w0 * w1 = 0 at hdet
      linarith
    rw [hs0, hs1, hs2, hw0_eq]
    have h12 : w1 + w2 ≠ 0 := by linarith
    field_simp [h12, hw1_ne, hw2_ne]
    ring
  rw [hfactor]
  obtain ⟨a1, ⟨ha1_lo, ha1_hi⟩, k1, hk1⟩ := cos_pos_exists_mem_Ioo hc1
  obtain ⟨a2, ⟨ha2_lo, ha2_hi⟩, k2, hk2⟩ := cos_pos_exists_mem_Ioo hc2
  have ht1 : t1 = 𝒞        a1 / 𝒜        a1 := by
    simp [t1, hk1, 𝒲                          , 𝒬                          ]
  have ht2 : t2 = 𝒞        a2 / 𝒜        a2 := by
    simp [t2, hk2, 𝒲                          , 𝒬                          ]
  have he0_eq : e0 = -(a1 + a2) + (-(k1 + k2) : ℤ) * (2 * Real.pi) := by
    push_cast; linarith
  have hc0_eq : 𝒜        (a1 + a2) < 0 := by
    rw [he0_eq, 𝒬                          , 𝓍           ] at hc0; exact hc0
  have ht0 : t0 = -(𝒞        (a1 + a2) / 𝒜        (a1 + a2)) := by
    simp only [t0, he0_eq, 𝒲                          , 𝒬                          ,
               𝓐           , 𝓍           ]
    ring
  have hprod_pos : 0 ≤ (t0 + t1 + t2) * (t0 / w0 ^ 2 + t1 / w1 ^ 2 + t2 / w2 ^ 2) := by
    by_cases hS : 0 ≤ a1 + a2
    · have hS_gt : Real.pi / 2 < a1 + a2 := by
        by_contra hle; push Not at hle
        linarith [𝓀                          (x := a1 + a2) ⟨by linarith [𝓁          ], hle⟩]
      have ht1p : 0 < t1 := by rw [ht1]; exact tan_pos_of_mem_Ioo (by linarith) ha1_hi
      have ht2p : 0 < t2 := by rw [ht2]; exact tan_pos_of_mem_Ioo (by linarith) ha2_hi
      have ht0p : 0 < t0 := by
        rw [ht0]
        have hsinp : 0 < 𝒞        (a1 + a2) :=
          𝒻                            (by linarith [𝓁          ]) (by linarith)
        have : 𝒞        (a1 + a2) / 𝒜        (a1 + a2) < 0 := div_neg_of_pos_of_neg hsinp hc0_eq
        linarith
      have hfac1 : 0 < t0 + t1 + t2 := by linarith
      have hfac2 : 0 < t0 / w0 ^ 2 + t1 / w1 ^ 2 + t2 / w2 ^ 2 := by positivity
      exact le_of_lt (mul_pos hfac1 hfac2)
    · push Not at hS
      have hS_lt : a1 + a2 < -(Real.pi / 2) := by
        by_contra hge; push Not at hge
        linarith [𝓀                          (x := a1 + a2) ⟨hge, by linarith [𝓁          ]⟩]
      have ht1n : t1 < 0 := by
        have h := tan_pos_of_mem_Ioo (a := -a1) (by linarith) (by linarith)
        rw [ht1]; simp only [𝓐           , 𝓍           , neg_div] at h; linarith
      have ht2n : t2 < 0 := by
        have h := tan_pos_of_mem_Ioo (a := -a2) (by linarith) (by linarith)
        rw [ht2]; simp only [𝓐           , 𝓍           , neg_div] at h; linarith
      have ht0n : t0 < 0 := by
        rw [ht0]
        have hsinn : 𝒞        (a1 + a2) < 0 := by
          have := 𝒻                            (x := -(a1 + a2)) (by linarith [𝓁          ]) (by linarith)
          rw [𝓐           ] at this; linarith
        have : 0 < 𝒞        (a1 + a2) / 𝒜        (a1 + a2) := div_pos_of_neg_of_neg hsinn hc0_eq
        linarith
      have hfac1 : t0 + t1 + t2 < 0 := by linarith
      have hfac2 : t0 / w0 ^ 2 + t1 / w1 ^ 2 + t2 / w2 ^ 2 < 0 := by
        have a0 : t0 / w0 ^ 2 < 0 := div_neg_of_neg_of_pos ht0n (sq_pos_of_ne_zero hw0_ne)
        have a1' : t1 / w1 ^ 2 < 0 := div_neg_of_neg_of_pos ht1n (sq_pos_of_ne_zero hw1_ne)
        have a2' : t2 / w2 ^ 2 < 0 := div_neg_of_neg_of_pos ht2n (sq_pos_of_ne_zero hw2_ne)
        linarith
      exact le_of_lt (mul_pos_of_neg_of_neg hfac1 hfac2)
  have hpref : 0 ≤ 9 * (w0 * w1 * w2) ^ 2 := by positivity
  calc 9 * (w0 * w1 * w2) ^ 2 * (t0 + t1 + t2) * (t0 / w0 ^ 2 + t1 / w1 ^ 2 + t2 / w2 ^ 2)
      = (9 * (w0 * w1 * w2) ^ 2) * ((t0 + t1 + t2) * (t0 / w0 ^ 2 + t1 / w1 ^ 2 + t2 / w2 ^ 2)) := by ring
    _ ≥ 0 := mul_nonneg hpref hprod_pos

lemma trig_prod_pos_n4_posS {a1 a2 a3 u1 u2 u3 : ℝ}
    (ha1 : a1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (ha2 : a2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (ha3 : a3 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hS_lo : Real.pi / 2 < a1 + a2 + a3) (hS_hi : a1 + a2 + a3 < 3 * Real.pi / 2)
    (hu1 : 0 < u1) (hu2 : 0 < u2) (hu3 : 0 < u3) :
    let t0 := -(𝒞        (a1 + a2 + a3) / 𝒜        (a1 + a2 + a3))
    let t1 := 𝒞        a1 / 𝒜        a1
    let t2 := 𝒞        a2 / 𝒜        a2
    let t3 := 𝒞        a3 / 𝒜        a3
    0 ≤ (t0 + t1 + t2 + t3) *
        ((u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3) := by
  intro t0 t1 t2 t3
  have hc1 : 0 < 𝒜        a1 := 𝒴                       ha1
  have hc2 : 0 < 𝒜        a2 := 𝒴                       ha2
  have hc3 : 0 < 𝒜        a3 := 𝒴                       ha3
  have hcS : 𝒜        (a1 + a2 + a3) < 0 := by
    have : 𝒜        (a1 + a2 + a3) = -𝒜        (a1 + a2 + a3 - Real.pi) := by
      rw [𝓙              ]; ring
    rw [this]
    linarith [𝒴                       (x := a1 + a2 + a3 - Real.pi) ⟨by linarith, by linarith⟩]
  have hpair_pos : ∀ {b1 b2 b3 : ℝ},
      b1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      b2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      b3 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) →
      Real.pi / 2 < b1 + b2 + b3 → b1 + b2 + b3 < Real.pi → b3 < 0 →
      0 < -(𝒞        (b1 + b2 + b3) / 𝒜        (b1 + b2 + b3)) + 𝒞        b3 / 𝒜        b3 := by
    intro b1 b2 b3 hb1 hb2 hb3 hlo hhi hb3n
    have hcb3 : 0 < 𝒜        b3 := 𝒴                       hb3
    have hcbS : 𝒜        (b1 + b2 + b3) < 0 := by
      have : 𝒜        (b1 + b2 + b3) = -𝒜        (b1 + b2 + b3 - Real.pi) := by
        rw [𝓙              ]; ring
      rw [this]
      linarith [𝒴                       (x := b1 + b2 + b3 - Real.pi) ⟨by linarith, by linarith⟩]
    have hsin12 : 0 < 𝒞        (b1 + b2) :=
      𝒻                            (by linarith [𝓁          ]) (by linarith [hb1.2, hb2.2])
    have heq : -(𝒞        (b1 + b2 + b3) / 𝒜        (b1 + b2 + b3)) + 𝒞        b3 / 𝒜        b3 =
        -𝒞        (b1 + b2) / (𝒜        (b1 + b2 + b3) * 𝒜        b3) := by
      have hsub : 𝒞        (b1 + b2) =
          𝒞        (b1 + b2 + b3) * 𝒜        b3 - 𝒜        (b1 + b2 + b3) * 𝒞        b3 := by
        have := 𝔲            (b1 + b2 + b3) b3
        simpa [add_sub_cancel_right] using this
      rw [hsub]
      field_simp [ne_of_lt hcbS, ne_of_gt hcb3]
      ring
    rw [heq]
    exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hcbS hcb3)
  rcases lt_trichotomy (a1 + a2 + a3) Real.pi with hlt | heq | hgt
  · have ht0p : 0 < t0 := by
      have hsinp : 0 < 𝒞        (a1 + a2 + a3) :=
        𝒻                            (by linarith [𝓁          ]) hlt
      have : 𝒞        (a1 + a2 + a3) / 𝒜        (a1 + a2 + a3) < 0 := div_neg_of_pos_of_neg hsinp hcS
      dsimp only [t0]; linarith
    have htan_nonneg : ∀ {a : ℝ}, 0 ≤ a → a < Real.pi / 2 → 0 ≤ 𝒞        a / 𝒜        a := by
      intro a h0 hhi
      rcases eq_or_lt_of_le h0 with rfl | hpos
      · simp
      · exact le_of_lt (tan_pos_of_mem_Ioo hpos hhi)
    by_cases h1 : a1 < 0
    · have hp : 0 < t0 + t1 := by
        have := hpair_pos ha2 ha3 ha1 (by linarith) (by linarith) h1
        have heqS : a2 + a3 + a1 = a1 + a2 + a3 := by ring
        simpa only [heqS, t0, t1] using this
      have ht2nn : 0 ≤ t2 := htan_nonneg (by linarith [ha3.2]) ha2.2
      have ht3nn : 0 ≤ t3 := htan_nonneg (by linarith [ha2.2]) ha3.2
      have hf1 : 0 < t0 + t1 + t2 + t3 := by linarith
      have hu01 : u1 ^ 2 < (u1 + u2 + u3) ^ 2 := by nlinarith
      have hf2 : 0 < (u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3 := by
        have h1' : u1 ^ 2 * (t0 + t1) < (u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 := by nlinarith
        have h2' : 0 < u1 ^ 2 * (t0 + t1) := mul_pos (sq_pos_of_pos hu1) hp
        nlinarith [mul_nonneg (sq_nonneg u2) ht2nn, mul_nonneg (sq_nonneg u3) ht3nn]
      exact le_of_lt (mul_pos hf1 hf2)
    · push Not at h1
      by_cases h2 : a2 < 0
      · have hp : 0 < t0 + t2 := by
          have := hpair_pos ha1 ha3 ha2 (by linarith) (by linarith) h2
          have heqS : a1 + a3 + a2 = a1 + a2 + a3 := by ring
          simpa only [heqS, t0, t2] using this
        have ht1nn : 0 ≤ t1 := htan_nonneg h1 ha1.2
        have ht3nn : 0 ≤ t3 := htan_nonneg (by linarith [ha1.2]) ha3.2
        have hf1 : 0 < t0 + t1 + t2 + t3 := by linarith
        have hu02 : u2 ^ 2 < (u1 + u2 + u3) ^ 2 := by nlinarith
        have hf2 : 0 < (u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3 := by
          have h1' : u2 ^ 2 * (t0 + t2) < (u1 + u2 + u3) ^ 2 * t0 + u2 ^ 2 * t2 := by nlinarith
          have h2' : 0 < u2 ^ 2 * (t0 + t2) := mul_pos (sq_pos_of_pos hu2) hp
          nlinarith [mul_nonneg (sq_nonneg u1) ht1nn, mul_nonneg (sq_nonneg u3) ht3nn]
        exact le_of_lt (mul_pos hf1 hf2)
      · push Not at h2
        by_cases h3 : a3 < 0
        · have hp : 0 < t0 + t3 := hpair_pos ha1 ha2 ha3 hS_lo hlt h3
          have ht1nn : 0 ≤ t1 := htan_nonneg h1 ha1.2
          have ht2nn : 0 ≤ t2 := htan_nonneg h2 ha2.2
          have hf1 : 0 < t0 + t1 + t2 + t3 := by linarith
          have hu03 : u3 ^ 2 < (u1 + u2 + u3) ^ 2 := by nlinarith
          have hf2 : 0 < (u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3 := by
            have h1' : u3 ^ 2 * (t0 + t3) < (u1 + u2 + u3) ^ 2 * t0 + u3 ^ 2 * t3 := by nlinarith
            have h2' : 0 < u3 ^ 2 * (t0 + t3) := mul_pos (sq_pos_of_pos hu3) hp
            nlinarith [mul_nonneg (sq_nonneg u1) ht1nn, mul_nonneg (sq_nonneg u2) ht2nn]
          exact le_of_lt (mul_pos hf1 hf2)
        · push Not at h3
          have ht1nn : 0 ≤ t1 := htan_nonneg h1 ha1.2
          have ht2nn : 0 ≤ t2 := htan_nonneg h2 ha2.2
          have ht3nn : 0 ≤ t3 := htan_nonneg h3 ha3.2
          have hf1 : 0 < t0 + t1 + t2 + t3 := by linarith
          have hf2 : 0 < (u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3 := by
            have : 0 < (u1 + u2 + u3) ^ 2 * t0 := mul_pos (by nlinarith) ht0p
            nlinarith [mul_nonneg (sq_nonneg u1) ht1nn, mul_nonneg (sq_nonneg u2) ht2nn,
                       mul_nonneg (sq_nonneg u3) ht3nn]
          exact le_of_lt (mul_pos hf1 hf2)
  · have ht0z : t0 = 0 := by simp [t0, heq, 𝔳          ]
    have ht1p : 0 < t1 := tan_pos_of_mem_Ioo (by linarith [ha2.2, ha3.2]) ha1.2
    have ht2p : 0 < t2 := tan_pos_of_mem_Ioo (by linarith [ha1.2, ha3.2]) ha2.2
    have ht3p : 0 < t3 := tan_pos_of_mem_Ioo (by linarith [ha1.2, ha2.2]) ha3.2
    rw [ht0z]
    have hf1 : 0 < 0 + t1 + t2 + t3 := by linarith
    have hf2 : 0 < (u1 + u2 + u3) ^ 2 * 0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3 := by
      nlinarith [mul_pos (sq_pos_of_pos hu1) ht1p, mul_pos (sq_pos_of_pos hu2) ht2p,
                 mul_pos (sq_pos_of_pos hu3) ht3p]
    exact le_of_lt (mul_pos hf1 hf2)
  · have hx : 0 < t1 := tan_pos_of_mem_Ioo (by linarith [ha2.2, ha3.2]) ha1.2
    have hy : 0 < t2 := tan_pos_of_mem_Ioo (by linarith [ha1.2, ha3.2]) ha2.2
    have hz : 0 < t3 := tan_pos_of_mem_Ioo (by linarith [ha1.2, ha2.2]) ha3.2
    have hcos_id : 𝒜        (a1 + a2 + a3) =
        𝒜        a1 * 𝒜        a2 * 𝒜        a3 * (1 - (t1 * t2 + t2 * t3 + t3 * t1)) := by
      rw [𝓴           , 𝓴           , 𝓳           ]
      dsimp only [t1, t2, t3]
      field_simp [ne_of_gt hc1, ne_of_gt hc2, ne_of_gt hc3]
      ring
    have hsin_id : 𝒞        (a1 + a2 + a3) =
        𝒜        a1 * 𝒜        a2 * 𝒜        a3 * (t1 + t2 + t3 - t1 * t2 * t3) := by
      rw [𝓳           , 𝓳           , 𝓴           ]
      dsimp only [t1, t2, t3]
      field_simp [ne_of_gt hc1, ne_of_gt hc2, ne_of_gt hc3]
      ring
    have hcprod : 0 < 𝒜        a1 * 𝒜        a2 * 𝒜        a3 := by positivity
    let e1 := t1 + t2 + t3
    let e2 := t1 * t2 + t2 * t3 + t3 * t1
    let e3 := t1 * t2 * t3
    have he2_gt : 1 < e2 := by
      rw [hcos_id] at hcS
      have h1e2 : 1 - e2 < 0 := by
        have := neg_of_mul_neg_right hcS (le_of_lt hcprod)
        exact this
      linarith
    have he2_pos : 0 < e2 := by positivity
    have hne : e2 - 1 ≠ 0 := by linarith
    have hne1 : 1 - e2 ≠ 0 := by linarith
    have ht0_eq : t0 = -(e3 - e1) / (e2 - 1) := by
      dsimp only [t0]
      rw [hsin_id, hcos_id]
      change -(𝒜        a1 * 𝒜        a2 * 𝒜        a3 * (e1 - e3) /
        (𝒜        a1 * 𝒜        a2 * 𝒜        a3 * (1 - e2))) = -(e3 - e1) / (e2 - 1)
      field_simp [ne_of_gt hcprod, hne, hne1]
      ring
    have he123 : 0 < e1 * e2 - e3 := by
      have : e1 * e2 - e3 =
          t1 ^ 2 * t2 + t1 * t2 ^ 2 + t2 ^ 2 * t3 + t2 * t3 ^ 2 +
          t3 ^ 2 * t1 + t3 * t1 ^ 2 + 2 * t1 * t2 * t3 := by
        dsimp only [e1, e2, e3]; ring
      rw [this]; positivity
    have hf1 : 0 < t0 + t1 + t2 + t3 := by
      rw [ht0_eq]
      have : -(e3 - e1) / (e2 - 1) + t1 + t2 + t3 = (e1 * e2 - e3) / (e2 - 1) := by
        field_simp [hne]; dsimp only [e1, e2, e3]; ring
      rw [this]
      exact div_pos he123 (by linarith)
    have hf2 : 0 < (u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3 := by
      rw [ht0_eq]
      have hdenom : 0 < e2 * (e2 - 1) := mul_pos he2_pos (by linarith)
      have hsos :
          ((u1 + u2 + u3) ^ 2 * (-(e3 - e1) / (e2 - 1)) + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3) *
            (e2 * (e2 - 1)) =
          (e2 - 1) * (t3 * (u1 * t1 - u2 * t2) ^ 2 + t1 * (u2 * t2 - u3 * t3) ^ 2 +
            t2 * (u3 * t3 - u1 * t1) ^ 2) + (u1 + u2 + u3) ^ 2 * (e1 * e2 - e3) := by
        field_simp [hne]; dsimp only [e1, e2, e3]; ring
      have hrhs : 0 < (e2 - 1) * (t3 * (u1 * t1 - u2 * t2) ^ 2 + t1 * (u2 * t2 - u3 * t3) ^ 2 +
            t2 * (u3 * t3 - u1 * t1) ^ 2) + (u1 + u2 + u3) ^ 2 * (e1 * e2 - e3) := by
        have h1' : 0 ≤ (e2 - 1) * (t3 * (u1 * t1 - u2 * t2) ^ 2 + t1 * (u2 * t2 - u3 * t3) ^ 2 +
            t2 * (u3 * t3 - u1 * t1) ^ 2) := by
          have : 0 < e2 - 1 := by linarith
          positivity
        have h2' : 0 < (u1 + u2 + u3) ^ 2 * (e1 * e2 - e3) := by positivity
        linarith
      have hmul_pos : 0 < ((u1 + u2 + u3) ^ 2 * (-(e3 - e1) / (e2 - 1)) +
          u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3) * (e2 * (e2 - 1)) := by
        rw [hsos]; exact hrhs
      exact pos_of_mul_pos_left hmul_pos (le_of_lt hdenom)
    exact le_of_lt (mul_pos hf1 hf2)

lemma delta4_pos_one_neg {g0 g1 g2 g3 e0 e1 e2 e3 : ℝ}
    (hg0 : 0 < g0) (hg1 : 0 < g1) (hg2 : 0 < g2) (hg3 : 0 < g3)
    (hsum : e0 + e1 + e2 + e3 = 0)
    (hc0 : 𝒜        e0 < 0) (hc1 : 0 < 𝒜        e1) (hc2 : 0 < 𝒜        e2) (hc3 : 0 < 𝒜        e3)
    (hdet : g1 * 𝒜        e1 * (g2 * 𝒜        e2) * (g3 * 𝒜        e3) +
            g0 * 𝒜        e0 * (g2 * 𝒜        e2) * (g3 * 𝒜        e3) +
            g0 * 𝒜        e0 * (g1 * 𝒜        e1) * (g3 * 𝒜        e3) +
            g0 * 𝒜        e0 * (g1 * 𝒜        e1) * (g2 * 𝒜        e2) = 0) :
    let w0 := g0 * 𝒜        e0; let w1 := g1 * 𝒜        e1
    let w2 := g2 * 𝒜        e2; let w3 := g3 * 𝒜        e3
    let s0 := g0 * 𝒞        e0; let s1 := g1 * 𝒞        e1
    let s2 := g2 * 𝒞        e2; let s3 := g3 * 𝒞        e3
    0 ≤ (-4 * s0 * (w1 * w2 + w1 * w3 + w2 * w3)) *
          (-4 * (s0 * w1 * w2 + s0 * w1 * w3 + s0 * w2 * w3 - s1 * w2 * w3 - s2 * w1 * w3 - s3 * w1 * w2)) +
        (-4 * s1 * (w0 * w2 + w0 * w3 + w2 * w3)) *
          (4 * (s0 * w2 * w3 - s1 * w0 * w2 - s1 * w0 * w3 - s1 * w2 * w3 + s2 * w0 * w3 + s3 * w0 * w2)) +
        (-4 * s2 * (w0 * w1 + w0 * w3 + w1 * w3)) *
          (4 * (s0 * w1 * w3 + s1 * w0 * w3 - s2 * w0 * w1 - s2 * w0 * w3 - s2 * w1 * w3 + s3 * w0 * w1)) +
        (-4 * s3 * (w0 * w1 + w0 * w2 + w1 * w2)) *
          (4 * (s0 * w1 * w2 + s1 * w0 * w2 + s2 * w0 * w1 - s3 * w0 * w1 - s3 * w0 * w2 - s3 * w1 * w2)) := by
  intro w0 w1 w2 w3 s0 s1 s2 s3
  have hw0 : w0 < 0 := mul_neg_of_pos_of_neg hg0 hc0
  have hw1 : 0 < w1 := mul_pos hg1 hc1
  have hw2 : 0 < w2 := mul_pos hg2 hc2
  have hw3 : 0 < w3 := mul_pos hg3 hc3
  have hc0_ne : 𝒜        e0 ≠ 0 := ne_of_lt hc0
  have hc1_ne : 𝒜        e1 ≠ 0 := ne_of_gt hc1
  have hc2_ne : 𝒜        e2 ≠ 0 := ne_of_gt hc2
  have hc3_ne : 𝒜        e3 ≠ 0 := ne_of_gt hc3
  let t0 := 𝒞        e0 / 𝒜        e0
  let t1 := 𝒞        e1 / 𝒜        e1
  let t2 := 𝒞        e2 / 𝒜        e2
  let t3 := 𝒞        e3 / 𝒜        e3
  let u1 := 1 / w1; let u2 := 1 / w2; let u3 := 1 / w3
  have hu1 : 0 < u1 := one_div_pos.mpr hw1
  have hu2 : 0 < u2 := one_div_pos.mpr hw2
  have hu3 : 0 < u3 := one_div_pos.mpr hw3
  have hfactor :
      (-4 * s0 * (w1 * w2 + w1 * w3 + w2 * w3)) *
        (-4 * (s0 * w1 * w2 + s0 * w1 * w3 + s0 * w2 * w3 - s1 * w2 * w3 - s2 * w1 * w3 - s3 * w1 * w2)) +
      (-4 * s1 * (w0 * w2 + w0 * w3 + w2 * w3)) *
        (4 * (s0 * w2 * w3 - s1 * w0 * w2 - s1 * w0 * w3 - s1 * w2 * w3 + s2 * w0 * w3 + s3 * w0 * w2)) +
      (-4 * s2 * (w0 * w1 + w0 * w3 + w1 * w3)) *
        (4 * (s0 * w1 * w3 + s1 * w0 * w3 - s2 * w0 * w1 - s2 * w0 * w3 - s2 * w1 * w3 + s3 * w0 * w1)) +
      (-4 * s3 * (w0 * w1 + w0 * w2 + w1 * w2)) *
        (4 * (s0 * w1 * w2 + s1 * w0 * w2 + s2 * w0 * w1 - s3 * w0 * w1 - s3 * w0 * w2 - s3 * w1 * w2)) =
      16 * (w0 * w1 * w2 * w3) ^ 2 * (t0 + t1 + t2 + t3) *
        ((u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3) := by
    have hs0 : s0 = w0 * t0 := by simp only [s0, w0, t0]; field_simp [hc0_ne]
    have hs1 : s1 = w1 * t1 := by simp only [s1, w1, t1]; field_simp [hc1_ne]
    have hs2 : s2 = w2 * t2 := by simp only [s2, w2, t2]; field_simp [hc2_ne]
    have hs3 : s3 = w3 * t3 := by simp only [s3, w3, t3]; field_simp [hc3_ne]
    have hden_pos : 0 < w2 * w3 + w1 * w3 + w1 * w2 := by positivity
    have hw0_eq : w0 = -(w1 * w2 * w3) / (w2 * w3 + w1 * w3 + w1 * w2) := by
      rw [eq_div_iff (ne_of_gt hden_pos)]
      change w1 * w2 * w3 + w0 * w2 * w3 + w0 * w1 * w3 + w0 * w1 * w2 = 0 at hdet
      linarith
    rw [hs0, hs1, hs2, hs3, hw0_eq]
    dsimp only [u1, u2, u3]
    field_simp [ne_of_gt hden_pos, ne_of_gt hw1, ne_of_gt hw2, ne_of_gt hw3]
    ring
  rw [hfactor]
  obtain ⟨a1, ha1, k1, hk1⟩ := cos_pos_exists_mem_Ioo hc1
  obtain ⟨a2, ha2, k2, hk2⟩ := cos_pos_exists_mem_Ioo hc2
  obtain ⟨a3, ha3, k3, hk3⟩ := cos_pos_exists_mem_Ioo hc3
  have ht1 : t1 = 𝒞        a1 / 𝒜        a1 := by
    simp [t1, hk1, 𝒲                          , 𝒬                          ]
  have ht2 : t2 = 𝒞        a2 / 𝒜        a2 := by
    simp [t2, hk2, 𝒲                          , 𝒬                          ]
  have ht3 : t3 = 𝒞        a3 / 𝒜        a3 := by
    simp [t3, hk3, 𝒲                          , 𝒬                          ]
  have he0_eq : e0 = -(a1 + a2 + a3) + (-(k1 + k2 + k3) : ℤ) * (2 * Real.pi) := by
    push_cast; linarith
  have hcS : 𝒜        (a1 + a2 + a3) < 0 := by
    rw [he0_eq, 𝒬                          , 𝓍           ] at hc0; exact hc0
  have ht0 : t0 = -(𝒞        (a1 + a2 + a3) / 𝒜        (a1 + a2 + a3)) := by
    simp only [t0, he0_eq, 𝒲                          , 𝒬                          ,
               𝓐           , 𝓍           ]
    ring
  have hprod_nonneg : 0 ≤ (t0 + t1 + t2 + t3) *
      ((u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3) := by
    by_cases hS : 0 ≤ a1 + a2 + a3
    · have hS_lo : Real.pi / 2 < a1 + a2 + a3 := by
        by_contra hle; push Not at hle
        linarith [𝓀                          (x := a1 + a2 + a3) ⟨by linarith [𝓁          ], hle⟩]
      have hS_hi : a1 + a2 + a3 < 3 * Real.pi / 2 := by linarith [ha1.2, ha2.2, ha3.2]
      rw [ht0, ht1, ht2, ht3]
      exact trig_prod_pos_n4_posS ha1 ha2 ha3 hS_lo hS_hi hu1 hu2 hu3
    · push Not at hS
      have hS_neg : Real.pi / 2 < (-a1) + (-a2) + (-a3) := by
        by_contra hle; push Not at hle
        linarith [𝓀                          (x := a1 + a2 + a3) ⟨by linarith, by linarith [𝓁          ]⟩]
      have hS_hi : (-a1) + (-a2) + (-a3) < 3 * Real.pi / 2 := by linarith [ha1.1, ha2.1, ha3.1]
      have hna1 : -a1 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ha1.2], by linarith [ha1.1]⟩
      have hna2 : -a2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ha2.2], by linarith [ha2.1]⟩
      have hna3 : -a3 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ha3.2], by linarith [ha3.1]⟩
      have hpos := trig_prod_pos_n4_posS hna1 hna2 hna3 hS_neg hS_hi hu1 hu2 hu3
      have heq_neg :
          (t0 + t1 + t2 + t3) *
            ((u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3) =
          (-(𝒞        (-a1 + -a2 + -a3) / 𝒜        (-a1 + -a2 + -a3)) +
            𝒞        (-a1) / 𝒜        (-a1) + 𝒞        (-a2) / 𝒜        (-a2) +
            𝒞        (-a3) / 𝒜        (-a3)) *
          ((u1 + u2 + u3) ^ 2 * (-(𝒞        (-a1 + -a2 + -a3) / 𝒜        (-a1 + -a2 + -a3))) +
            u1 ^ 2 * (𝒞        (-a1) / 𝒜        (-a1)) +
            u2 ^ 2 * (𝒞        (-a2) / 𝒜        (-a2)) +
            u3 ^ 2 * (𝒞        (-a3) / 𝒜        (-a3))) := by
        rw [ht0, ht1, ht2, ht3]
        have hsum_neg : -a1 + -a2 + -a3 = -(a1 + a2 + a3) := by ring
        rw [hsum_neg]
        simp only [𝓐           , 𝓍           ]
        ring
      rw [heq_neg]; exact hpos
  have hpref : 0 ≤ 16 * (w0 * w1 * w2 * w3) ^ 2 := by positivity
  calc 16 * (w0 * w1 * w2 * w3) ^ 2 * (t0 + t1 + t2 + t3) *
        ((u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3)
      = (16 * (w0 * w1 * w2 * w3) ^ 2) *
          ((t0 + t1 + t2 + t3) *
            ((u1 + u2 + u3) ^ 2 * t0 + u1 ^ 2 * t1 + u2 ^ 2 * t2 + u3 ^ 2 * t3)) := by ring
    _ ≥ 0 := mul_nonneg hpref hprod_nonneg

-- === 5. Fast pure-variable boundary lemmas & main Part 3 Theorem ===

lemma delta3_nonneg_all_nonneg {w0 w1 w2 s0 s1 s2 : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (hdet : w1 * w2 + w0 * w2 + w0 * w1 = 0) :
    0 ≤ (-3 * s0 * (w1 + w2)) * (-3 * (s0 * w1 + s0 * w2 - s1 * w2 - s2 * w1)) +
        (-3 * s1 * (w0 + w2)) * (3 * (s0 * w2 - s1 * w0 - s1 * w2 + s2 * w0)) +
        (-3 * s2 * (w0 + w1)) * (3 * (s0 * w1 + s1 * w0 - s2 * w0 - s2 * w1)) := by
  have := sq_nonneg (w2 * (s0 - s1)); have := sq_nonneg (w1 * (s0 - s2))
  have := sq_nonneg (w0 * (s1 - s2))
  rcases h0.eq_or_lt with rfl | h0 <;> rcases h1.eq_or_lt with rfl | h1 <;>
    rcases h2.eq_or_lt with rfl | h2 <;>
    first | exact absurd hdet (ne_of_gt (by positivity)) | linarith

lemma delta4_nonneg_all_nonneg {w0 w1 w2 w3 s0 s1 s2 s3 : ℝ}
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hdet : w1 * w2 * w3 + w0 * w2 * w3 + w0 * w1 * w3 + w0 * w1 * w2 = 0) :
    0 ≤ (-4 * s0 * (w1 * w2 + w1 * w3 + w2 * w3)) *
          (-4 * (s0 * w1 * w2 + s0 * w1 * w3 + s0 * w2 * w3 - s1 * w2 * w3 - s2 * w1 * w3 - s3 * w1 * w2)) +
        (-4 * s1 * (w0 * w2 + w0 * w3 + w2 * w3)) *
          (4 * (s0 * w2 * w3 - s1 * w0 * w2 - s1 * w0 * w3 - s1 * w2 * w3 + s2 * w0 * w3 + s3 * w0 * w2)) +
        (-4 * s2 * (w0 * w1 + w0 * w3 + w1 * w3)) *
          (4 * (s0 * w1 * w3 + s1 * w0 * w3 - s2 * w0 * w1 - s2 * w0 * w3 - s2 * w1 * w3 + s3 * w0 * w1)) +
        (-4 * s3 * (w0 * w1 + w0 * w2 + w1 * w2)) *
          (4 * (s0 * w1 * w2 + s1 * w0 * w2 + s2 * w0 * w1 - s3 * w0 * w1 - s3 * w0 * w2 - s3 * w1 * w2)) := by
  have := sq_nonneg (w2 * w3 * (s0 - s1)); have := sq_nonneg (w1 * w3 * (s0 - s2))
  have := sq_nonneg (w1 * w2 * (s0 - s3)); have := sq_nonneg (w0 * w3 * (s1 - s2))
  have := sq_nonneg (w0 * w2 * (s1 - s3)); have := sq_nonneg (w0 * w1 * (s2 - s3))
  rcases h0.eq_or_lt with rfl | h0 <;> rcases h1.eq_or_lt with rfl | h1 <;>
    rcases h2.eq_or_lt with rfl | h2 <;> rcases h3.eq_or_lt with rfl | h3 <;>
    first | exact absurd hdet (ne_of_gt (by positivity)) | linarith

lemma sharpness_n3 {P : Matrix (Fin 2) (Fin 3) ℝ} (hP : IsOrthoProj 3 P)
    (θ γ : Fin 3 → ℝ) (hγ : ∀ i, 0 < γ i)
    (hdet : detRed P θ γ = 0)
    (hpsd : ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i, x i * (jacMat θ γ).mulVec x i) :
    0 ≤ delta P θ γ := by
  let w := fun i : Fin 3 => γ i * 𝒜        (eta θ i)
  have hpair : ∀ x : Fin 3 → ℝ,
      0 ≤ w 0 * (x 1 - x 0) ^ 2 + w 1 * (x 2 - x 1) ^ 2 + w 2 * (x 0 - x 2) ^ 2 := by
    intro x
    have h := hpsd x
    rw [quadForm_jacMat, Fin.sum_univ_three] at h
    simpa [w, nextIdx] using h
  have h01 : 0 ≤ w 0 + w 1 := by
    have := hpair ![0, 1, 0]; simp at this; linarith
  have h12 : 0 ≤ w 1 + w 2 := by
    have := hpair ![0, 0, 1]; simp at this; linarith
  have h02 : 0 ≤ w 0 + w 2 := by
    have := hpair ![1, 0, 0]; simp at this; linarith
  have hdet' : w 1 * w 2 + w 0 * w 2 + w 0 * w 1 = 0 := by
    rw [detRed_n3 hP θ γ] at hdet; linarith
  have hsum_eta : eta θ 0 + eta θ 1 + eta θ 2 = 0 := by
    have h0 : eta θ 0 = θ 1 - θ 0 := rfl
    have h1 : eta θ 1 = θ 2 - θ 1 := rfl
    have h2 : eta θ 2 = θ 0 - θ 2 := rfl
    rw [h0, h1, h2]; ring
  rw [delta_n3_formula hP θ γ]
  by_cases h0 : w 0 < 0
  · have hw1 : 0 < w 1 := by linarith
    have hw2 : 0 < w 2 := by linarith
    exact delta3_pos_one_neg (hγ 0) (hγ 1) (hγ 2) hsum_eta
      (by nlinarith [hγ 0]) (by nlinarith [hγ 1]) (by nlinarith [hγ 2]) hdet'
  · by_cases h1 : w 1 < 0
    · have hw0 : 0 < w 0 := by linarith
      have hw2 : 0 < w 2 := by linarith
      have h := delta3_pos_one_neg (e0 := eta θ 1) (e1 := eta θ 2) (e2 := eta θ 0)
        (hγ 1) (hγ 2) (hγ 0) (by linarith)
        (by nlinarith [hγ 1]) (by nlinarith [hγ 2]) (by nlinarith [hγ 0]) (by linarith)
      convert h using 1; ring
    · by_cases h2 : w 2 < 0
      · have hw0 : 0 < w 0 := by linarith
        have hw1 : 0 < w 1 := by linarith
        have h := delta3_pos_one_neg (e0 := eta θ 2) (e1 := eta θ 0) (e2 := eta θ 1)
          (hγ 2) (hγ 0) (hγ 1) (by linarith)
          (by nlinarith [hγ 2]) (by nlinarith [hγ 0]) (by nlinarith [hγ 1]) (by linarith)
        convert h using 1; ring
      · push Not at h0 h1 h2
        exact delta3_nonneg_all_nonneg h0 h1 h2 hdet'

lemma sharpness_n4 {P : Matrix (Fin 3) (Fin 4) ℝ} (hP : IsOrthoProj 4 P)
    (θ γ : Fin 4 → ℝ) (hγ : ∀ i, 0 < γ i)
    (hdet : detRed P θ γ = 0)
    (hpsd : ∀ x : Fin 4 → ℝ, 0 ≤ ∑ i, x i * (jacMat θ γ).mulVec x i) :
    0 ≤ delta P θ γ := by
  let w := fun i : Fin 4 => γ i * 𝒜        (eta θ i)
  have hpair : ∀ x : Fin 4 → ℝ,
      0 ≤ w 0 * (x 1 - x 0) ^ 2 + w 1 * (x 2 - x 1) ^ 2 +
          w 2 * (x 3 - x 2) ^ 2 + w 3 * (x 0 - x 3) ^ 2 := by
    intro x
    have h := hpsd x
    rw [quadForm_jacMat, Fin.sum_univ_four] at h
    simpa [w, nextIdx] using h
  have h01 : 0 ≤ w 0 + w 1 := by have := hpair ![0, 1, 0, 0]; simp at this; linarith
  have h12 : 0 ≤ w 1 + w 2 := by have := hpair ![0, 0, 1, 0]; simp at this; linarith
  have h23 : 0 ≤ w 2 + w 3 := by have := hpair ![0, 0, 0, 1]; simp at this; linarith
  have h03 : 0 ≤ w 0 + w 3 := by have := hpair ![1, 0, 0, 0]; simp at this; linarith
  have h13 : 0 ≤ w 1 + w 3 := by have := hpair ![1, 1, 0, 0]; simp at this; linarith
  have h02 : 0 ≤ w 0 + w 2 := by have := hpair ![0, 1, 1, 0]; simp at this; linarith
  have hdet' : w 1 * w 2 * w 3 + w 0 * w 2 * w 3 + w 0 * w 1 * w 3 + w 0 * w 1 * w 2 = 0 := by
    rw [detRed_n4 hP θ γ] at hdet; linarith
  have hsum_eta : eta θ 0 + eta θ 1 + eta θ 2 + eta θ 3 = 0 := by
    have h0 : eta θ 0 = θ 1 - θ 0 := rfl
    have h1 : eta θ 1 = θ 2 - θ 1 := rfl
    have h2 : eta θ 2 = θ 3 - θ 2 := rfl
    have h3 : eta θ 3 = θ 0 - θ 3 := rfl
    rw [h0, h1, h2, h3]; ring
  rw [delta_n4_formula hP θ γ]
  by_cases h0 : w 0 < 0
  · have hw1 : 0 < w 1 := by linarith
    have hw2 : 0 < w 2 := by linarith
    have hw3 : 0 < w 3 := by linarith
    exact delta4_pos_one_neg (hγ 0) (hγ 1) (hγ 2) (hγ 3) hsum_eta
      (by nlinarith [hγ 0]) (by nlinarith [hγ 1]) (by nlinarith [hγ 2]) (by nlinarith [hγ 3]) hdet'
  · by_cases h1 : w 1 < 0
    · have hw0 : 0 < w 0 := by linarith
      have hw2 : 0 < w 2 := by linarith
      have hw3 : 0 < w 3 := by linarith
      have h := delta4_pos_one_neg (e0 := eta θ 1) (e1 := eta θ 0) (e2 := eta θ 2) (e3 := eta θ 3)
        (hγ 1) (hγ 0) (hγ 2) (hγ 3) (by linarith)
        (by nlinarith [hγ 1]) (by nlinarith [hγ 0]) (by nlinarith [hγ 2]) (by nlinarith [hγ 3])
        (by linarith)
      convert h using 1; ring
    · by_cases h2 : w 2 < 0
      · have hw0 : 0 < w 0 := by linarith
        have hw1 : 0 < w 1 := by linarith
        have hw3 : 0 < w 3 := by linarith
        have h := delta4_pos_one_neg (e0 := eta θ 2) (e1 := eta θ 0) (e2 := eta θ 1) (e3 := eta θ 3)
          (hγ 2) (hγ 0) (hγ 1) (hγ 3) (by linarith)
          (by nlinarith [hγ 2]) (by nlinarith [hγ 0]) (by nlinarith [hγ 1]) (by nlinarith [hγ 3])
          (by linarith)
        convert h using 1; ring
      · by_cases h3 : w 3 < 0
        · have hw0 : 0 < w 0 := by linarith
          have hw1 : 0 < w 1 := by linarith
          have hw2 : 0 < w 2 := by linarith
          have h := delta4_pos_one_neg (e0 := eta θ 3) (e1 := eta θ 0) (e2 := eta θ 1) (e3 := eta θ 2)
            (hγ 3) (hγ 0) (hγ 1) (hγ 2) (by linarith)
            (by nlinarith [hγ 3]) (by nlinarith [hγ 0]) (by nlinarith [hγ 1]) (by nlinarith [hγ 2])
            (by linarith)
          convert h using 1; ring
        · push Not at h0 h1 h2 h3
          exact delta4_nonneg_all_nonneg h0 h1 h2 h3 hdet'

theorem part3_sharpness_n3_n4 :
    ∀ (n : ℕ), n = 3 ∨ n = 4 →
      ∀ (P : Matrix (Fin (n - 1)) (Fin n) ℝ), IsOrthoProj n P →
      ∀ (θ γ : Fin n → ℝ), (∀ i, 0 < γ i) →
        detRed P θ γ = 0 →
        (∀ x : Fin n → ℝ, 0 ≤ ∑ i, x i * (jacMat θ γ).mulVec x i) →
        0 ≤ delta P θ γ := by
  rintro n (rfl | rfl) P hP θ γ hγ hdet hpsd
  · exact sharpness_n3 hP θ γ hγ hdet hpsd
  · exact sharpness_n4 hP θ γ hγ hdet hpsd

end OMAProof_arxiv_2001_11011

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_11011.main :=
  ⟨OMAProof_arxiv_2001_11011.part1_generic_local_subcritical,
   OMAProof_arxiv_2001_11011.part2_ell_ne_zero,
   OMAProof_arxiv_2001_11011.part3_sharpness_n3_n4⟩
