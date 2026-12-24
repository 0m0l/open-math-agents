import OMAStatements.S_mo_455553
import Mathlib

/-!
# The Chern integral criterion and the first nonflat dimension
Source: https://mathoverflow.net/questions/455553
Credit: @Cameron-Lyons

Expand the two wedge contractions in a unitary frame. Projection onto
the constant-curvature model gives the sharp upper bound. A product
with one variable scale realizes the target exactly by continuity.
For the geometric conventions see also Ping Li, arXiv:1403.2147, §3.
-/

namespace OMA.S_mo_455553

open Filter Set Function MeasureTheory
open scoped Topology BigOperators Real ComplexConjugate

noncomputable section

/-! ## Chern–Weil contraction in complex components -/

section

variable {ι : Type} [Fintype ι] {R : Tensor ι}

lemma ric_hermitian (h : kaehler R) (i j : ι) : conj (ric R i j) = ric R j i := by
  unfold ric
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => (h i j k k).1

lemma scalar_trace (h : kaehler R) : (↑(scalar R) : ℂ) = ∑ i, ric R i i := by
  apply Complex.conj_eq_iff_re.mp
  simp [map_sum,ric_hermitian h]

lemma contract_ric (h : kaehler R) :
    (∑ i, ∑ j, ric R i j * ric R j i) = (↑(ricSq R) : ℂ) := by
  simp only [ricSq,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← ric_hermitian h i j,Complex.mul_conj]

lemma contract_rm (h : kaehler R) :
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * R j i l k) = (↑(rmSq R) : ℂ) := by
  simp only [rmSq,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← (h i j k l).1,Complex.mul_conj]

lemma contraction (h : kaehler R) :
    chern R = scalar R^2 - 2*ricSq R + rmSq R := by
  have he : (∑ i, ∑ j, wedge (R i j) (R j i)) = (↑(ricSq R) : ℂ) - ↑(rmSq R) := by
    simp only [wedge,Finset.sum_sub_distrib]
    rw [contract_rm h]
    exact congrArg (fun z : ℂ => z - (rmSq R:ℂ)) (contract_ric h)
  unfold chern
  rw [he,wedge,contract_ric h,← scalar_trace h]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma rm_nonneg (R : Tensor ι) : 0 ≤ rmSq R :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma flat (hz : rmSq R = 0) : R = 0 := by
  funext i j k l
  unfold rmSq at hz
  have step {f : ι → ℝ} (hf : ∀ a, 0 ≤ f a) (x : ι) (hs : ∑ i, f i = 0) : f x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hf a)).mp hs x (Finset.mem_univ _)
  have h₁ := step (fun _ => by repeat' first | apply Finset.sum_nonneg; intro _ _ | exact Complex.normSq_nonneg _) i hz
  have h₂ := step (fun _ => by repeat' first | apply Finset.sum_nonneg; intro _ _ | exact Complex.normSq_nonneg _) j h₁
  have h₃ := step (fun _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) k h₂
  exact Complex.normSq_eq_zero.mp (step (fun _ => Complex.normSq_nonneg _) l h₃)

end

/-! ## Complex space forms -/

section

variable {ι : Type} [DecidableEq ι]

lemma space_kaehler (ι : Type) [DecidableEq ι] (a : ℝ) : kaehler (spaceForm ι a) := by
  intro i j k l
  simp [spaceForm,apply_ite (starRingEnd ℂ),eq_comm,and_comm,add_comm]

variable [Fintype ι]

lemma ric_space (a : ℝ) (i j : ι) :
    ric (spaceForm ι a) i j =
      if i = j then (((Fintype.card ι : ℂ) + 1) * a) else 0 := by
  classical
  simp only [ric,spaceForm,Finset.sum_add_distrib,eq_self, and_true]
  simp [ite_and,Finset.sum_ite_irrel,eq_comm]
  split <;> ring

lemma scalar_space (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℝ) :
    scalar (spaceForm ι a) = (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)+1)*a := by
  simp [scalar,ric_space,Complex.mul_re]
  ring

lemma ricSq_space (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℝ) :
    ricSq (spaceForm ι a) = (Fintype.card ι:ℝ)*(((Fintype.card ι:ℝ)+1)*a)^2 := by
  have he : (Fintype.card ι:ℂ) + 1 = ↑((Fintype.card ι:ℝ)+1) := by push_cast; rfl
  simp only [ricSq,ric_space,he,← Complex.ofReal_mul,apply_ite Complex.normSq,
    Complex.normSq_ofReal,map_zero]
  simp [sq]

end

/-! ## Trace against the space form tensor -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Tensor ι}

def weight (i j k l : ι) : ℝ :=
  (if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)

lemma project (h : kaehler R) :
    (∑ i, ∑ j, ∑ k, ∑ l, (R i j k l).re * weight i j k l) = 2 * scalar R := by
  simp only [weight,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib]
  rw [two_mul]
  congr 1
  · simp [ite_and,Finset.sum_ite_irrel,scalar,ric,Complex.re_sum]
  · simp [ite_and,scalar,ric,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg Complex.re (h i j j i).2.1

omit [Fintype ι] in
lemma space_weight (a : ℝ) (i j k l : ι) :
    spaceForm ι a i j k l = ↑(a * weight i j k l) := by
  unfold spaceForm weight
  simp only [mul_add,mul_ite,mul_one,mul_zero,Complex.ofReal_add]
  split_ifs <;> simp

lemma weight_sq (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ∑ j, ∑ k, ∑ l, weight i j k l ^ 2) =
      2 * Fintype.card ι * ((Fintype.card ι:ℝ)+1) := by
  have he := project (space_kaehler ι 1)
  simp only [scalar_space,space_weight,one_mul,mul_one,Complex.ofReal_re,← sq] at he
  rw [he]
  ring

lemma rmSq_space (ι : Type) [Fintype ι] [DecidableEq ι] (a : ℝ) :
    rmSq (spaceForm ι a) = 2 * Fintype.card ι * ((Fintype.card ι:ℝ)+1)*a^2 := by
  unfold rmSq
  simp only [space_weight,Complex.normSq_ofReal,← sq,mul_pow,← Finset.mul_sum]
  rw [weight_sq,mul_comm]

end

/-! ## Sharp dimension bound -/

section

variable {ι : Type} [Fintype ι] {R : Tensor ι}

lemma sum_projection {I : Type} [Fintype I] (F : I → ℂ) (w : I → ℝ) :
    (∑ a, (F a).re * w a)^2 ≤ (∑ a, Complex.normSq (F a)) * ∑ a, (w a)^2 := by
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => (F a).re) w).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply Finset.sum_le_sum
  intro a _
  rw [Complex.normSq_apply,sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

lemma projection_ric (R : Tensor ι) :
    scalar R ^ 2 ≤ Fintype.card ι * ricSq R := by
  classical
  have he := sum_projection (fun x : ι × ι => ric R x.1 x.2)
    (fun x => if x.1=x.2 then 1 else 0)
  simp only [Fintype.sum_prod_type] at he
  rw [mul_comm]
  simpa [mul_ite,ite_pow,scalar,Complex.re_sum,ricSq] using he

lemma projection_rm (h : kaehler R) :
    2*scalar R ^ 2 ≤ Fintype.card ι * ((Fintype.card ι:ℝ)+1) * rmSq R := by
  classical
  have he := sum_projection (fun x : ι × ι × ι × ι => R x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x => weight x.1 x.2.1 x.2.2.1 x.2.2.2)
  simp only [Fintype.sum_prod_type,project h,weight_sq] at he
  unfold rmSq
  linarith

lemma sharp_bound (hn : 2 ≤ Fintype.card ι) (h : kaehler R) :
    chern R ≤ ((Fintype.card ι:ℝ) * (Fintype.card ι-1:ℝ) / 2) * rmSq R := by
  let n : ℝ := Fintype.card ι
  have hn' : 2 ≤ n := by unfold n; exact_mod_cast hn
  have h₁ := projection_ric R
  have h₂ := projection_rm h
  rw [contraction h]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < n)
  unfold n at *
  linear_combination 2 * h₁ + ((Fintype.card ι:ℝ)-2)/2 * h₂

end

/-! ## Integrated criterion and flatness -/

section

variable {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X} {R : X → Tensor ι}

lemma identity_iff (hk : ∀ x, kaehler (R x))
    (hs : Integrable (fun x => scalar (R x)^2) μ)
    (hr : Integrable (fun x => ricSq (R x)) μ) (ht : Integrable (fun x => rmSq (R x)) μ)
    (c : ℝ) :
    ((∫ x, chern (R x) ∂μ) = c * ∫ x, rmSq (R x) ∂μ) ↔
        (∫ x, scalar (R x)^2 ∂μ) =
          2 * (∫ x, ricSq (R x) ∂μ) + (c-1) * ∫ x, rmSq (R x) ∂μ := by
  simp_rw [fun x => contraction (hk x)]
  rw [integral_add (f:=fun x => scalar (R x)^2 - 2*ricSq (R x)) (hs.sub (hr.const_mul 2)) ht,integral_sub hs (hr.const_mul 2),
    integral_const_mul]
  constructor <;> intro he <;> linarith

lemma constant_lower : 78 < 8*π^2 := by nlinarith [Real.pi_gt_d2]

lemma lower_dimension (hn : 2 ≤ Fintype.card ι) (hk : ∀ x, kaehler (R x))
    (hs : Integrable (fun x => scalar (R x)^2) μ)
    (hr : Integrable (fun x => ricSq (R x)) μ) (ht : Integrable (fun x => rmSq (R x)) μ)
    (h₁ : Fintype.card ι ≤ 13)
    (he : (∫ x, chern (R x) ∂μ) = 8*π^2 * ∫ x, rmSq (R x) ∂μ) :
    ∀ᵐ x ∂μ, R x = 0 := by
  have hi : Integrable (fun x => chern (R x)) μ := by
    simp_rw [fun x => contraction (hk x)]
    exact (hs.sub (hr.const_mul 2)).add ht
  have hb : (Fintype.card ι:ℝ) * (Fintype.card ι-1:ℝ) / 2 ≤ 78 := by
    have hu : (Fintype.card ι:ℝ) ≤ 13 := by exact_mod_cast h₁
    nlinarith [show 0 ≤ (Fintype.card ι:ℝ) by positivity]
  have hu := integral_mono hi (ht.const_mul 78)
    (fun x => (sharp_bound hn (hk x)).trans (mul_le_mul_of_nonneg_right hb (rm_nonneg _)))
  rw [he,integral_const_mul] at hu
  have hz : (∫ x, rmSq (R x) ∂μ) = 0 := by
    have hp : 0 ≤ ∫ x, rmSq (R x) ∂μ := integral_nonneg fun _ => rm_nonneg _
    by_contra h
    exact (mul_lt_mul_of_pos_right constant_lower (hp.lt_of_ne (Ne.symm h))).not_ge hu
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => rm_nonneg _) ht).mp hz]
    with x hx using flat hx

end

/-! ## Products of curvature tensors -/

section

variable {ι κ : Type} {P : Tensor ι} {Q : Tensor κ}

lemma kaehler_product (hp : kaehler P) (hq : kaehler Q) : kaehler (product P Q) := by
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l <;> simp [product]
  · exact hp _ _ _ _
  · exact hq _ _ _ _

variable [Fintype ι] [Fintype κ]

lemma product_LL (P : Tensor ι) (Q : Tensor κ) (i j : ι) :
    ric (product P Q) (.inl i) (.inl j) = ric P i j := by
  simp [ric,Fintype.sum_sum_type,product]

lemma product_RR (P : Tensor ι) (Q : Tensor κ) (i j : κ) :
    ric (product P Q) (.inr i) (.inr j) = ric Q i j := by
  simp [ric,Fintype.sum_sum_type,product]

lemma product_scalar (P : Tensor ι) (Q : Tensor κ) :
    scalar (product P Q) = scalar P + scalar Q := by
  simp [scalar,Fintype.sum_sum_type,product_LL,product_RR]

lemma product_ricSq (P : Tensor ι) (Q : Tensor κ) :
    ricSq (product P Q) = ricSq P + ricSq Q := by
  simp [ricSq,ric,Fintype.sum_sum_type,product]

lemma product_rmSq (P : Tensor ι) (Q : Tensor κ) :
    rmSq (product P Q) = rmSq P + rmSq Q := by
  simp [rmSq,Fintype.sum_sum_type,product]

end

/-! ## Einstein failure and a non-Einstein example in dimension fourteen -/

lemma model2 : let R := spaceForm (Fin 2) 1
    kaehler R ∧ einstein R ∧ chern R ≠ 8*π^2 * rmSq R := by
  have hk := space_kaehler (Fin 2) 1
  refine ⟨hk, ⟨3, ?_⟩,?_⟩
  · intro i j
    rw [ric_space]
    norm_num
  · rw [contraction hk,scalar_space,ricSq_space,rmSq_space]
    norm_num
    linarith [constant_lower]

lemma example_kaehler (t : ℝ) : kaehler (example14 t) :=
  kaehler_product (space_kaehler _ _) (space_kaehler _ _)

lemma example_not {t : ℝ} (ht : t < 1) : ¬einstein (example14 t) := by
  rintro ⟨a,ha⟩
  have h₁ := ha (.inl 0) (.inl 0)
  have h₂ := ha (.inr 0) (.inr 0)
  unfold example14 at h₁ h₂
  rw [product_LL,ric_space] at h₁
  rw [product_RR,ric_space] at h₂
  norm_num at h₁ h₂
  have h : (t : ℂ) = 1 := by linear_combination h₂ - h₁
  exact ht.ne (by exact_mod_cast h)

lemma ex_sq (t : ℝ) : rmSq (example14 t) = 13/7+t^2 := by
  unfold example14
  rw [product_rmSq,rmSq_space,rmSq_space]
  norm_num
  ring

lemma ex_c (t : ℝ) : chern (example14 t) = 1014/7+26*t := by
  rw [contraction (example_kaehler t),ex_sq]
  unfold example14
  rw [product_scalar,product_ricSq,scalar_space,scalar_space,ricSq_space,ricSq_space]
  norm_num
  ring

/-! ## Existence of an exact scale -/

lemma model14 : ∃ t ∈ Set.Ioo (0:ℝ) 1,
    let R := example14 t
    kaehler R ∧ ¬einstein R ∧ 0 < rmSq R ∧ chern R = 8*π^2 * rmSq R := by
  let F (t : ℝ) := 1014/7+26*t-8*π^2*(13/7+t^2)
  have hn : F 0 < 0 := by unfold F; linarith [constant_lower]
  have hu : 8*π^2 < 79 := by nlinarith [Real.pi_lt_d4,Real.pi_pos]
  have hp : 0 < F (1/6) := by unfold F; linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/6)
    (show Continuous F by fun_prop).continuousOn
    (show (0:ℝ) ∈ Set.Icc (F 0) (F (1/6)) from ⟨hn.le,hp.le⟩)
  have ht₁ : t < 1 := ht.2.trans_lt (by norm_num)
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; exact hn.ne he)
  refine ⟨t,⟨ht₀,ht₁⟩,example_kaehler t,example_not ht₁,?_,?_⟩
  · rw [ex_sq]
    positivity
  · rw [ex_c,ex_sq]
    exact sub_eq_zero.mp he

end

end OMA.S_mo_455553

open OMA.S_mo_455553

theorem OMA.solution : type_of% @OMA.S_mo_455553.main := by
  refine ⟨?_,model2,model14⟩
  intro ι X _ _ μ R hn hk hs hr ht
  exact ⟨identity_iff hk hs hr ht,lower_dimension hn hk hs hr ht⟩
