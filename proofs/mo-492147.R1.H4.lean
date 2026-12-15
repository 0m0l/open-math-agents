import OMAReductions.R_mo_492147_R1
import Mathlib

-- Proof of mo-492147.R1.H3 (degree-5 modular equation for the level-26 eta quotient)

open Complex Function ModularGroup ModularForm Matrix.SpecialLinearGroup
  CongruenceSubgroup Filter
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups ModularForm Manifold

namespace Mo492147R1H4Proof

noncomputable section

/-! ### Section 1: Complex level-26 eta quotient, holomorphicity, and real-axis match -/

private def scaleH (k : ℕ) (hk : 0 < k) (z : ℍ) : ℍ :=
  ⟨(k : ℂ) * (z : ℂ), by
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa [Complex.mul_im] using mul_pos hk' z.im_pos⟩

@[simp]
private lemma coe_scaleH (k : ℕ) (hk : 0 < k) (z : ℍ) :
    ((scaleH k hk z : ℍ) : ℂ) = (k : ℂ) * (z : ℂ) := rfl

private lemma scaleH_comp (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (z : ℍ) :
    scaleH a ha (scaleH b hb z) = scaleH (a * b) (Nat.mul_pos ha hb) z := by
  ext
  simp [coe_scaleH, Nat.cast_mul, mul_assoc]

private def eta2 (z : ℍ) : ℂ := ModularForm.eta z ^ 2

private lemma eta2_ne_zero (z : ℍ) : eta2 z ≠ 0 :=
  pow_ne_zero 2 (ModularForm.eta_ne_zero z.2)

private def Afun (z : ℍ) : ℂ :=
  eta2 (scaleH 2 (by decide) z) * eta2 (scaleH 13 (by decide) z) /
    (eta2 z * eta2 (scaleH 26 (by decide) z))

private lemma Afun_ne_zero (z : ℍ) : Afun z ≠ 0 :=
  div_ne_zero (mul_ne_zero (eta2_ne_zero _) (eta2_ne_zero _))
    (mul_ne_zero (eta2_ne_zero _) (eta2_ne_zero _))

private def Jfun (z : ℍ) : ℂ := Afun z - 2 + (Afun z)⁻¹

private def Ffun (z : ℍ) : ℂ :=
  let s := Jfun z + Jfun (scaleH 5 (by decide) z)
  let p := Jfun z * Jfun (scaleH 5 (by decide) z)
  s ^ 6 - 20 * s ^ 5 - 36 * s ^ 4 * p + 150 * s ^ 4 + 20 * s ^ 3 * p ^ 2 + 520 * s ^ 3 * p
    - 500 * s ^ 3 + 20 * s ^ 2 * p ^ 3 + 924 * s ^ 2 * p ^ 2 - 1880 * s ^ 2 * p + 625 * s ^ 2
    + 520 * s * p ^ 3 - 1380 * s * p ^ 2 + 680 * s * p - p ^ 5 + 90 * p ^ 4 - 397 * p ^ 3
    + 540 * p ^ 2 - 196 * p

private lemma differentiableAt_eta2_scale (k : ℕ) (hk : 0 < k) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta ((k : ℂ) * w) ^ 2) z := by
  have hkz : (k : ℂ) * z ∈ upperHalfPlaneSet := by
    have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos hk' hz
  have h1 : DifferentiableAt ℂ ModularForm.eta ((k : ℂ) * z) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hkz
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (k : ℂ) * w) z :=
    differentiableAt_const _ |>.mul differentiableAt_id
  exact (h1.comp z h2).pow 2

private lemma mdifferentiable_Afun : MDiff Afun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let g : ℂ → ℂ := fun w =>
    ModularForm.eta (2 * w) ^ 2 * ModularForm.eta (13 * w) ^ 2 /
      (ModularForm.eta w ^ 2 * ModularForm.eta (26 * w) ^ 2)
  have hEq : upperHalfPlaneSet.EqOn (Afun ∘ ofComplex) g := by
    intro w hw
    simp [g, Afun, eta2, ofComplex_apply_of_im_pos hw, coe_scaleH]
  refine DifferentiableOn.congr (fun w hw => ?_) hEq
  refine DifferentiableAt.differentiableWithinAt ?_
  have h2 := differentiableAt_eta2_scale 2 (by decide) hw
  have h13 := differentiableAt_eta2_scale 13 (by decide) hw
  have h1 : DifferentiableAt ℂ (fun x : ℂ => ModularForm.eta x ^ 2) w :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow 2
  have h26 := differentiableAt_eta2_scale 26 (by decide) hw
  have hden : ModularForm.eta w ^ 2 * ModularForm.eta (26 * w) ^ 2 ≠ 0 := by
    have h26w : (26 : ℂ) * w ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 26) hw
    exact mul_ne_zero (pow_ne_zero 2 (ModularForm.eta_ne_zero hw))
      (pow_ne_zero 2 (ModularForm.eta_ne_zero h26w))
  exact (h2.fun_mul h13).fun_div (h1.fun_mul h26) hden

private lemma mdifferentiable_Jfun : MDiff Jfun := by
  have hinv : MDiff (fun z : ℍ => (Afun z)⁻¹) := by
    have hA := mdifferentiable_Afun
    rw [UpperHalfPlane.mdifferentiable_iff] at hA ⊢
    intro z hz
    exact (hA z hz).inv (Afun_ne_zero _)
  exact (mdifferentiable_Afun.sub mdifferentiable_const).add hinv

private lemma mdifferentiable_Jfun_scale5 : MDiff (fun z : ℍ => Jfun (scaleH 5 (by decide) z)) := by
  have hJ := mdifferentiable_Jfun
  rw [UpperHalfPlane.mdifferentiable_iff] at hJ ⊢
  intro z hz
  have h5z : (5 : ℂ) * z ∈ upperHalfPlaneSet := by
    simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) hz
  have hcomp : DifferentiableAt ℂ ((Jfun ∘ ofComplex) ∘ (fun w : ℂ => (5 : ℂ) * w)) z :=
    (hJ.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds h5z)).comp z
      ((differentiableAt_const _).mul differentiableAt_id)
  refine hcomp.differentiableWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w hw
    have h5w : (5 : ℂ) * w ∈ upperHalfPlaneSet := by
      simpa [upperHalfPlaneSet, Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 5) hw
    have heq : scaleH 5 (by decide) (ofComplex w) = ofComplex ((5 : ℂ) * w) := by
      ext; simp [coe_scaleH, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos h5w]
    simp [Function.comp_def, heq]
  · have heq : scaleH 5 (by decide) (ofComplex z) = ofComplex ((5 : ℂ) * z) := by
      ext; simp [coe_scaleH, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos h5z]
    simp [Function.comp_def, heq]

private lemma mdifferentiable_Ffun : MDiff Ffun := by
  have h1 := mdifferentiable_Jfun
  have h5 := mdifferentiable_Jfun_scale5
  have hs : MDiff (fun z : ℍ => Jfun z + Jfun (scaleH 5 (by decide) z)) := h1.add h5
  have hp : MDiff (fun z : ℍ => Jfun z * Jfun (scaleH 5 (by decide) z)) := h1.mul h5
  have c : ∀ k : ℂ, MDiff (fun _ : ℍ => k) := fun _ => mdifferentiable_const
  have t1 := hs.pow 6
  have t2 := (c 20).mul (hs.pow 5)
  have t3 := ((c 36).mul (hs.pow 4)).mul hp
  have t4 := (c 150).mul (hs.pow 4)
  have t5 := ((c 20).mul (hs.pow 3)).mul (hp.pow 2)
  have t6 := ((c 520).mul (hs.pow 3)).mul hp
  have t7 := (c 500).mul (hs.pow 3)
  have t8 := ((c 20).mul (hs.pow 2)).mul (hp.pow 3)
  have t9 := ((c 924).mul (hs.pow 2)).mul (hp.pow 2)
  have t10 := ((c 1880).mul (hs.pow 2)).mul hp
  have t11 := (c 625).mul (hs.pow 2)
  have t12 := ((c 520).mul hs).mul (hp.pow 3)
  have t13 := ((c 1380).mul hs).mul (hp.pow 2)
  have t14 := ((c 680).mul hs).mul hp
  have t15 := hp.pow 5
  have t16 := (c 90).mul (hp.pow 4)
  have t17 := (c 397).mul (hp.pow 3)
  have t18 := (c 540).mul (hp.pow 2)
  have t19 := (c 196).mul hp
  exact ((((((((((((((((((t1.sub t2).sub t3).add t4).add t5).add t6).sub t7).add t8).add t9).sub t10).add t11).add t12).sub t13).add t14).sub t15).add t16).sub t17).add t18).sub t19)

/-! Infinite product formula for `Afun z` in terms of `q = cexp (2 * π * I * z)` -/

private lemma multipliable_one_add_pow {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ => 1 + q ^ (n + 1) := by
  apply multipliable_one_add_of_summable (f := fun n => q ^ (n + 1))
  simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

private lemma tprod_one_sub_sq_div {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) / (∏' n : ℕ, (1 - q ^ (n + 1))) =
      ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q]
  have hm1 := ModularForm.multipliable_one_sub_pow hq
  have hm2 := ModularForm.multipliable_one_sub_pow hq2
  have hma := multipliable_one_add_pow hq
  have hne : (∏' n : ℕ, (1 - q ^ (n + 1))) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := fun n => -q ^ (n + 1)) (fun n => ?_) ?_
    · intro h
      have h1 : q ^ (n + 1) = 1 := by linear_combination -h
      have h2 : ‖q ^ (n + 1)‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
      linarith
    · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
  rw [div_eq_iff hne]
  rw [← hma.tprod_mul hm1]
  congr 1
  ext n
  ring

private lemma tprod_filter_not_dvd13 {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) / (∏' n : ℕ, (1 + (q ^ 13) ^ (n + 1))) =
      ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
  have hq13 : ‖q ^ 13‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hma := multipliable_one_add_pow hq
  have hma13 := multipliable_one_add_pow hq13
  have hne13 : (∏' n : ℕ, (1 + (q ^ 13) ^ (n + 1))) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := fun n => (q ^ 13) ^ (n + 1)) (fun n => ?_) ?_
    · intro h
      have h1 : (q ^ 13) ^ (n + 1) = -1 := by linear_combination h
      have h2 : ‖(q ^ 13) ^ (n + 1)‖ = 1 := by rw [h1, norm_neg, norm_one]
      rw [norm_pow] at h2
      have h3 : ‖q ^ 13‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq13 (Nat.succ_ne_zero n)
      linarith
    · simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq13)
  have hmf : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) =
        fun n => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hmg : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then q ^ (n + 1) else (0 : ℂ)) =
        fun n => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then q ^ (n + 1) else (0 : ℂ)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hsplit : (∏' n : ℕ, (1 + q ^ (n + 1))) =
      (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1))) *
      (∏' n : ℕ, (if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ))) := by
    rw [← hmf.tprod_mul hmg]
    congr 1; ext n; split_ifs <;> ring
  have h13eq : (∏' n : ℕ, (if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ))) =
      ∏' m : ℕ, (1 + (q ^ 13) ^ (m + 1)) := by
    let e : ℕ → ℕ := fun m => 13 * (m + 1) - 1
    have hinj : Function.Injective e := by
      intro a b hab
      dsimp [e] at hab
      omega
    have hsupp : Function.mulSupport (fun n : ℕ => if 13 ∣ n + 1 then 1 + q ^ (n + 1) else (1 : ℂ)) ⊆
        Set.range e := by
      intro n hn
      rw [Function.mem_mulSupport] at hn
      have hdvd : 13 ∣ n + 1 := by
        by_contra h
        simp [h] at hn
      rcases hdvd with ⟨k, hk⟩
      have hkpos : 1 ≤ k := by omega
      refine ⟨k - 1, ?_⟩
      dsimp [e]
      omega
    rw [← hinj.tprod_eq hsupp]
    congr 1; ext m
    have h1 : e m + 1 = 13 * (m + 1) := by dsimp [e]; omega
    rw [h1]
    simp [pow_mul]
  rw [div_eq_iff hne13, hsplit, h13eq]

private lemma Afun_eq_q_prod (z : ℍ) :
    let q := cexp (2 * π * I * (z : ℂ))
    Afun z = q⁻¹ * ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2) := by
  intro q
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hq_eq : Periodic.qParam 1 (z : ℂ) = q := by
    simp [q, Periodic.qParam]
  have hq_k (k : ℕ) (hk : 0 < k) :
      Periodic.qParam 1 ((scaleH k hk z : ℍ) : ℂ) = q ^ k := by
    simp [q, Periodic.qParam, coe_scaleH, ← Complex.exp_nat_mul]
    congr 1; ring
  have hpre :
      (Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) ^ 2) /
      (Periodic.qParam 24 (z : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) ^ 2) = q⁻¹ := by
    simp only [Periodic.qParam, coe_scaleH, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_sub, ← Complex.exp_neg, q]
    congr 1
    push_cast
    ring
  have hmf : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1)) := by
    have hfn : (fun n : ℕ => (1 : ℂ) + if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) =
        fun n => if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1) := by
      ext n; split_ifs <;> simp
    rw [← hfn]
    refine multipliable_one_add_of_summable
      (f := fun n => if 13 ∣ n + 1 then (0 : ℂ) else q ^ (n + 1)) ?_
    have hsum : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
    split_ifs <;> simp
  have hpow2 : (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else 1 + q ^ (n + 1))) ^ 2 =
      ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2) := by
    rw [← hmf.tprod_pow 2]
    congr 1; ext n; split_ifs <;> ring
  have hq13 : ‖q ^ 13‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hdiv1 := tprod_one_sub_sq_div hq
  have hdiv13 := tprod_one_sub_sq_div hq13
  have hdivf := tprod_filter_not_dvd13 hq
  have h13_26 : (q ^ 13) ^ 2 = q ^ 26 := by ring
  rw [h13_26] at hdiv13
  unfold Afun eta2 ModularForm.eta
  simp only [ModularForm.eta_q, hq_eq, hq_k]
  have h_rearrange :
      (Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) *
        ∏' n, (1 - (q ^ 2) ^ (n + 1))) ^ 2 *
      (Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) *
        ∏' n, (1 - (q ^ 13) ^ (n + 1))) ^ 2 /
      ((Periodic.qParam 24 (z : ℂ) * ∏' n, (1 - q ^ (n + 1))) ^ 2 *
        (Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) *
          ∏' n, (1 - (q ^ 26) ^ (n + 1))) ^ 2) =
      ((Periodic.qParam 24 ((scaleH 2 (by decide) z : ℍ) : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 13 (by decide) z : ℍ) : ℂ) ^ 2) /
       (Periodic.qParam 24 (z : ℂ) ^ 2 *
        Periodic.qParam 24 ((scaleH 26 (by decide) z : ℍ) : ℂ) ^ 2)) *
      (((∏' n, (1 - (q ^ 2) ^ (n + 1))) / (∏' n, (1 - q ^ (n + 1)))) /
       ((∏' n, (1 - (q ^ 26) ^ (n + 1))) / (∏' n, (1 - (q ^ 13) ^ (n + 1))))) ^ 2 := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [h_rearrange, hpre, hdiv1, hdiv13, hdivf, hpow2]

private def realJ (y : ℝ) : ℝ :=
  let q := Real.exp (-2 * Real.pi * y)
  let A := Real.exp (2 * Real.pi * y) *
    ∏' n : ℕ, (if 13 ∣ n + 1 then 1 else (1 + q ^ (n + 1)) ^ 2)
  A - 2 + 1 / A

private lemma Jfun_I_mul_real {y : ℝ} (hy : 0 < y) :
    Jfun ⟨I * (y : ℂ), by simpa using hy⟩ = (realJ y : ℂ) := by
  let z : ℍ := ⟨I * (y : ℂ), by simpa using hy⟩
  have hA := Afun_eq_q_prod z
  have hq : cexp (2 * π * I * (z : ℂ)) = ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    simp only [z, ofReal_mul, ofReal_neg, ofReal_ofNat]
    have hI : I * I = -1 := I_mul_I
    linear_combination (2 * (π : ℂ) * (y : ℂ)) * hI
  have hqinv : (cexp (2 * π * I * (z : ℂ)))⁻¹ = ((Real.exp (2 * Real.pi * y) : ℝ) : ℂ) := by
    rw [hq, ← Complex.ofReal_inv, ← Real.exp_neg]
    congr 2; ring
  have hprod :
      (∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + cexp (2 * π * I * (z : ℂ)) ^ (n + 1)) ^ 2)) =
      ((∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℝ) else (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) : ℝ) : ℂ) := by
    rw [hq]
    have hcast : (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℂ) else
        (1 + ((Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) ^ (n + 1)) ^ 2) =
        fun n : ℕ => Complex.ofRealHom (if 13 ∣ n + 1 then (1 : ℝ) else
          (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) := by
      ext n; split_ifs <;> simp
    rw [hcast]
    have hreal_m : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℝ) else
        (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) := by
      have hqr1 : ‖Real.exp (-2 * Real.pi * y)‖ < 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      have hfn : (fun n : ℕ => (1 : ℝ) + if 13 ∣ n + 1 then (0 : ℝ) else
          Real.exp (-2 * Real.pi * y) ^ (n + 1)) =
          fun n => if 13 ∣ n + 1 then (1 : ℝ) else 1 + Real.exp (-2 * Real.pi * y) ^ (n + 1) := by
        ext n; split_ifs <;> simp
      have h1 : Multipliable (fun n : ℕ => if 13 ∣ n + 1 then (1 : ℝ) else
          1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) := by
        rw [← hfn]
        refine multipliable_one_add_of_summable
          (f := fun n => if 13 ∣ n + 1 then (0 : ℝ) else Real.exp (-2 * Real.pi * y) ^ (n + 1)) ?_
        have hsum : Summable (fun n : ℕ => ‖Real.exp (-2 * Real.pi * y) ^ (n + 1)‖) := by
          simpa using (summable_nat_add_iff 1).mpr
            (summable_geometric_of_lt_one (norm_nonneg _) hqr1)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
        split_ifs
        · simp; positivity
        · exact le_rfl
      have h2 : (fun n : ℕ => (if 13 ∣ n + 1 then (1 : ℝ) else
          1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) =
          fun n => if 13 ∣ n + 1 then (1 : ℝ) else
            (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2 := by
        ext n; split_ifs <;> simp
      rw [← h2]
      exact h1.pow 2
    exact (hreal_m.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm
  have hA_eq : Afun z =
      ((Real.exp (2 * Real.pi * y) *
        ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℝ) else (1 + Real.exp (-2 * Real.pi * y) ^ (n + 1)) ^ 2) : ℝ) : ℂ) := by
    rw [hA, hqinv, hprod, Complex.ofReal_mul]
  change Afun z - 2 + (Afun z)⁻¹ = (realJ y : ℂ)
  rw [hA_eq]
  unfold realJ
  push_cast
  simp [one_div]

/-! ### Section 2: Exact weight-1 transformation law for `eta2` on `SL(2, ℤ)` -/

private lemma coe_sl_num (γ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.num γ z = (γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ) := by
  simp [UpperHalfPlane.num]

private lemma coe_sl_denom (γ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom γ z = (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

private lemma coe_sl_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * (z : ℂ) + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) := by
  change (((mapGL ℝ γ : GL (Fin 2) ℝ) • z : ℍ) : ℂ) = _
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  exact congrArg₂ (· / ·) (coe_sl_num γ z) (coe_sl_denom γ z)

private def zeta12 : ℂ := cexp (π * I / 6)

private lemma zeta12_pow_12 : zeta12 ^ 12 = 1 := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have : ((12 : ℕ) : ℂ) * (↑π * I / 6) = 2 * ↑π * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma zeta12_pow_9 : zeta12 ^ 9 = -I := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have h1 : ((9 : ℕ) : ℂ) * (↑π * I / 6) = ↑π * I + ↑π / 2 * I := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private lemma zeta12_pow_3 : zeta12 ^ 3 = I := by
  unfold zeta12
  rw [← Complex.exp_nat_mul]
  have h1 : ((3 : ℕ) : ℂ) * (↑π * I / 6) = ↑π / 2 * I := by push_cast; ring
  rw [h1, Complex.exp_pi_div_two_mul_I]

private lemma zeta12_pow_zmod (a b : ZMod 12) :
    zeta12 ^ (a + b).val = zeta12 ^ a.val * zeta12 ^ b.val := by
  rw [← pow_add]
  have hmod : (a + b).val = (a.val + b.val) % 12 := ZMod.val_add a b
  rw [hmod]
  have hdiv := Nat.div_add_mod (a.val + b.val) 12
  calc zeta12 ^ ((a.val + b.val) % 12)
      = (zeta12 ^ 12) ^ ((a.val + b.val) / 12) * zeta12 ^ ((a.val + b.val) % 12) := by
          rw [zeta12_pow_12, one_pow, one_mul]
    _ = zeta12 ^ (12 * ((a.val + b.val) / 12) + (a.val + b.val) % 12) := by
          rw [← pow_mul, ← pow_add]
    _ = zeta12 ^ (a.val + b.val) := by rw [hdiv]

private lemma zeta12_zpow_eq_zmod (n : ℤ) :
    zeta12 ^ n = zeta12 ^ ((n : ZMod 12).val) := by
  have hne : zeta12 ≠ 0 := Complex.exp_ne_zero _
  have h12 : (zeta12 : ℂ) ^ (12 : ℤ) = 1 := by exact_mod_cast zeta12_pow_12
  have hrem : n = 12 * (n / 12) + (n % 12) := by omega
  have hnn : 0 ≤ n % 12 := Int.emod_nonneg n (by decide)
  have hval : ((n : ZMod 12).val : ℤ) = n % 12 := by
    have hlt : (n % 12).toNat < 12 := by omega
    have hcast : (n : ZMod 12) = (((n % 12).toNat : ℕ) : ZMod 12) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      exact (ZMod.intCast_mod n 12).symm
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg hnn]
  conv_lhs => rw [hrem]
  rw [zpow_add₀ hne, zpow_mul, h12, one_zpow, one_mul, ← hval, zpow_natCast]

private lemma eta2_slash_T : eta2 ∣[(1 : ℤ)] ModularGroup.T = zeta12 • eta2 := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul, Pi.smul_apply, smul_eq_mul]
  have hden : UpperHalfPlane.denom ModularGroup.T z = 1 := by
    rw [coe_sl_denom]; simp [ModularGroup.T]
  rw [hden, one_zpow, mul_one]
  unfold eta2 ModularForm.eta zeta12
  have hq1 : Periodic.qParam 1 (((1 : ℝ) +ᵥ z : ℍ) : ℂ) = Periodic.qParam 1 (z : ℂ) := by
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ofReal_one, div_one]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hq24 : Periodic.qParam 24 (((1 : ℝ) +ᵥ z : ℍ) : ℂ) ^ 2 =
      cexp (↑π * I / 6) * Periodic.qParam 24 (z : ℂ) ^ 2 := by
    simp only [Periodic.qParam, UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hprod : (∏' n, (1 - ModularForm.eta_q n (((1 : ℝ) +ᵥ z : ℍ) : ℂ))) =
      ∏' n, (1 - ModularForm.eta_q n (z : ℂ)) := by
    congr 1; ext n; rw [ModularForm.eta_q, ModularForm.eta_q, hq1]
  rw [mul_pow, mul_pow, hq24, hprod]
  ring

private lemma eta2_slash_S : eta2 ∣[(1 : ℤ)] ModularGroup.S = (-I) • eta2 := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, Pi.smul_apply, smul_eq_mul]
  have hden : UpperHalfPlane.denom ModularGroup.S z = (z : ℂ) := by
    rw [coe_sl_denom]; simp [ModularGroup.S]
  rw [hden, zpow_neg_one]
  have he : ModularForm.eta (-(z : ℂ)⁻¹) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (z : ℂ) * ModularForm.eta z) := by
    simpa [neg_div, one_div] using ModularForm.eta_comp_eq_csqrt_I_inv z.2
  have hsq (w : ℂ) (hw : w ≠ 0) : Complex.sqrt w ^ 2 = w := by
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (Complex.log w * (2 : ℂ)⁻¹) = Complex.log w := by push_cast; ring
    rw [this, Complex.exp_log hw]
  have hsqI : Complex.sqrt I ^ 2 = I := hsq I I_ne_zero
  have hsqz : Complex.sqrt (z : ℂ) ^ 2 = (z : ℂ) := hsq (z : ℂ) z.ne_zero
  have hinvI : (I : ℂ)⁻¹ = -I := inv_I
  simp only [eta2, inv_neg]
  rw [he, mul_pow, mul_pow, inv_pow, hsqI, hsqz, hinvI]
  field_simp [z.ne_zero]

private lemma exists_eta2_multiplier (γ : SL(2, ℤ)) :
    ∃ c : ℂ, c ≠ 0 ∧ eta2 ∣[(1 : ℤ)] γ = c • eta2 := by
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  refine Subgroup.closure_induction (p := fun g _ => ∃ c : ℂ, c ≠ 0 ∧ eta2 ∣[(1 : ℤ)] g = c • eta2)
    ?_ ?_ ?_ ?_ hmem
  · intro g hg
    rcases hg with rfl | rfl
    · exact ⟨-I, neg_ne_zero.mpr I_ne_zero, eta2_slash_S⟩
    · exact ⟨zeta12, Complex.exp_ne_zero _, eta2_slash_T⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  · rintro g h _ _ ⟨c₁, hc₁, hg⟩ ⟨c₂, hc₂, hh⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [SlashAction.slash_mul, hg, SL_smul_slash, hh, smul_smul]
  · rintro g _ ⟨c, hc, hg⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have h1 : eta2 = (eta2 ∣[(1 : ℤ)] g) ∣[(1 : ℤ)] g⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [hg, SL_smul_slash] at h1
    have h2 := congr_arg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ hc] using h2.symm

private def epsFun (γ : SL(2, ℤ)) : ℂ := (eta2 ∣[(1 : ℤ)] γ) UpperHalfPlane.I / eta2 UpperHalfPlane.I

private lemma eta2_slash_eq_eps (γ : SL(2, ℤ)) :
    eta2 ∣[(1 : ℤ)] γ = epsFun γ • eta2 := by
  obtain ⟨c, _, hc⟩ := exists_eta2_multiplier γ
  have hI : epsFun γ = c := by
    unfold epsFun
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (eta2_ne_zero _)]
  rw [hI, hc]

private lemma eps_ne_zero (γ : SL(2, ℤ)) : epsFun γ ≠ 0 := by
  obtain ⟨c, hc0, hc⟩ := exists_eta2_multiplier γ
  have hI : epsFun γ = c := by
    unfold epsFun
    rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (eta2_ne_zero _)]
  rw [hI]; exact hc0

private lemma eta2_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    eta2 (γ • z) = epsFun γ * UpperHalfPlane.denom γ z * eta2 z := by
  have h := congr_fun (eta2_slash_eq_eps γ) z
  rw [SL_slash_apply, Pi.smul_apply, smul_eq_mul, zpow_neg_one] at h
  have hden : UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have h' := congr_arg (· * UpperHalfPlane.denom γ z) h
  field_simp [hden] at h' ⊢
  linear_combination h'

private def epsHom : SL(2, ℤ) →* ℂ where
  toFun := epsFun
  map_one' := by
    unfold epsFun
    rw [SlashAction.slash_one, div_self (eta2_ne_zero _)]
  map_mul' g h := by
    have h1 : eta2 ∣[(1 : ℤ)] (g * h) = (epsFun g * epsFun h) • eta2 := by
      rw [SlashAction.slash_mul, eta2_slash_eq_eps g, SL_smul_slash, eta2_slash_eq_eps h, smul_smul]
    have h2 := eta2_slash_eq_eps (g * h)
    have hI := congr_fun (h2.symm.trans h1) UpperHalfPlane.I
    simp only [Pi.smul_apply, smul_eq_mul] at hI
    exact mul_right_cancel₀ (eta2_ne_zero _) hI

private lemma eps_T : epsHom ModularGroup.T = zeta12 := by
  have h := congr_fun ((eta2_slash_eq_eps ModularGroup.T).symm.trans eta2_slash_T) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (eta2_ne_zero _) h

private lemma eps_S : epsHom ModularGroup.S = zeta12 ^ 9 := by
  rw [zeta12_pow_9]
  have h := congr_fun ((eta2_slash_eq_eps ModularGroup.S).symm.trans eta2_slash_S) UpperHalfPlane.I
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (eta2_ne_zero _) h

private lemma eps_inv (γ : SL(2, ℤ)) : epsHom γ⁻¹ = (epsHom γ)⁻¹ := by
  have h1 : epsHom γ * epsHom γ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact eq_inv_of_mul_eq_one_right h1

private lemma eps_S_inv : epsHom (ModularGroup.S⁻¹) = zeta12 ^ 3 := by
  rw [eps_inv, eps_S, zeta12_pow_9, zeta12_pow_3]
  have : (-I) * I = 1 := by simp
  exact (eq_inv_of_mul_eq_one_right this).symm

private lemma eps_T_zpow (n : ℤ) : epsHom (ModularGroup.T ^ n) = zeta12 ^ ((n : ZMod 12).val) := by
  have h : epsHom (ModularGroup.T ^ n) = zeta12 ^ n := by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow, eps_T, zpow_natCast]
    | negSucc k =>
      rw [zpow_negSucc, eps_inv, map_pow, eps_T, zpow_negSucc]
  rw [h, zeta12_zpow_eq_zmod]

/-! Computable word evaluator for `SL(2, ℤ)` -/

private inductive Step
  | S
  | Si
  | T (n : ℤ)
  deriving DecidableEq

private abbrev Mat2Z := ℤ × ℤ × ℤ × ℤ

private def matMul (A B : Mat2Z) : Mat2Z :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def matInv (A : Mat2Z) : Mat2Z := (A.2.2.2, -A.2.1, -A.2.2.1, A.1)

private def matNeg (A : Mat2Z) : Mat2Z := (-A.1, -A.2.1, -A.2.2.1, -A.2.2.2)

private def matDet (A : Mat2Z) : ℤ := A.1 * A.2.2.2 - A.2.1 * A.2.2.1

private def stepMat : Step → Mat2Z
  | .S => (0, -1, 1, 0)
  | .Si => (0, 1, -1, 0)
  | .T n => (1, n, 0, 1)

private def wordMat : List Step → Mat2Z
  | [] => (1, 0, 0, 1)
  | s :: ws => matMul (stepMat s) (wordMat ws)

private def stepExp : Step → ZMod 12
  | .S => 9
  | .Si => 3
  | .T n => (n : ZMod 12)

private def wordExp : List Step → ZMod 12
  | [] => 0
  | s :: ws => stepExp s + wordExp ws

private def stepSL : Step → SL(2, ℤ)
  | .S => ModularGroup.S
  | .Si => ModularGroup.S⁻¹
  | .T n => ModularGroup.T ^ n

private def wordSL : List Step → SL(2, ℤ)
  | [] => 1
  | s :: ws => stepSL s * wordSL ws

private def slToMat2Z (g : SL(2, ℤ)) : Mat2Z := (g 0 0, g 0 1, g 1 0, g 1 1)

private lemma slToMat2Z_one : slToMat2Z 1 = (1, 0, 0, 1) := by
  simp [slToMat2Z]

private lemma slToMat2Z_mul (g h : SL(2, ℤ)) :
    slToMat2Z (g * h) = matMul (slToMat2Z g) (slToMat2Z h) := by
  simp [slToMat2Z, matMul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma slToMat2Z_inv (g : SL(2, ℤ)) :
    slToMat2Z g⁻¹ = matInv (slToMat2Z g) := by
  have h1 : (g⁻¹ : SL(2, ℤ)).1 = Matrix.adjugate g.1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
  simp [slToMat2Z, matInv, h1, Matrix.adjugate_fin_two]

private lemma slToMat2Z_neg (g : SL(2, ℤ)) :
    slToMat2Z (-g) = matNeg (slToMat2Z g) := by
  simp [slToMat2Z, matNeg]

private lemma slToMat2Z_inj : Function.Injective slToMat2Z := by
  intro g h hEq
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [slToMat2Z]

private lemma slToMat2Z_stepSL (s : Step) : slToMat2Z (stepSL s) = stepMat s := by
  cases s with
  | S => simp [stepSL, stepMat, slToMat2Z, ModularGroup.S]
  | Si =>
    rw [stepSL, slToMat2Z_inv]
    simp [stepMat, slToMat2Z, matInv, ModularGroup.S]
  | T n =>
    simp [stepSL, stepMat, slToMat2Z, ModularGroup.coe_T_zpow]

private lemma slToMat2Z_wordSL (w : List Step) : slToMat2Z (wordSL w) = wordMat w := by
  induction w with
  | nil => exact slToMat2Z_one
  | cons s ws ih =>
    rw [wordSL, wordMat, slToMat2Z_mul, slToMat2Z_stepSL, ih]

private lemma eps_wordSL (w : List Step) : epsHom (wordSL w) = zeta12 ^ (wordExp w).val := by
  induction w with
  | nil => simp [wordSL, wordExp]
  | cons s ws ih =>
    rw [wordSL, wordExp, map_mul, ih, zeta12_pow_zmod]
    congr 1
    cases s with
    | S => rw [stepSL, stepExp, eps_S]; rfl
    | Si => rw [stepSL, stepExp, eps_S_inv]; rfl
    | T n => rw [stepSL, stepExp, eps_T_zpow]

/-! ### Section 3: `Gamma0 26`-invariance of `Afun` via 42-coset Schreier lemma -/

private lemma conj_Gamma0_26_sl (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 26) (k : ℕ) (hk : k ∣ 26) :
    ∃ γk : SL(2, ℤ),
      slToMat2Z γk = (γ 0 0, (k : ℤ) * γ 0 1, γ 1 0 / (k : ℤ), γ 1 1) := by
  have hdvd26 : (26 : ℤ) ∣ γ 1 0 := by
    have h0 : (γ 1 0 : ZMod 26) = 0 := Gamma0_mem.mp hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hkdvd : (k : ℤ) ∣ γ 1 0 := dvd_trans (Int.ofNat_dvd.mpr hk) hdvd26
  have hdet : γ 0 0 * γ 1 1 - ((k : ℤ) * γ 0 1) * (γ 1 0 / (k : ℤ)) = 1 := by
    have hmul : (k : ℤ) * (γ 1 0 / (k : ℤ)) = γ 1 0 := Int.mul_ediv_cancel' hkdvd
    have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    linear_combination hγdet - γ 0 1 * hmul
  refine ⟨⟨!![γ 0 0, (k : ℤ) * γ 0 1; γ 1 0 / (k : ℤ), γ 1 1], ?_⟩, ?_⟩
  · simpa [Matrix.det_fin_two] using hdet
  · simp [slToMat2Z]

private lemma scaleH_smul_eq (γ γk : SL(2, ℤ)) (k : ℕ) (hk : 0 < k)
    (h00 : γk 0 0 = γ 0 0) (h01 : γk 0 1 = (k : ℤ) * γ 0 1)
    (h10 : (k : ℤ) * γk 1 0 = γ 1 0) (h11 : γk 1 1 = γ 1 1) (z : ℍ) :
    scaleH k hk (γ • z) = γk • scaleH k hk z ∧
      UpperHalfPlane.denom γk (scaleH k hk z) = UpperHalfPlane.denom γ z := by
  have h10c : (k : ℂ) * (γk 1 0 : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast h10
  have hden : UpperHalfPlane.denom γk (scaleH k hk z) = UpperHalfPlane.denom γ z := by
    rw [coe_sl_denom, coe_sl_denom, coe_scaleH, h11]
    linear_combination (z : ℂ) * h10c
  refine ⟨?_, hden⟩
  ext
  rw [coe_scaleH, coe_sl_smul, coe_sl_smul, coe_scaleH]
  have hden_eq : (γk 1 0 : ℂ) * ((k : ℂ) * (z : ℂ)) + (γk 1 1 : ℂ) =
      (γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ) := by
    rw [h11]; linear_combination (z : ℂ) * h10c
  rw [hden_eq, ← mul_div_assoc, h00, h01]
  push_cast
  ring

private def conjK (k : ℕ) (hk : k ∣ 26) (γ : Gamma0 26) : SL(2, ℤ) :=
  (conj_Gamma0_26_sl γ.1 γ.2 k hk).choose

private lemma slToMat2Z_conjK (k : ℕ) (hk : k ∣ 26) (γ : Gamma0 26) :
    slToMat2Z (conjK k hk γ) = (γ.1 0 0, (k : ℤ) * γ.1 0 1, γ.1 1 0 / (k : ℤ), γ.1 1 1) :=
  (conj_Gamma0_26_sl γ.1 γ.2 k hk).choose_spec

private lemma conjK_one (k : ℕ) (hk : k ∣ 26) : conjK k hk 1 = 1 := by
  apply slToMat2Z_inj
  rw [slToMat2Z_conjK, slToMat2Z_one]
  simp

private lemma conjK_mul (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) (g h : Gamma0 26) :
    conjK k hk (g * h) = conjK k hk g * conjK k hk h := by
  apply slToMat2Z_inj
  rw [slToMat2Z_mul, slToMat2Z_conjK, slToMat2Z_conjK, slToMat2Z_conjK]
  have hg : (k : ℤ) ∣ g.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr hk) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.2))
  have hh : (k : ℤ) ∣ h.1 1 0 :=
    dvd_trans (Int.ofNat_dvd.mpr hk) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h.2))
  rcases hg with ⟨gc, hgc⟩
  rcases hh with ⟨hc, hhc⟩
  have hkZ : (k : ℤ) ≠ 0 := by omega
  have hm00 : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm10 : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [matMul, Prod.mk.injEq, hm00, hm01, hm10, hm11, hgc, hhc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_ediv_cancel_left _ hkZ]; ring
  · ring
  · rw [Int.mul_ediv_cancel_left _ hkZ, Int.mul_ediv_cancel_left _ hkZ]
    have : (k : ℤ) * gc * h.1 0 0 + g.1 1 1 * ((k : ℤ) * hc) =
        (k : ℤ) * (gc * h.1 0 0 + g.1 1 1 * hc) := by ring
    rw [this, Int.mul_ediv_cancel_left _ hkZ]
  · rw [Int.mul_ediv_cancel_left _ hkZ]; ring

private def conjKHom (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) : Gamma0 26 →* SL(2, ℤ) where
  toFun := conjK k hk
  map_one' := conjK_one k hk
  map_mul' := conjK_mul k hk hk0

private def chi26 : Gamma0 26 →* ℂ where
  toFun γ :=
    epsHom (conjKHom 2 (by decide) (by decide) γ) *
    epsHom (conjKHom 13 (by decide) (by decide) γ) *
    (epsHom (conjKHom 1 (by decide) (by decide) γ))⁻¹ *
    (epsHom (conjKHom 26 (by decide) (by decide) γ))⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, mul_inv]
    ring

private lemma Afun_smul_Gamma0_26 (γ : Gamma0 26) (z : ℍ) :
    Afun (γ.1 • z) = chi26 γ * Afun z := by
  have hstep (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) :
      eta2 (scaleH k hk0 (γ.1 • z)) =
        epsHom (conjKHom k hk hk0 γ) * UpperHalfPlane.denom γ.1 z * eta2 (scaleH k hk0 z) := by
    have hs := slToMat2Z_conjK k hk γ
    have hkdvd : (k : ℤ) ∣ γ.1 1 0 :=
      dvd_trans (Int.ofNat_dvd.mpr hk)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp γ.2))
    have h00 : (conjKHom k hk hk0 γ) 0 0 = γ.1 0 0 := by
      have := congr_arg Prod.fst hs; exact this
    have h01 : (conjKHom k hk hk0 γ) 0 1 = (k : ℤ) * γ.1 0 1 := by
      have := congr_arg (fun p => p.2.1) hs; exact this
    have h10 : (k : ℤ) * (conjKHom k hk hk0 γ) 1 0 = γ.1 1 0 := by
      have h10' : (conjKHom k hk hk0 γ) 1 0 = γ.1 1 0 / (k : ℤ) :=
        congr_arg (fun p => p.2.2.1) hs
      rw [h10', Int.mul_ediv_cancel' hkdvd]
    have h11 : (conjKHom k hk hk0 γ) 1 1 = γ.1 1 1 := by
      have := congr_arg (fun p => p.2.2.2) hs; exact this
    obtain ⟨hsmul, hden⟩ := scaleH_smul_eq γ.1 (conjKHom k hk hk0 γ) k hk0 h00 h01 h10 h11 z
    rw [hsmul, eta2_smul_eq, hden]
    rfl
  have h1 : eta2 (γ.1 • z) = epsHom (conjKHom 1 (by decide) (by decide) γ) *
      UpperHalfPlane.denom γ.1 z * eta2 z := by
    have h1' := hstep 1 (by decide) (by decide)
    have hs1 : scaleH 1 (by decide) (γ.1 • z) = γ.1 • z := by ext; simp [coe_scaleH]
    have hs1' : scaleH 1 (by decide) z = z := by ext; simp [coe_scaleH]
    rwa [hs1, hs1'] at h1'
  have h2 := hstep 2 (by decide) (by decide)
  have h13 := hstep 13 (by decide) (by decide)
  have h26 := hstep 26 (by decide) (by decide)
  have hden : UpperHalfPlane.denom γ.1 z ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have he1 : epsHom (conjKHom 1 (by decide) (by decide) γ) ≠ 0 := eps_ne_zero _
  have he26 : epsHom (conjKHom 26 (by decide) (by decide) γ) ≠ 0 := eps_ne_zero _
  unfold Afun chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [h2, h13, h1, h26]
  field_simp [hden, he1, he26, eta2_ne_zero z, eta2_ne_zero (scaleH 26 (by decide) z)]

private def kerChi26 : Subgroup SL(2, ℤ) :=
  (chi26.ker).map (Gamma0 26).subtype

private lemma mem_kerChi26_iff {γ : SL(2, ℤ)} :
    γ ∈ kerChi26 ↔ ∃ h : γ ∈ Gamma0 26, chi26 ⟨γ, h⟩ = 1 := by
  simp [kerChi26, MonoidHom.mem_ker]

private lemma neg_one_mem_kerChi26 : (-1 : SL(2, ℤ)) ∈ kerChi26 := by
  have hmem : (-1 : SL(2, ℤ)) ∈ Gamma0 26 := by
    rw [Gamma0_mem]; simp
  refine mem_kerChi26_iff.mpr ⟨hmem, ?_⟩
  have hck (k : ℕ) (hk : k ∣ 26) (hk0 : 0 < k) : conjKHom k hk hk0 ⟨-1, hmem⟩ = -1 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_neg, slToMat2Z_one]
    simp [matNeg]
  unfold chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hck]
  have hne : epsHom (-1 : SL(2, ℤ)) ≠ 0 := eps_ne_zero _
  field_simp [hne]

private lemma mem_kerChi26_of_words (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 26)
    (w1 w2 w13 w26 : List Step)
    (h1 : wordMat w1 = (γ 0 0, γ 0 1, γ 1 0, γ 1 1))
    (h2 : wordMat w2 = (γ 0 0, 2 * γ 0 1, γ 1 0 / 2, γ 1 1))
    (h13 : wordMat w13 = (γ 0 0, 13 * γ 0 1, γ 1 0 / 13, γ 1 1))
    (h26 : wordMat w26 = (γ 0 0, 26 * γ 0 1, γ 1 0 / 26, γ 1 1))
    (hexp : wordExp w2 + wordExp w13 = wordExp w1 + wordExp w26) :
    γ ∈ kerChi26 := by
  refine mem_kerChi26_iff.mpr ⟨hγ, ?_⟩
  have hc1 : conjKHom 1 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w1 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h1]
    simp
  have hc2 : conjKHom 2 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w2 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h2]
    rfl
  have hc13 : conjKHom 13 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w13 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h13]
    rfl
  have hc26 : conjKHom 26 (by decide) (by decide) ⟨γ, hγ⟩ = wordSL w26 := by
    apply slToMat2Z_inj
    rw [conjKHom, MonoidHom.coe_mk, OneHom.coe_mk, slToMat2Z_conjK, slToMat2Z_wordSL, h26]
    rfl
  unfold chi26
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, hc1, hc2, hc13, hc26, eps_wordSL]
  have hne1 : zeta12 ^ (wordExp w1).val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hne26 : zeta12 ^ (wordExp w26).val ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have heq : zeta12 ^ (wordExp w2).val * zeta12 ^ (wordExp w13).val =
      zeta12 ^ (wordExp w1).val * zeta12 ^ (wordExp w26).val := by
    rw [← zeta12_pow_zmod, ← zeta12_pow_zmod, hexp]
  field_simp [hne1, hne26]
  exact heq

/-! 42-coset Schreier table and 13 generators for `Gamma0 26` -/

private inductive EdgeKind
  | one
  | negOne
  | gen (k : Fin 13)
  | negGen (k : Fin 13)
  | invGen (k : Fin 13)
  | negInvGen (k : Fin 13)
  deriving DecidableEq

private def repMatData : Array Mat2Z := #[
  (1, 0, 0, 1), (0, -1, 1, 0), (0, -1, 1, 1), (0, -1, 1, -1),
  (0, -1, 1, 2), (0, -1, 1, -2), (0, -1, 1, 3), (-1, 0, 2, -1),
  (0, -1, 1, -3), (-1, 0, -2, -1), (0, -1, 1, 4), (-1, 0, 3, -1),
  (-1, 1, 2, -3), (0, -1, 1, -4), (-1, 0, -3, -1), (-1, -1, -2, -3),
  (0, -1, 1, 5), (-1, 0, 4, -1), (-1, -1, 3, 2), (-1, 1, 3, -4),
  (-1, 2, 2, -5), (0, -1, 1, -5), (-1, 0, -4, -1), (-1, -1, -3, -4),
  (-1, 1, -3, 2), (-1, -2, -2, -5), (0, -1, 1, 6), (-1, 1, 4, -5),
  (-1, -2, 3, 5), (-1, 2, 3, -7), (0, -1, 1, -6), (-1, -1, -4, -5),
  (-1, -2, -3, -7), (-1, 2, -3, 5), (-1, 2, 4, -9), (-1, 3, 3, -10),
  (-1, -2, -4, -9), (-1, -3, -3, -10), (-1, 3, 4, -13), (-1, 4, 3, -13),
  (3, 1, -13, -4), (4, 1, -13, -3)
]

private def genMatData : Array Mat2Z := #[
  (-55, -13, 182, 43),
  (-49, -11, 156, 35),
  (-25, -8, -78, -25),
  (-25, -6, -104, -25),
  (-23, -5, -78, -17),
  (-23, 5, 78, -17),
  (-11, -3, 26, 7),
  (-11, 3, -26, 7),
  (-9, -1, -26, -3),
  (-9, 1, 26, -3),
  (-5, -1, 26, 5),
  (-5, 1, -26, 5),
  (-1, -1, 0, -1)
]

private def genWordsData : Array (List Step × List Step × List Step × List Step) := #[
  ([.Si, .T (3), .Si, .T (-3), .Si, .T (4), .Si, .T (-4), .S], [.Si, .T (2), .Si, .T (3), .Si, .T (10), .Si, .T (2), .S, .T (1)], [.T (-4), .Si, .T (-14), .S, .T (3)], [.T (-8), .Si, .T (-7), .S, .T (6)]),
  ([.Si, .T (3), .Si, .T (-5), .Si, .T (2), .Si, .T (-4), .S], [.Si, .T (2), .Si, .T (2), .Si, .T (-2), .Si, .T (4), .Si, .T (-2), .Si], [.T (-4), .Si, .T (12), .Si, .T (3)], [.T (-8), .Si, .T (6), .Si, .T (6)]),
  ([.Si, .T (-3), .Si, .T (8), .Si, .T (-3), .S], [.Si, .T (-2), .Si, .T (-2), .Si, .T (4), .Si, .T (3), .Si, .T (1)], [.T (4), .Si, .T (-6), .Si, .T (4)], [.T (8), .Si, .T (-3), .Si, .T (8)]),
  ([.Si, .T (-4), .Si, .T (6), .Si, .T (-4), .S], [.Si, .T (-2), .Si, .T (12), .Si, .T (-2), .S], [.T (3), .Si, .T (-8), .Si, .T (3)], [.T (6), .Si, .T (-4), .Si, .T (6)]),
  ([.Si, .T (-3), .Si, .T (3), .Si, .T (2), .Si, .T (-4), .Si], [.Si, .T (-2), .Si, .T (-3), .Si, .T (4), .Si, .T (2), .Si, .T (1)], [.T (4), .Si, .T (6), .S, .T (3)], [.T (8), .Si, .T (3), .S, .T (6)]),
  ([.Si, .T (3), .Si, .T (-3), .Si, .T (-2), .Si, .T (4), .S], [.Si, .T (2), .Si, .T (3), .Si, .T (-4), .Si, .T (-2), .S, .T (-1)], [.T (-4), .Si, .T (-6), .S, .T (-3)], [.T (-8), .Si, .T (-3), .S, .T (-6)]),
  ([.Si, .T (2), .Si, .T (-3), .Si, .T (-4), .Si], [.Si, .T (1), .Si, .T (-6), .Si, .T (-2), .Si], [.T (-6), .Si, .T (-2), .S, .T (3)], [.T (-11), .S, .T (7)]),
  ([.Si, .T (-2), .Si, .T (3), .Si, .T (4), .Si], [.Si, .T (-1), .Si, .T (6), .Si, .T (2), .Si], [.T (6), .Si, .T (2), .S, .T (-3)], [.T (11), .Si, .T (-7)]),
  ([.Si, .T (-3), .Si, .T (-9), .Si], [.Si, .T (-1), .Si, .T (2), .Si, .T (-4), .S], [.T (4), .Si, .T (-2), .Si, .T (1)], [.T (9), .Si, .T (3)]),
  ([.Si, .T (3), .Si, .T (9), .S], [.Si, .T (1), .Si, .T (-2), .Si, .T (4), .S], [.T (-4), .Si, .T (2), .Si, .T (-1)], [.T (-9), .S, .T (-3)]),
  ([.Si, .T (5), .Si, .T (-5), .Si], [.Si, .T (3), .Si, .T (2), .Si, .T (-2), .S], [.T (-2), .Si, .T (2), .Si, .T (3)], [.T (-5), .S, .T (5)]),
  ([.Si, .T (-5), .Si, .T (5), .S], [.Si, .T (-3), .Si, .T (-2), .Si, .T (2), .S], [.T (2), .Si, .T (-2), .Si, .T (-3)], [.T (5), .Si, .T (-5)]),
  ([.S, .S, .T (1)], [.S, .S, .T (2)], [.S, .S, .T (13)], [.S, .S, .T (26)])
]

private def edgeSData : Array (Fin 42 × EdgeKind) := #[
  (1, .one), (0, .negOne), (3, .negInvGen 12), (2, .gen 12),
  (7, .one), (9, .one), (11, .one), (4, .negOne),
  (14, .one), (5, .negOne), (17, .one), (6, .negOne),
  (18, .negOne), (22, .one), (8, .negOne), (24, .one),
  (16, .gen 10), (10, .negOne), (12, .one), (20, .negInvGen 6),
  (19, .gen 6), (21, .negGen 11), (13, .negOne), (25, .invGen 7),
  (15, .negOne), (23, .negGen 7), (27, .negGen 10), (26, .negGen 10),
  (29, .negGen 6), (28, .invGen 6), (31, .negGen 11), (30, .negGen 11),
  (33, .negInvGen 7), (32, .gen 7), (37, .invGen 4), (36, .gen 5),
  (35, .negInvGen 5), (34, .negGen 4), (40, .one), (41, .one),
  (38, .negOne), (39, .negOne)
]

private def edgeTData : Array (Fin 42 × EdgeKind) := #[
  (0, .negGen 12), (2, .one), (4, .one), (1, .one),
  (6, .one), (3, .one), (10, .one), (9, .invGen 12),
  (5, .one), (15, .one), (16, .one), (18, .one),
  (7, .one), (8, .one), (23, .one), (25, .one),
  (26, .one), (20, .invGen 6), (28, .one), (11, .one),
  (12, .one), (13, .one), (31, .one), (32, .one),
  (14, .one), (22, .gen 7), (33, .invGen 8), (17, .one),
  (30, .negGen 9), (19, .one), (21, .one), (36, .one),
  (37, .one), (24, .one), (27, .one), (29, .one),
  (38, .negGen 3), (39, .negGen 2), (34, .one), (35, .one),
  (41, .invGen 0), (40, .negGen 1)
]

private def repMat (i : Fin 42) : Mat2Z := repMatData[i.val]'(by simpa [repMatData] using i.2)

private def genMat (k : Fin 13) : Mat2Z := genMatData[k.val]'(by simpa [genMatData] using k.2)

private def genWords (k : Fin 13) : List Step × List Step × List Step × List Step :=
  genWordsData[k.val]'(by simpa [genWordsData] using k.2)

private def edgeS (i : Fin 42) : Fin 42 × EdgeKind :=
  edgeSData[i.val]'(by simpa [edgeSData] using i.2)

private def edgeT (i : Fin 42) : Fin 42 × EdgeKind :=
  edgeTData[i.val]'(by simpa [edgeTData] using i.2)

private lemma repMat_det : ∀ i : Fin 42, matDet (repMat i) = 1 := by decide

private lemma genMat_det : ∀ k : Fin 13, matDet (genMat k) = 1 := by decide

private lemma genMat_c_mod : ∀ k : Fin 13, (genMat k).2.2.1 % 26 = 0 := by decide

private lemma repMat_distinct :
    ∀ i j : Fin 42, (matMul (repMat i) (matInv (repMat j))).2.2.1 % 26 = 0 → i = j := by decide

private lemma genWords_check :
    ∀ k : Fin 13,
      let g := genMat k
      let ws := genWords k
      wordMat ws.1 = g ∧
      wordMat ws.2.1 = (g.1, 2 * g.2.1, g.2.2.1 / 2, g.2.2.2) ∧
      wordMat ws.2.2.1 = (g.1, 13 * g.2.1, g.2.2.1 / 13, g.2.2.2) ∧
      wordMat ws.2.2.2 = (g.1, 26 * g.2.1, g.2.2.1 / 26, g.2.2.2) ∧
      wordExp ws.2.1 + wordExp ws.2.2.1 = wordExp ws.1 + wordExp ws.2.2.2 := by decide

private def edgeKindMat : EdgeKind → Mat2Z
  | .one => (1, 0, 0, 1)
  | .negOne => (-1, 0, 0, -1)
  | .gen k => genMat k
  | .negGen k => matNeg (genMat k)
  | .invGen k => matInv (genMat k)
  | .negInvGen k => matNeg (matInv (genMat k))

private lemma edgeS_check :
    ∀ i : Fin 42,
      matMul (matMul (repMat i) (0, -1, 1, 0)) (matInv (repMat (edgeS i).1)) =
        edgeKindMat (edgeS i).2 := by decide

private lemma edgeT_check :
    ∀ i : Fin 42,
      matMul (matMul (repMat i) (1, 1, 0, 1)) (matInv (repMat (edgeT i).1)) =
        edgeKindMat (edgeT i).2 := by decide

private def mkSL (M : Mat2Z) (hdet : matDet M = 1) : SL(2, ℤ) :=
  ⟨!![M.1, M.2.1; M.2.2.1, M.2.2.2], by simpa [Matrix.det_fin_two, matDet] using hdet⟩

private lemma slToMat2Z_mkSL (M : Mat2Z) (hdet : matDet M = 1) :
    slToMat2Z (mkSL M hdet) = M := by
  simp [slToMat2Z, mkSL]

private lemma mkSL_00 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 0 0 = M.1 := rfl
private lemma mkSL_01 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 0 1 = M.2.1 := rfl
private lemma mkSL_10 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 1 0 = M.2.2.1 := rfl
private lemma mkSL_11 (M : Mat2Z) (hdet : matDet M = 1) : (mkSL M hdet) 1 1 = M.2.2.2 := rfl

private def repSL (i : Fin 42) : SL(2, ℤ) := mkSL (repMat i) (repMat_det i)

private def genSL (k : Fin 13) : SL(2, ℤ) := mkSL (genMat k) (genMat_det k)

private lemma genSL_mem_kerChi26 (k : Fin 13) : genSL k ∈ kerChi26 := by
  have hc := genWords_check k
  have hmem : genSL k ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero (genMat_c_mod k)
  refine mem_kerChi26_of_words (genSL k) hmem
    (genWords k).1 (genWords k).2.1 (genWords k).2.2.1 (genWords k).2.2.2 ?_ ?_ ?_ ?_ hc.2.2.2.2
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2.1

private lemma edgeKind_mem_kerChi26 (g : SL(2, ℤ)) (ek : EdgeKind)
    (h : slToMat2Z g = edgeKindMat ek) : g ∈ kerChi26 := by
  cases ek with
  | one =>
    have : g = 1 := slToMat2Z_inj (by rw [h, slToMat2Z_one]; rfl)
    rw [this]; exact kerChi26.one_mem
  | negOne =>
    have : g = -1 := slToMat2Z_inj (by rw [h, slToMat2Z_neg, slToMat2Z_one]; rfl)
    rw [this]; exact neg_one_mem_kerChi26
  | gen k =>
    have : g = genSL k := slToMat2Z_inj (by rw [h, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact genSL_mem_kerChi26 k
  | negGen k =>
    have : g = (-1) * genSL k := slToMat2Z_inj (by
      rw [h, neg_one_mul, slToMat2Z_neg, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.mul_mem neg_one_mem_kerChi26 (genSL_mem_kerChi26 k)
  | invGen k =>
    have : g = (genSL k)⁻¹ := slToMat2Z_inj (by
      rw [h, slToMat2Z_inv, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.inv_mem (genSL_mem_kerChi26 k)
  | negInvGen k =>
    have : g = (-1) * (genSL k)⁻¹ := slToMat2Z_inj (by
      rw [h, neg_one_mul, slToMat2Z_neg, slToMat2Z_inv, genSL, slToMat2Z_mkSL]; rfl)
    rw [this]; exact kerChi26.mul_mem neg_one_mem_kerChi26 (kerChi26.inv_mem (genSL_mem_kerChi26 k))

private lemma repSL_distinct {i j : Fin 42} (h : repSL i * (repSL j)⁻¹ ∈ Gamma0 26) : i = j := by
  have hdvd : (26 : ℤ) ∣ (repSL i * (repSL j)⁻¹) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp h)
  have hmod : (matMul (repMat i) (matInv (repMat j))).2.2.1 % 26 = 0 := by
    have heq : (matMul (repMat i) (matInv (repMat j))).2.2.1 = (repSL i * (repSL j)⁻¹) 1 0 := by
      have hm : slToMat2Z (repSL i * (repSL j)⁻¹) = matMul (repMat i) (matInv (repMat j)) := by
        rw [slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
      exact (congr_arg (fun p => p.2.2.1) hm).symm
    rw [heq]
    exact Int.emod_eq_zero_of_dvd hdvd
  exact repMat_distinct i j hmod

private lemma Gamma0_26_le_kerChi26 : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 26 → γ ∈ kerChi26 := by
  let P : SL(2, ℤ) → Prop := fun g =>
    ∀ i : Fin 42, ∃ j : Fin 42, repSL i * g * (repSL j)⁻¹ ∈ kerChi26
  have hP : ∀ g : SL(2, ℤ), P g := by
    intro g
    have hmem : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; trivial
    refine Subgroup.closure_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ hmem
    · intro x hx
      rcases hx with rfl | rfl
      · intro i
        refine ⟨(edgeS i).1, edgeKind_mem_kerChi26 _ (edgeS i).2 ?_⟩
        rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
        have hS : slToMat2Z ModularGroup.S = (0, -1, 1, 0) := by
          simp [slToMat2Z, ModularGroup.S]
        rw [hS]
        exact edgeS_check i
      · intro i
        refine ⟨(edgeT i).1, edgeKind_mem_kerChi26 _ (edgeT i).2 ?_⟩
        rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, repSL, repSL, slToMat2Z_mkSL, slToMat2Z_mkSL]
        have hT : slToMat2Z ModularGroup.T = (1, 1, 0, 1) := by
          simp [slToMat2Z, ModularGroup.T]
        rw [hT]
        exact edgeT_check i
    · intro i
      exact ⟨i, by simp [kerChi26.one_mem]⟩
    · intro x y _ _ hx hy i
      obtain ⟨j, hj⟩ := hx i
      obtain ⟨k, hk⟩ := hy j
      refine ⟨k, ?_⟩
      have hmul : (repSL i * x * (repSL j)⁻¹) * (repSL j * y * (repSL k)⁻¹) =
          repSL i * (x * y) * (repSL k)⁻¹ := by group
      rw [← hmul]
      exact kerChi26.mul_mem hj hk
    · intro x _ hx
      let f : Fin 42 → Fin 42 := fun i => (hx i).choose
      have hf : ∀ i, repSL i * x * (repSL (f i))⁻¹ ∈ kerChi26 := fun i => (hx i).choose_spec
      have hinj : Function.Injective f := by
        intro a b hab
        have ha := (mem_kerChi26_iff.mp (hf a)).1
        have hb := (mem_kerChi26_iff.mp (hf b)).1
        have h1 : repSL a * (repSL b)⁻¹ =
            (repSL a * x * (repSL (f a))⁻¹) * (repSL b * x * (repSL (f b))⁻¹)⁻¹ := by
          rw [hab]; group
        exact repSL_distinct (by rw [h1]; exact (Gamma0 26).mul_mem ha ((Gamma0 26).inv_mem hb))
      have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
      intro k
      obtain ⟨i, rfl⟩ := hsurj k
      refine ⟨i, ?_⟩
      have hinv : (repSL i * x * (repSL (f i))⁻¹)⁻¹ = repSL (f i) * x⁻¹ * (repSL i)⁻¹ := by group
      rw [← hinv]
      exact kerChi26.inv_mem (hf i)
  intro γ hγ
  obtain ⟨j, hj⟩ := hP γ 0
  have h0 : repSL 0 = 1 := slToMat2Z_inj (by rw [repSL, slToMat2Z_mkSL, slToMat2Z_one]; rfl)
  rw [h0, one_mul] at hj
  have hjG : γ * (repSL j)⁻¹ ∈ Gamma0 26 := (mem_kerChi26_iff.mp hj).1
  have hrepj : repSL j ∈ Gamma0 26 := by
    have : (repSL j)⁻¹ = γ⁻¹ * (γ * (repSL j)⁻¹) := by group
    have hinv : (repSL j)⁻¹ ∈ Gamma0 26 := by
      rw [this]; exact (Gamma0 26).mul_mem ((Gamma0 26).inv_mem hγ) hjG
    simpa using (Gamma0 26).inv_mem hinv
  have hj0 : j = 0 := by
    apply repSL_distinct
    rw [h0, inv_one, mul_one]
    exact hrepj
  subst hj0
  simpa [h0] using hj

private lemma Afun_Gamma0_26_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 26) (z : ℍ) :
    Afun (γ • z) = Afun z := by
  have hk := Gamma0_26_le_kerChi26 γ hγ
  obtain ⟨hγ', hchi⟩ := mem_kerChi26_iff.mp hk
  have h := Afun_smul_Gamma0_26 ⟨γ, hγ'⟩ z
  rw [hchi, one_mul] at h
  exact h

private lemma Jfun_Gamma0_26_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 26) (z : ℍ) :
    Jfun (γ • z) = Jfun z := by
  unfold Jfun
  rw [Afun_Gamma0_26_invariant hγ z]

private lemma Gamma0_130_le_Gamma0_26 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 130) : γ ∈ Gamma0 26 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans (by decide : (26 : ℤ) ∣ 130) hγ

private lemma Ffun_Gamma0_130_invariant {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 130) (z : ℍ) :
    Ffun (γ • z) = Ffun z := by
  have h26 : γ ∈ Gamma0 26 := Gamma0_130_le_Gamma0_26 hγ
  have hJ1 : Jfun (γ • z) = Jfun z := Jfun_Gamma0_26_invariant h26 z
  have h130dvd : (130 : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have h5dvd : (5 : ℤ) ∣ γ 1 0 := dvd_trans (by decide : (5 : ℤ) ∣ 130) h130dvd
  have hdet5 : γ 0 0 * γ 1 1 - (5 * γ 0 1) * (γ 1 0 / 5) = 1 := by
    have hmul : (5 : ℤ) * (γ 1 0 / 5) = γ 1 0 := Int.mul_ediv_cancel' h5dvd
    have hγdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.2
    linear_combination hγdet - γ 0 1 * hmul
  let γ5 : SL(2, ℤ) := ⟨!![γ 0 0, 5 * γ 0 1; γ 1 0 / 5, γ 1 1], by
    simpa [Matrix.det_fin_two] using hdet5⟩
  have hγ5_26 : γ5 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases h130dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    show γ 1 0 / 5 = 26 * c
    rw [hc]
    have : (130 : ℤ) * c = 5 * (26 * c) := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by decide)]
  have hsmul5 : scaleH 5 (by decide) (γ • z) = γ5 • scaleH 5 (by decide) z := by
    refine (scaleH_smul_eq γ γ5 5 (by decide) rfl rfl ?_ rfl z).1
    exact Int.mul_ediv_cancel' h5dvd
  have hJ5 : Jfun (scaleH 5 (by decide) (γ • z)) = Jfun (scaleH 5 (by decide) z) := by
    rw [hsmul5, Jfun_Gamma0_26_invariant hγ5_26]
  unfold Ffun
  rw [hJ1, hJ5]

/-! ### Section 4: Atkin-Lehner involutions and 8-cusp decomposition on `Gamma0 130` -/

private def mkGLPos (a b c d : ℝ) (hdet : 0 < a * d - b * c) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by
    simpa [Matrix.det_fin_two] using hdet.ne')

private lemma mkGLPos_det (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    0 < (mkGLPos a b c d hdet).det.val := by
  simpa [mkGLPos, Matrix.det_fin_two] using hdet

private lemma coe_mkGLPos_smul (a b c d : ℝ) (hdet : 0 < a * d - b * c) (z : ℍ) :
    ((mkGLPos a b c d hdet • z : ℍ) : ℂ) =
      ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (mkGLPos_det a b c d hdet)]
  simp [mkGLPos, UpperHalfPlane.num, UpperHalfPlane.denom]

private def W26 : GL (Fin 2) ℝ := mkGLPos 0 (-1) 26 0 (by norm_num)

private lemma Afun_W26 (z : ℍ) : Afun (W26 • z) = Afun z := by
  have hW : ((W26 • z : ℍ) : ℂ) = -1 / (26 * (z : ℂ)) := by
    rw [W26, coe_mkGLPos_smul]; push_cast; ring
  have hStep (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (hkm : k * m = 26) :
      scaleH k hk (W26 • z) = ModularGroup.S • scaleH m hm z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    have hkmc : (k : ℂ) * (m : ℂ) = 26 := by exact_mod_cast hkm
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hkc, hmc, z.ne_zero]
    linear_combination -(z : ℂ) * hkmc
  have h1 : W26 • z = ModularGroup.S • scaleH 26 (by decide) z := by
    have := hStep 1 26 (by decide) (by decide) rfl
    have hs : scaleH 1 (by decide) (W26 • z) = W26 • z := by ext; simp [coe_scaleH]
    rwa [hs] at this
  have h2 := hStep 2 13 (by decide) (by decide) rfl
  have h13 := hStep 13 2 (by decide) (by decide) rfl
  have h26 := hStep 26 1 (by decide) (by decide) rfl
  have hs1 : scaleH 1 (by decide) z = z := by ext; simp [coe_scaleH]
  rw [hs1] at h26
  have hS (w : ℍ) : eta2 (ModularGroup.S • w) = (-I) * (w : ℂ) * eta2 w := by
    rw [eta2_smul_eq, show epsFun ModularGroup.S = epsHom ModularGroup.S from rfl,
      eps_S, zeta12_pow_9, coe_sl_denom]
    simp [ModularGroup.S]
  unfold Afun
  rw [h2, h13, h26, h1, hS, hS, hS, hS]
  simp only [coe_scaleH]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp [hz, I_ne_zero, eta2_ne_zero z, eta2_ne_zero (scaleH 26 (by decide) z)]
  ring

private lemma Jfun_W26 (z : ℍ) : Jfun (W26 • z) = Jfun z := by
  unfold Jfun; rw [Afun_W26]

private def W2_26 : GL (Fin 2) ℝ := mkGLPos 2 (-1) 26 (-12) (by norm_num)

private lemma Afun_W2_26 (z : ℍ) : Afun (W2_26 • z) = (Afun z)⁻¹ := by
  let a1 : SL(2, ℤ) := mkSL (1, -1, 13, -12) (by decide)
  let a2 : SL(2, ℤ) := mkSL (2, -1, 13, -6) (by decide)
  let a13 : SL(2, ℤ) := mkSL (1, -13, 1, -12) (by decide)
  let a26 : SL(2, ℤ) := mkSL (2, -13, 1, -6) (by decide)
  have hw1 : a1 = wordSL [.Si, .T (-13), .S, .T (-1)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw2 : a2 = wordSL [.Si, .T (-6), .Si, .T (2), .Si] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw13 : a13 = wordSL [.T (1), .S, .T (-12)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have hw26 : a26 = wordSL [.T (2), .S, .T (-6)] := slToMat2Z_inj (by
    rw [slToMat2Z_wordSL, slToMat2Z_mkSL]; decide)
  have heps : epsHom a2 * epsHom a13 = epsHom a1 * epsHom a26 := by
    rw [hw1, hw2, hw13, hw26, eps_wordSL, eps_wordSL, eps_wordSL, eps_wordSL,
      ← zeta12_pow_zmod, ← zeta12_pow_zmod]
    congr 2
  have hW : ((W2_26 • z : ℍ) : ℂ) = (2 * (z : ℂ) - 1) / (26 * (z : ℂ) - 12) := by
    rw [W2_26, coe_mkGLPos_smul]; push_cast; ring
  have hden0 : (26 * (z : ℂ) - 12) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp at him
    linarith [z.im_pos]
  have hden13 : (13 * (z : ℂ) - 6) ≠ 0 := by
    intro h
    have : 26 * (z : ℂ) - 12 = 2 * (13 * (z : ℂ) - 6) := by ring
    exact hden0 (by rw [this, h, mul_zero])
  have h1 : W2_26 • z = a1 • scaleH 2 (by decide) z := by
    ext
    rw [hW, coe_sl_smul, coe_scaleH]
    simp only [a1, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast; ring
  have h2 : scaleH 2 (by decide) (W2_26 • z) = a2 • z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul]
    simp only [a2, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden13 using 1; ring)]
    ring
  have h13 : scaleH 13 (by decide) (W2_26 • z) = a13 • scaleH 26 (by decide) z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [a13, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden0 using 1; ring)]
    ring
  have h26 : scaleH 26 (by decide) (W2_26 • z) = a26 • scaleH 13 (by decide) z := by
    ext
    rw [coe_scaleH, hW, coe_sl_smul, coe_scaleH]
    simp only [a26, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 (by convert hden13 using 1; ring)]
    ring
  have hd1 : UpperHalfPlane.denom a1 (scaleH 2 (by decide) z) = 26 * (z : ℂ) - 12 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a1, mkSL_10, mkSL_11]; push_cast; ring
  have hd2 : UpperHalfPlane.denom a2 z = 13 * (z : ℂ) - 6 := by
    rw [coe_sl_denom]; simp only [a2, mkSL_10, mkSL_11]; push_cast; ring
  have hd13 : UpperHalfPlane.denom a13 (scaleH 26 (by decide) z) = 26 * (z : ℂ) - 12 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a13, mkSL_10, mkSL_11]; push_cast; ring
  have hd26 : UpperHalfPlane.denom a26 (scaleH 13 (by decide) z) = 13 * (z : ℂ) - 6 := by
    rw [coe_sl_denom, coe_scaleH]; simp only [a26, mkSL_10, mkSL_11]; push_cast; ring
  unfold Afun
  rw [h2, h13, h26, h1, eta2_smul_eq, eta2_smul_eq, eta2_smul_eq, eta2_smul_eq,
    hd1, hd2, hd13, hd26]
  have he1 : epsFun a1 ≠ 0 := eps_ne_zero a1
  have he26 : epsFun a26 ≠ 0 := eps_ne_zero a26
  have heps' : epsFun a2 * epsFun a13 = epsFun a1 * epsFun a26 := heps
  have hnum_rew :
      epsFun a2 * (13 * (z : ℂ) - 6) * eta2 z *
        (epsFun a13 * (26 * (z : ℂ) - 12) * eta2 (scaleH 26 (by decide) z)) =
      (epsFun a1 * epsFun a26) * ((13 * (z : ℂ) - 6) * (26 * (z : ℂ) - 12) *
        (eta2 z * eta2 (scaleH 26 (by decide) z))) := by
    rw [← heps']; ring
  have hL : (epsFun a2 * (13 * (z : ℂ) - 6) * eta2 z *
        (epsFun a13 * (26 * (z : ℂ) - 12) * eta2 (scaleH 26 (by decide) z))) /
      (epsFun a1 * (26 * (z : ℂ) - 12) * eta2 (scaleH 2 (by decide) z) *
        (epsFun a26 * (13 * (z : ℂ) - 6) * eta2 (scaleH 13 (by decide) z))) =
      (eta2 z * eta2 (scaleH 26 (by decide) z)) /
      (eta2 (scaleH 2 (by decide) z) * eta2 (scaleH 13 (by decide) z)) := by
    rw [hnum_rew]
    field_simp [hden0, hden13, he1, he26, eta2_ne_zero z, eta2_ne_zero (scaleH 2 (by decide) z),
      eta2_ne_zero (scaleH 13 (by decide) z), eta2_ne_zero (scaleH 26 (by decide) z)]
    rw [div_self (by convert hden0 using 1; ring)]
  rw [hL, inv_div]

private lemma Jfun_W2_26 (z : ℍ) : Jfun (W2_26 • z) = Jfun z := by
  unfold Jfun
  rw [Afun_W2_26, inv_inv]
  ring

private def W2_130 : GL (Fin 2) ℝ := mkGLPos 16 (-1) 130 (-8) (by norm_num)
private def W5_130 : GL (Fin 2) ℝ := mkGLPos 5 (-1) 130 (-25) (by norm_num)
private def W130 : GL (Fin 2) ℝ := mkGLPos 0 (-1) 130 0 (by norm_num)

private lemma Ffun_W130 (z : ℍ) : Ffun (W130 • z) = Ffun z := by
  have h1 : W130 • z = W26 • scaleH 5 (by decide) z := by
    ext
    rw [W130, W26, coe_mkGLPos_smul, coe_mkGLPos_smul, coe_scaleH]
    push_cast; ring
  have h5 : scaleH 5 (by decide) (W130 • z) = W26 • z := by
    ext
    rw [coe_scaleH, W130, W26, coe_mkGLPos_smul, coe_mkGLPos_smul]
    push_cast
    have hz : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
    field_simp [hz]
    ring
  unfold Ffun
  rw [h5, h1, Jfun_W26, Jfun_W26]
  ring

private lemma Ffun_W5_130 (z : ℍ) : Ffun (W5_130 • z) = Ffun z := by
  let g1 : SL(2, ℤ) := mkSL (1, -1, 26, -25) (by decide)
  let g5 : SL(2, ℤ) := mkSL (5, -1, 26, -5) (by decide)
  have hg1 : g1 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g1, mkSL_10]
  have hg5 : g5 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g5, mkSL_10]
  have h1 : W5_130 • z = g1 • scaleH 5 (by decide) z := by
    ext
    rw [W5_130, coe_mkGLPos_smul, coe_sl_smul, coe_scaleH]
    simp only [g1, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast; ring
  have h5 : scaleH 5 (by decide) (W5_130 • z) = g5 • z := by
    have hden0 : (130 * (z : ℂ) + -25) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hden5 : (26 * (z : ℂ) + -5) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    ext
    rw [coe_scaleH, W5_130, coe_mkGLPos_smul, coe_sl_smul]
    simp only [g5, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hden0 hden5]
    ring
  unfold Ffun
  rw [h5, h1, Jfun_Gamma0_26_invariant hg1, Jfun_Gamma0_26_invariant hg5]
  ring

private lemma Ffun_W2_130 (z : ℍ) : Ffun (W2_130 • z) = Ffun z := by
  let g1 : SL(2, ℤ) := mkSL (-83, 7, -676, 57) (by decide)
  let g5 : SL(2, ℤ) := mkSL (-31, 3, -52, 5) (by decide)
  have hg1 : g1 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g1, mkSL_10]
  have hg5 : g5 ∈ Gamma0 26 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [g5, mkSL_10]
  have h1 : W2_130 • z = g1 • (W2_26 • z) := by
    change W2_130 • z = (mapGL ℝ g1) • (W2_26 • z)
    rw [← mul_smul]
    congr 1
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W2_130, W2_26, g1, mkGLPos, mkSL_00, mkSL_01, mkSL_10, mkSL_11, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix] <;> norm_num
  have h5 : scaleH 5 (by decide) (W2_130 • z) = g5 • (W2_26 • scaleH 5 (by decide) z) := by
    let w : ℍ := W2_26 • scaleH 5 (by decide) z
    have hdenA : (130 * (z : ℂ) + -8) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hdenB : (26 * (5 * (z : ℂ)) - 12) ≠ 0 := by
      intro h; have him := congr_arg Complex.im h; simp at him; linarith [z.im_pos]
    have hinner : (w : ℂ) = (2 * (5 * (z : ℂ)) - 1) / (26 * (5 * (z : ℂ)) - 12) := by
      dsimp [w]; rw [W2_26, coe_mkGLPos_smul, coe_scaleH]; push_cast; ring
    have hdenC : (-(52 : ℂ) * ((2 * (5 * (z : ℂ)) - 1) / (26 * (5 * (z : ℂ)) - 12)) + 5) ≠ 0 := by
      have h : UpperHalfPlane.denom g5 w ≠ 0 := UpperHalfPlane.denom_ne_zero (mapGL ℝ g5) w
      rw [coe_sl_denom, hinner] at h
      simp only [g5, mkSL_10, mkSL_11] at h
      push_cast at h
      exact h
    ext
    change ((scaleH 5 (by decide) (W2_130 • z) : ℍ) : ℂ) = ((g5 • w : ℍ) : ℂ)
    rw [coe_scaleH, W2_130, coe_mkGLPos_smul, coe_sl_smul, hinner]
    simp only [g5, mkSL_00, mkSL_01, mkSL_10, mkSL_11]
    push_cast
    rw [mul_div_assoc', div_eq_div_iff hdenA hdenC]
    set D : ℂ := 26 * (5 * (z : ℂ)) - 12
    field_simp [hdenB]
    dsimp [D]
    ring
  unfold Ffun
  rw [h5, h1, Jfun_Gamma0_26_invariant hg1, Jfun_W2_26, Jfun_Gamma0_26_invariant hg5, Jfun_W2_26]

private lemma smul_scale_pos {c : ℝ} (hc : 0 < c) (M N : GL (Fin 2) ℝ)
    (hMN : ∀ i j, (M : Matrix (Fin 2) (Fin 2) ℝ) i j = c * (N : Matrix (Fin 2) (Fin 2) ℝ) i j)
    (hM : 0 < M.det.val) (hN : 0 < N.det.val) (z : ℍ) :
    M • z = N • z := by
  ext
  rw [UpperHalfPlane.coe_smul_of_det_pos hM, UpperHalfPlane.coe_smul_of_det_pos hN]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hMN]
  push_cast
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hd : ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
      ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ≠ 0 := UpperHalfPlane.denom_ne_zero N z
  have hd' : (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
      (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ≠ 0 := by
    have : (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
        (c : ℂ) * ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
        (c : ℂ) * (((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (z : ℂ) +
          ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hc' hd
  field_simp [hc', hd, hd']

/-! General squarefree cusp decomposition for `Gamma0 130`:
For any `m ∣ 130`, we have an Atkin-Lehner matrix `W_m = B_m * diag(m, 1)` with `B_m ∈ SL(2, ℤ)`
such that `Ffun (W_m • z) = Ffun z`. -/

private structure ALData (m : ℕ) where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ
  hdet : (m : ℤ) * x * w - ((130 / m : ℕ) : ℤ) * y * z = 1
  W : GL (Fin 2) ℝ
  hW_det : 0 < W.det.val
  hW_eq : (W : Matrix (Fin 2) (Fin 2) ℝ) = !![(m : ℝ) * x, (y : ℝ); (130 : ℝ) * z, (m : ℝ) * w]
  hF_inv : ∀ τ : ℍ, Ffun (W • τ) = Ffun τ

private def alDataOfDiv (m : ℕ) (hm : m ∣ 130) : ALData m :=
  if h1 : m = 1 then
    h1 ▸ {
      x := 1, y := 0, z := 0, w := 1, hdet := by decide,
      W := 1, hW_det := by simp,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp,
      hF_inv := fun τ => by simp
    }
  else if h2 : m = 2 then
    h2 ▸ {
      x := 8, y := -1, z := 1, w := -4, hdet := by decide,
      W := W2_130, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W2_130, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W2_130
    }
  else if h5 : m = 5 then
    h5 ▸ {
      x := 1, y := -1, z := 1, w := -5, hdet := by decide,
      W := W5_130, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W5_130, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W5_130
    }
  else if h10 : m = 10 then
    h10 ▸ {
      x := -5, y := 9, z := -3, w := 7, hdet := by decide,
      W := W2_130 * W5_130,
      hW_det := by
        rw [map_mul, Units.val_mul]
        exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _),
      hW_eq := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [W2_130, W5_130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num,
      hF_inv := fun τ => by rw [mul_smul, Ffun_W2_130, Ffun_W5_130]
    }
  else if h13 : m = 13 then
    h13 ▸ {
      x := 9, y := 5, z := 7, w := 3, hdet := by decide,
      W := mkGLPos 117 5 910 39 (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos] <;> norm_num,
      hF_inv := fun τ => by
        have hM : (W2_130 * W5_130 * W130) • τ =
            mkGLPos 117 5 910 39 (by norm_num) • τ := by
          refine smul_scale_pos (c := 10) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W2_130, W5_130, W130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _))
              (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, mul_smul, Ffun_W2_130, Ffun_W5_130, Ffun_W130]
    }
  else if h26 : m = 26 then
    h26 ▸ {
      x := -1, y := -1, z := -5, w := -1, hdet := by decide,
      W := mkGLPos (-26) (-1) (-650) (-26) (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos] <;> norm_num,
      hF_inv := fun τ => by
        have hM : (W5_130 * W130) • τ = mkGLPos (-26) (-1) (-650) (-26) (by norm_num) • τ := by
          refine smul_scale_pos (c := 5) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W5_130, W130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, Ffun_W5_130, Ffun_W130]
    }
  else if h65 : m = 65 then
    h65 ▸ {
      x := -1, y := -8, z := -4, w := -1, hdet := by decide,
      W := mkGLPos (-65) (-8) (-520) (-65) (by norm_num),
      hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [mkGLPos] <;> norm_num,
      hF_inv := fun τ => by
        have hM : (W2_130 * W130) • τ = mkGLPos (-65) (-8) (-520) (-65) (by norm_num) • τ := by
          refine smul_scale_pos (c := 2) (by norm_num) _ _ ?_ ?_ (mkGLPos_det _ _ _ _ _) τ
          · intro i j; fin_cases i <;> fin_cases j <;>
              simp [W2_130, W130, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
          · simp only [map_mul, Units.val_mul]
            exact mul_pos (mkGLPos_det _ _ _ _ _) (mkGLPos_det _ _ _ _ _)
        rw [← hM, mul_smul, Ffun_W2_130, Ffun_W130]
    }
  else if h130 : m = 130 then
    h130 ▸ {
      x := 0, y := -1, z := 1, w := 0, hdet := by decide,
      W := W130, hW_det := mkGLPos_det _ _ _ _ _,
      hW_eq := by ext i j; fin_cases i <;> fin_cases j <;> simp [W130, mkGLPos] <;> norm_num,
      hF_inv := Ffun_W130
    }
  else
    False.elim (by
      have : m ∈ ({1, 2, 5, 10, 13, 26, 65, 130} : Finset ℕ) := by
        have hle : m ≤ 130 := Nat.le_of_dvd (by decide) hm
        interval_cases m <;> simp_all
      simp_all)

private lemma exists_cusp_decomp_130 (g : SL(2, ℤ)) :
    ∃ (γ₀ : SL(2, ℤ)) (W U : GL (Fin 2) ℝ),
      γ₀ ∈ Gamma0 130 ∧
      (∀ τ : ℍ, Ffun (W • τ) = Ffun τ) ∧
      0 < U.det.val ∧ U 1 0 = 0 ∧
      mapGL ℝ g = mapGL ℝ γ₀ * W * U := by
  let c : ℤ := g 1 0
  let d : ℤ := g 1 1
  let e : ℕ := Int.gcd c 130
  have he_dvd130 : e ∣ 130 := Nat.gcd_dvd_right _ _
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd130 (by decide)
  let m : ℕ := 130 / e
  have hm_dvd130 : m ∣ 130 := Nat.div_dvd_of_dvd he_dvd130
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd130 (by decide)
  have hem : e * m = 130 := Nat.mul_div_cancel' he_dvd130
  have h130divm : 130 / m = e := by rw [← hem, Nat.mul_div_cancel _ hm_pos]
  have hcop_em : Nat.Coprime e m := by
    have hle : e ≤ 130 := Nat.le_of_dvd (by decide) he_dvd130
    have hcop_all : ∀ k ≤ 130, k ∣ 130 → Nat.Coprime k (130 / k) := by decide
    exact hcop_all e hle he_dvd130
  have he_dvdc : (e : ℤ) ∣ c := Int.gcd_dvd_left c 130
  have hcop_cm : IsCoprime c (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hc_gcd : Nat.gcd (c.natAbs) m = 1 := by
      rcases he_dvdc with ⟨c', hc'⟩
      have hc'abs : c.natAbs = e * c'.natAbs := by
        rw [hc', Int.natAbs_mul, Int.natAbs_natCast]
      have hcop_c'm : Nat.Coprime c'.natAbs m := by
        have hg1 : Nat.gcd (e * c'.natAbs) (e * m) = e := by
          rw [← hc'abs, hem]; exact rfl
        rw [Nat.gcd_mul_left] at hg1
        have : Nat.gcd c'.natAbs m = 1 := by
          have := Nat.eq_of_mul_eq_mul_left he_pos (hg1.trans (mul_one e).symm)
          exact this
        exact this
      rw [hc'abs]
      exact hcop_em.mul_left hcop_c'm
    simpa [Int.gcd] using hc_gcd
  obtain ⟨u, v, huv⟩ := hcop_cm
  let k : ℤ := -d * u
  have hmk : (m : ℤ) ∣ c * k + d := by
    refine ⟨d * v, ?_⟩
    dsimp [k]
    linear_combination -d * huv
  let al := alDataOfDiv m hm_dvd130
  have hBdet : al.x * ((m : ℤ) * al.w) - al.y * ((e : ℤ) * al.z) = 1 := by
    have h := al.hdet
    rw [h130divm] at h
    linear_combination h
  let B : SL(2, ℤ) := mkSL (al.x, al.y, (e : ℤ) * al.z, (m : ℤ) * al.w) (by
    simpa [matDet] using hBdet)
  let γ₀ : SL(2, ℤ) := g * (ModularGroup.T ^ k) * B⁻¹
  have hγ₀_mem : γ₀ ∈ Gamma0 130 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmat : slToMat2Z γ₀ =
        matMul (matMul (slToMat2Z g) (1, k, 0, 1)) (matInv (al.x, al.y, (e : ℤ) * al.z, (m : ℤ) * al.w)) := by
      rw [slToMat2Z_mul, slToMat2Z_mul, slToMat2Z_inv, slToMat2Z_mkSL]
      have hTk : slToMat2Z (ModularGroup.T ^ k) = (1, k, 0, 1) := by
        simp [slToMat2Z, ModularGroup.coe_T_zpow]
      rw [hTk]
    have h10 : γ₀ 1 0 = c * ((m : ℤ) * al.w) - (c * k + d) * ((e : ℤ) * al.z) := by
      have := congr_arg (fun p => p.2.2.1) hmat
      simp only [slToMat2Z, matMul, matInv, c, d] at this
      linear_combination this
    rw [h10]
    rcases he_dvdc with ⟨c', hc'⟩
    rcases hmk with ⟨q, hq⟩
    have hemZ : (e : ℤ) * (m : ℤ) = 130 := by exact_mod_cast hem
    refine ⟨c' * al.w - q * al.z, ?_⟩
    rw [hq, hc']
    linear_combination (c' * al.w - q * al.z) * hemZ
  let U : GL (Fin 2) ℝ := mkGLPos ((m : ℝ)⁻¹) (-(k : ℝ) * (m : ℝ)⁻¹) 0 1 (by
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    simp [hmR])
  refine ⟨γ₀, al.W, U, hγ₀_mem, al.hF_inv, mkGLPos_det _ _ _ _ _, by simp [U, mkGLPos], ?_⟩
  have hBmul : mapGL ℝ B = al.W * mkGLPos ((m : ℝ)⁻¹) 0 0 1 (by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; simp [hmR]) := by
    apply Units.ext
    ext i j
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hemR : (e : ℝ) * (m : ℝ) = 130 := by exact_mod_cast hem
    fin_cases i <;> fin_cases j <;>
      simp [B, mkSL_00, mkSL_01, mkSL_10, mkSL_11, al.hW_eq, mkGLPos, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    · field_simp [hmR]
    · field_simp [hmR]; rw [← hemR]; ring
  have hUeq : mkGLPos ((m : ℝ)⁻¹) 0 0 1 (by
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; simp [hmR]) *
      mapGL ℝ (ModularGroup.T ^ (-k)) = U := by
    have hTmat : ((mapGL ℝ (ModularGroup.T ^ (-k)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, -(k : ℝ); 0, 1] := by
      set M : SL(2, ℤ) := ModularGroup.T ^ (-k)
      have hT : (M : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -k; 0, 1] :=
        ModularGroup.coe_T_zpow (-k)
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, hT]
    apply Units.ext
    ext i j
    change (((mkGLPos ((m : ℝ)⁻¹) 0 0 1 _ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((mapGL ℝ (ModularGroup.T ^ (-k)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
      ((U : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [hTmat]
    fin_cases i <;> fin_cases j <;>
      simp [U, mkGLPos, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hgeq : g = γ₀ * B * (ModularGroup.T ^ (-k)) := by
    dsimp [γ₀]
    rw [mul_assoc (g * ModularGroup.T ^ k), inv_mul_cancel, mul_one, mul_assoc,
      ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  calc mapGL ℝ g
      = mapGL ℝ (γ₀ * B * (ModularGroup.T ^ (-k))) := by rw [← hgeq]
    _ = mapGL ℝ γ₀ * (mapGL ℝ B * mapGL ℝ (ModularGroup.T ^ (-k))) := by
        simp [map_mul, mul_assoc]
    _ = mapGL ℝ γ₀ * al.W * U := by
        rw [hBmul, mul_assoc, hUeq, mul_assoc]

/-! ### Section 5: Exact q-expansion cancellation via truncated `List ℤ` polynomials -/

private def evalPoly (cs : List ℤ) (q : ℂ) : ℂ :=
  match cs with
  | [] => 0
  | c :: rest => (c : ℂ) + q * evalPoly rest q

private def addPoly : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addPoly as bs

private def negPoly (a : List ℤ) : List ℤ := a.map (- ·)

private def subPoly (a b : List ℤ) : List ℤ := addPoly a (negPoly b)

private def scalePoly (k : ℤ) (a : List ℤ) : List ℤ := a.map (k * ·)

private def mulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, b => addPoly (scalePoly a b) (0 :: mulPoly as b)

private def shiftPoly (n : ℕ) (a : List ℤ) : List ℤ := List.replicate n 0 ++ a

private def addPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (addPoly a b).take N
private def subPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (subPoly a b).take N
private def scalePolyN (N : ℕ) (k : ℤ) (a : List ℤ) : List ℤ := (scalePoly k a).take N
private def shiftPolyN (N : ℕ) (n : ℕ) (a : List ℤ) : List ℤ := (shiftPoly n a).take N
private def mulPolyN (N : ℕ) (a b : List ℤ) : List ℤ := (mulPoly (a.take N) (b.take N)).take N

private def powPolyN (N : ℕ) (a : List ℤ) : ℕ → List ℤ
  | 0 => [1].take N
  | n + 1 => mulPolyN N a (powPolyN N a n)

private lemma evalPoly_add (a b : List ℤ) (q : ℂ) :
    evalPoly (addPoly a b) q = evalPoly a q + evalPoly b q := by
  induction a generalizing b with
  | nil => simp [addPoly, evalPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [addPoly, evalPoly]
    | cons y ys =>
      simp [addPoly, evalPoly, ih]
      ring

private lemma evalPoly_neg (a : List ℤ) (q : ℂ) :
    evalPoly (negPoly a) q = -evalPoly a q := by
  induction a with
  | nil => simp [negPoly, evalPoly]
  | cons x xs ih =>
    simp only [negPoly, List.map_cons, evalPoly, Int.cast_neg]
    rw [← negPoly, ih]
    ring

private lemma evalPoly_sub (a b : List ℤ) (q : ℂ) :
    evalPoly (subPoly a b) q = evalPoly a q - evalPoly b q := by
  rw [subPoly, evalPoly_add, evalPoly_neg, sub_eq_add_neg]

private lemma evalPoly_scale (k : ℤ) (a : List ℤ) (q : ℂ) :
    evalPoly (scalePoly k a) q = (k : ℂ) * evalPoly a q := by
  induction a with
  | nil => simp [scalePoly, evalPoly]
  | cons x xs ih =>
    simp only [scalePoly, List.map_cons, evalPoly, Int.cast_mul]
    rw [← scalePoly, ih]
    ring

private lemma evalPoly_mul (a b : List ℤ) (q : ℂ) :
    evalPoly (mulPoly a b) q = evalPoly a q * evalPoly b q := by
  induction a with
  | nil => simp [mulPoly, evalPoly]
  | cons x xs ih =>
    simp [mulPoly, evalPoly_add, evalPoly_scale, evalPoly, ih]
    ring

private lemma evalPoly_shift (n : ℕ) (a : List ℤ) (q : ℂ) :
    evalPoly (shiftPoly n a) q = q ^ n * evalPoly a q := by
  induction n with
  | zero => simp [shiftPoly]
  | succ k ih =>
    simp only [shiftPoly, List.replicate_succ, List.cons_append, evalPoly, Int.cast_zero, zero_add]
    rw [← shiftPoly, ih, pow_succ']
    ring

private lemma evalPoly_split (n : ℕ) (a : List ℤ) (q : ℂ) :
    evalPoly a q = evalPoly (a.take n) q + q ^ n * evalPoly (a.drop n) q := by
  induction n generalizing a with
  | zero => simp [evalPoly]
  | succ k ih =>
    cases a with
    | nil => simp [evalPoly]
    | cons x xs =>
      simp only [List.take_succ_cons, List.drop_succ_cons, evalPoly]
      rw [ih xs]
      ring

private lemma evalPoly_zero_of_all_zero {l : List ℤ} (h : l.all (· == 0) = true) (q : ℂ) :
    evalPoly l q = 0 := by
  induction l with
  | nil => simp [evalPoly]
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [evalPoly, h.1, ih h.2]

private lemma evalPoly_bound (cs : List ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖evalPoly cs q‖ ≤ C := by
  induction cs with
  | nil => exact ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  | cons c rest ih =>
    obtain ⟨C, hC, hrest⟩ := ih
    refine ⟨|(c : ℝ)| + C, by positivity, fun q hq => ?_⟩
    simp only [evalPoly]
    calc ‖(c : ℂ) + q * evalPoly rest q‖
        ≤ ‖(c : ℂ)‖ + ‖q * evalPoly rest q‖ := norm_add_le _ _
      _ = |(c : ℝ)| + ‖q‖ * ‖evalPoly rest q‖ := by simp [norm_mul]
      _ ≤ |(c : ℝ)| + 1 * C := by gcongr; exact hrest q hq
      _ = |(c : ℝ)| + C := by ring

private def PolyApprox (N : ℕ) (f : ℂ → ℂ) (cs : List ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖f q - evalPoly cs q‖ ≤ C * ‖q‖ ^ N

private lemma polyApprox_bound {N : ℕ} {f : ℂ → ℂ} {cs : List ℤ} (h : PolyApprox N f cs) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℂ, ‖q‖ ≤ 1 → ‖f q‖ ≤ B := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cp, hCp, hp⟩ := evalPoly_bound cs
  refine ⟨Cp + C, by positivity, fun q hq => ?_⟩
  have h1 : ‖f q‖ ≤ ‖evalPoly cs q‖ + ‖f q - evalPoly cs q‖ := by
    simpa using norm_add_le (evalPoly cs q) (f q - evalPoly cs q)
  have hqN : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
  have h2 := hf q hq
  have h3 := hp q hq
  nlinarith

private lemma polyApprox_take {N : ℕ} {f : ℂ → ℂ} {cs : List ℤ} (h : PolyApprox N f cs) :
    PolyApprox N f (cs.take N) := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cd, hCd, hd⟩ := evalPoly_bound (cs.drop N)
  refine ⟨C + Cd, by positivity, fun q hq => ?_⟩
  have hsp : f q - evalPoly (cs.take N) q = (f q - evalPoly cs q) + q ^ N * evalPoly (cs.drop N) q := by
    rw [evalPoly_split N cs q]; ring
  rw [hsp]
  calc ‖(f q - evalPoly cs q) + q ^ N * evalPoly (cs.drop N) q‖
      ≤ ‖f q - evalPoly cs q‖ + ‖q ^ N * evalPoly (cs.drop N) q‖ := norm_add_le _ _
    _ = ‖f q - evalPoly cs q‖ + ‖q‖ ^ N * ‖evalPoly (cs.drop N) q‖ := by rw [norm_mul, norm_pow]
    _ ≤ C * ‖q‖ ^ N + ‖q‖ ^ N * Cd := by gcongr; exact hf q hq; exact hd q hq
    _ = (C + Cd) * ‖q‖ ^ N := by ring

private lemma polyApprox_self (N : ℕ) (cs : List ℤ) :
    PolyApprox N (evalPoly cs) (cs.take N) :=
  polyApprox_take ⟨0, le_rfl, fun q _ => by simp⟩

private lemma polyApprox_congr {N : ℕ} {f : ℂ → ℂ} {a b : List ℤ}
    (h : PolyApprox N f a) (hab : ((subPoly a b).take N).all (· == 0) = true) :
    PolyApprox N f b := by
  obtain ⟨C, hC, hf⟩ := h
  obtain ⟨Cd, hCd, hd⟩ := evalPoly_bound ((subPoly a b).drop N)
  refine ⟨C + Cd, by positivity, fun q hq => ?_⟩
  have hdiff : evalPoly a q - evalPoly b q = q ^ N * evalPoly ((subPoly a b).drop N) q := by
    rw [← evalPoly_sub, evalPoly_split N (subPoly a b) q, evalPoly_zero_of_all_zero hab q, zero_add]
  have hrew : f q - evalPoly b q = (f q - evalPoly a q) + (evalPoly a q - evalPoly b q) := by ring
  rw [hrew, hdiff]
  calc ‖(f q - evalPoly a q) + q ^ N * evalPoly ((subPoly a b).drop N) q‖
      ≤ ‖f q - evalPoly a q‖ + ‖q ^ N * evalPoly ((subPoly a b).drop N) q‖ := norm_add_le _ _
    _ = ‖f q - evalPoly a q‖ + ‖q‖ ^ N * ‖evalPoly ((subPoly a b).drop N) q‖ := by rw [norm_mul, norm_pow]
    _ ≤ C * ‖q‖ ^ N + ‖q‖ ^ N * Cd := by gcongr; exact hf q hq; exact hd q hq
    _ = (C + Cd) * ‖q‖ ^ N := by ring

private lemma polyApprox_add {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q + g q) (addPolyN N a b) := by
  apply polyApprox_take
  obtain ⟨C1, hC1, h1⟩ := hf
  obtain ⟨C2, hC2, h2⟩ := hg
  refine ⟨C1 + C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_add]
  have hrew : f q + g q - (evalPoly a q + evalPoly b q) = (f q - evalPoly a q) + (g q - evalPoly b q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly a q) + (g q - evalPoly b q)‖
      ≤ ‖f q - evalPoly a q‖ + ‖g q - evalPoly b q‖ := norm_add_le _ _
    _ ≤ C1 * ‖q‖ ^ N + C2 * ‖q‖ ^ N := by gcongr; exact h1 q hq; exact h2 q hq
    _ = (C1 + C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_sub {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q - g q) (subPolyN N a b) := by
  apply polyApprox_take
  obtain ⟨C1, hC1, h1⟩ := hf
  obtain ⟨C2, hC2, h2⟩ := hg
  refine ⟨C1 + C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_sub]
  have hrew : f q - g q - (evalPoly a q - evalPoly b q) = (f q - evalPoly a q) - (g q - evalPoly b q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly a q) - (g q - evalPoly b q)‖
      ≤ ‖f q - evalPoly a q‖ + ‖g q - evalPoly b q‖ := norm_sub_le _ _
    _ ≤ C1 * ‖q‖ ^ N + C2 * ‖q‖ ^ N := by gcongr; exact h1 q hq; exact h2 q hq
    _ = (C1 + C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_scale {N : ℕ} {f : ℂ → ℂ} {a : List ℤ} (k : ℤ)
    (hf : PolyApprox N f a) :
    PolyApprox N (fun q => (k : ℂ) * f q) (scalePolyN N k a) := by
  apply polyApprox_take
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨|(k : ℝ)| * C, by positivity, fun q hq => ?_⟩
  rw [evalPoly_scale, ← mul_sub, norm_mul]
  have hk : ‖(k : ℂ)‖ = |(k : ℝ)| := by simp
  rw [hk]
  calc |(k : ℝ)| * ‖f q - evalPoly a q‖ ≤ |(k : ℝ)| * (C * ‖q‖ ^ N) := by gcongr; exact h1 q hq
    _ = (|(k : ℝ)| * C) * ‖q‖ ^ N := by ring

private lemma polyApprox_shift {N : ℕ} {f : ℂ → ℂ} {a : List ℤ} (k : ℕ)
    (hf : PolyApprox N f a) :
    PolyApprox N (fun q => q ^ k * f q) (shiftPolyN N k a) := by
  apply polyApprox_take
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun q hq => ?_⟩
  rw [evalPoly_shift, ← mul_sub, norm_mul, norm_pow]
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq
  calc ‖q‖ ^ k * ‖f q - evalPoly a q‖ ≤ 1 * (C * ‖q‖ ^ N) := by gcongr; exact h1 q hq
    _ = C * ‖q‖ ^ N := one_mul _

private lemma polyApprox_mul {N : ℕ} {f g : ℂ → ℂ} {a b : List ℤ}
    (hf : PolyApprox N f a) (hg : PolyApprox N g b) :
    PolyApprox N (fun q => f q * g q) (mulPolyN N a b) := by
  have hf' := polyApprox_take hf
  have hg' := polyApprox_take hg
  apply polyApprox_take
  obtain ⟨Bf, hBf, hbf⟩ := polyApprox_bound hf'
  obtain ⟨C1, hC1, h1⟩ := hf'
  obtain ⟨C2, hC2, h2⟩ := hg'
  obtain ⟨Bb, hBb, hbb⟩ := evalPoly_bound (b.take N)
  refine ⟨C1 * Bb + Bf * C2, by positivity, fun q hq => ?_⟩
  rw [evalPoly_mul]
  have hrew : f q * g q - evalPoly (a.take N) q * evalPoly (b.take N) q =
      (f q - evalPoly (a.take N) q) * evalPoly (b.take N) q +
      f q * (g q - evalPoly (b.take N) q) := by ring
  rw [hrew]
  calc ‖(f q - evalPoly (a.take N) q) * evalPoly (b.take N) q +
          f q * (g q - evalPoly (b.take N) q)‖
      ≤ ‖(f q - evalPoly (a.take N) q) * evalPoly (b.take N) q‖ +
        ‖f q * (g q - evalPoly (b.take N) q)‖ := norm_add_le _ _
    _ = ‖f q - evalPoly (a.take N) q‖ * ‖evalPoly (b.take N) q‖ +
        ‖f q‖ * ‖g q - evalPoly (b.take N) q‖ := by rw [norm_mul, norm_mul]
    _ ≤ (C1 * ‖q‖ ^ N) * Bb + Bf * (C2 * ‖q‖ ^ N) := by
        gcongr; exact h1 q hq; exact hbb q hq; exact hbf q hq; exact h2 q hq
    _ = (C1 * Bb + Bf * C2) * ‖q‖ ^ N := by ring

private lemma polyApprox_pow {N : ℕ} {f : ℂ → ℂ} {a : List ℤ}
    (hf : PolyApprox N f a) (m : ℕ) :
    PolyApprox N (fun q => f q ^ m) (powPolyN N a m) := by
  induction m with
  | zero =>
    simpa [powPolyN, evalPoly] using polyApprox_self N [1]
  | succ k ih =>
    simpa [powPolyN, pow_succ'] using polyApprox_mul hf ih

private def oneAddQk (k : ℕ) : List ℤ := addPoly [1] (shiftPoly k [1])

private lemma evalPoly_oneAddQk (k : ℕ) (q : ℂ) :
    evalPoly (oneAddQk k) q = 1 + q ^ k := by
  simp [oneAddQk, evalPoly_add, evalPoly_shift, evalPoly]

private def P30Trunc : List ℤ := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9341, 11504, 14126]

private lemma polyApprox_P30 :
    PolyApprox 31 (fun q => ∏ k ∈ Finset.range 30,
      if 13 ∣ k + 1 then (1 : ℂ) else (1 + q ^ (k + 1)) ^ 2) P30Trunc := by
  have hstep {f : ℂ → ℂ} {a b : List ℤ} (k : ℕ) (hf : PolyApprox 31 f a)
      (hchk : ((subPoly (mulPolyN 31 a (powPolyN 31 (oneAddQk k) 2)) b).take 31).all (· == 0) = true) :
      PolyApprox 31 (fun q => f q * (1 + q ^ k) ^ 2) b := by
    have hfac : PolyApprox 31 (fun q => (1 + q ^ k) ^ 2) (powPolyN 31 (oneAddQk k) 2) :=
      polyApprox_pow ⟨0, le_rfl, fun q _ => by simp [evalPoly_oneAddQk]⟩ 2
    exact polyApprox_congr (polyApprox_mul hf hfac) hchk
  have h0 : PolyApprox 31 (fun _ => (1 : ℂ)) [1] := ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have h1 := hstep 1 h0 (b := [1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h2 := hstep 2 h1 (b := [1, 2, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h3 := hstep 3 h2 (b := [1, 2, 3, 6, 7, 8, 10, 8, 7, 6, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h4 := hstep 4 h3 (b := [1, 2, 3, 6, 9, 12, 16, 20, 22, 24, 26, 24, 22, 20, 16, 12, 9, 6, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide)
  have h5 := hstep 5 h4 (b := [1, 2, 3, 6, 9, 14, 20, 26, 34, 42, 51, 58, 65, 70, 73, 76, 73, 70, 65, 58, 51, 42, 34, 26, 20, 14, 9, 6, 3, 2, 1]) (by decide)
  have h6 := hstep 6 h5 (b := [1, 2, 3, 6, 9, 14, 22, 30, 40, 54, 69, 86, 106, 124, 144, 166, 184, 200, 215, 224, 231, 236, 231, 224, 215, 200, 184, 166, 144, 124, 106]) (by decide)
  have h7 := hstep 7 h6 (b := [1, 2, 3, 6, 9, 14, 22, 32, 44, 60, 81, 104, 134, 168, 205, 248, 295, 344, 396, 450, 501, 554, 603, 646, 684, 716, 738, 752, 760, 752, 738]) (by decide)
  have h8 := hstep 8 h7 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 64, 87, 116, 152, 196, 249, 312, 384, 466, 561, 664, 778, 904, 1035, 1174, 1318, 1464, 1611, 1756, 1896, 2028, 2149]) (by decide)
  have h9 := hstep 9 h8 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 91, 122, 164, 214, 277, 356, 448, 558, 690, 840, 1013, 1214, 1436, 1686, 1964, 2264, 2589, 2942, 3311, 3700, 4109]) (by decide)
  have h10 := hstep 10 h9 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 126, 170, 226, 295, 384, 492, 622, 782, 972, 1196, 1460, 1767, 2120, 2527, 2990, 3507, 4090, 4737, 5446, 6226]) (by decide)
  have h11 := hstep 11 h10 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 174, 232, 307, 402, 520, 666, 846, 1064, 1328, 1646, 2020, 2462, 2982, 3586, 4284, 5088, 6003, 7042, 8216]) (by decide)
  have h12 := hstep 12 h11 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 313, 414, 538, 694, 890, 1128, 1420, 1778, 2206, 2718, 3331, 4052, 4901, 5898, 7052, 8388, 9930]) (by decide)
  -- k = 13 skipped (13 ∣ 13)
  have h14 := hstep 14 h12 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 418, 544, 706, 908, 1156, 1464, 1842, 2298, 2850, 3517, 4308, 5253, 6370, 7679, 9218, 11009]) (by decide)
  have h15 := hstep 15 h14 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 548, 712, 920, 1174, 1492, 1886, 2362, 2942, 3649, 4494, 5509, 6722, 8151, 9848, 11846]) (by decide)
  have h16 := hstep 16 h15 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 716, 926, 1186, 1510, 1914, 2406, 3006, 3741, 4626, 5695, 6978, 8503, 10320, 12476]) (by decide)
  have h17 := hstep 17 h16 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 930, 1192, 1522, 1932, 2434, 3050, 3805, 4718, 5827, 7164, 8759, 10672, 12948]) (by decide)
  have h18 := hstep 18 h17 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1196, 1528, 1944, 2452, 3078, 3849, 4782, 5919, 7296, 8945, 10928, 13300]) (by decide)
  have h19 := hstep 19 h18 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1532, 1950, 2464, 3096, 3877, 4826, 5983, 7388, 9077, 11114, 13556]) (by decide)
  have h20 := hstep 20 h19 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1954, 2470, 3108, 3895, 4854, 6027, 7452, 9169, 11246, 13742]) (by decide)
  have h21 := hstep 21 h20 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2474, 3114, 3907, 4872, 6055, 7496, 9233, 11338, 13874]) (by decide)
  have h22 := hstep 22 h21 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3118, 3913, 4884, 6073, 7524, 9277, 11402, 13966]) (by decide)
  have h23 := hstep 23 h22 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3917, 4890, 6085, 7542, 9305, 11446, 14030]) (by decide)
  have h24 := hstep 24 h23 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4894, 6091, 7554, 9323, 11474, 14074]) (by decide)
  have h25 := hstep 25 h24 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7560, 9335, 11492, 14102]) (by decide)
  -- k = 26 skipped (13 ∣ 26)
  have h27 := hstep 27 h25 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9339, 11498, 14114]) (by decide)
  have h28 := hstep 28 h27 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9341, 11502, 14120]) (by decide)
  have h29 := hstep 29 h28 (b := [1, 2, 3, 6, 9, 14, 22, 32, 46, 66, 93, 128, 176, 236, 315, 420, 550, 718, 932, 1198, 1534, 1956, 2476, 3120, 3919, 4896, 6095, 7562, 9341, 11504, 14124]) (by decide)
  have h30 := hstep 30 h29 (b := P30Trunc) (by decide)
  convert h30 using 1
  ext q
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, mul_one,
    show ¬ (13 ∣ 1) by decide, show ¬ (13 ∣ 2) by decide, show ¬ (13 ∣ 3) by decide,
    show ¬ (13 ∣ 4) by decide, show ¬ (13 ∣ 5) by decide, show ¬ (13 ∣ 6) by decide,
    show ¬ (13 ∣ 7) by decide, show ¬ (13 ∣ 8) by decide, show ¬ (13 ∣ 9) by decide,
    show ¬ (13 ∣ 10) by decide, show ¬ (13 ∣ 11) by decide, show ¬ (13 ∣ 12) by decide,
    show (13 ∣ 13) by decide, show ¬ (13 ∣ 14) by decide, show ¬ (13 ∣ 15) by decide,
    show ¬ (13 ∣ 16) by decide, show ¬ (13 ∣ 17) by decide, show ¬ (13 ∣ 18) by decide,
    show ¬ (13 ∣ 19) by decide, show ¬ (13 ∣ 20) by decide, show ¬ (13 ∣ 21) by decide,
    show ¬ (13 ∣ 22) by decide, show ¬ (13 ∣ 23) by decide, show ¬ (13 ∣ 24) by decide,
    show ¬ (13 ∣ 25) by decide, show (13 ∣ 26) by decide, show ¬ (13 ∣ 27) by decide,
    show ¬ (13 ∣ 28) by decide, show ¬ (13 ∣ 29) by decide, show ¬ (13 ∣ 30) by decide,
    ↓reduceIte]

private def Q29Poly : List ℤ := [1, -2, 1, -2, 4, -4, 5, -6, 9, -12, 13, -16, 21, -24, 25, -34, 42, -46, 54, -64, 78, -88, 98, -116, 139, -158, 178, -212, 242]

private def J1Poly31 : List ℤ := [1, 0, 4, 4, 10, 12, 26, 28, 51, 60, 102, 116, 189, 220, 336, 396, 575, 684, 974, 1152, 1588, 1892, 2554, 3032, 4017, 4780, 6234, 7404, 9519, 11292, 14368]

private def J5Poly31 : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 10, 0, 0, 0, 0, 12, 0, 0, 0, 0, 26]

private def substPow5 : List ℤ → List ℤ
  | [] => []
  | c :: cs => c :: 0 :: 0 :: 0 :: 0 :: substPow5 cs

private lemma evalPoly_substPow5 (a : List ℤ) (q : ℂ) :
    evalPoly (substPow5 a) q = evalPoly a (q ^ 5) := by
  induction a with
  | nil => simp [substPow5, evalPoly]
  | cons c cs ih =>
    simp [substPow5, evalPoly, ih]
    ring

private lemma P30_mul_Q29_check :
    ((subPoly (mulPolyN 29 P30Trunc Q29Poly) [1]).take 29).all (· == 0) = true := by decide

private lemma J1_match_check :
    ((subPoly (addPolyN 31 (subPolyN 31 P30Trunc (shiftPolyN 31 1 [2])) (shiftPolyN 31 2 Q29Poly))
      J1Poly31).take 31).all (· == 0) = true := by decide

private lemma J5_match_check :
    ((subPoly (substPow5 J1Poly31) J5Poly31).take 31).all (· == 0) = true := by decide

private def evalTerms : List (ℤ × ℕ × ℕ × ℕ) → ℂ → ℂ → ℂ → ℂ
  | [], _, _, _ => 0
  | (c, k, a, b) :: rest, q, S, P => (c : ℂ) * q ^ k * S ^ a * P ^ b + evalTerms rest q S P

private def phi4Terms : List (ℤ × ℕ × ℕ × ℕ) :=
  [
    (1, 0, 6, 0),
    (-20, 5, 5, 0),
    (-36, 4, 4, 1),
    (150, 10, 4, 0),
    (20, 3, 3, 2),
    (520, 9, 3, 1),
    (-500, 15, 3, 0),
    (20, 2, 2, 3),
    (924, 8, 2, 2),
    (-1880, 14, 2, 1),
    (625, 20, 2, 0),
    (520, 7, 1, 3),
    (-1380, 13, 1, 2),
    (680, 19, 1, 1),
    (-1, 0, 0, 5),
    (90, 6, 0, 4),
    (-397, 12, 0, 3),
    (540, 18, 0, 2),
    (-196, 24, 0, 1)
  ]

private def S1Poly : List ℤ := [1, 0, 0, 0, 1, 0, 4, 4, 10, 12, 30, 28, 51, 60, 102, 120, 189, 220, 336, 396, 585, 684, 974, 1152, 1588, 1904, 2554, 3032, 4017, 4780, 6260]
private def S2Poly : List ℤ := [1, 0, 0, 0, 2, 0, 8, 8, 21, 24, 68, 64, 138, 176, 360, 472, 916, 1264, 2252, 3200, 5436, 7688, 12416, 17672, 27535, 39000, 58968, 82768, 122240, 170272, 246348]
private def S3Poly : List ℤ := [1, 0, 0, 0, 3, 0, 12, 12, 33, 36, 114, 108, 262, 348, 786, 1068, 2259, 3264, 6190, 9216, 16686, 24904, 43032, 65304, 109456, 166596, 272526, 414636, 664035, 1007616, 1584414]
private def S4Poly : List ℤ := [1, 0, 0, 0, 4, 0, 16, 16, 46, 48, 168, 160, 424, 576, 1392, 1920, 4297, 6352, 12608, 19264, 36604, 56464, 102480, 161728, 284730, 451888, 776360, 1234848, 2074820, 3296368, 5440056]
private def S5Poly : List ℤ := [1, 0, 0, 0, 5, 0, 20, 20, 60, 60, 230, 220, 625, 860, 2190, 3040, 7110, 10660, 21980, 34180, 67596, 106740, 201390, 326580, 596710, 974340, 1735200, 2844220, 4948680, 8112960, 13866814]
private def S6Poly : List ℤ := [1, 0, 0, 0, 6, 0, 24, 24, 75, 72, 300, 288, 866, 1200, 3192, 4440, 10779, 16320, 34796, 54816, 112206, 180344, 351384, 581472, 1094934, 1826064, 3347148, 5612016, 10041282, 16859712, 29633564]
private def R1Poly : List ℤ := [1, 0, 4, 4, 10, 12, 26, 28, 51, 60, 106, 116, 205, 236, 376, 448, 679, 812, 1194, 1432, 2054, 2460, 3462, 4156, 5701, 6904, 9258, 11224, 14853, 17964, 23494]
private def R2Poly : List ℤ := [1, 0, 8, 8, 36, 56, 148, 232, 506, 792, 1508, 2304, 4106, 6128, 10316, 15264, 24611, 35944, 56156, 81080, 123322, 176080, 262164, 370376, 541293, 757848, 1089620, 1512608, 2144632, 2952968, 4135760]
private def R3Poly : List ℤ := [1, 0, 12, 12, 78, 132, 430, 804, 2037, 3796, 8286, 15060, 29935, 52572, 97860, 166896, 295344, 490836, 835898, 1357692, 2241930, 3569584, 5746776, 8988672, 14165463, 21809724, 33742452, 51222000, 77984490, 116876604, 175438468]
private def R4Poly : List ℤ := [1, 0, 16, 16, 136, 240, 936, 1936, 5572, 11696, 28616, 58656, 129332, 255616, 524072, 998272, 1935898, 3565456, 6617192, 11824832, 21177604, 36851408, 64069728, 108907552, 184649450, 307436864, 510082976, 833781520, 1357435628, 2182577376, 3494419232]
private def R5Poly : List ℤ := [1, 0, 20, 20, 210, 380, 1730, 3820, 12295, 28140, 75794, 170260, 410385, 889260, 1983680, 4131744, 8689085, 17429180, 34962250, 67757920, 130719990, 245645060, 458540730, 838343300, 1521269765, 2714192192, 4805517390, 8389023960, 14534989135, 24883345820, 42293301226]
private def T1Poly : List ℤ := [1, 0, 0, 0, 6, 0, 24, 24, 75, 72, 300, 288, 866, 1200, 3192, 4440, 10779, 16320, 34796, 54816, 112206, 180344, 351384, 581472, 1094934, 1826064, 3347148, 5612016, 10041282, 16859712, 29633564]
private def T2Poly : List ℤ := [0, 0, 0, 0, 0, -20, 0, 0, 0, -100, 0, -400, -400, -1200, -1200, -4600, -4400, -12500, -17200, -43800, -60800, -142200, -213200, -439600, -683600, -1351920, -2134800, -4027800, -6531600, -11934200, -19486800]
private def M3Poly : List ℤ := [1, 0, 4, 4, 14, 12, 58, 60, 201, 284, 786, 1116, 2765, 4260, 9244, 14760, 30542, 49828, 97970, 163556, 309366, 518784, 952128, 1599928, 2858692, 4795532, 8397240, 14028996, 24146726, 40139640, 68073758]
private def T3Poly : List ℤ := [0, 0, 0, 0, -36, 0, -144, -144, -504, -432, -2088, -2160, -7236, -10224, -28296, -40176, -99540, -153360, -332784, -531360, -1099512, -1793808, -3526920, -5888016, -11137176, -18676224, -34276608, -57597408, -102912912, -172639152, -302300640]
private def T4Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 150, 0, 0, 0, 600, 0, 2400, 2400, 6900, 7200, 25200, 24000, 63600, 86400, 208800, 288000, 644550, 952800, 1891200, 2889600, 5490600]
private def M5Poly : List ℤ := [1, 0, 8, 8, 39, 56, 184, 268, 743, 1188, 2858, 4764, 10722, 18332, 38446, 66956, 133262, 232152, 444406, 773088, 1433459, 2482600, 4493492, 7732356, 13710840, 23420208, 40799380, 69093728, 118506048, 198873820, 336338068]
private def T5Poly : List ℤ := [0, 0, 0, 20, 0, 160, 160, 780, 1120, 3680, 5360, 14860, 23760, 57160, 95280, 214440, 366640, 768920, 1339120, 2665240, 4643040, 8888120, 15461760, 28669180, 49652000, 89869840, 154647120, 274216800, 468404160, 815987600, 1381874560]
private def M6Poly : List ℤ := [1, 0, 4, 4, 13, 12, 50, 52, 162, 228, 598, 848, 2006, 3056, 6338, 9944, 19652, 31304, 59016, 95864, 174390, 284144, 502454, 818836, 1410489, 2290424, 3865160, 6239084, 10344232, 16587088, 27081892]
private def T6Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 520, 0, 2080, 2080, 6760, 6240, 26000, 27040, 84240, 118560, 310960, 440960, 1043120, 1589120, 3295760, 5170880, 10219040, 16278080, 30688320, 49849280, 90682800, 147754880]
private def T7Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -500, 0, 0, 0, -1500, 0, -6000, -6000, -16500, -18000, -57000, -54000, -131000, -174000, -393000, -534000]
private def M8Poly : List ℤ := [1, 0, 12, 12, 80, 132, 462, 836, 2310, 4276, 10186, 18952, 41385, 76440, 157446, 289092, 569743, 1036736, 1976220, 3555488, 6591331, 11713516, 21209504, 37204336, 66011972, 114317264, 199244350, 340764008, 584575780, 987804912, 1670408514]
private def T8Poly : List ℤ := [0, 0, 20, 0, 240, 240, 1600, 2640, 9240, 16720, 46200, 85520, 203720, 379040, 827700, 1528800, 3148920, 5781840, 11394860, 20734720, 39524400, 71109760, 131826620, 234270320, 424190080, 744086720, 1320239440, 2286345280, 3984887000, 6815280160, 11691515600]
private def M9Poly : List ℤ := [1, 0, 8, 8, 38, 56, 172, 256, 663, 1056, 2392, 3928, 8380, 14024, 28112, 47776, 91237, 154704, 284596, 480152, 855762, 1432856, 2491936, 4135464, 7043723, 11583104, 19376308, 31549328, 51939278, 83708784, 135806956]
private def T9Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 924, 0, 7392, 7392, 35112, 51744, 158928, 236544, 612612, 975744, 2210208, 3629472, 7743120, 12958176, 25975488, 44145024, 84302988, 142946496, 262966704, 443660448, 790724088, 1323958944, 2302548864]
private def M10Poly : List ℤ := [1, 0, 4, 4, 12, 12, 42, 44, 124, 172, 422, 592, 1327, 1984, 3902, 5964, 11136, 17120, 30544, 47580, 82095, 127960, 215018, 334588, 548097, 848292, 1360388, 2088044, 3285553, 4996508, 7728586]
private def T10Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1880, 0, -7520, -7520, -22560, -22560, -78960, -82720, -233120, -323360, -793360, -1112960, -2494760, -3729920, -7335760, -11212320, -20935680]
private def T11Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 625, 0, 0, 0, 1250, 0, 5000, 5000, 13125, 15000, 42500]
private def M12Poly : List ℤ := [1, 0, 12, 12, 79, 132, 446, 820, 2173, 4036, 9226, 16996, 35555, 64316, 126784, 226084, 426332, 749652, 1367622, 2370496, 4207766, 7189192, 12464692, 20984732, 35635053, 59124824, 98533120, 161176164, 264066078, 426068480, 687268618]
private def T12Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 520, 0, 6240, 6240, 41080, 68640, 231920, 426400, 1129960, 2098720, 4797520, 8837920, 18488600, 33444320, 65927680, 117563680, 221692640, 389819040, 711163440, 1232657920, 2188038320, 3738379840, 6481639840, 10912060640]
private def M13Poly : List ℤ := [1, 0, 8, 8, 37, 56, 160, 244, 584, 924, 1942, 3108, 6175, 9956, 18742, 30552, 55090, 89428, 155760, 250756, 423212, 673460, 1107298, 1739188, 2794349, 4333132, 6822652, 10445532, 16158231, 24436712, 37209298]
private def T13Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1380, 0, -11040, -11040, -51060, -77280, -220800, -336720, -805920, -1275120, -2679960, -4289040, -8521500, -13739280, -25863960, -42161760, -76024200, -123410640]
private def M14Poly : List ℤ := [1, 0, 4, 4, 11, 12, 34, 36, 87, 116, 258, 348, 727, 1044, 1920, 2804, 4857, 7036, 11586, 16748, 26555, 38012, 58534, 83112, 124617, 175524, 257558, 359508, 518208, 717032, 1017580]
private def T14Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 680, 0, 2720, 2720, 7480, 8160, 23120, 24480, 59160, 78880, 175440, 236640]
private def T15Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1730, -3820, -12295, -28140, -75794, -170260, -410385, -889260, -1983680, -4131744, -8689085, -17429180, -34962250, -67757920, -130719990, -245645060, -458540730, -838343300, -1521269765, -2714192192, -4805517390, -8389023960, -14534989135, -24883345820, -42293301226]
private def T16Poly : List ℤ := [0, 0, 0, 0, 0, 0, 90, 0, 1440, 1440, 12240, 21600, 84240, 174240, 501480, 1052640, 2575440, 5279040, 11639880, 23005440, 47166480, 89844480, 174230820, 320891040, 595547280, 1064234880, 1905984360, 3316626720, 5766275520, 9801679680, 16618450500]
private def T17Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -397, 0, -4764, -4764, -30966, -52404, -170710, -319188, -808689, -1507012, -3289542, -5978820, -11884195, -20871084, -38850420, -66257712, -117251568, -194861892, -331851506]
private def T18Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 540, 0, 4320, 4320, 19440, 30240, 79920, 125280, 273240, 427680, 814320, 1244160, 2217240]
private def T19Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -196, 0, -784, -784, -1960, -2352, -5096]
private def C1Poly : List ℤ := [-1, 0, 0, 0, -6, 0, -24, -24, -75, -72, -300, -288, -866, -1200, -3192, -4440, -10779, -16320, -34796, -54816, -112206, -180344, -351384, -581472, -1094934, -1826064, -3347148, -5612016, -10041282, -16859712, -29633564]
private def C2Poly : List ℤ := [-1, 0, 0, 0, -6, 20, -24, -24, -75, 28, -300, 112, -466, 0, -1992, 160, -6379, -3820, -17596, -11016, -51406, -38144, -138184, -141872, -411334, -474144, -1212348, -1584216, -3509682, -4925512, -10146764]
private def C3Poly : List ℤ := [-1, 0, 0, 0, 30, 20, 120, 120, 429, 460, 1788, 2272, 6770, 10224, 26304, 40336, 93161, 149540, 315188, 520344, 1048106, 1755664, 3388736, 5746144, 10725842, 18202080, 33064260, 56013192, 99403230, 167713640, 292153876]
private def C4Poly : List ℤ := [-1, 0, 0, 0, 30, 20, 120, 120, 429, 460, 1638, 2272, 6770, 10224, 25704, 40336, 90761, 147140, 308288, 513144, 1022906, 1731664, 3325136, 5659744, 10517042, 17914080, 32419710, 55060392, 97512030, 164824040, 286663276]
private def C5Poly : List ℤ := [-1, 0, 0, -20, 30, -140, -40, -660, -691, -3220, -3722, -12588, -16990, -46936, -69576, -174104, -275879, -621780, -1030832, -2152096, -3620134, -7156456, -12136624, -23009436, -39134958, -71955760, -122227410, -219156408, -370892130, -651163560, -1095211284]
private def C6Poly : List ℤ := [-1, 0, 0, -20, 30, -140, -40, -660, -691, -3740, -3722, -14668, -19070, -53696, -75816, -200104, -302919, -706020, -1149392, -2463056, -4061094, -8199576, -13725744, -26305196, -44305838, -82174800, -138505490, -249844728, -420741410, -741846360, -1242966164]
private def C7Poly : List ℤ := [-1, 0, 0, -20, 30, -140, -40, -660, -691, -3740, -3722, -14668, -19070, -53696, -75816, -199604, -302919, -706020, -1149392, -2461556, -4061094, -8193576, -13719744, -26288696, -44287838, -82117800, -138451490, -249713728, -420567410, -741453360, -1242432164]
private def C8Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -9931, -20460, -49922, -100188, -222790, -432736, -903516, -1728404, -3451839, -6487860, -12544252, -23196276, -43585494, -79303336, -145546364, -260559016, -468477918, -826204520, -1458690930, -2536059008, -4405454410, -7556733520, -12933947764]
private def C9Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -10855, -20460, -57314, -107580, -257902, -484480, -1062444, -1964948, -4064451, -7463604, -14754460, -26825748, -51328614, -92261512, -171521852, -304704040, -552780906, -969151016, -1721657634, -2979719456, -5196178498, -8880692464, -15236496628]
private def C10Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -10855, -20460, -57314, -107580, -257902, -484480, -1060564, -1964948, -4056931, -7456084, -14731900, -26803188, -51249654, -92178792, -171288732, -304380680, -551987546, -968038056, -1719162874, -2975989536, -5188842738, -8869480144, -15215560948]
private def C11Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3300, -10855, -20460, -57314, -107580, -257902, -484480, -1060564, -1964948, -4056931, -7456084, -14731900, -26803188, -51250279, -92178792, -171288732, -304380680, -551988796, -968038056, -1719167874, -2975994536, -5188855863, -8869495144, -15215603448]
private def C12Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3820, -10855, -26700, -63554, -148660, -326542, -716400, -1486964, -3094908, -6155651, -12253604, -23569820, -45291788, -84694599, -158106472, -288852412, -526073320, -941807836, -1679201496, -2951825794, -5164032856, -8927235703, -15351134984, -26127664088]
private def C13Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3820, -10855, -26700, -63554, -148660, -326542, -715020, -1486964, -3083868, -6144611, -12202544, -23492540, -45070988, -84357879, -157300552, -287577292, -523393360, -937518796, -1670679996, -2938086514, -5138168896, -8885073943, -15275110784, -26004253448]
private def C14Poly : List ℤ := [-1, 0, -20, -20, -210, -380, -1640, -3820, -10855, -26700, -63554, -148660, -326542, -715020, -1486964, -3083868, -6144611, -12202544, -23492540, -45071668, -84357879, -157303272, -287580012, -523400840, -937526956, -1670703116, -2938110994, -5138228056, -8885152823, -15275286224, -26004490088]
private def C15Poly : List ℤ := [0, 0, 0, 0, 0, 0, 90, 0, 1440, 1440, 12240, 21600, 83843, 174240, 496716, 1047876, 2544474, 5226636, 11469710, 22686252, 46362111, 88341788, 170960718, 314942460, 583742809, 1043489076, 1867406396, 3250795904, 5649836312, 9608059596, 16288811138]
private def C16Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -397, 0, -4764, -4764, -30966, -52404, -170170, -319188, -804369, -1502692, -3270102, -5948580, -11804471, -20745804, -38577964, -65830816, -116439208, -193620084, -329639362]
private def C17Poly : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 540, 0, 4320, 4320, 19440, 30240, 79724, 125280, 272456, 426896, 812360, 1241808, 2212144]

private lemma polyApprox_Phi4 :
    PolyApprox 31 (fun q =>
      evalTerms phi4Terms q
        (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q)
        (evalPoly J1Poly31 q * evalPoly J5Poly31 q)) [] := by
  have hJ1 : PolyApprox 31 (fun q => evalPoly J1Poly31 q) J1Poly31 :=
    ⟨0, le_rfl, fun _ _ => by simp⟩
  have hJ5 : PolyApprox 31 (fun q => evalPoly J5Poly31 q) J5Poly31 :=
    ⟨0, le_rfl, fun _ _ => by simp⟩
  have hS1 : PolyApprox 31 (fun q => q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) S1Poly :=
    polyApprox_congr (polyApprox_add (polyApprox_shift 4 hJ1) hJ5) (b := S1Poly) (by decide)
  have hR1 : PolyApprox 31 (fun q => evalPoly J1Poly31 q * evalPoly J5Poly31 q) R1Poly :=
    polyApprox_congr (polyApprox_mul hJ1 hJ5) (b := R1Poly) (by decide)
  have hS2 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2) S2Poly := by
    have h := polyApprox_congr (polyApprox_mul hS1 hS1) (b := S2Poly) (by decide)
    convert h using 1; ext q; ring
  have hS3 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3) S3Poly := by
    have h := polyApprox_congr (polyApprox_mul hS2 hS1) (b := S3Poly) (by decide)
    convert h using 1; ext q; ring
  have hS4 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 4) S4Poly := by
    have h := polyApprox_congr (polyApprox_mul hS3 hS1) (b := S4Poly) (by decide)
    convert h using 1; ext q; ring
  have hS5 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 5) S5Poly := by
    have h := polyApprox_congr (polyApprox_mul hS4 hS1) (b := S5Poly) (by decide)
    convert h using 1; ext q; ring
  have hS6 : PolyApprox 31 (fun q => (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 6) S6Poly := by
    have h := polyApprox_congr (polyApprox_mul hS5 hS1) (b := S6Poly) (by decide)
    convert h using 1; ext q; ring
  have hR2 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) R2Poly := by
    have h := polyApprox_congr (polyApprox_mul hR1 hR1) (b := R2Poly) (by decide)
    convert h using 1; ext q; ring
  have hR3 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) R3Poly := by
    have h := polyApprox_congr (polyApprox_mul hR2 hR1) (b := R3Poly) (by decide)
    convert h using 1; ext q; ring
  have hR4 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 4) R4Poly := by
    have h := polyApprox_congr (polyApprox_mul hR3 hR1) (b := R4Poly) (by decide)
    convert h using 1; ext q; ring
  have hR5 : PolyApprox 31 (fun q => (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 5) R5Poly := by
    have h := polyApprox_congr (polyApprox_mul hR4 hR1) (b := R5Poly) (by decide)
    convert h using 1; ext q; ring
  have hS0 : PolyApprox 31 (fun _ : ℂ => (1 : ℂ)) [1] := ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have hR0 : PolyApprox 31 (fun _ : ℂ => (1 : ℂ)) [1] := hS0
  have hT1 : PolyApprox 31 (fun q => ((1 : ℤ) : ℂ) * q ^ 0 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 6 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T1Poly := by
    have h := polyApprox_congr (polyApprox_scale (1) (polyApprox_shift 0 hS6)) (b := T1Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT2 : PolyApprox 31 (fun q => ((-20 : ℤ) : ℂ) * q ^ 5 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 5 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T2Poly := by
    have h := polyApprox_congr (polyApprox_scale (-20) (polyApprox_shift 5 hS5)) (b := T2Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM3 := polyApprox_congr (polyApprox_mul hS4 hR1) (b := M3Poly) (by decide)
  have hT3 : PolyApprox 31 (fun q => ((-36 : ℤ) : ℂ) * q ^ 4 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 4 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T3Poly := by
    have h := polyApprox_congr (polyApprox_scale (-36) (polyApprox_shift 4 hM3)) (b := T3Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT4 : PolyApprox 31 (fun q => ((150 : ℤ) : ℂ) * q ^ 10 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 4 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T4Poly := by
    have h := polyApprox_congr (polyApprox_scale (150) (polyApprox_shift 10 hS4)) (b := T4Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM5 := polyApprox_congr (polyApprox_mul hS3 hR2) (b := M5Poly) (by decide)
  have hT5 : PolyApprox 31 (fun q => ((20 : ℤ) : ℂ) * q ^ 3 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T5Poly := by
    have h := polyApprox_congr (polyApprox_scale (20) (polyApprox_shift 3 hM5)) (b := T5Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM6 := polyApprox_congr (polyApprox_mul hS3 hR1) (b := M6Poly) (by decide)
  have hT6 : PolyApprox 31 (fun q => ((520 : ℤ) : ℂ) * q ^ 9 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T6Poly := by
    have h := polyApprox_congr (polyApprox_scale (520) (polyApprox_shift 9 hM6)) (b := T6Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT7 : PolyApprox 31 (fun q => ((-500 : ℤ) : ℂ) * q ^ 15 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 3 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T7Poly := by
    have h := polyApprox_congr (polyApprox_scale (-500) (polyApprox_shift 15 hS3)) (b := T7Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM8 := polyApprox_congr (polyApprox_mul hS2 hR3) (b := M8Poly) (by decide)
  have hT8 : PolyApprox 31 (fun q => ((20 : ℤ) : ℂ) * q ^ 2 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) T8Poly := by
    have h := polyApprox_congr (polyApprox_scale (20) (polyApprox_shift 2 hM8)) (b := T8Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM9 := polyApprox_congr (polyApprox_mul hS2 hR2) (b := M9Poly) (by decide)
  have hT9 : PolyApprox 31 (fun q => ((924 : ℤ) : ℂ) * q ^ 8 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T9Poly := by
    have h := polyApprox_congr (polyApprox_scale (924) (polyApprox_shift 8 hM9)) (b := T9Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM10 := polyApprox_congr (polyApprox_mul hS2 hR1) (b := M10Poly) (by decide)
  have hT10 : PolyApprox 31 (fun q => ((-1880 : ℤ) : ℂ) * q ^ 14 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T10Poly := by
    have h := polyApprox_congr (polyApprox_scale (-1880) (polyApprox_shift 14 hM10)) (b := T10Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT11 : PolyApprox 31 (fun q => ((625 : ℤ) : ℂ) * q ^ 20 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 2 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 0) T11Poly := by
    have h := polyApprox_congr (polyApprox_scale (625) (polyApprox_shift 20 hS2)) (b := T11Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM12 := polyApprox_congr (polyApprox_mul hS1 hR3) (b := M12Poly) (by decide)
  have hT12 : PolyApprox 31 (fun q => ((520 : ℤ) : ℂ) * q ^ 7 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 1 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) T12Poly := by
    have h := polyApprox_congr (polyApprox_scale (520) (polyApprox_shift 7 hM12)) (b := T12Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM13 := polyApprox_congr (polyApprox_mul hS1 hR2) (b := M13Poly) (by decide)
  have hT13 : PolyApprox 31 (fun q => ((-1380 : ℤ) : ℂ) * q ^ 13 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 1 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T13Poly := by
    have h := polyApprox_congr (polyApprox_scale (-1380) (polyApprox_shift 13 hM13)) (b := T13Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hM14 := polyApprox_congr (polyApprox_mul hS1 hR1) (b := M14Poly) (by decide)
  have hT14 : PolyApprox 31 (fun q => ((680 : ℤ) : ℂ) * q ^ 19 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 1 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T14Poly := by
    have h := polyApprox_congr (polyApprox_scale (680) (polyApprox_shift 19 hM14)) (b := T14Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT15 : PolyApprox 31 (fun q => ((-1 : ℤ) : ℂ) * q ^ 0 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 5) T15Poly := by
    have h := polyApprox_congr (polyApprox_scale (-1) (polyApprox_shift 0 hR5)) (b := T15Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT16 : PolyApprox 31 (fun q => ((90 : ℤ) : ℂ) * q ^ 6 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 4) T16Poly := by
    have h := polyApprox_congr (polyApprox_scale (90) (polyApprox_shift 6 hR4)) (b := T16Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT17 : PolyApprox 31 (fun q => ((-397 : ℤ) : ℂ) * q ^ 12 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 3) T17Poly := by
    have h := polyApprox_congr (polyApprox_scale (-397) (polyApprox_shift 12 hR3)) (b := T17Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT18 : PolyApprox 31 (fun q => ((540 : ℤ) : ℂ) * q ^ 18 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 2) T18Poly := by
    have h := polyApprox_congr (polyApprox_scale (540) (polyApprox_shift 18 hR2)) (b := T18Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hT19 : PolyApprox 31 (fun q => ((-196 : ℤ) : ℂ) * q ^ 24 *
      (q ^ 4 * evalPoly J1Poly31 q + evalPoly J5Poly31 q) ^ 0 *
      (evalPoly J1Poly31 q * evalPoly J5Poly31 q) ^ 1) T19Poly := by
    have h := polyApprox_congr (polyApprox_scale (-196) (polyApprox_shift 24 hR1)) (b := T19Poly) (by decide)
    convert h using 1; ext q; push_cast; ring
  have hC19 : PolyApprox 31 (fun _ : ℂ => (0 : ℂ)) [] := ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
  have hC18 := polyApprox_congr (polyApprox_add hT19 hC19) (b := T19Poly) (by decide)
  have hC17 := polyApprox_congr (polyApprox_add hT18 hC18) (b := C17Poly) (by decide)
  have hC16 := polyApprox_congr (polyApprox_add hT17 hC17) (b := C16Poly) (by decide)
  have hC15 := polyApprox_congr (polyApprox_add hT16 hC16) (b := C15Poly) (by decide)
  have hC14 := polyApprox_congr (polyApprox_add hT15 hC15) (b := C14Poly) (by decide)
  have hC13 := polyApprox_congr (polyApprox_add hT14 hC14) (b := C13Poly) (by decide)
  have hC12 := polyApprox_congr (polyApprox_add hT13 hC13) (b := C12Poly) (by decide)
  have hC11 := polyApprox_congr (polyApprox_add hT12 hC12) (b := C11Poly) (by decide)
  have hC10 := polyApprox_congr (polyApprox_add hT11 hC11) (b := C10Poly) (by decide)
  have hC9 := polyApprox_congr (polyApprox_add hT10 hC10) (b := C9Poly) (by decide)
  have hC8 := polyApprox_congr (polyApprox_add hT9 hC9) (b := C8Poly) (by decide)
  have hC7 := polyApprox_congr (polyApprox_add hT8 hC8) (b := C7Poly) (by decide)
  have hC6 := polyApprox_congr (polyApprox_add hT7 hC7) (b := C6Poly) (by decide)
  have hC5 := polyApprox_congr (polyApprox_add hT6 hC6) (b := C5Poly) (by decide)
  have hC4 := polyApprox_congr (polyApprox_add hT5 hC5) (b := C4Poly) (by decide)
  have hC3 := polyApprox_congr (polyApprox_add hT4 hC4) (b := C3Poly) (by decide)
  have hC2 := polyApprox_congr (polyApprox_add hT3 hC3) (b := C2Poly) (by decide)
  have hC1 := polyApprox_congr (polyApprox_add hT2 hC2) (b := C1Poly) (by decide)
  have hC0 := polyApprox_congr (polyApprox_add hT1 hC1) (b := []) (by decide)
  simpa only [phi4Terms, evalTerms] using hC0

/-! Elementary infinite product tail bound: `∏_{n ≥ 14} (1 + a_n) = 1 + O(q^14)` -/

private lemma finset_prod_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hP : ‖∏ j ∈ s, (1 + a j)‖ ≤ ∏ j ∈ s, (1 + ‖a j‖) := by
      calc ‖∏ j ∈ s, (1 + a j)‖
          = ∏ j ∈ s, ‖1 + a j‖ := norm_prod _ _
        _ ≤ ∏ j ∈ s, (1 + ‖a j‖) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            (fun j _ => by simpa using norm_add_le (1 : ℂ) (a j))
    have hrew : (1 + a i) * (∏ j ∈ s, (1 + a j)) - 1 =
        ((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j)) := by ring
    rw [hrew]
    calc ‖((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j))‖
        ≤ ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i * (∏ j ∈ s, (1 + a j))‖ := norm_add_le _ _
      _ = ‖(∏ j ∈ s, (1 + a j)) - 1‖ + ‖a i‖ * ‖∏ j ∈ s, (1 + a j)‖ := by rw [norm_mul]
      _ ≤ ((∏ j ∈ s, (1 + ‖a j‖)) - 1) + ‖a i‖ * (∏ j ∈ s, (1 + ‖a j‖)) := by gcongr
      _ = (1 + ‖a i‖) * (∏ j ∈ s, (1 + ‖a j‖)) - 1 := by ring

private lemma tprod_sub_one_le_exp {a : ℕ → ℂ} (hsum : Summable (fun n => ‖a n‖)) :
    ‖(∏' n : ℕ, (1 + a n)) - 1‖ ≤ Real.exp (∑' n : ℕ, ‖a n‖) - 1 := by
  have hmul : Multipliable (fun n : ℕ => 1 + a n) := multipliable_one_add_of_summable hsum
  have htend : Tendsto (fun s : Finset ℕ => ‖(∏ i ∈ s, (1 + a i)) - 1‖) atTop
      (𝓝 ‖(∏' n : ℕ, (1 + a n)) - 1‖) :=
    (hmul.hasProd.sub_const 1).norm
  refine le_of_tendsto htend (Eventually.of_forall fun s => ?_)
  calc ‖(∏ i ∈ s, (1 + a i)) - 1‖
      ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := finset_prod_sub_one_le s a
    _ ≤ (∏ i ∈ s, Real.exp ‖a i‖) - 1 := by
        gcongr with i _
        linarith [Real.add_one_le_exp ‖a i‖]
    _ = Real.exp (∑ i ∈ s, ‖a i‖) - 1 := by rw [Real.exp_sum]
    _ ≤ Real.exp (∑' n : ℕ, ‖a n‖) - 1 := by
        gcongr
        exact hsum.sum_le_tsum s (fun _ _ => norm_nonneg _)

private lemma prod_tail_bound {q : ℂ} (hq : ‖q‖ ≤ 1 / 4) :
    let P := ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2)
    let P30 := ∏ k ∈ Finset.range 30, (if 13 ∣ k + 1 then (1 : ℂ) else (1 + q ^ (k + 1)) ^ 2)
    ‖P - P30‖ ≤ ‖P30‖ * (8 * ‖q‖ ^ 31) := by
  intro P P30
  have hq1 : ‖q‖ < 1 := by linarith
  let f : ℕ → ℂ := fun n => if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2
  let a : ℕ → ℂ := fun n => if 13 ∣ n + 31 then 0 else 2 * q ^ (n + 31) + q ^ (2 * (n + 31))
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ 3 * ‖q‖ ^ 31 * ‖q‖ ^ n := by
    intro n
    dsimp [a]
    split_ifs
    · simp; positivity
    · calc ‖2 * q ^ (n + 31) + q ^ (2 * (n + 31))‖
          ≤ ‖2 * q ^ (n + 31)‖ + ‖q ^ (2 * (n + 31))‖ := norm_add_le _ _
        _ = 2 * ‖q‖ ^ (n + 31) + ‖q‖ ^ (2 * (n + 31)) := by simp [norm_pow]
        _ ≤ 2 * ‖q‖ ^ (n + 31) + ‖q‖ ^ (n + 31) := by
            refine add_le_add le_rfl ?_
            rw [two_mul, pow_add]
            exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq1.le)
        _ = 3 * ‖q‖ ^ 31 * ‖q‖ ^ n := by rw [pow_add]; ring
  have hgeom : Summable (fun n : ℕ => 3 * ‖q‖ ^ 31 * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq1).mul_left _
  have hsum : Summable (fun n : ℕ => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha_le hgeom
  have hP_split : P = P30 * ∏' n : ℕ, (1 + a n) := by
    let g1 : ℕ → ℂ := fun n => if n < 30 then f n else 1
    let g2 : ℕ → ℂ := fun n => if n < 30 then 1 else f n
    have hg1_supp : (Function.mulSupport g1).Finite :=
      (Finset.range 30).finite_toSet.subset (fun n hn => by
        rw [Function.mem_mulSupport] at hn
        by_contra h
        simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
        have : ¬ n < 30 := not_lt.mpr h
        simp [g1, this] at hn)
    have hg1_m : Multipliable g1 := multipliable_of_hasFiniteMulSupport hg1_supp
    have hg2_m : Multipliable g2 := by
      have hfn : (fun n : ℕ => (1 : ℂ) + if n < 30 then 0 else a (n - 30)) = g2 := by
        ext n; dsimp [g2, f, a]
        by_cases hlt : n < 30
        · simp [hlt]
        · have h1 : n - 30 + 31 = n + 1 := by omega
          simp only [hlt, ↓reduceIte, h1]
          split_ifs <;> ring
      rw [← hfn]
      refine multipliable_one_add_of_summable (f := fun n => if n < 30 then (0 : ℂ) else a (n - 30)) ?_
      have hsum_shift : Summable (fun n : ℕ => ‖if n < 30 then (0 : ℂ) else a (n - 30)‖) := by
        rw [← summable_nat_add_iff 30]
        refine hsum.congr fun n => ?_
        have : ¬ n + 30 < 30 := by omega
        simp [this]
      exact hsum_shift
    have hmul : (∏' n : ℕ, f n) = (∏' n : ℕ, g1 n) * (∏' n : ℕ, g2 n) := by
      rw [← hg1_m.tprod_mul hg2_m]
      congr 1; ext n; dsimp [g1, g2]; split_ifs <;> ring
    have hg1_eq : (∏' n : ℕ, g1 n) = P30 := by
      rw [tprod_eq_prod (s := Finset.range 30) (fun n hn => by
        simp only [Finset.mem_range, not_lt] at hn
        simp [g1, not_lt.mpr hn])]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk' : k < 30 := Finset.mem_range.mp hk
      simp [g1, f, hk']
    have hg2_eq : (∏' n : ℕ, g2 n) = ∏' m : ℕ, (1 + a m) := by
      let e : ℕ → ℕ := fun m => m + 30
      have hinj : Function.Injective e := fun x y hxy => by dsimp [e] at hxy; omega
      have hsupp : Function.mulSupport g2 ⊆ Set.range e := by
        intro n hn
        rw [Function.mem_mulSupport] at hn
        have hge : 30 ≤ n := by
          by_contra h; push Not at h; simp [g2, h] at hn
        exact ⟨n - 30, by dsimp [e]; omega⟩
      rw [← hinj.tprod_eq hsupp]
      congr 1; ext m
      have hm : m + 30 + 1 = m + 31 := by omega
      dsimp [e, g2, f, a]
      rw [hm]
      split_ifs <;> ring
    change (∏' n : ℕ, f n) = _
    rw [hmul, hg1_eq, hg2_eq]
  have htsum_le : ∑' n : ℕ, ‖a n‖ ≤ 4 * ‖q‖ ^ 31 := by
    calc ∑' n : ℕ, ‖a n‖
        ≤ ∑' n : ℕ, (3 * ‖q‖ ^ 31 * ‖q‖ ^ n) := hsum.tsum_le_tsum ha_le hgeom
      _ = 3 * ‖q‖ ^ 31 * (1 - ‖q‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hq1]
      _ ≤ 3 * ‖q‖ ^ 31 * (4 / 3) := by
          gcongr
          have h1 : (3 / 4 : ℝ) ≤ 1 - ‖q‖ := by linarith
          have h2 : (1 - ‖q‖)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
          linarith
      _ = 4 * ‖q‖ ^ 31 := by ring
  have htsum_le1 : ∑' n : ℕ, ‖a n‖ ≤ 1 := by
    have hq31 : ‖q‖ ^ 31 ≤ 1 / 4 := by
      calc ‖q‖ ^ 31 ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq1.le (by decide)
        _ ≤ 1 / 4 := hq
    linarith
  have hexp_le : Real.exp (∑' n : ℕ, ‖a n‖) - 1 ≤ 8 * ‖q‖ ^ 31 := by
    have hnn : 0 ≤ ∑' n : ℕ, ‖a n‖ := tsum_nonneg (fun _ => norm_nonneg _)
    have hbound : Real.exp (∑' n : ℕ, ‖a n‖) - 1 ≤ 2 * (∑' n : ℕ, ‖a n‖) := by
      have h := Real.exp_bound' hnn (by linarith : ∑' n : ℕ, ‖a n‖ ≤ 1) (n := 1) (by decide)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, mul_one] at h
      have hconst : (1 + 1 : ℝ) / (1 * 1) = 2 := by norm_num
      linarith
    linarith
  have hT := (tprod_sub_one_le_exp hsum).trans hexp_le
  rw [hP_split]
  have hrew : P30 * (∏' n, (1 + a n)) - P30 = P30 * ((∏' n, (1 + a n)) - 1) := by ring
  rw [hrew, norm_mul]
  gcongr

private lemma Jfun_poly_approx :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ ∃ K1 : ℝ, 0 ≤ K1 ∧
      ∀ z : ℍ, let q := cexp (2 * π * I * (z : ℂ))
        ‖q‖ ≤ r₀ → ‖q * Jfun z - evalPoly J1Poly31 q‖ ≤ K1 * ‖q‖ ^ 31 := by
  obtain ⟨CP30t, hCP30t_nn, hCP30t⟩ := evalPoly_bound P30Trunc
  obtain ⟨CP30_err, hCP30_err_nn, hP30_err⟩ := polyApprox_P30
  have hPQ_approx : PolyApprox 29 (fun q => evalPoly P30Trunc q * evalPoly Q29Poly q) [1] :=
    polyApprox_congr (polyApprox_mul ⟨0, le_rfl, fun _ _ => by simp⟩ ⟨0, le_rfl, fun _ _ => by simp⟩)
      P30_mul_Q29_check
  obtain ⟨CRinv, hCRinv_nn, hCRinv⟩ := hPQ_approx
  have hJ1_approx : PolyApprox 31
      (fun q => evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q) J1Poly31 := by
    have h1 : PolyApprox 31 (fun q => evalPoly P30Trunc q - q ^ 1 * (2 : ℂ) + q ^ 2 * evalPoly Q29Poly q)
        (addPolyN 31 (subPolyN 31 P30Trunc (shiftPolyN 31 1 [2])) (shiftPolyN 31 2 Q29Poly)) := by
      refine polyApprox_add (polyApprox_sub ⟨0, le_rfl, fun _ _ => by simp⟩ ?_)
        (polyApprox_shift 2 ⟨0, le_rfl, fun _ _ => by simp⟩)
      exact polyApprox_shift 1 ⟨0, le_rfl, fun _ _ => by simp [evalPoly]⟩
    have h2 : PolyApprox 31 (fun q => evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q)
        (addPolyN 31 (subPolyN 31 P30Trunc (shiftPolyN 31 1 [2])) (shiftPolyN 31 2 Q29Poly)) := by
      convert h1 using 1; ext q; ring
    exact polyApprox_congr h2 J1_match_check
  obtain ⟨CRJ1, hCRJ1_nn, hCRJ1⟩ := hJ1_approx
  have hsmall_exists : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      (∀ q : ℂ, ‖q‖ ≤ r₀ →
        1 / 2 ≤ ‖evalPoly P30Trunc q‖ ∧
        CP30_err * ‖q‖ ^ 31 ≤ 1 / 8 ∧
        (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) ≤ 1 / 8) := by
    have hP30_head : P30Trunc.head? = some 1 := by decide
    have hP30_0 : evalPoly P30Trunc 0 = 1 := by
      cases h : P30Trunc with
      | nil => simp [h] at hP30_head
      | cons c rest =>
        rw [h] at hP30_head
        simp only [List.head?_cons, Option.some.injEq] at hP30_head
        simp [evalPoly, hP30_head]
    have hcont : Continuous (fun q : ℂ => evalPoly P30Trunc q) := by
      have : ∀ cs : List ℤ, Continuous (fun q : ℂ => evalPoly cs q) := by
        intro cs; induction cs with
        | nil => simp [evalPoly]; fun_prop
        | cons c rest ih => simp only [evalPoly]; fun_prop
      exact this P30Trunc
    have hnhds : ∀ᶠ q in 𝓝 (0 : ℂ), 1 / 2 ≤ ‖evalPoly P30Trunc q‖ := by
      have ht : Tendsto (fun q : ℂ => ‖evalPoly P30Trunc q‖) (𝓝 0) (𝓝 1) := by
        simpa [hP30_0] using (hcont.continuousAt (x := 0)).norm.tendsto
      exact ht.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδpos, hδ⟩ := hnhds
    let D : ℝ := 8 * (CP30_err + 8 * (CP30t + CP30_err) + 1)
    let r₀ : ℝ := min (min (δ / 2) (1 / 4)) (1 / D)
    have hr₀pos : 0 < r₀ := by positivity
    refine ⟨r₀, hr₀pos, (min_le_left _ _).trans (min_le_right _ _), fun q hq => ?_⟩
    have hq1 : ‖q‖ ≤ 1 := hq.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num))
    have hqD : ‖q‖ ≤ 1 / D := hq.trans (min_le_right _ _)
    have hq31 : ‖q‖ ^ 31 ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq1 (by decide)
    refine ⟨?_, ?_, ?_⟩
    · apply hδ
      rw [dist_zero_right]
      have hle : r₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      linarith only [hq, hle, hδpos]
    · calc CP30_err * ‖q‖ ^ 31 ≤ CP30_err * (1 / D) := by gcongr; exact hq31.trans hqD
        _ ≤ 1 / 8 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            dsimp [D]; linarith only [hCP30t_nn, hCP30_err_nn]
    · calc (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) ≤ (CP30t + CP30_err) * (8 * (1 / D)) := by
            gcongr; exact hq31.trans hqD
        _ ≤ 1 / 8 := by
            rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            dsimp [D]; linarith only [hCP30t_nn, hCP30_err_nn]
  obtain ⟨r₀, hr₀pos, hr₀_4, hr₀_props⟩ := hsmall_exists
  let C_tail : ℝ := CP30_err + 8 * (CP30t + CP30_err)
  let K1 : ℝ := C_tail + 8 * C_tail + 2 * CRinv + CRJ1
  have hK1_nn : 0 ≤ K1 := by positivity
  refine ⟨r₀, hr₀pos, hr₀_4, K1, hK1_nn, fun z => ?_⟩
  intro q hq
  have hq4 : ‖q‖ ≤ 1 / 4 := hq.trans hr₀_4
  have hq1 : ‖q‖ ≤ 1 := hq4.trans (by norm_num)
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hP30t_ge, hP30_e1, hP30_e2⟩ := hr₀_props q hq
  let P := ∏' n : ℕ, (if 13 ∣ n + 1 then (1 : ℂ) else (1 + q ^ (n + 1)) ^ 2)
  let P30 := ∏ k ∈ Finset.range 30, (if 13 ∣ k + 1 then (1 : ℂ) else (1 + q ^ (k + 1)) ^ 2)
  have hA : Afun z = q⁻¹ * P := Afun_eq_q_prod z
  have hP30_le : ‖P30‖ ≤ CP30t + CP30_err := by
    have h1 : ‖P30‖ ≤ ‖evalPoly P30Trunc q‖ + ‖P30 - evalPoly P30Trunc q‖ := by
      simpa using norm_add_le (evalPoly P30Trunc q) (P30 - evalPoly P30Trunc q)
    have h2 := hCP30t q hq1
    have h3 := hP30_err q hq1
    have hq31 : ‖q‖ ^ 31 ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
    have h4 : CP30_err * ‖q‖ ^ 31 ≤ CP30_err := mul_le_of_le_one_right hCP30_err_nn hq31
    linarith only [h1, h2, h3, h4]
  have hP_sub_P30t : ‖P - evalPoly P30Trunc q‖ ≤ C_tail * ‖q‖ ^ 31 := by
    have hrew : P - evalPoly P30Trunc q = (P - P30) + (P30 - evalPoly P30Trunc q) := by ring
    rw [hrew]
    have h1 := prod_tail_bound hq4
    have h2 := hP30_err q hq1
    calc ‖(P - P30) + (P30 - evalPoly P30Trunc q)‖
        ≤ ‖P - P30‖ + ‖P30 - evalPoly P30Trunc q‖ := norm_add_le _ _
      _ ≤ ‖P30‖ * (8 * ‖q‖ ^ 31) + CP30_err * ‖q‖ ^ 31 := by gcongr
      _ ≤ (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) + CP30_err * ‖q‖ ^ 31 := by gcongr
      _ = C_tail * ‖q‖ ^ 31 := by dsimp [C_tail]; ring
  have hP_ge : 1 / 4 ≤ ‖P‖ := by
    have h1 : ‖evalPoly P30Trunc q‖ - ‖P‖ ≤ ‖P - evalPoly P30Trunc q‖ := by
      simpa [norm_sub_rev] using norm_sub_norm_le (evalPoly P30Trunc q) P
    have h2 : C_tail * ‖q‖ ^ 31 ≤ 1 / 4 := by
      have : C_tail * ‖q‖ ^ 31 = CP30_err * ‖q‖ ^ 31 + (CP30t + CP30_err) * (8 * ‖q‖ ^ 31) := by
        dsimp [C_tail]; ring
      linarith only [this, hP30_e1, hP30_e2]
    linarith only [h1, hP30t_ge, hP_sub_P30t, h2]
  have hP_ne : P ≠ 0 := by intro h; rw [h, norm_zero] at hP_ge; linarith only [hP_ge]
  have hP30t_ne : evalPoly P30Trunc q ≠ 0 := by intro h; rw [h, norm_zero] at hP30t_ge; linarith only [hP30t_ge]
  have hP30t_inv : ‖(evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q‖ ≤ 2 * CRinv * ‖q‖ ^ 29 := by
    have hrew : (evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q =
        -(evalPoly P30Trunc q)⁻¹ * (evalPoly P30Trunc q * evalPoly Q29Poly q - 1) := by
      field_simp [hP30t_ne]; ring
    rw [hrew, norm_mul, norm_neg, norm_inv]
    have hinv2 : ‖evalPoly P30Trunc q‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hP30t_ge
      linarith only [h]
    have hrem : ‖evalPoly P30Trunc q * evalPoly Q29Poly q - 1‖ ≤ CRinv * ‖q‖ ^ 29 := by
      have h0 := hCRinv q hq1
      rwa [show evalPoly [1] q = 1 by simp [evalPoly]] at h0
    calc ‖evalPoly P30Trunc q‖⁻¹ * ‖evalPoly P30Trunc q * evalPoly Q29Poly q - 1‖
        ≤ 2 * (CRinv * ‖q‖ ^ 29) := by gcongr
      _ = 2 * CRinv * ‖q‖ ^ 29 := by ring
  have hP_inv_diff : ‖P⁻¹ - (evalPoly P30Trunc q)⁻¹‖ ≤ 8 * C_tail * ‖q‖ ^ 31 := by
    have hrew : P⁻¹ - (evalPoly P30Trunc q)⁻¹ =
        -P⁻¹ * (evalPoly P30Trunc q)⁻¹ * (P - evalPoly P30Trunc q) := by
      field_simp [hP_ne, hP30t_ne]; ring
    rw [hrew, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv]
    have hP4 : ‖P‖⁻¹ ≤ 4 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hP_ge; linarith only [h]
    have hP2 : ‖evalPoly P30Trunc q‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hP30t_ge; linarith only [h]
    calc ‖P‖⁻¹ * ‖evalPoly P30Trunc q‖⁻¹ * ‖P - evalPoly P30Trunc q‖
        ≤ 4 * 2 * (C_tail * ‖q‖ ^ 31) := by gcongr
      _ = 8 * C_tail * ‖q‖ ^ 31 := by ring
  have hqJ : q * Jfun z - evalPoly J1Poly31 q =
      (P - evalPoly P30Trunc q) +
      q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹) +
      q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q) +
      (evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q - evalPoly J1Poly31 q) := by
    unfold Jfun
    rw [hA, mul_inv, inv_inv]
    field_simp [hq_ne]
    ring
  rw [hqJ]
  have h1 := norm_add_le
    ((P - evalPoly P30Trunc q) + q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹) +
      q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q))
    (evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q - evalPoly J1Poly31 q)
  have h2 := norm_add_le
    ((P - evalPoly P30Trunc q) + q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹))
    (q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q))
  have h3 := norm_add_le (P - evalPoly P30Trunc q) (q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹))
  have hq2_le : ‖q ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have ht2 : ‖q ^ 2 * (P⁻¹ - (evalPoly P30Trunc q)⁻¹)‖ ≤ 8 * C_tail * ‖q‖ ^ 31 := by
    rw [norm_mul]
    calc ‖q ^ 2‖ * ‖P⁻¹ - (evalPoly P30Trunc q)⁻¹‖
        ≤ 1 * (8 * C_tail * ‖q‖ ^ 31) := by gcongr
      _ = 8 * C_tail * ‖q‖ ^ 31 := one_mul _
  have ht3 : ‖q ^ 2 * ((evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q)‖ ≤ 2 * CRinv * ‖q‖ ^ 31 := by
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ 2 * ‖(evalPoly P30Trunc q)⁻¹ - evalPoly Q29Poly q‖
        ≤ ‖q‖ ^ 2 * (2 * CRinv * ‖q‖ ^ 29) := by gcongr
      _ = 2 * CRinv * ‖q‖ ^ 31 := by ring
  have ht4 : ‖evalPoly P30Trunc q - 2 * q + q ^ 2 * evalPoly Q29Poly q - evalPoly J1Poly31 q‖ ≤
      CRJ1 * ‖q‖ ^ 31 := hCRJ1 q hq1
  have hK1_eq : K1 * ‖q‖ ^ 31 =
      C_tail * ‖q‖ ^ 31 + 8 * C_tail * ‖q‖ ^ 31 + 2 * CRinv * ‖q‖ ^ 31 + CRJ1 * ‖q‖ ^ 31 := by
    dsimp [K1]; ring
  linarith only [h1, h2, h3, hP_sub_P30t, ht2, ht3, ht4, hK1_eq]

private lemma pow_sub_pow_le {x y : ℂ} {B d : ℝ} (hB : 0 ≤ B)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hxy : ‖x - y‖ ≤ d) :
    ∀ n : ℕ, ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * B ^ (n - 1) * d
  | 0 => by simp
  | 1 => by simpa using hxy
  | n + 2 => by
    have ih := pow_sub_pow_le hB hx hy hxy (n + 1)
    have hrew : x ^ (n + 2) - y ^ (n + 2) =
        (x - y) * x ^ (n + 1) + y * (x ^ (n + 1) - y ^ (n + 1)) := by ring
    rw [hrew]
    have hxn : ‖x ^ (n + 1)‖ ≤ B ^ (n + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx _
    have h1 : ‖(x - y) * x ^ (n + 1)‖ ≤ d * B ^ (n + 1) := by
      rw [norm_mul]; exact mul_le_mul hxy hxn (norm_nonneg _) (le_trans (norm_nonneg _) hxy)
    have h2 : ‖y * (x ^ (n + 1) - y ^ (n + 1))‖ ≤ B * (((n + 1 : ℕ) : ℝ) * B ^ n * d) := by
      rw [norm_mul]; exact mul_le_mul hy ih (norm_nonneg _) hB
    calc ‖(x - y) * x ^ (n + 1) + y * (x ^ (n + 1) - y ^ (n + 1))‖
        ≤ ‖(x - y) * x ^ (n + 1)‖ + ‖y * (x ^ (n + 1) - y ^ (n + 1))‖ := norm_add_le _ _
      _ ≤ d * B ^ (n + 1) + B * (((n + 1 : ℕ) : ℝ) * B ^ n * d) := add_le_add h1 h2
      _ = ((n + 2 : ℕ) : ℝ) * B ^ (n + 1) * d := by push_cast; ring

private lemma mono_lip {q S S₀ P P₀ : ℂ} {BS BP KS KP : ℝ}
    (hBS : 0 ≤ BS) (hBP : 0 ≤ BP) (hKS : 0 ≤ KS) (hKP : 0 ≤ KP)
    (hq1 : ‖q‖ ≤ 1)
    (hS : ‖S‖ ≤ BS) (hS₀ : ‖S₀‖ ≤ BS) (hSd : ‖S - S₀‖ ≤ KS * ‖q‖ ^ 31)
    (hP : ‖P‖ ≤ BP) (hP₀ : ‖P₀‖ ≤ BP) (hPd : ‖P - P₀‖ ≤ KP * ‖q‖ ^ 31)
    (c : ℂ) (k a b : ℕ) :
    ‖c * q ^ k * S ^ a * P ^ b - c * q ^ k * S₀ ^ a * P₀ ^ b‖ ≤
      ‖c‖ * ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
        BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by
  have hrew : c * q ^ k * S ^ a * P ^ b - c * q ^ k * S₀ ^ a * P₀ ^ b =
      c * q ^ k * ((S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)) := by ring
  rw [hrew, norm_mul, norm_mul, norm_pow]
  have hqk : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) hq1
  have hcq : ‖c‖ * ‖q‖ ^ k ≤ ‖c‖ := mul_le_of_le_one_right (norm_nonneg c) hqk
  have hSa := pow_sub_pow_le hBS hS hS₀ hSd a
  have hPb := pow_sub_pow_le hBP hP hP₀ hPd b
  have hPb_le : ‖P ^ b‖ ≤ BP ^ b := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hP _
  have hS0a_le : ‖S₀ ^ a‖ ≤ BS ^ a := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hS₀ _
  have hin : ‖(S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)‖ ≤
      ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
        BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by
    calc ‖(S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)‖
        ≤ ‖(S ^ a - S₀ ^ a) * P ^ b‖ + ‖S₀ ^ a * (P ^ b - P₀ ^ b)‖ := norm_add_le _ _
      _ = ‖S ^ a - S₀ ^ a‖ * ‖P ^ b‖ + ‖S₀ ^ a‖ * ‖P ^ b - P₀ ^ b‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((a : ℝ) * BS ^ (a - 1) * (KS * ‖q‖ ^ 31)) * BP ^ b +
          BS ^ a * ((b : ℝ) * BP ^ (b - 1) * (KP * ‖q‖ ^ 31)) := by gcongr
      _ = ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
            BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by ring
  calc ‖c‖ * ‖q‖ ^ k * ‖(S ^ a - S₀ ^ a) * P ^ b + S₀ ^ a * (P ^ b - P₀ ^ b)‖
      ≤ ‖c‖ * (((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
          BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31) := by gcongr
    _ = ‖c‖ * ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
          BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP)) * ‖q‖ ^ 31 := by ring

private lemma evalTerms_lip (terms : List (ℤ × ℕ × ℕ × ℕ)) {BS BP KS KP : ℝ}
    (hBS : 0 ≤ BS) (hBP : 0 ≤ BP) (hKS : 0 ≤ KS) (hKP : 0 ≤ KP) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q S S₀ P P₀ : ℂ), ‖q‖ ≤ 1 →
      ‖S‖ ≤ BS → ‖S₀‖ ≤ BS → ‖S - S₀‖ ≤ KS * ‖q‖ ^ 31 →
      ‖P‖ ≤ BP → ‖P₀‖ ≤ BP → ‖P - P₀‖ ≤ KP * ‖q‖ ^ 31 →
      ‖evalTerms terms q S P - evalTerms terms q S₀ P₀‖ ≤ M * ‖q‖ ^ 31 := by
  induction terms with
  | nil => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp [evalTerms]⟩
  | cons t rest ih =>
    rcases t with ⟨c, k, a, b⟩
    obtain ⟨Mr, hMr_nn, hMr⟩ := ih
    let Mt : ℝ := ‖(c : ℂ)‖ * ((a : ℝ) * BS ^ (a - 1) * KS * BP ^ b +
      BS ^ a * ((b : ℝ) * BP ^ (b - 1) * KP))
    refine ⟨Mt + Mr, by positivity, fun q S S₀ P P₀ hq1 hS hS₀ hSd hP hP₀ hPd => ?_⟩
    simp only [evalTerms]
    have hrew : ((c : ℂ) * q ^ k * S ^ a * P ^ b + evalTerms rest q S P) -
        ((c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b + evalTerms rest q S₀ P₀) =
        ((c : ℂ) * q ^ k * S ^ a * P ^ b - (c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b) +
        (evalTerms rest q S P - evalTerms rest q S₀ P₀) := by ring
    rw [hrew]
    have h1 := mono_lip hBS hBP hKS hKP hq1 hS hS₀ hSd hP hP₀ hPd (c : ℂ) k a b
    have h2 := hMr q S S₀ P P₀ hq1 hS hS₀ hSd hP hP₀ hPd
    calc ‖((c : ℂ) * q ^ k * S ^ a * P ^ b - (c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b) +
            (evalTerms rest q S P - evalTerms rest q S₀ P₀)‖
        ≤ ‖(c : ℂ) * q ^ k * S ^ a * P ^ b - (c : ℂ) * q ^ k * S₀ ^ a * P₀ ^ b‖ +
          ‖evalTerms rest q S P - evalTerms rest q S₀ P₀‖ := norm_add_le _ _
      _ ≤ Mt * ‖q‖ ^ 31 + Mr * ‖q‖ ^ 31 := add_le_add h1 h2
      _ = (Mt + Mr) * ‖q‖ ^ 31 := by ring

private lemma Ffun_isZeroAtImInfty : IsZeroAtImInfty Ffun := by
  obtain ⟨r₀, hr₀pos, hr₀_4, K1, hK1_nn, hJ1_err⟩ := Jfun_poly_approx
  have hJ5_approx : PolyApprox 31 (fun q => evalPoly J1Poly31 (q ^ 5)) J5Poly31 := by
    have h1 : PolyApprox 31 (fun q => evalPoly J1Poly31 (q ^ 5)) (substPow5 J1Poly31) :=
      ⟨0, le_rfl, fun q _ => by rw [evalPoly_substPow5]; simp⟩
    exact polyApprox_congr h1 J5_match_check
  obtain ⟨CRJ5, hCRJ5_nn, hCRJ5⟩ := hJ5_approx
  obtain ⟨CRPhi, hCRPhi_nn, hCRPhi⟩ := polyApprox_Phi4
  obtain ⟨CJ1, hCJ1_nn, hCJ1⟩ := evalPoly_bound J1Poly31
  obtain ⟨CJ5, hCJ5_nn, hCJ5⟩ := evalPoly_bound J5Poly31
  let K5 : ℝ := K1 + CRJ5
  have hK5_nn : 0 ≤ K5 := by positivity
  let BS : ℝ := CJ1 + CJ5 + K1 + K5
  let BP : ℝ := (CJ1 + K1) * (CJ5 + K5)
  let KS : ℝ := K1 + K5
  let KP : ℝ := CJ1 * K5 + (CJ5 + K5) * K1
  obtain ⟨M_diff, hMdiff_nn, hLip⟩ :=
    evalTerms_lip phi4Terms (BS := BS) (BP := BP) (KS := KS) (KP := KP)
      (by positivity) (by positivity) (by positivity) (by positivity)
  let M_err : ℝ := M_diff + CRPhi
  have hMerr_nn : 0 ≤ M_err := by positivity
  rw [UpperHalfPlane.isZeroAtImInfty_iff]
  intro ε hε
  let r₁ : ℝ := min r₀ (ε / (M_err + 1))
  have hr₁_pos : 0 < r₁ := by positivity
  have htend_q : Tendsto (fun z : ℍ => cexp (2 * π * I * (z : ℂ))) atImInfty (𝓝 0) := by
    simpa [Periodic.qParam] using UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
  have hev := htend_q.eventually (Metric.closedBall_mem_nhds (0 : ℂ) hr₁_pos)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨A, hA_bound⟩ := hev
  refine ⟨A, fun z hz => ?_⟩
  have hq_r1 : ‖cexp (2 * π * I * (z : ℂ))‖ ≤ r₁ := by
    have := hA_bound z.im hz z rfl
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  let q := cexp (2 * π * I * (z : ℂ))
  have hq_r0 : ‖q‖ ≤ r₀ := hq_r1.trans (min_le_left _ _)
  have hq1 : ‖q‖ ≤ 1 := hq_r0.trans (hr₀_4.trans (by norm_num))
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hq5eq : cexp (2 * π * I * ((scaleH 5 (by decide) z : ℍ) : ℂ)) = q ^ 5 := by
    simp only [q, coe_scaleH, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hq5_r0 : ‖cexp (2 * π * I * ((scaleH 5 (by decide) z : ℍ) : ℂ))‖ ≤ r₀ := by
    rw [hq5eq, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg q) hq1 (by decide)).trans hq_r0
  let u := q * Jfun z
  let v := q ^ 5 * Jfun (scaleH 5 (by decide) z)
  let u₀ := evalPoly J1Poly31 q
  let v₀ := evalPoly J5Poly31 q
  have hu_err : ‖u - u₀‖ ≤ K1 * ‖q‖ ^ 31 := hJ1_err z hq_r0
  have hv_err : ‖v - v₀‖ ≤ K5 * ‖q‖ ^ 31 := by
    have h5 := hJ1_err (scaleH 5 (by decide) z) hq5_r0
    rw [hq5eq] at h5
    have hsplit : v - v₀ = (q ^ 5 * Jfun (scaleH 5 (by decide) z) - evalPoly J1Poly31 (q ^ 5)) +
        (evalPoly J1Poly31 (q ^ 5) - v₀) := by dsimp [v, v₀]; ring
    rw [hsplit]
    have hpow155 : ‖q‖ ^ 155 ≤ ‖q‖ ^ 31 := pow_le_pow_of_le_one (norm_nonneg q) hq1 (by decide)
    have h155 : K1 * ‖q ^ 5‖ ^ 31 ≤ K1 * ‖q‖ ^ 31 := by
      rw [norm_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left hpow155 hK1_nn
    have hJ5e : ‖evalPoly J1Poly31 (q ^ 5) - v₀‖ ≤ CRJ5 * ‖q‖ ^ 31 := hCRJ5 q hq1
    calc ‖(q ^ 5 * Jfun (scaleH 5 (by decide) z) - evalPoly J1Poly31 (q ^ 5)) +
            (evalPoly J1Poly31 (q ^ 5) - v₀)‖
        ≤ ‖q ^ 5 * Jfun (scaleH 5 (by decide) z) - evalPoly J1Poly31 (q ^ 5)‖ +
          ‖evalPoly J1Poly31 (q ^ 5) - v₀‖ := norm_add_le _ _
      _ ≤ K1 * ‖q ^ 5‖ ^ 31 + CRJ5 * ‖q‖ ^ 31 := add_le_add h5 hJ5e
      _ ≤ K1 * ‖q‖ ^ 31 + CRJ5 * ‖q‖ ^ 31 := add_le_add h155 le_rfl
      _ = K5 * ‖q‖ ^ 31 := by dsimp [K5]; ring
  have hu₀_le : ‖u₀‖ ≤ CJ1 := hCJ1 q hq1
  have hv₀_le : ‖v₀‖ ≤ CJ5 := hCJ5 q hq1
  have hu_le : ‖u‖ ≤ CJ1 + K1 := by
    have h1 : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by simpa using norm_add_le u₀ (u - u₀)
    have h2 : K1 * ‖q‖ ^ 31 ≤ K1 := mul_le_of_le_one_right hK1_nn (pow_le_one₀ (norm_nonneg q) hq1)
    linarith only [h1, hu₀_le, hu_err, h2]
  have hv_le : ‖v‖ ≤ CJ5 + K5 := by
    have h1 : ‖v‖ ≤ ‖v₀‖ + ‖v - v₀‖ := by simpa using norm_add_le v₀ (v - v₀)
    have h2 : K5 * ‖q‖ ^ 31 ≤ K5 := mul_le_of_le_one_right hK5_nn (pow_le_one₀ (norm_nonneg q) hq1)
    linarith only [h1, hv₀_le, hv_err, h2]
  set S := q ^ 4 * u + v
  set S₀ := q ^ 4 * u₀ + v₀
  set P := u * v
  set P₀ := u₀ * v₀
  have hq4 : ‖q ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1
  have hS_le : ‖S‖ ≤ BS := by
    have h1 := norm_add_le (q ^ 4 * u) v
    have hqu : ‖q ^ 4 * u‖ ≤ CJ1 + K1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg u) hq4).trans hu_le
    dsimp [BS]; linarith only [h1, hqu, hv_le]
  have hS₀_le : ‖S₀‖ ≤ BS := by
    have h1 := norm_add_le (q ^ 4 * u₀) v₀
    have hqu : ‖q ^ 4 * u₀‖ ≤ CJ1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg u₀) hq4).trans hu₀_le
    dsimp [BS]; linarith only [h1, hqu, hv₀_le, hK1_nn, hK5_nn]
  have hS_diff : ‖S - S₀‖ ≤ KS * ‖q‖ ^ 31 := by
    have hrew : S - S₀ = q ^ 4 * (u - u₀) + (v - v₀) := by dsimp [S, S₀]; ring
    rw [hrew]
    calc ‖q ^ 4 * (u - u₀) + (v - v₀)‖
        ≤ ‖q ^ 4 * (u - u₀)‖ + ‖v - v₀‖ := norm_add_le _ _
      _ = ‖q ^ 4‖ * ‖u - u₀‖ + ‖v - v₀‖ := by rw [norm_mul]
      _ ≤ 1 * (K1 * ‖q‖ ^ 31) + K5 * ‖q‖ ^ 31 := by gcongr
      _ = KS * ‖q‖ ^ 31 := by dsimp [KS]; ring
  have hP_le : ‖P‖ ≤ BP := by dsimp [P, BP]; rw [norm_mul]; gcongr
  have hP₀_le : ‖P₀‖ ≤ BP := by
    dsimp [P₀, BP]; rw [norm_mul]
    calc ‖u₀‖ * ‖v₀‖ ≤ CJ1 * CJ5 := by gcongr
      _ ≤ (CJ1 + K1) * (CJ5 + K5) :=
          mul_le_mul (le_add_of_nonneg_right hK1_nn) (le_add_of_nonneg_right hK5_nn) hCJ5_nn (by positivity)
  have hP_diff : ‖P - P₀‖ ≤ KP * ‖q‖ ^ 31 := by
    have hrew : P - P₀ = u₀ * (v - v₀) + v * (u - u₀) := by dsimp [P, P₀]; ring
    rw [hrew]
    calc ‖u₀ * (v - v₀) + v * (u - u₀)‖
        ≤ ‖u₀ * (v - v₀)‖ + ‖v * (u - u₀)‖ := norm_add_le _ _
      _ = ‖u₀‖ * ‖v - v₀‖ + ‖v‖ * ‖u - u₀‖ := by rw [norm_mul, norm_mul]
      _ ≤ CJ1 * (K5 * ‖q‖ ^ 31) + (CJ5 + K5) * (K1 * ‖q‖ ^ 31) := by gcongr
      _ = KP * ‖q‖ ^ 31 := by dsimp [KP]; ring
  have hPhi_le : ‖evalTerms phi4Terms q S₀ P₀‖ ≤ CRPhi * ‖q‖ ^ 31 := by
    have h0 := hCRPhi q hq1
    rwa [show evalPoly [] q = 0 from rfl, sub_zero] at h0
  have htot : ‖q ^ 30 * Ffun z‖ ≤ M_err * ‖q‖ ^ 31 := by
    have hq30F : q ^ 30 * Ffun z = evalTerms phi4Terms q S P := by
      simp only [Ffun, phi4Terms, evalTerms]
      dsimp [S, P, u, v]
      push_cast
      ring
    rw [hq30F]
    have hrew : evalTerms phi4Terms q S P =
        (evalTerms phi4Terms q S P - evalTerms phi4Terms q S₀ P₀) +
        evalTerms phi4Terms q S₀ P₀ := by ring
    rw [hrew]
    have hd := hLip q S S₀ P P₀ hq1 hS_le hS₀_le hS_diff hP_le hP₀_le hP_diff
    calc ‖(evalTerms phi4Terms q S P - evalTerms phi4Terms q S₀ P₀) +
            evalTerms phi4Terms q S₀ P₀‖
        ≤ ‖evalTerms phi4Terms q S P - evalTerms phi4Terms q S₀ P₀‖ +
          ‖evalTerms phi4Terms q S₀ P₀‖ := norm_add_le _ _
      _ ≤ M_diff * ‖q‖ ^ 31 + CRPhi * ‖q‖ ^ 31 := add_le_add hd hPhi_le
      _ = M_err * ‖q‖ ^ 31 := by dsimp [M_err]; ring
  rw [norm_mul, norm_pow] at htot
  have hqpos : 0 < ‖q‖ ^ 30 := pow_pos (norm_pos_iff.mpr hq_ne) 30
  have hF_le : ‖Ffun z‖ ≤ M_err * ‖q‖ := by
    have h1 : ‖q‖ ^ 30 * ‖Ffun z‖ ≤ ‖q‖ ^ 30 * (M_err * ‖q‖) := by
      calc ‖q‖ ^ 30 * ‖Ffun z‖ ≤ M_err * ‖q‖ ^ 31 := htot
        _ = ‖q‖ ^ 30 * (M_err * ‖q‖) := by ring
    exact le_of_mul_le_mul_left h1 hqpos
  calc ‖Ffun z‖ ≤ M_err * ‖q‖ := hF_le
    _ ≤ M_err * (ε / (M_err + 1)) := by gcongr; exact hq_r1.trans (min_le_right _ _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith only [hε]

/-! ### Section 6: Modular form of weight 0, constancy, vanishing, and final proof of `H4` -/

private def F_modForm : ModularForm (Gamma0 130) 0 where
  toFun := Ffun
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    ext z
    change (Ffun ∣[(0 : ℤ)] γ) z = Ffun z
    rw [SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact Ffun_Gamma0_130_invariant hγ z
  holo' := mdifferentiable_Ffun
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro g _
    obtain ⟨γ₀, W, U, hγ₀, hW, hUdet, hU10, hdecomp⟩ := exists_cusp_decomp_130 g
    have hFU_bdd : IsBoundedAtImInfty (Ffun ∣[(0 : ℤ)] U) :=
      Ffun_isZeroAtImInfty.isBoundedAtImInfty.slash 0 hU10
    have heq : (Ffun ∣[(0 : ℤ)] g) = (U.det.val : ℂ) • (Ffun ∣[(0 : ℤ)] U) := by
      ext τ
      rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, Pi.smul_apply, smul_eq_mul,
        ModularForm.slash_apply]
      have hdet_abs : |(U.det.val : ℝ)| = U.det.val := abs_of_pos hUdet
      have hσ : UpperHalfPlane.σ U (Ffun (U • τ)) = Ffun (U • τ) := by
        simp only [UpperHalfPlane.σ, hUdet, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
      rw [hσ, hdet_abs, zero_sub, zpow_neg_one, neg_zero, zpow_zero, mul_one]
      have hsmul : g • τ = γ₀ • (W • (U • τ)) := by
        change (mapGL ℝ g) • τ = (mapGL ℝ γ₀) • (W • (U • τ))
        rw [hdecomp, mul_smul, mul_smul]
      rw [hsmul, Ffun_Gamma0_130_invariant hγ₀, hW]
      have hUne : (U.det.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUdet.ne'
      field_simp [hUne]
    rw [heq]
    rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hFU_bdd ⊢
    obtain ⟨M, A, hMA⟩ := hFU_bdd
    refine ⟨‖(U.det.val : ℂ)‖ * max M 0, A, fun z hz => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMA z hz).trans (le_max_left M 0)) (norm_nonneg _)

private lemma Ffun_eq_zero (z : ℍ) : Ffun z = 0 := by
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F_modForm
  have hF_const : ∀ w : ℍ, Ffun w = c := fun w => congr_fun hc w
  have hc0 : c = 0 := by
    have ht1 : Tendsto Ffun atImInfty (𝓝 0) := Ffun_isZeroAtImInfty
    have ht2 : Tendsto Ffun atImInfty (𝓝 c) := by
      have : Ffun = Function.const ℍ c := funext hF_const
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht2 ht1
  rw [hF_const z, hc0]

private theorem target_proof : OMA.R_mo_492147_R1.H4 := by
  intro t
  let y : ℝ := Real.sqrt (5 / 26) * Real.exp t
  let yn : ℝ := Real.sqrt (5 / 26) * Real.exp (-t)
  have hy_pos : 0 < y := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos t)
  have hyn_pos : 0 < yn := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos (-t))
  let y5 : ℝ := y / 5
  have hy5_pos : 0 < y5 := div_pos hy_pos (by norm_num)
  let z : ℍ := ⟨I * (y5 : ℂ), by simpa [Complex.mul_im] using hy5_pos⟩
  have hz5 : scaleH 5 (by decide) z = ⟨I * (y : ℂ), by simpa [Complex.mul_im] using hy_pos⟩ := by
    ext
    simp only [coe_scaleH, z, y5, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hW26_z : W26 • z = ⟨I * (yn : ℂ), by simpa [Complex.mul_im] using hyn_pos⟩ := by
    ext
    rw [W26, coe_mkGLPos_smul]
    simp only [z, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat, zero_mul, zero_add, add_zero]
    have hprod : 26 * y5 * yn = 1 := by
      dsimp [y5, y, yn]
      have hsq : Real.sqrt (5 / 26) * Real.sqrt (5 / 26) = 5 / 26 :=
        Real.mul_self_sqrt (by norm_num)
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 26 * (Real.sqrt (5 / 26) * Real.exp t / 5) * (Real.sqrt (5 / 26) * Real.exp (-t))
          = (26 / 5) * (Real.sqrt (5 / 26) * Real.sqrt (5 / 26)) * (Real.exp t * Real.exp (-t)) := by
            ring
        _ = (26 / 5) * (5 / 26) * 1 := by rw [hsq, hexp]
        _ = 1 := by norm_num
    have hprodC : (26 : ℂ) * (y5 : ℂ) * (yn : ℂ) = 1 := by
      have := congr_arg ((↑) : ℝ → ℂ) hprod
      simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one] using this
    have hden : (26 : ℂ) * (I * (y5 : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy5_pos.ne'))
    rw [div_eq_iff hden]
    have hI2 : I * I = -1 := I_mul_I
    linear_combination -((26 : ℂ) * (y5 : ℂ) * (yn : ℂ)) * hI2 + hprodC
  have hJ_pos : Jfun (scaleH 5 (by decide) z) = (realJ y : ℂ) := by
    rw [hz5]; exact Jfun_I_mul_real hy_pos
  have hJ_neg : Jfun z = (realJ yn : ℂ) := by
    rw [← Jfun_W26 z, hW26_z]; exact Jfun_I_mul_real hyn_pos
  have hF0 := Ffun_eq_zero z
  unfold Ffun at hF0
  rw [hJ_pos, hJ_neg] at hF0
  let s : ℝ := realJ y + realJ yn
  let p : ℝ := realJ y * realJ yn
  have hcast :
      ((s ^ 6 - 20 * s ^ 5 - 36 * s ^ 4 * p + 150 * s ^ 4 + 20 * s ^ 3 * p ^ 2 + 520 * s ^ 3 * p
        - 500 * s ^ 3 + 20 * s ^ 2 * p ^ 3 + 924 * s ^ 2 * p ^ 2 - 1880 * s ^ 2 * p + 625 * s ^ 2
        + 520 * s * p ^ 3 - 1380 * s * p ^ 2 + 680 * s * p - p ^ 5 + 90 * p ^ 4 - 397 * p ^ 3
        + 540 * p ^ 2 - 196 * p : ℝ) : ℂ) = 0 := by
    dsimp only [s, p]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    linear_combination hF0
  have hreal :
      s ^ 6 - 20 * s ^ 5 - 36 * s ^ 4 * p + 150 * s ^ 4 + 20 * s ^ 3 * p ^ 2 + 520 * s ^ 3 * p
        - 500 * s ^ 3 + 20 * s ^ 2 * p ^ 3 + 924 * s ^ 2 * p ^ 2 - 1880 * s ^ 2 * p + 625 * s ^ 2
        + 520 * s * p ^ 3 - 1380 * s * p ^ 2 + 680 * s * p - p ^ 5 + 90 * p ^ 4 - 397 * p ^ 3
        + 540 * p ^ 2 - 196 * p = 0 :=
    Complex.ofReal_eq_zero.mp hcast
  exact hreal

end

end Mo492147R1H4Proof

theorem OMA.solution : OMA.R_mo_492147_R1.H4 :=
  Mo492147R1H4Proof.target_proof

