import OMAStatements.S_mo_382923

open OMA.S_mo_382923
open scoped ContDiff

namespace Aux382923

variable {n : ℕ}

lemma pd_smooth {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    ContDiff ℝ ∞ (pd i g) := by
  unfold pd
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma pd_add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  unfold pd
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma pd_mul {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp
  ring

lemma pd_neg {f : EuclideanSpace ℝ (Fin n) → ℝ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pd i (fun y => - f y) x = - pd i f x := by
  unfold pd
  rw [fderiv_fun_neg]
  rfl

lemma pd_const_mul {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  rw [pd_mul contDiff_const hf]
  simp [pd]

lemma pd_sum {ι : Type*} (s : Finset ι) {F : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : ∀ k, ContDiff ℝ ∞ (F k)) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    pd i (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, pd i (F k) x := by
  unfold pd
  rw [fderiv_fun_sum (fun k _ => (hF k).differentiable (by simp) x)]
  simp

lemma pd_comm {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : pd j (pd i g) x = pd i (pd j g) x := by
  have hs := (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have key : ∀ i j : Fin n, pd j (pd i g) x =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    intro i j
    unfold pd
    have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
      ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _


abbrev Ev (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma diff_smooth {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j)) (i j : Fin n) :
    ContDiff ℝ ∞ (fun y => diffusion σ y i j) := by
  unfold diffusion
  exact ContDiff.sum fun k _ => (hσ i k).mul (hσ j k)

lemma diffusion_symm (σ : Ev n → Matrix (Fin n) (Fin n) ℝ) (x : Ev n) (i j : Fin n) :
    diffusion σ x i j = diffusion σ x j i := by
  unfold diffusion
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma intg {f F : Ev n → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hF : Continuous F) :
    MeasureTheory.Integrable (fun x => f x * F x) :=
  (hf.mul hF).integrable_of_hasCompactSupport (hc.mul_right)

lemma ibp {φ ψ : Ev n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport φ)
    (i : Fin n) :
    ∫ x, φ x * pd i ψ x = - ∫ x, pd i φ x * ψ x := by
  have hφ' : Continuous φ := hφ.continuous
  have hψ' : Continuous ψ := hψ.continuous
  have hdφ : Continuous (pd i φ) := (pd_smooth hφ i).continuous
  have hdψ : Continuous (pd i ψ) := (pd_smooth hψ i).continuous
  have hcd : HasCompactSupport (pd i φ) := hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := MeasureTheory.volume)
    (v := EuclideanSpace.single i 1) (intg hdφ hcd hψ') (intg hφ' hc hdψ) (intg hφ' hc hψ')
    (fun x _ => hφ.differentiable (by simp) x) (fun x _ => hψ.differentiable (by simp) x)

lemma int_lin {P : Fin n → Ev n → ℝ} {Q : Fin n → Fin n → Ev n → ℝ}
    (hP : ∀ i, MeasureTheory.Integrable (P i)) (hQ : ∀ i j, MeasureTheory.Integrable (Q i j))
    (c₁ c₂ : ℝ) :
    ∫ x, (c₁ * (∑ i, P i x) + c₂ * (∑ i, ∑ j, Q i j x)) =
      c₁ * (∑ i, ∫ x, P i x) + c₂ * (∑ i, ∑ j, ∫ x, Q i j x) := by
  have h1 : MeasureTheory.Integrable (fun x => c₁ * ∑ i, P i x) :=
    (MeasureTheory.integrable_finsetSum _ fun i _ => hP i).const_mul c₁
  have hQs : ∀ i, MeasureTheory.Integrable (fun x => ∑ j, Q i j x) := fun i =>
    MeasureTheory.integrable_finsetSum _ fun j _ => hQ i j
  have h2 : MeasureTheory.Integrable (fun x => c₂ * ∑ i, ∑ j, Q i j x) :=
    (MeasureTheory.integrable_finsetSum _ fun i _ => hQs i).const_mul c₂
  have hP' : ∫ x, ∑ i, P i x = ∑ i, ∫ x, P i x :=
    MeasureTheory.integral_finsetSum _ fun i _ => hP i
  have hQ' : ∫ x, ∑ i, ∑ j, Q i j x = ∑ i, ∑ j, ∫ x, Q i j x := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ => hQs i]
    exact Finset.sum_congr rfl fun i _ => MeasureTheory.integral_finsetSum _ fun j _ => hQ i j
  rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hP', hQ']

/-- the generator `L` -/
noncomputable def Lop (b : Ev n → Fin n → ℝ) (σ : Ev n → Matrix (Fin n) (Fin n) ℝ)
    (f : Ev n → ℝ) (x : Ev n) : ℝ :=
  (∑ i, pd i f x * b x i) + (1 / 2) * (∑ i, ∑ j, diffusion σ x i j * pd i (pd j f) x)

lemma green {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    {f h : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hh : ContDiff ℝ ∞ h) :
    ∫ x, f x * dualGen b σ h x = ∫ x, h x * Lop b σ f x := by
  have hA := diff_smooth hσ
  have hfd : ∀ i, ContDiff ℝ ∞ (pd i f) := fun i => pd_smooth hf i
  have hT : ∀ i, ContDiff ℝ ∞ (fun y => h y * b y i) := fun i => hh.mul (hb i)
  have hS : ∀ i j, ContDiff ℝ ∞ (fun y => diffusion σ y i j * h y) := fun i j => (hA i j).mul hh
  have hcd : ∀ i, HasCompactSupport (pd i f) := fun i =>
    hfc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have e1 : ∀ x, f x * dualGen b σ h x =
      (-1) * (∑ i, f x * pd i (fun y => h y * b y i) x) +
        (1 / 2) * (∑ i, ∑ j, f x * pd j (pd i (fun y => diffusion σ y i j * h y)) x) := by
    intro x
    have : f x * dualGen b σ h x = (-1) * (f x * (∑ i, pd i (fun y => h y * b y i) x)) +
        (1 / 2) * (f x * (∑ i, ∑ j, pd j (pd i (fun y => diffusion σ y i j * h y)) x)) := by
      unfold dualGen
      ring
    rw [this]
    simp only [Finset.mul_sum]
  have e2 : ∀ x, h x * Lop b σ f x =
      (∑ i, pd i f x * (h x * b x i)) +
        (1 / 2) * (∑ i, ∑ j, pd i (pd j f) x * (diffusion σ x i j * h x)) := by
    intro x
    have : h x * Lop b σ f x = (h x * (∑ i, pd i f x * b x i)) +
        (1 / 2) * (h x * (∑ i, ∑ j, diffusion σ x i j * pd i (pd j f) x)) := by
      unfold Lop
      ring
    rw [this]
    simp only [Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have i1 : ∀ i, ∫ x, f x * pd i (fun y => h y * b y i) x = - ∫ x, pd i f x * (h x * b x i) :=
    fun i => ibp hf (hT i) hfc i
  have i2 : ∀ i j, ∫ x, f x * pd j (pd i (fun y => diffusion σ y i j * h y)) x =
      ∫ x, pd i (pd j f) x * (diffusion σ x i j * h x) := by
    intro i j
    rw [ibp hf (pd_smooth (hS i j) i) hfc j, ibp (hfd j) (hS i j) (hcd j) i, neg_neg]
  have hP : ∀ i, MeasureTheory.Integrable (fun x => pd i f x * (h x * b x i)) := fun i =>
    intg (hfd i).continuous (hcd i) (hT i).continuous
  have hQ : ∀ i j, MeasureTheory.Integrable
      (fun x => pd i (pd j f) x * (diffusion σ x i j * h x)) := fun i j =>
    intg (pd_smooth (hfd j) i).continuous
      ((hcd j).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)) (hS i j).continuous
  simp_rw [e1, e2]
  rw [int_lin (fun i => intg hf.continuous hfc (pd_smooth (hT i) i).continuous)
    (fun i j => intg hf.continuous hfc (pd_smooth (pd_smooth (hS i j) i) j).continuous)]
  have key := int_lin hP hQ 1 (1 / 2)
  simp only [one_mul] at key
  rw [key]
  simp_rw [i1, i2]
  simp [Finset.sum_neg_distrib]


lemma ident {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    {f : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Ev n) :
    Lop b σ f x - dualGen b σ f x =
      (∑ k, (2 * b x k - ∑ i, pd i (fun y => diffusion σ y i k) x) * pd k f x) +
      ((∑ i, pd i (fun y => b y i) x) -
        (1 / 2) * (∑ i, ∑ j, pd j (pd i (fun y => diffusion σ y i j)) x)) * f x := by
  have hA := diff_smooth hσ
  have hT : ∀ i, pd i (fun y => f y * b y i) x =
      pd i f x * b x i + f x * pd i (fun y => b y i) x := fun i => pd_mul hf (hb i) i x
  have hS : ∀ i j, pd j (pd i (fun y => diffusion σ y i j * f y)) x =
      (pd j (pd i (fun y => diffusion σ y i j)) x * f x + pd i (fun y => diffusion σ y i j) x * pd j f x) +
      (pd j (fun y => diffusion σ y i j) x * pd i f x +
        diffusion σ x i j * pd j (pd i f) x) := by
    intro i j
    have e : pd i (fun y => diffusion σ y i j * f y) = fun y =>
        pd i (fun y => diffusion σ y i j) y * f y + diffusion σ y i j * pd i f y :=
      funext fun y => pd_mul (hA i j) hf i y
    rw [e, pd_add ((pd_smooth (hA i j) i).mul hf) ((hA i j).mul (pd_smooth hf i)) j x,
      pd_mul (pd_smooth (hA i j) i) hf j x, pd_mul (hA i j) (pd_smooth hf i) j x]
  have K1 : ∑ i, ∑ j, diffusion σ x i j * pd i (pd j f) x =
      ∑ i, ∑ j, diffusion σ x i j * pd j (pd i f) x :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [pd_comm hf i j]
  have K2 : ∑ i, (∑ j, pd j (fun y => diffusion σ y i j) x) * pd i f x =
      ∑ i, ∑ j, pd i (fun y => diffusion σ y i j) x * pd j f x := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (fun y => diffusion σ y j i) = fun y => diffusion σ y i j :=
      funext fun y => diffusion_symm σ y j i
    rw [this]
  have r1 : ∑ k, (2 * b x k - ∑ i, pd i (fun y => diffusion σ y i k) x) * pd k f x =
      2 * (∑ k, pd k f x * b x k) -
        ∑ i, ∑ k, pd i (fun y => diffusion σ y i k) x * pd k f x := by
    have e : ∀ k, (2 * b x k - ∑ i, pd i (fun y => diffusion σ y i k) x) * pd k f x =
        2 * (pd k f x * b x k) - ∑ i, pd i (fun y => diffusion σ y i k) x * pd k f x := fun k => by
      rw [sub_mul, Finset.sum_mul]; ring
    rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_comm]
  unfold Lop dualGen
  simp only [hT, hS]
  rw [r1, K1]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  linarith [K2]


noncomputable def Gexp (b : Ev n → Fin n → ℝ) (σ : Ev n → Matrix (Fin n) (Fin n) ℝ)
    (f : Ev n → ℝ) (x : Ev n) : ℝ :=
  (∑ k, (2 * b x k - ∑ i, pd i (fun y => diffusion σ y i k) x) * pd k f x) +
      ((∑ i, pd i (fun y => b y i) x) -
        (1 / 2) * (∑ i, ∑ j, pd j (pd i (fun y => diffusion σ y i j)) x)) * f x

lemma Gexp_smooth {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    {f : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Gexp b σ f) := by
  unfold Gexp
  refine ContDiff.add (ContDiff.sum fun k _ => ?_) (ContDiff.mul ?_ hf)
  · exact ((contDiff_const.mul (hb k)).sub
      (ContDiff.sum fun i _ => pd_smooth (diff_smooth hσ i k) i)).mul (pd_smooth hf k)
  · exact (ContDiff.sum fun i _ => pd_smooth (hb i) i).sub (contDiff_const.mul
      (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        pd_smooth (pd_smooth (diff_smooth hσ i j) i) j))

lemma dual_smooth {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    {f : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dualGen b σ f) := by
  unfold dualGen
  exact (ContDiff.neg (ContDiff.sum fun i _ => pd_smooth (hf.mul (hb i)) i)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      pd_smooth (pd_smooth ((diff_smooth hσ i j).mul hf) i) j))

lemma Lop_smooth {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    {f : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Lop b σ f) := by
  unfold Lop
  exact (ContDiff.sum fun i _ => (pd_smooth hf i).mul (hb i)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (diff_smooth hσ i j).mul (pd_smooth (pd_smooth hf j) i)))

lemma weak_to_strong {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    (Sym : ∀ f h : Ev n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ h → HasCompactSupport h →
        ∫ x, f x * dualGen b σ h x = ∫ x, h x * dualGen b σ f x)
    {f : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : Ev n) :
    Gexp b σ f x = 0 := by
  have hG := Gexp_smooth hb hσ hf
  have hz : ∀ g : Ev n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, g x • Gexp b σ f x = 0 := by
    intro g hg hgc
    have e : ∀ x, g x • Gexp b σ f x = g x * Lop b σ f x - g x * dualGen b σ f x := by
      intro x
      rw [smul_eq_mul, ← mul_sub]
      exact congrArg _ (ident hb hσ hf x).symm
    simp_rw [e]
    rw [MeasureTheory.integral_sub (intg hg.continuous hgc (Lop_smooth hb hσ hf).continuous)
      (intg hg.continuous hgc (dual_smooth hb hσ hf).continuous),
      ← green hb hσ hf hfc hg, Sym f g hf hfc hg hgc, sub_self]
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := MeasureTheory.volume) (hG.continuous.locallyIntegrable) hz
  have : Gexp b σ f = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq MeasureTheory.volume hG.continuous continuous_const).mp hae
  exact congrFun this x


lemma symm_sum (σ : Ev n → Matrix (Fin n) (Fin n) ℝ) (x : Ev n) (i : Fin n) :
    ∑ j, pd j (fun y => diffusion σ y i j) x = ∑ j, pd j (fun y => diffusion σ y j i) x :=
  Finset.sum_congr rfl fun j _ => by
    rw [show (fun y => diffusion σ y i j) = fun y => diffusion σ y j i from
      funext fun y => diffusion_symm σ y i j]

lemma cutoff (x₀ : Ev n) {ψ : Ev n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ f : Ev n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f =ᶠ[nhds x₀] ψ := by
  let χ : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun y => χ y * ψ y, χ.contDiff.mul hψ, χ.hasCompactSupport.mul_right, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with y hy
  rw [χ.one_of_mem_closedBall hy, one_mul]

lemma pd_congr_nhds {f g : Ev n → ℝ} {x₀ : Ev n} (h : f =ᶠ[nhds x₀] g) (k : Fin n) :
    pd k f x₀ = pd k g x₀ := by
  unfold pd
  rw [h.fderiv_eq]

lemma extract {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (H : ∀ f : Ev n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ x, Gexp b σ f x = 0)
    (x₀ : Ev n) (k₀ : Fin n) :
    2 * b x₀ k₀ - ∑ i, pd i (fun y => diffusion σ y i k₀) x₀ = 0 := by
  obtain ⟨f1, hf1, hc1, he1⟩ := cutoff x₀ (ψ := fun _ => (1 : ℝ)) contDiff_const
  obtain ⟨f2, hf2, hc2, he2⟩ := cutoff x₀ (ψ := fun y : Ev n => y k₀)
    (EuclideanSpace.proj k₀ : Ev n →L[ℝ] ℝ).contDiff
  have h1 := H f1 hf1 hc1 x₀
  have h2 := H f2 hf2 hc2 x₀
  have v1 : f1 x₀ = 1 := he1.eq_of_nhds
  have v2 : f2 x₀ = x₀ k₀ := he2.eq_of_nhds
  have d1 : ∀ k, pd k f1 x₀ = 0 := fun k => by
    rw [pd_congr_nhds he1 k]
    simp [pd]
  have d2 : ∀ k, pd k f2 x₀ = if k = k₀ then 1 else 0 := fun k => by
    rw [pd_congr_nhds he2 k]
    have : fderiv ℝ (fun y : Ev n => y k₀) x₀ = EuclideanSpace.proj k₀ :=
      (EuclideanSpace.proj k₀ : Ev n →L[ℝ] ℝ).fderiv
    unfold pd
    rw [this]
    simp [eq_comm]
  unfold Gexp at h1 h2
  simp only [d1, mul_zero, Finset.sum_const_zero, zero_add, v1, mul_one] at h1
  simp only [d2, v2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, h1, zero_mul, add_zero] at h2
  exact h2


lemma Gexp_zero_of_H {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    (H : ∀ x i, b x i = (1 / 2) * (∑ j, pd j (fun y => diffusion σ y i j) x))
    (f : Ev n → ℝ) (x : Ev n) : Gexp b σ f x = 0 := by
  have hc : ∀ k, 2 * b x k - ∑ i, pd i (fun y => diffusion σ y i k) x = 0 := by
    intro k
    rw [H x k, symm_sum σ x k]
    ring
  have hbp : ∀ i, pd i (fun y => b y i) x =
      (1 / 2) * ∑ j, pd i (pd j (fun y => diffusion σ y i j)) x := by
    intro i
    have e : (fun y => b y i) =
        fun y => (1 / 2) * (∑ j, pd j (fun y => diffusion σ y i j) y) := funext fun y => H y i
    rw [e, pd_const_mul (ContDiff.sum fun j _ => pd_smooth (diff_smooth hσ i j) j) _ i x,
      pd_sum _ (fun j => pd_smooth (diff_smooth hσ i j) j) i x]
  have hC : (∑ i, pd i (fun y => b y i) x) -
      (1 / 2) * (∑ i, ∑ j, pd j (pd i (fun y => diffusion σ y i j)) x) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => hbp i, ← Finset.mul_sum]
    have : ∑ i, ∑ j, pd i (pd j (fun y => diffusion σ y i j)) x =
        ∑ i, ∑ j, pd j (pd i (fun y => diffusion σ y i j)) x :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        (pd_comm (diff_smooth hσ i j) i j x).symm
    rw [this]
    ring
  unfold Gexp
  rw [Finset.sum_eq_zero (fun k _ => by rw [hc k, zero_mul]), hC]
  simp

lemma Lop_eq_dual {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    (H : ∀ x i, b x i = (1 / 2) * (∑ j, pd j (fun y => diffusion σ y i j) x))
    {f : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Ev n) : Lop b σ f x = dualGen b σ f x := by
  have h1 := ident hb hσ hf x
  have h0 := Gexp_zero_of_H hσ H f x
  unfold Gexp at h0
  linarith

lemma quad_nonneg (σ : Ev n → Matrix (Fin n) (Fin n) ℝ) (x : Ev n) (ξ : Fin n → ℝ) :
    0 ≤ ∑ i, ξ i * ∑ j, diffusion σ x i j * ξ j := by
  have e : ∑ i, ξ i * ∑ j, diffusion σ x i j * ξ j = ∑ k, (∑ i, σ x i k * ξ i) ^ 2 := by
    calc ∑ i, ξ i * ∑ j, diffusion σ x i j * ξ j
        = ∑ i, ∑ k, ∑ j, ξ i * (σ x i k * σ x j k * ξ j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [diffusion, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ξ i * (σ x i k * σ x j k * ξ j) := Finset.sum_comm
      _ = ∑ k, (∑ i, σ x i k * ξ i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma neg_part {b : Ev n → Fin n → ℝ} {σ : Ev n → Matrix (Fin n) (Fin n) ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i)) (hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j))
    (H : ∀ x i, b x i = (1 / 2) * (∑ j, pd j (fun y => diffusion σ y i j) x))
    {f : Ev n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, f x * dualGen b σ f x ≤ 0 := by
  have hA := diff_smooth hσ
  have hfd : ∀ i, ContDiff ℝ ∞ (pd i f) := fun i => pd_smooth hf i
  have hcd : ∀ i, HasCompactSupport (pd i f) := fun i =>
    hfc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hY : ∀ i, ContDiff ℝ ∞ (fun y => ∑ j, diffusion σ y i j * pd j f y) := fun i =>
    ContDiff.sum fun j _ => (hA i j).mul (hfd j)
  have Lpt : ∀ x, dualGen b σ f x =
      (1 / 2) * ∑ i, pd i (fun y => ∑ j, diffusion σ y i j * pd j f y) x := by
    intro x
    rw [← Lop_eq_dual hb hσ H hf x]
    have hc : ∀ k, 2 * b x k = ∑ i, pd i (fun y => diffusion σ y i k) x := by
      intro k
      rw [H x k, symm_sum σ x k]
      ring
    have hY' : ∀ i, pd i (fun y => ∑ j, diffusion σ y i j * pd j f y) x =
        ∑ j, (pd i (fun y => diffusion σ y i j) x * pd j f x +
          diffusion σ x i j * pd i (pd j f) x) := by
      intro i
      rw [pd_sum _ (fun j => (hA i j).mul (hfd j)) i x]
      exact Finset.sum_congr rfl fun j _ => pd_mul (hA i j) (hfd j) i x
    have hb' : ∑ k, pd k f x * b x k =
        (1 / 2) * ∑ i, ∑ j, pd i (fun y => diffusion σ y i j) x * pd j f x := by
      have : ∀ k, pd k f x * b x k =
          (1 / 2) * ∑ i, pd i (fun y => diffusion σ y i k) x * pd k f x := fun k => by
        rw [← Finset.sum_mul, ← hc k]
        ring
      rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, Finset.sum_comm]
    unfold Lop
    simp only [hY']
    simp only [Finset.sum_add_distrib, mul_add]
    rw [hb']
  have e1 : ∀ x, f x * dualGen b σ f x =
      (1 / 2) * ∑ i, f x * pd i (fun y => ∑ j, diffusion σ y i j * pd j f y) x := by
    intro x
    rw [Lpt x, mul_left_comm, Finset.mul_sum]
  have i1 : ∀ i, ∫ x, f x * pd i (fun y => ∑ j, diffusion σ y i j * pd j f y) x =
      - ∫ x, pd i f x * ∑ j, diffusion σ x i j * pd j f x := fun i => ibp hf (hY i) hfc i
  simp_rw [e1]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ =>
    intg hf.continuous hfc (pd_smooth (hY i) i).continuous]
  simp_rw [i1]
  rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum _ fun i _ =>
    intg (hfd i).continuous (hcd i) (hY i).continuous]
  have : 0 ≤ ∫ x, ∑ i, pd i f x * ∑ j, diffusion σ x i j * pd j f x :=
    MeasureTheory.integral_nonneg fun x => quad_nonneg σ x (fun i => pd i f x)
  linarith

end Aux382923

open Aux382923 in
theorem OMA.solution : type_of% @OMA.S_mo_382923.main := by
  intro n b σ hb hσ
  refine ⟨⟨fun Sym x i => ?_, fun H f h hf hfc hh _ => ?_⟩, fun H f hf hfc => neg_part hb hσ H hf hfc⟩
  · have e := extract (fun f hf hc x => weak_to_strong hb hσ Sym hf hc x) x i
    rw [symm_sum σ x i] 
    linarith
  · rw [green hb hσ hf hfc hh]
    have : ∀ x, h x * Lop b σ f x = h x * dualGen b σ f x := fun x => by
      rw [Lop_eq_dual hb hσ H hf x]
    simp only [this]
