import OMAStatements.S_mo_269113
import Mathlib

namespace OMA_Helpers

noncomputable def pd {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  deriv (fun t : ℝ => g (Function.update y i t)) (y i)

lemma pd_eq {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ)
    (hg : DifferentiableAt ℝ g y) : pd i g y = fderiv ℝ g y (Pi.single i 1) := by
  have h1 := hasDerivAt_update y i (y i)
  have h2 : HasFDerivAt g (fderiv ℝ g y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]; exact hg.hasFDerivAt
  exact (h2.comp_hasDerivAt (y i) h1).deriv

lemma pd_contDiff {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (pd i g) := by
  have : pd i g = fun y => fderiv ℝ g y (Pi.single i 1) := by
    funext y; exact pd_eq i g y (hg.differentiable (by norm_num) y)
  rw [this]
  exact (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma fd_expand {m : ℕ} (f : (Fin m → ℝ) → ℝ) (z w : Fin m → ℝ)
    (hf : DifferentiableAt ℝ f z) : fderiv ℝ f z w = ∑ k, w k * pd k f z := by
  have hw : w = ∑ k, w k • (Pi.single k (1 : ℝ) : Fin m → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul, pd_eq _ _ _ hf]

lemma pd_comp {n m : ℕ} (i : Fin n) (f : (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → Fin m → ℝ)
    (y : Fin n → ℝ) (hf : Differentiable ℝ f)
    (hφ : ∀ k, Differentiable ℝ (fun y => φ y k)) :
    pd i (fun y => f (φ y)) y = ∑ k, pd i (fun y => φ y k) y * pd k f (φ y) := by
  have hp : Differentiable ℝ φ := differentiable_pi.2 hφ
  have h := (hf (φ y)).hasFDerivAt.comp y (hp y).hasFDerivAt
  have h' : HasFDerivAt (fun y => f (φ y)) ((fderiv ℝ f (φ y)).comp (fderiv ℝ φ y)) y := h
  rw [pd_eq _ _ _ h'.differentiableAt, h'.fderiv, ContinuousLinearMap.comp_apply,
    fd_expand _ _ _ (hf _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : HasFDerivAt (fun y => φ y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp (fderiv ℝ φ y)) y :=
    (hasFDerivAt_pi'.1 (hp y).hasFDerivAt) k
  rw [pd_eq _ _ _ (hφ k y), hk.fderiv]
  rfl

lemma pd_sum_mul {n : ℕ} {ι : Type*} (s : Finset ι) (i : Fin n) (u v : ι → (Fin n → ℝ) → ℝ)
    (y : Fin n → ℝ) (hu : ∀ k, Differentiable ℝ (u k)) (hv : ∀ k, Differentiable ℝ (v k)) :
    pd i (fun y => ∑ k ∈ s, u k y * v k y) y
      = ∑ k ∈ s, (pd i (u k) y * v k y + u k y * pd i (v k) y) := by
  have h : HasFDerivAt (fun y => ∑ k ∈ s, u k y * v k y)
      (∑ k ∈ s, (u k y • fderiv ℝ (v k) y + v k y • fderiv ℝ (u k) y)) y :=
    HasFDerivAt.fun_sum fun k _ => (hu k y).hasFDerivAt.mul (hv k y).hasFDerivAt
  rw [pd_eq _ _ _ h.differentiableAt, h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_eq _ _ _ (hu k y), pd_eq _ _ _ (hv k y)]; ring

lemma pd_pd_comp {n m : ℕ} (i j : Fin n) (f : (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → Fin m → ℝ)
    (x : Fin n → ℝ) (hf : ContDiff ℝ 2 f) (hφ : ∀ k, ContDiff ℝ 2 (fun y => φ y k)) :
    pd i (pd j (fun y => f (φ y))) x =
      ∑ k, (pd i (pd j (fun y => φ y k)) x * pd k f (φ x) +
        pd j (fun y => φ y k) x * ∑ l, pd i (fun y => φ y l) x * pd l (pd k f) (φ x)) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hφ1 : ∀ k, Differentiable ℝ (fun y => φ y k) := fun k => (hφ k).differentiable (by norm_num)
  have hp : Differentiable ℝ φ := differentiable_pi.2 hφ1
  have hd : ∀ k, Differentiable ℝ (pd k f) := fun k =>
    (pd_contDiff k f hf).differentiable (by norm_num)
  have e : pd j (fun y => f (φ y)) = fun y => ∑ k, pd j (fun y => φ y k) y * pd k f (φ y) := by
    funext y; exact pd_comp j f φ y hf1 hφ1
  rw [e, pd_sum_mul Finset.univ i (fun k => pd j (fun y => φ y k)) (fun k y => pd k f (φ y)) x
    (fun k => (pd_contDiff j _ (hφ k)).differentiable (by norm_num))
    (fun k => (hd k).comp hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_comp i (pd k f) φ x (hd k) hφ1]

lemma s3 {n m : ℕ} (F : Fin n → Fin n → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ k, ∑ i, ∑ j, F i j k := by
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma s4 {n m : ℕ} (F : Fin n → Fin n → Fin m → Fin m → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ l, ∑ i, ∑ j, F i j l k := by
  rw [s3 (fun i j k => ∑ l, F i j k l), Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin m)))]
  exact Finset.sum_congr rfl fun k _ => s3 (fun i j l => F i j k l)

lemma part1 (n m : ℕ) (f : (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → Fin m → ℝ)
    (b : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (hf : ContDiff ℝ 2 f) (hφ : ∀ k : Fin m, ContDiff ℝ 2 (fun y => φ y k)) :
    (∑ i : Fin n, b i * pd i (fun y => f (φ y)) x) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i j * pd i (pd j (fun y => f (φ y))) x =
      (∑ k : Fin m, ((∑ i : Fin n, b i * pd i (fun y => φ y k) x) +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, a i j * pd i (pd j (fun y => φ y k)) x)
            * pd k f (φ x)) +
        (1 / 2 : ℝ) * ∑ k : Fin m, ∑ l : Fin m,
          (∑ i : Fin n, ∑ j : Fin n, pd i (fun y => φ y k) x * a i j * pd j (fun y => φ y l) x)
            * pd k (pd l f) (φ x) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hφ1 : ∀ k, Differentiable ℝ (fun y => φ y k) := fun k => (hφ k).differentiable (by norm_num)
  simp only [pd_pd_comp _ _ f φ x hf hφ, pd_comp _ f φ x hf1 hφ1]
  have e1 : ∑ i, b i * ∑ k, pd i (fun y => φ y k) x * pd k f (φ x)
      = ∑ k, (∑ i, b i * pd i (fun y => φ y k) x) * pd k f (φ x) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have e2 : ∑ i, ∑ j, a i j * ∑ k, pd i (pd j (fun y => φ y k)) x * pd k f (φ x)
      = ∑ k, (∑ i, ∑ j, a i j * pd i (pd j (fun y => φ y k)) x) * pd k f (φ x) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [s3]
    simp only [mul_assoc]
  have e3 : ∑ i, ∑ j, a i j * ∑ k, pd j (fun y => φ y k) x *
        ∑ l, pd i (fun y => φ y l) x * pd l (pd k f) (φ x)
      = ∑ k, ∑ l, (∑ i, ∑ j, pd i (fun y => φ y k) x * a i j * pd j (fun y => φ y l) x)
            * pd k (pd l f) (φ x) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [s4]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e5 : ∀ A B C : Fin m → ℝ, ∑ k, (A k + (1 / 2 : ℝ) * B k) * C k
      = ∑ k, A k * C k + (1 / 2 : ℝ) * ∑ k, B k * C k := by
    intro A B C
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e5, ← e1, ← e2, ← e3]
  simp only [Finset.sum_add_distrib, mul_add]
  ring

lemma part2 (n m : ℕ) (f : (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → Fin m → ℝ)
    (v : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (hf : ContDiff ℝ 2 f) (hφ : ∀ k : Fin m, ContDiff ℝ 2 (fun y => φ y k))
    (hv : ∀ i : Fin n, ContDiff ℝ 1 (fun y => v y i)) :
    (∀ x, ∑ i, v x i * pd i (fun y => f (φ y)) x
      = ∑ k, (∑ i, v x i * pd i (fun y => φ y k) x) * pd k f (φ x)) ∧
    ∑ i, v x i * pd i (fun y => ∑ i, v y i * pd i (fun y => f (φ y)) y) x =
      (∑ k, (∑ i, v x i * pd i (fun y => ∑ i, v y i * pd i (fun z => φ z k) y) x)
        * pd k f (φ x)) +
      ∑ k, ∑ l, ((∑ i, v x i * pd i (fun y => φ y k) x) *
        (∑ i, v x i * pd i (fun y => φ y l) x)) * pd k (pd l f) (φ x) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hφ1 : ∀ k, Differentiable ℝ (fun y => φ y k) := fun k => (hφ k).differentiable (by norm_num)
  have hp : Differentiable ℝ φ := differentiable_pi.2 hφ1
  have key : ∀ (g : (Fin m → ℝ) → ℝ), Differentiable ℝ g → ∀ x,
      ∑ i, v x i * pd i (fun y => g (φ y)) x
      = ∑ k, (∑ i, v x i * pd i (fun y => φ y k) x) * pd k g (φ x) := by
    intro g hg x
    simp only [pd_comp _ g φ x hg hφ1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  refine ⟨key f hf1, ?_⟩
  have hd : ∀ k, Differentiable ℝ (pd k f) := fun k =>
    (pd_contDiff k f hf).differentiable (by norm_num)
  have hw : ∀ k, Differentiable ℝ (fun y => ∑ i, v y i * pd i (fun z => φ z k) y) := fun k =>
    Differentiable.fun_sum fun i _ => ((hv i).differentiable (by norm_num)).mul
      ((pd_contDiff i _ (hφ k)).differentiable (by norm_num))
  have e : (fun y => ∑ i, v y i * pd i (fun y => f (φ y)) y) =
      fun y => ∑ k, (∑ i, v y i * pd i (fun y => φ y k) y) * pd k f (φ y) :=
    funext (key f hf1)
  rw [e]
  have e6 : ∀ i, pd i (fun y => ∑ k, (∑ i, v y i * pd i (fun y => φ y k) y) * pd k f (φ y)) x
      = _ := fun i => pd_sum_mul Finset.univ i
    (fun k y => ∑ i, v y i * pd i (fun z => φ z k) y) (fun k y => pd k f (φ y)) x hw
    (fun k => (hd k).comp hp)
  have e4 : ∀ k, (∑ i, v x i * pd i (fun z => φ z k) x) *
      ∑ i, v x i * pd i (fun y => pd k f (φ y)) x = ∑ l, ((∑ i, v x i * pd i (fun y => φ y l) x) *
        (∑ i, v x i * pd i (fun y => φ y k) x)) * pd l (pd k f) (φ x) := by
    intro k
    rw [key (pd k f) (hd k) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun i _ => congrArg (v x i * ·) (e6 i)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin m)))]
  simp only [← e4]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.mul_sum (s := (Finset.univ : Finset (Fin m)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma part3 (φ g : ℝ → ℝ) (b a x : ℝ) (hφ : ContDiff ℝ 2 φ) (hg : ContDiff ℝ 1 g)
    (h1 : deriv φ x ≠ 0) (h2 : g (φ x) ≠ 0) :
    deriv φ x * b + (1 / 2 : ℝ) * deriv (deriv φ) x * a +
      (1 / 2 : ℝ) * ((deriv φ x) ^ 2 * a) * (deriv g (φ x) / (2 * g (φ x))) =
    deriv φ x * (b + (1 / 2 : ℝ) * a * (deriv (fun t => g (φ t) * (deriv φ t) ^ 2) x /
      (2 * (g (φ x) * (deriv φ x) ^ 2)))) := by
  have d1 : HasDerivAt φ (deriv φ x) x := (hφ.differentiable (by norm_num) x).hasDerivAt
  have hφ' : ContDiff ℝ 1 (deriv φ) := by
    have : ContDiff ℝ (1 + 1) φ := by simpa [one_add_one_eq_two] using hφ
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have d2 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    (hφ'.differentiable (by norm_num) x).hasDerivAt
  have d3 : HasDerivAt g (deriv g (φ x)) (φ x) := (hg.differentiable (by norm_num) _).hasDerivAt
  have := ((d3.comp x d1).mul (d2.pow 2)).deriv
  have e : deriv (fun t => g (φ t) * (deriv φ t) ^ 2) x =
      deriv g (φ x) * deriv φ x * deriv φ x ^ 2 +
        g (φ x) * (2 * deriv φ x * deriv (deriv φ) x) := by
    refine Eq.trans this ?_
    simp
  rw [e]
  field_simp
  ring

lemma pd_symm (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (z : Fin 2 → ℝ) (i j : Fin 2) :
    pd i (pd j f) z = pd j (pd i f) z := by
  have hF : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h : ∀ i j, pd i (pd j f) z = fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    rw [pd_eq _ _ _ ((pd_contDiff j f hf).differentiable (by norm_num) z)]
    have : pd j f = fun y => fderiv ℝ f y (Pi.single j 1) := by
      funext y; exact pd_eq j f y (hf.differentiable (by norm_num) y)
    rw [this, fderiv_clm_apply (hF z) (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma circ (f : (Fin 2 → ℝ) → ℝ) (hf : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (fun t => f ![Real.cos t, Real.sin t])
      (-Real.sin t * pd 0 f ![Real.cos t, Real.sin t] +
        Real.cos t * pd 1 f ![Real.cos t, Real.sin t]) t := by
  have h : HasDerivAt (fun t => ![Real.cos t, Real.sin t]) ![-Real.sin t, Real.cos t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using Real.hasDerivAt_cos t
    · simpa using Real.hasDerivAt_sin t
  have := (hf ![Real.cos t, Real.sin t]).hasFDerivAt.comp_hasDerivAt t h
  rw [fd_expand _ _ _ (hf _), Fin.sum_univ_two] at this
  exact this

lemma part4 (f : (Fin 2 → ℝ) → ℝ) (θ : ℝ) (hf : ContDiff ℝ 2 f) :
    (1 / 2 : ℝ) * deriv (deriv (fun t => f ![Real.cos t, Real.sin t])) θ =
        -(1 / 2 : ℝ) * (Real.cos θ * pd 0 f ![Real.cos θ, Real.sin θ] +
          Real.sin θ * pd 1 f ![Real.cos θ, Real.sin θ]) +
        (1 / 2 : ℝ) * ((Real.sin θ) ^ 2 * pd 0 (pd 0 f) ![Real.cos θ, Real.sin θ] -
          2 * Real.sin θ * Real.cos θ * pd 0 (pd 1 f) ![Real.cos θ, Real.sin θ] +
          (Real.cos θ) ^ 2 * pd 1 (pd 1 f) ![Real.cos θ, Real.sin θ]) := by
  have hd : ∀ k, Differentiable ℝ (pd k f) := fun k =>
    (pd_contDiff k f hf).differentiable (by norm_num)
  have e := funext fun t => (circ f (hf.differentiable (by norm_num)) t).deriv
  have h := (((Real.hasDerivAt_sin θ).neg.mul (circ _ (hd 0) θ)).add
    ((Real.hasDerivAt_cos θ).mul (circ _ (hd 1) θ))).deriv
  rw [e]
  refine (congrArg _ (Eq.trans ?_ h)).trans ?_
  · rfl
  · rw [pd_symm f hf _ 1 0]
    simp only [Pi.neg_apply]
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_269113.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m f φ b a x hf hφ
    exact OMA_Helpers.part1 n m f φ b a x hf hφ
  · intro n m f φ v x hf hφ hv
    have h := OMA_Helpers.part2 n m f φ v x hf hφ hv
    exact ⟨h.1 x, h.2⟩
  · intro φ g b a x h1 h2 h3 h4
    exact OMA_Helpers.part3 φ g b a x h1 h2 h3 h4
  · intro f θ hf
    exact OMA_Helpers.part4 f θ hf
