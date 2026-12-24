import OMAStatements.S_mo_307410
import Mathlib

namespace OMA_Helpers

noncomputable def dd (m : Fin 3) (g : (Fin 3 → ℝ) → ℂ) (y : Fin 3 → ℝ) : ℂ :=
  deriv (fun t : ℝ => g (Function.update y m t)) (y m)

lemma cd_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {g : E → ℂ}
    (h : ContDiff ℝ n (fun y => (g y).re) ∧ ContDiff ℝ n (fun y => (g y).im)) :
    ContDiff ℝ n g := by
  have h1 : ContDiff ℝ n (fun y => ((g y).re : ℂ) + ((g y).im : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp h.1).add
      ((Complex.ofRealCLM.contDiff.comp h.2).mul contDiff_const)
  simpa only [Complex.re_add_im] using h1

lemma dd_has {g : (Fin 3 → ℝ) → ℂ} (hg : Differentiable ℝ g) (m : Fin 3) (y : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => g (Function.update y m t)) (fderiv ℝ g y (Pi.single m 1)) (y m) := by
  have h1 := hasDerivAt_update y m (y m)
  have h2 : HasFDerivAt g (fderiv ℝ g y) (Function.update y m (y m)) := by
    rw [Function.update_eq_self]; exact (hg y).hasFDerivAt
  exact h2.comp_hasDerivAt (y m) h1

lemma dd_eq {g : (Fin 3 → ℝ) → ℂ} (hg : Differentiable ℝ g) (m : Fin 3) :
    dd m g = fun y => fderiv ℝ g y (Pi.single m 1) := by
  funext y
  exact (dd_has hg m y).deriv

lemma dd_diff {g : (Fin 3 → ℝ) → ℂ} (hg : ContDiff ℝ 2 g) (m : Fin 3) :
    Differentiable ℝ (dd m g) := by
  rw [dd_eq (hg.differentiable (by norm_num))]
  have : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  exact (this.differentiable (by norm_num)).clm_apply (differentiable_const _)

lemma dd_comm {g : (Fin 3 → ℝ) → ℂ} (hg : ContDiff ℝ 2 g) (j k : Fin 3) (x : Fin 3 → ℝ) :
    dd j (dd k g) x = dd k (dd j g) x := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have key : ∀ a b : Fin 3, dd a (dd b g) x
      = fderiv ℝ (fderiv ℝ g) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    rw [dd_eq (dd_diff hg b), dd_eq (hg.differentiable (by norm_num))]
    have := ((hd x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1:ℝ)) x)).fderiv
    simp only [this]
    simp
  rw [key, key]
  have hs : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs _ _

lemma dd_lin {f g h : (Fin 3 → ℝ) → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) (a b c : ℂ) (m : Fin 3) (x : Fin 3 → ℝ) :
    dd m (fun y => a * f y + b * g y + c * h y) x = a * dd m f x + b * dd m g x + c * dd m h x := by
  have := (((dd_has hf m x).const_mul a).add ((dd_has hg m x).const_mul b)).add
    ((dd_has hh m x).const_mul c)
  rw [dd_eq hf, dd_eq hg, dd_eq hh]
  exact this.deriv

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_307410.main := by
  intro γ P
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hcl : ∀ v w : Fin 3 → ℝ,
      γ v * γ w + γ w * γ v = ((-2 * ∑ k : Fin 3, v k * w k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      γ v * γ v = ((-(∑ k : Fin 3, (v k) ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      star (γ v) = -γ v := by
    intro v w
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp [hI2] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring_nf <;> simp [hI2] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ, Matrix.star_apply] <;> ring
  have hker : ∀ (s : ℝ) (N : Fin 3 → ℝ) (ψ : Fin 2 → ℂ), (s = 1 ∨ s = -1) →
      (P s N).mulVec ψ = 0 → (γ N).mulVec ψ = ((s : ℂ) * Complex.I) • ψ := by
    intro s N ψ hs h
    have hs2 : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    simp only [P, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linear_combination (-(s : ℂ) * Complex.I) * hi
      + (γ N).mulVec ψ i * (s : ℂ) * s * hI - (γ N).mulVec ψ i * hs2
  refine ⟨hcl, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ x hψ pd D
    have h0 : ContDiff ℝ 2 (fun y => ψ y 0) := cd_of (hψ 0)
    have h1 : ContDiff ℝ 2 (fun y => ψ y 1) := cd_of (hψ 1)
    have hD : ∀ (f : (Fin 3 → ℝ) → Fin 2 → ℂ) (y : Fin 3 → ℝ),
        D f y 0 = (-Complex.I) * dd 0 (fun y => f y 1) y + (-1) * dd 1 (fun y => f y 1) y
          + (-Complex.I) * dd 2 (fun y => f y 0) y ∧
        D f y 1 = (-Complex.I) * dd 0 (fun y => f y 0) y + 1 * dd 1 (fun y => f y 0) y
          + Complex.I * dd 2 (fun y => f y 1) y := by
      intro f y
      constructor <;>
        simp [D, pd, γ, dd, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e0 : (fun y => D ψ y 0) = _ := funext fun y => (hD ψ y).1
    have e1 : (fun y => D ψ y 1) = _ := funext fun y => (hD ψ y).2
    have hp : ∀ (k : Fin 3) (i : Fin 2), pd k (pd k ψ) x i = dd k (dd k (fun y => ψ y i)) x :=
      fun k i => rfl
    ext i
    fin_cases i
    · change D (D ψ) x 0 = (-(∑ k : Fin 3, pd k (pd k ψ) x)) 0
      rw [(hD (D ψ) x).1, e0, e1]
      simp only [dd_lin (dd_diff h0 _) (dd_diff h0 _) (dd_diff h1 _),
        dd_lin (dd_diff h1 _) (dd_diff h1 _) (dd_diff h0 _), Pi.neg_apply, Pi.add_apply, hp,
        Fin.sum_univ_three]
      rw [dd_comm h0 1 0, dd_comm h1 2 0, dd_comm h1 2 1]
      linear_combination (dd 0 (dd 0 fun y => ψ y 0) x + dd 2 (dd 2 fun y => ψ y 0) x) * hI
    · change D (D ψ) x 1 = (-(∑ k : Fin 3, pd k (pd k ψ) x)) 1
      rw [(hD (D ψ) x).2, e0, e1]
      simp only [dd_lin (dd_diff h0 _) (dd_diff h0 _) (dd_diff h1 _),
        dd_lin (dd_diff h1 _) (dd_diff h1 _) (dd_diff h0 _), Pi.neg_apply, Pi.add_apply, hp,
        Fin.sum_univ_three]
      rw [dd_comm h1 1 0, dd_comm h0 2 0, dd_comm h0 2 1]
      linear_combination (dd 0 (dd 0 fun y => ψ y 1) x + dd 2 (dd 2 fun y => ψ y 1) x) * hI
  · intro N hN Pp Pm
    have hN' : (N 0 : ℂ) ^ 2 + (N 1 : ℂ) ^ 2 + (N 2 : ℂ) ^ 2 = 1 := by
      rw [Fin.sum_univ_three] at hN; exact_mod_cast hN
    have hp : Pp = !![1 + (N 2 : ℂ), (N 0 : ℂ) - Complex.I * N 1;
        (N 0 : ℂ) + Complex.I * N 1, 1 - (N 2 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Pp, P, γ] <;> ring_nf <;> simp [hI2] <;> ring
    have hm : Pm = !![1 - (N 2 : ℂ), -(N 0 : ℂ) + Complex.I * N 1;
        -(N 0 : ℂ) - Complex.I * N 1, 1 + (N 2 : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Pm, P, γ] <;> ring_nf <;> simp [hI2] <;> ring
    rw [hp, hm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hN' - (N 1 : ℂ) ^ 2 * hI
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hN' - (N 1 : ℂ) ^ 2 * hI
    · ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination -hN' + (N 1 : ℂ) ^ 2 * hI
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination -hN' + (N 1 : ℂ) ^ 2 * hI
    · simp [Matrix.trace_fin_two]; ring
    · simp [Matrix.trace_fin_two]; ring
  · intro N T s hs hN hNT hT ψ h1 h2
    have hs2 : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have k1 := hker s N ψ hs h1
    have hpos : 0 < ∑ k : Fin 3, (T k) ^ 2 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hT
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
    have hr := Real.mul_self_sqrt hpos.le
    have hsq := (hcl T T).2.1
    set S := ∑ k : Fin 3, (T k) ^ 2 with hS
    set r := Real.sqrt S with hrdef
    have k2 : (γ T).mulVec ψ = ((r : ℂ) * s) • ψ := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, k1] at h2
      ext i
      have hi := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination hi - (r : ℂ) * s * ψ i * hI
    have k3 := congrArg (fun M => M.mulVec ψ) hsq
    simp only [← Matrix.mulVec_mulVec, k2, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at k3
    have hrc : (r : ℂ) * r = (S : ℂ) := by exact_mod_cast hr
    have hrn : (S : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    ext i
    have hi := congrFun k3 i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg] at hi
    have : (S : ℂ) * ψ i = 0 := by
      linear_combination hi / 2 - (r : ℂ) * r * ψ i * hs2 / 2 - ψ i * hrc / 2
    exact (mul_eq_zero.mp this).resolve_left hrn
  · intro N1 N2 h1 h2 h12
    have hac := (hcl N1 N2).1
    rw [h12] at hac
    simp only [mul_zero, Complex.ofReal_zero, zero_smul] at hac
    refine ⟨?_, ?_⟩
    · simp only [Matrix.smul_mul, Matrix.mul_smul]
      rw [← smul_add, ← smul_add, hac, smul_zero, smul_zero]
    · intro s1 s2 hs1 hs2 ψ p1 p2
      have k1 := hker s1 N1 ψ hs1 p1
      have k2 := hker s2 N2 ψ hs2 p2
      have e1 : (s1 : ℂ) * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have e2 : (s2 : ℂ) * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
      have k3 := congrArg (fun M => M.mulVec ψ) hac
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, k1, k2, Matrix.mulVec_smul,
        Matrix.zero_mulVec] at k3
      ext i
      have hi := congrFun k3 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linear_combination (-(s1 : ℂ) * s2 / 2) * hi + s1 * s1 * s2 * s2 * ψ i * hI
        - s2 * s2 * ψ i * e1 - ψ i * e2
  · intro L hL e3 hpair
    refine ⟨?_, ?_⟩
    · intro ψ φ hψ hφ dψ dφ
      have a : ∀ i, ContDiff ℝ 1 (fun t => ψ t i) := fun i => cd_of (hψ i)
      have b : ∀ i, ContDiff ℝ 1 (fun t => φ t i) := fun i => cd_of (hφ i)
      have a' : ∀ i t, HasDerivAt (fun t => ψ t i) (dψ t i) t := fun i t =>
        ((a i).differentiable (by norm_num) t).hasDerivAt
      have b' : ∀ i t, HasDerivAt (fun t => φ t i) (dφ t i) t := fun i t =>
        ((b i).differentiable (by norm_num) t).hasDerivAt
      have ca : ∀ i, Continuous (fun t => dψ t i) := fun i => (a i).continuous_deriv (by norm_num)
      have cb : ∀ i, Continuous (fun t => dφ t i) := fun i => (b i).continuous_deriv (by norm_num)
      have a0 := fun i => (a i).continuous
      have b0 := fun i => (b i).continuous
      have hF : ∀ u v : Fin 2 → ℂ, hpair ((γ e3).mulVec u) v
          = Complex.I * (star (u 0) * v 0) - Complex.I * (star (u 1) * v 1) := by
        intro u v
        simp [hpair, γ, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hG : ∀ u v : Fin 2 → ℂ, hpair u ((γ e3).mulVec v)
          = -(Complex.I * (star (u 0) * v 0) - Complex.I * (star (u 1) * v 1)) := by
        intro u v
        simp [hpair, γ, e3, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      simp only [hF, hG]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => Complex.I * (star (ψ t 0) * φ t 0) - Complex.I * (star (ψ t 1) * φ t 1)) ?_ ?_
      · intro t _
        have := (((a' 0 t).star.mul (b' 0 t)).const_mul Complex.I).sub
          (((a' 1 t).star.mul (b' 1 t)).const_mul Complex.I)
        refine this.congr_deriv ?_
        ring
      · apply Continuous.intervalIntegrable
        have := a0 0; have := a0 1; have := b0 0; have := b0 1
        have := ca 0; have := ca 1; have := cb 0; have := cb 1
        fun_prop
    · intro ψ hψ hd h1 h2 t ht
      have a : ∀ i, ContDiff ℝ 1 (fun t => ψ t i) := fun i => cd_of (hψ i)
      have hc : ∀ i, ∀ t ∈ Set.Icc 0 L, ψ t i = ψ 0 i := by
        intro i
        refine constant_of_has_deriv_right_zero (f := fun t => ψ t i) (a i).continuous.continuousOn ?_
        intro x hx
        have h := ((a i).differentiable (by norm_num) x).hasDerivAt
        have hz : deriv (fun t => ψ t i) x = 0 := by
          have := hd x ⟨hx.1, hx.2.le⟩
          fin_cases i
          · exact this.1
          · exact this.2
        rw [hz] at h
        exact h.hasDerivWithinAt
      have hL0 : ψ L = ψ 0 := funext fun i => hc i L ⟨hL.le, le_rfl⟩
      rw [hL0] at h1
      have h3 : ψ 0 = 0 := by
        have hneg : γ (-e3) = -γ e3 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [γ, e3]
        have k1 := hker 1 e3 _ (Or.inl rfl) h1
        have k2 := hker 1 (-e3) _ (Or.inl rfl) h2
        rw [hneg, Matrix.neg_mulVec, k1] at k2
        ext i
        have hi := congrFun k2 i
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one] at hi
        simp only [Pi.zero_apply]
        linear_combination (Complex.I / 2) * hi + ψ 0 i * hI
      funext i
      rw [hc i t ht, h3]
