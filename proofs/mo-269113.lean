import OMAStatements.S_mo_269113
import Mathlib

private lemma contDiff_upd {d : ℕ} (y : Fin d → ℝ) (i : Fin d) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t : ℝ => Function.update y i t) := by
  refine contDiff_pi.mpr fun j => ?_
  by_cases hji : j = i
  · subst hji
    have : (fun t : ℝ => Function.update y j t j) = id := funext fun t => Function.update_self j t y
    rw [this]; exact contDiff_id
  · have : (fun t : ℝ => Function.update y i t j) = fun _ => y j :=
      funext fun t => Function.update_of_ne hji t y
    rw [this]; exact contDiff_const

private lemma hasFDerivAt_upd {d : ℕ} (y : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasFDerivAt (fun s : ℝ => Function.update y i s)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i 1)) t := by
  have h1 : HasFDerivAt (fun s : ℝ => Function.update y i s)
      (ContinuousLinearMap.pi fun j => if j = i then (1 : ℝ →L[ℝ] ℝ) else 0) t := by
    rw [hasFDerivAt_pi]; intro j
    by_cases hji : j = i
    · subst hji
      have heq : (fun s : ℝ => Function.update y j s j) = id := funext fun s => Function.update_self j s y
      rw [heq, if_pos rfl]
      exact hasFDerivAt_id (𝕜 := ℝ) t
    · have heq : (fun s : ℝ => Function.update y i s j) = fun _ => y j :=
        funext fun s => Function.update_of_ne hji s y
      rw [heq, if_neg hji]
      exact hasFDerivAt_const (𝕜 := ℝ) (y j) t
  refine h1.congr_fderiv ?_
  ext j
  by_cases hji : j = i <;> simp [hji, Pi.single_apply]

private lemma hasDerivAt_comp_upd {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin d → ℝ) → E} {g' : (Fin d → ℝ) →L[ℝ] E}
    (y : Fin d → ℝ) (i : Fin d) (hg : HasFDerivAt g g' y) :
    HasDerivAt (fun t : ℝ => g (Function.update y i t)) (g' (Pi.single i 1)) (y i) := by
  have hg' : HasFDerivAt g g' (Function.update y i (y i)) := by rwa [Function.update_eq_self]
  have hc := hg'.comp (y i) (hasFDerivAt_upd y i (y i))
  simpa [Function.comp_def] using hc.hasDerivAt

private lemma pd_eq_fderiv {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (i : Fin d) (y : Fin d → ℝ) :
    deriv (fun t : ℝ => g (Function.update y i t)) (y i) = fderiv ℝ g y (Pi.single i 1) := by
  have hupd := hasFDerivAt_upd y i (y i)
  have hc := (hg _).hasFDerivAt.comp (y i) hupd
  rw [Function.update_eq_self] at hc
  simpa [Function.comp_def] using hc.hasDerivAt.deriv

private lemma pd2_eq_sndFDeriv {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (i j : Fin d) (y : Fin d → ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => g (Function.update (Function.update y i t) j s))
      (Function.update y i t j)) (y i) =
    fderiv ℝ (fderiv ℝ g) y (Pi.single i 1) (Pi.single j 1) := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfun : (fun t : ℝ => deriv (fun s : ℝ => g (Function.update (Function.update y i t) j s))
      (Function.update y i t j)) =
      fun t : ℝ => fderiv ℝ g (Function.update y i t) (Pi.single j 1) :=
    funext fun t => pd_eq_fderiv hg1 j (Function.update y i t)
  rw [hfun]
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero y
  have houter := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp y hdf.hasFDerivAt
  simpa [Function.comp_def] using (hasDerivAt_comp_upd y i houter).deriv

private lemma contDiff_comp_pi {n m : ℕ} {φ : (Fin n → ℝ) → Fin m → ℝ}
    (hφ : ∀ k : Fin m, ContDiff ℝ 2 (fun y => φ y k)) : ContDiff ℝ 2 φ :=
  contDiff_pi.mpr hφ

private lemma chain_pd1 {n m : ℕ} {f : (Fin m → ℝ) → ℝ} {φ : (Fin n → ℝ) → Fin m → ℝ}
    (hf : Differentiable ℝ f) (hφ : Differentiable ℝ φ) (i : Fin n) (y : Fin n → ℝ) :
    deriv (fun t : ℝ => f (φ (Function.update y i t))) (y i) =
      ∑ k : Fin m, deriv (fun t : ℝ => φ (Function.update y i t) k) (y i) *
        fderiv ℝ f (φ y) (Pi.single k 1) := by
  have houter := (hf (φ y)).hasFDerivAt.comp y (hφ y).hasFDerivAt
  have hval : deriv (fun t : ℝ => f (φ (Function.update y i t))) (y i) =
      fderiv ℝ f (φ y) (fderiv ℝ φ y (Pi.single i 1)) := by
    simpa [Function.comp_def] using (hasDerivAt_comp_upd y i houter).deriv
  rw [hval]
  have hbasis : fderiv ℝ φ y (Pi.single i 1) =
      ∑ k : Fin m, (fderiv ℝ φ y (Pi.single i 1) k) • Pi.single k (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [hbasis, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  have hφk : Differentiable ℝ (fun z => φ z k) := (differentiable_pi.mp hφ) k
  rw [pd_eq_fderiv hφk i y]
  have hproj := ((ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp y (hφ y).hasFDerivAt).fderiv
  have := congrArg (fun L => L (Pi.single i 1)) hproj
  simpa [Function.comp_def] using this.symm

private lemma chain_pd2 {n m : ℕ} {f : (Fin m → ℝ) → ℝ} {φ : (Fin n → ℝ) → Fin m → ℝ}
    (hf : ContDiff ℝ 2 f) (hφ : ∀ k : Fin m, ContDiff ℝ 2 (fun y => φ y k))
    (i j : Fin n) (x : Fin n → ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => f (φ (Function.update (Function.update x i t) j s)))
      (Function.update x i t j)) (x i) =
    (∑ k : Fin m, deriv (fun t : ℝ => deriv (fun s : ℝ => φ (Function.update (Function.update x i t) j s) k)
      (Function.update x i t j)) (x i) * fderiv ℝ f (φ x) (Pi.single k 1)) +
    ∑ k : Fin m, ∑ l : Fin m,
      deriv (fun t : ℝ => φ (Function.update x i t) k) (x i) *
      deriv (fun s : ℝ => φ (Function.update x j s) l) (x j) *
      fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single k 1) (Pi.single l 1) := by
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_comp_pi hφ
  have hφ_diff : Differentiable ℝ φ := hφ_cd.differentiable (by norm_num)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfun : (fun t : ℝ => deriv (fun s : ℝ => f (φ (Function.update (Function.update x i t) j s)))
      (Function.update x i t j)) =
      fun t : ℝ => ∑ k : Fin m,
        fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1) *
        fderiv ℝ f (φ (Function.update x i t)) (Pi.single k 1) := by
    ext t
    rw [chain_pd1 hf_diff hφ_diff j (Function.update x i t)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_eq_fderiv ((hφ k).differentiable (by norm_num)) j (Function.update x i t)]
  rw [hfun]
  have hterm_d : ∀ k : Fin m, HasDerivAt
      (fun t : ℝ => fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1) *
        fderiv ℝ f (φ (Function.update x i t)) (Pi.single k 1))
      (fderiv ℝ (fderiv ℝ (fun z => φ z k)) x (Pi.single i 1) (Pi.single j 1) *
          fderiv ℝ f (φ x) (Pi.single k 1) +
        fderiv ℝ (fun z => φ z k) x (Pi.single j 1) *
          ∑ l : Fin m, fderiv ℝ (fun z => φ z l) x (Pi.single i 1) *
            fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single l 1) (Pi.single k 1)) (x i) := by
    intro k
    have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1))
        (fderiv ℝ (fderiv ℝ (fun z => φ z k)) x (Pi.single i 1) (Pi.single j 1)) (x i) := by
      have hdf := ((hφ k).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero x
      have houter := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hdf.hasFDerivAt
      simpa [Function.comp_def] using hasDerivAt_comp_upd x i houter
    have hd2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (φ (Function.update x i t)) (Pi.single k 1))
        (∑ l : Fin m, fderiv ℝ (fun z => φ z l) x (Pi.single i 1) *
          fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single l 1) (Pi.single k 1)) (x i) := by
      have hdf : DifferentiableAt ℝ (fderiv ℝ f) (φ x) :=
        (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero (φ x)
      have houter := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).hasFDerivAt.comp (φ x) hdf.hasFDerivAt).comp
        x (hφ_diff x).hasFDerivAt
      have hcd : HasDerivAt (fun t : ℝ => fderiv ℝ f (φ (Function.update x i t)) (Pi.single k 1))
          ((((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ f) (φ x))).comp (fderiv ℝ φ x)) (Pi.single i 1)) (x i) :=
        hasDerivAt_comp_upd x i houter
      refine hcd.congr_deriv ?_
      have hbasis : fderiv ℝ φ x (Pi.single i 1) =
          ∑ l : Fin m, (fderiv ℝ φ x (Pi.single i 1) l) • Pi.single l (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      rw [hbasis, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
      congr 1
      have hproj := ((ContinuousLinearMap.proj (R := ℝ) l).hasFDerivAt.comp x (hφ_diff x).hasFDerivAt).fderiv
      have hpt := congrArg (fun L => L (Pi.single i 1)) hproj
      simpa [Function.comp_def] using hpt.symm
    have hp := hd1.fun_mul hd2
    simpa [Function.update_eq_self] using hp
  rw [(HasDerivAt.fun_sum fun k _ => hterm_d k).deriv, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd2_eq_sndFDeriv (hφ k) i j x]
  · simp_rw [Finset.mul_sum, pd_eq_fderiv ((hφ _).differentiable (by norm_num))]
    have hsym := (hf.contDiffAt (x := φ x)).isSymmSndFDerivAt (by simp)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    have : fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single l 1) (Pi.single k 1) =
        fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single k 1) (Pi.single l 1) :=
      hsym (Pi.single l 1) (Pi.single k 1)
    rw [this]; ring

theorem OMA.solution : type_of% @OMA.S_mo_269113.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Intrinsic 2-jet chain rule / Ito generator pushforward.
    intro n m f φ b a x hf hφ
    dsimp only
    have hf1 := hf.differentiable (by norm_num)
    have hφ1 := (contDiff_comp_pi hφ).differentiable (by norm_num)
    have hp1 : ∀ i : Fin n,
        deriv (fun t : ℝ => f (φ (Function.update x i t))) (x i) =
        ∑ k : Fin m, deriv (fun t : ℝ => φ (Function.update x i t) k) (x i) *
          deriv (fun t : ℝ => f (Function.update (φ x) k t)) (φ x k) := by
      intro i
      rw [chain_pd1 hf1 hφ1 i x]
      refine Finset.sum_congr rfl fun k _ => by rw [pd_eq_fderiv hf1 k (φ x)]
    have hp2 : ∀ i j : Fin n,
        deriv (fun t : ℝ => deriv (fun s : ℝ => f (φ (Function.update (Function.update x i t) j s)))
          (Function.update x i t j)) (x i) =
        (∑ k : Fin m, deriv (fun t : ℝ => deriv (fun s : ℝ => φ (Function.update (Function.update x i t) j s) k)
          (Function.update x i t j)) (x i) * deriv (fun t : ℝ => f (Function.update (φ x) k t)) (φ x k)) +
        ∑ k : Fin m, ∑ l : Fin m,
          deriv (fun t : ℝ => φ (Function.update x i t) k) (x i) *
          deriv (fun s : ℝ => φ (Function.update x j s) l) (x j) *
          deriv (fun t : ℝ => deriv (fun s : ℝ => f (Function.update (Function.update (φ x) k t) l s))
            (Function.update (φ x) k t l)) (φ x k) := by
      intro i j
      rw [chain_pd2 hf hφ i j x]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by rw [pd_eq_fderiv hf1 k (φ x)]
      · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [pd2_eq_sndFDeriv hf k l (φ x)]
    simp_rw [hp1, hp2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hdrift1 : (∑ i : Fin n, ∑ k : Fin m, b i * (deriv (fun t => φ (Function.update x i t) k) (x i) *
          deriv (fun t => f (Function.update (φ x) k t)) (φ x k))) =
        ∑ k : Fin m, ∑ i : Fin n, b i * deriv (fun t => φ (Function.update x i t) k) (x i) *
          deriv (fun t => f (Function.update (φ x) k t)) (φ x k) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have hdrift2 : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m,
          a i j * (deriv (fun t => deriv (fun s => φ (Function.update (Function.update x i t) j s) k)
            (Function.update x i t j)) (x i) * deriv (fun t => f (Function.update (φ x) k t)) (φ x k)) =
        ∑ k : Fin m, (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          a i j * deriv (fun t => deriv (fun s => φ (Function.update (Function.update x i t) j s) k)
            (Function.update x i t j)) (x i) * deriv (fun t => f (Function.update (φ x) k t)) (φ x k) := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin m, _
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, (1 / 2 : ℝ) * (a i j *
              (deriv (fun t => deriv (fun s => φ (Function.update (Function.update x i t) j s) k)
                (Function.update x i t j)) (x i) * deriv (fun t => f (Function.update (φ x) k t)) (φ x k))) := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum ..
        _ = ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (a i j *
              (deriv (fun t => deriv (fun s => φ (Function.update (Function.update x i t) j s) k)
                (Function.update x i t j)) (x i) * deriv (fun t => f (Function.update (φ x) k t)) (φ x k))) := by
              calc _ = ∑ i, ∑ k, ∑ j, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ k, ∑ i, ∑ j, _ := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hdiff : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin m,
          a i j * (deriv (fun t => φ (Function.update x i t) k) (x i) *
            deriv (fun s => φ (Function.update x j s) l) (x j) *
            deriv (fun t => deriv (fun s => f (Function.update (Function.update (φ x) k t) l s))
              (Function.update (φ x) k t l)) (φ x k)) =
        (1 / 2 : ℝ) * ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin n, ∑ j : Fin n,
          deriv (fun t => φ (Function.update x i t) k) (x i) * a i j *
          deriv (fun s => φ (Function.update x j s) l) (x j) *
          deriv (fun t => deriv (fun s => f (Function.update (Function.update (φ x) k t) l s))
            (Function.update (φ x) k t l)) (φ x k) := by
      congr 1
      calc ∑ i, ∑ j, ∑ k, ∑ l, _
          = ∑ i, ∑ k, ∑ j, ∑ l, _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, ∑ l, _ := Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ l, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i, ∑ j, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hdrift1' : (∑ i : Fin n, ∑ k : Fin m, b i * (deriv (fun t => φ (Function.update x i t) k) (x i) *
          deriv (fun t => f (Function.update (φ x) k t)) (φ x k))) =
        ∑ k : Fin m, ∑ i : Fin n, b i * deriv (fun t => φ (Function.update x i t) k) (x i) *
          deriv (fun t => f (Function.update (φ x) k t)) (φ x k) := hdrift1
    rw [hdrift1', mul_add, hdrift2, hdiff]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hcombine : ∀ (A B : ℝ), A + (1 / 2 : ℝ) * B = A + (1 / 2 : ℝ) * B := fun _ _ => rfl
    ring_nf
  · -- 2. Stratonovich first-order covariance and V(V f).
    intro n m f φ v x hf hφ hv
    dsimp only
    have hf1 := hf.differentiable (by norm_num)
    have hφ1 := (contDiff_comp_pi hφ).differentiable (by norm_num)
    have hV1 : ∀ y : Fin n → ℝ,
        ∑ i : Fin n, v y i * deriv (fun t => f (φ (Function.update y i t))) (y i) =
        ∑ k : Fin m, (∑ i : Fin n, v y i * deriv (fun t => φ (Function.update y i t) k) (y i)) *
          deriv (fun t => f (Function.update (φ y) k t)) (φ y k) := by
      intro y
      simp_rw [chain_pd1 hf1 hφ1 _ y, Finset.mul_sum, ← pd_eq_fderiv hf1 _ (φ y)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨hV1 x, ?_⟩
    have hVfun : (fun y => ∑ i : Fin n, v y i * deriv (fun t => f (φ (Function.update y i t))) (y i)) =
        fun y => ∑ k : Fin m, (∑ i : Fin n, v y i * fderiv ℝ (fun z => φ z k) y (Pi.single i 1)) *
          fderiv ℝ f (φ y) (Pi.single k 1) := by
      ext y; rw [hV1 y]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pd_eq_fderiv hf1 k (φ y)]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_eq_fderiv ((hφ k).differentiable (by norm_num)) i y]
    have hVfun_eq : ∀ y, (∑ i : Fin n, v y i * deriv (fun t => f (φ (Function.update y i t))) (y i)) =
        ∑ k : Fin m, (∑ i : Fin n, v y i * fderiv ℝ (fun z => φ z k) y (Pi.single i 1)) *
          fderiv ℝ f (φ y) (Pi.single k 1) := fun y => congrFun hVfun y
    simp_rw [hVfun_eq]
    have hterm_i : ∀ i : Fin n,
        deriv (fun t => ∑ k : Fin m, (∑ j : Fin n, v (Function.update x i t) j *
            fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1)) *
          fderiv ℝ f (φ (Function.update x i t)) (Pi.single k 1)) (x i) =
        ∑ k : Fin m,
          deriv (fun t => ∑ j : Fin n, v (Function.update x i t) j *
              fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1)) (x i) *
            deriv (fun t => f (Function.update (φ x) k t)) (φ x k) +
        ∑ k : Fin m, ∑ l : Fin m,
          (∑ j : Fin n, v x j * fderiv ℝ (fun z => φ z k) x (Pi.single j 1)) *
            fderiv ℝ (fun z => φ z l) x (Pi.single i 1) *
            fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single l 1) (Pi.single k 1) := by
      intro i
      have hA_diff : ∀ k : Fin m, DifferentiableAt ℝ
          (fun t => ∑ j : Fin n, v (Function.update x i t) j *
            fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1)) (x i) := by
        intro k
        have hsum_d : DifferentiableAt ℝ (fun t => ∑ j : Fin n, v (Function.update x i t) j *
            fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1)) (x i) := by
          exact (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
            (((hv j).comp (contDiff_upd x i)).differentiable one_ne_zero (x i)).hasDerivAt.fun_mul
            (((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).contDiff.comp
              (((hφ k).fderiv_right (m := (1 : ℕ)) (by norm_num)).comp (contDiff_upd x i))).differentiable one_ne_zero (x i)).hasDerivAt).differentiableAt
        exact hsum_d
      have hB_d : ∀ k : Fin m, HasDerivAt
          (fun t => fderiv ℝ f (φ (Function.update x i t)) (Pi.single k 1))
          (∑ l : Fin m, fderiv ℝ (fun z => φ z l) x (Pi.single i 1) *
            fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single l 1) (Pi.single k 1)) (x i) := by
        intro k
        have hdf := (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero (φ x)
        have houter := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).hasFDerivAt.comp (φ x) hdf.hasFDerivAt).comp
          x (hφ1 x).hasFDerivAt
        have hcd : HasDerivAt (fun t : ℝ => fderiv ℝ f (φ (Function.update x i t)) (Pi.single k 1))
            ((((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).comp (fderiv ℝ (fderiv ℝ f) (φ x))).comp (fderiv ℝ φ x)) (Pi.single i 1)) (x i) :=
          hasDerivAt_comp_upd x i houter
        refine hcd.congr_deriv ?_
        have hbasis : fderiv ℝ φ x (Pi.single i 1) =
            ∑ l : Fin m, (fderiv ℝ φ x (Pi.single i 1) l) • Pi.single l (1 : ℝ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        rw [hbasis, map_sum, sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
        congr 1
        have hproj := ((ContinuousLinearMap.proj (R := ℝ) l).hasFDerivAt.comp x (hφ1 x).hasFDerivAt).fderiv
        have hpt := congrArg (fun L => L (Pi.single i 1)) hproj
        simpa [Function.comp_def] using hpt.symm
      rw [(HasDerivAt.fun_sum fun k _ => (hA_diff k).hasDerivAt.fun_mul (hB_d k)).deriv,
        Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => by rw [Function.update_eq_self, pd_eq_fderiv hf1 k (φ x)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Function.update_eq_self, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hterm_i, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq_in : ∀ t, (∑ j : Fin n, v (Function.update x i t) j *
          deriv (fun s => φ (Function.update (Function.update x i t) j s) k) (Function.update x i t j)) =
        ∑ j : Fin n, v (Function.update x i t) j *
          fderiv ℝ (fun z => φ z k) (Function.update x i t) (Pi.single j 1) :=
        fun t => Finset.sum_congr rfl fun j _ => by
          rw [pd_eq_fderiv ((hφ k).differentiable (by norm_num)) j]
      simp_rw [heq_in]; ring
    · have hsym := (hf.contDiffAt (x := φ x)).isSymmSndFDerivAt (by simp)
      calc ∑ i : Fin n, v x i * ∑ k : Fin m, ∑ l : Fin m, _
          = ∑ i : Fin n, ∑ k : Fin m, ∑ l : Fin m, v x i * _ :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum ..
        _ = ∑ k : Fin m, ∑ l : Fin m, ∑ i : Fin n, _ := by
              calc _ = ∑ k, ∑ i, ∑ l, _ := Finset.sum_comm
                _ = ∑ k, ∑ l, ∑ i, _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [pd2_eq_sndFDeriv hf k l (φ x),
                show fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single l 1) (Pi.single k 1) =
                  fderiv ℝ (fderiv ℝ f) (φ x) (Pi.single k 1) (Pi.single l 1) from hsym _ _]
              simp_rw [pd_eq_fderiv ((hφ _).differentiable (by norm_num))]
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
  · -- 3. 1D Riemannian covariant Ito-Emery drift transformation rule.
    intro φ g_tilde b a x hφ hgt hφ' hgt0
    dsimp only
    have hdφ : HasDerivAt φ (deriv φ x) x := (hφ.differentiable (by norm_num) x).hasDerivAt
    have hd2φ : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
      ((hφ.deriv' : ContDiff ℝ 1 (deriv φ)).differentiable one_ne_zero x).hasDerivAt
    have hdgt : HasDerivAt (fun t => g_tilde (φ t)) (deriv g_tilde (φ x) * deriv φ x) x :=
      (hgt.differentiable one_ne_zero (φ x)).hasDerivAt.comp x hdφ
    have hdg : deriv (fun t => g_tilde (φ t) * (deriv φ t) ^ 2) x =
        deriv g_tilde (φ x) * (deriv φ x) ^ 3 +
          2 * g_tilde (φ x) * deriv φ x * deriv (deriv φ) x := by
      have hsq : HasDerivAt (fun t => (deriv φ t) ^ 2) (2 * deriv φ x * deriv (deriv φ) x) x :=
        (hd2φ.pow 2).congr_deriv (by simp [pow_one])
      exact ((hdgt.fun_mul hsq).congr_deriv (by ring)).deriv
    rw [hdg]
    field_simp [hφ', hgt0]; ring
  · -- 4. Intrinsic vs ambient Ito formula on S^1.
    intro f θ hf
    dsimp only
    have hf1 := hf.differentiable (by norm_num)
    let φ : ℝ → Fin 2 → ℝ := fun t => ![Real.cos t, Real.sin t]
    have hφ_d : ∀ t : ℝ, HasFDerivAt φ
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ![-Real.sin t, Real.cos t]) t := by
      intro t
      have h1 : HasFDerivAt φ
          (ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (![-Real.sin t, Real.cos t] i)) t := by
        rw [hasFDerivAt_pi]; intro i
        fin_cases i
        · refine (Real.hasDerivAt_cos t).hasFDerivAt.congr_fderiv ?_; ext; simp
        · refine (Real.hasDerivAt_sin t).hasFDerivAt.congr_fderiv ?_; ext; simp
      refine h1.congr_fderiv ?_
      ext i; fin_cases i <;> simp
    have hd1 : ∀ t : ℝ, deriv (fun s => f (φ s)) t =
        -Real.sin t * fderiv ℝ f (φ t) (Pi.single 0 1) +
        Real.cos t * fderiv ℝ f (φ t) (Pi.single 1 1) := by
      intro t
      have hc := (hf1 (φ t)).hasFDerivAt.comp t (hφ_d t)
      have hval : deriv (fun s => f (φ s)) t = fderiv ℝ f (φ t) ![-Real.sin t, Real.cos t] := by
        simpa [Function.comp_def] using hc.hasDerivAt.deriv
      rw [hval]
      have hdecomp : (![-Real.sin t, Real.cos t] : Fin 2 → ℝ) =
          (-Real.sin t) • Pi.single 0 1 + (Real.cos t) • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [funext hd1]
    have hdf := (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable one_ne_zero (φ θ)
    have hF_d : ∀ k : Fin 2, HasDerivAt (fun t => fderiv ℝ f (φ t) (Pi.single k 1))
        (-Real.sin θ * fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 0 1) (Pi.single k 1) +
          Real.cos θ * fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 1 1) (Pi.single k 1)) θ := by
      intro k
      have hc := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).hasFDerivAt.comp (φ θ) hdf.hasFDerivAt).comp
        θ (hφ_d θ)
      have hcd : HasDerivAt (fun t => fderiv ℝ f (φ t) (Pi.single k 1))
          (((fderiv ℝ (fderiv ℝ f) (φ θ)) ![-Real.sin θ, Real.cos θ]) (Pi.single k 1)) θ :=
        by simpa [Function.comp_def] using hc.hasDerivAt
      refine hcd.congr_deriv ?_
      have hdecomp : (![-Real.sin θ, Real.cos θ] : Fin 2 → ℝ) =
          (-Real.sin θ) • Pi.single 0 1 + (Real.cos θ) • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hdecomp, map_add, map_smul, map_smul]
      simp [smul_eq_mul]
    have htot : HasDerivAt (fun t => -Real.sin t * fderiv ℝ f (φ t) (Pi.single 0 1) +
          Real.cos t * fderiv ℝ f (φ t) (Pi.single 1 1))
        ((-Real.cos θ) * fderiv ℝ f (φ θ) (Pi.single 0 1) +
          (-Real.sin θ) * (-Real.sin θ * fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 0 1) (Pi.single 0 1) +
            Real.cos θ * fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 1 1) (Pi.single 0 1)) +
          ((-Real.sin θ) * fderiv ℝ f (φ θ) (Pi.single 1 1) +
            Real.cos θ * (-Real.sin θ * fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 0 1) (Pi.single 1 1) +
              Real.cos θ * fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 1 1) (Pi.single 1 1)))) θ :=
      (((Real.hasDerivAt_sin θ).neg).fun_mul (hF_d 0)).fun_add ((Real.hasDerivAt_cos θ).fun_mul (hF_d 1))
    rw [htot.deriv]
    have hpd_s : ∀ k : Fin 2,
        deriv (fun s : ℝ => f (Function.update ![Real.cos θ, Real.sin θ] k s)) (![Real.cos θ, Real.sin θ] k) =
        fderiv ℝ f (φ θ) (Pi.single k 1) := fun k => pd_eq_fderiv hf1 k (φ θ)
    have hpd2_s : ∀ k l : Fin 2,
        deriv (fun s : ℝ => deriv (fun t : ℝ => f (Function.update (Function.update ![Real.cos θ, Real.sin θ] k s) l t))
          (Function.update ![Real.cos θ, Real.sin θ] k s l)) (![Real.cos θ, Real.sin θ] k) =
        fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single k 1) (Pi.single l 1) := fun k l => pd2_eq_sndFDeriv hf k l (φ θ)
    simp_rw [hpd_s, hpd2_s]
    have hsym : fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 1 1) (Pi.single 0 1) =
        fderiv ℝ (fderiv ℝ f) (φ θ) (Pi.single 0 1) (Pi.single 1 1) :=
      (hf.contDiffAt (x := φ θ)).isSymmSndFDerivAt (by norm_num) _ _
    rw [hsym]; ring
