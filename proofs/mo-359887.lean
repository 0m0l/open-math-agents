import OMAStatements.S_mo_359887

open OMA.S_mo_359887

namespace M359887

private lemma zne (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := fun h => by
  have := congrArg Fin.val h; norm_num at this

private lemma sb {n : ℕ} (i j : Fin (n + 2)) :
    (∑ k : Fin (n + 2), basisVec i k * basisVec j k) = if i = j then 1 else 0 := by
  have h : ∀ k, basisVec i k * basisVec j k = if k = i then basisVec j i else 0 := fun k => by
    simp only [basisVec, Pi.single_apply]
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  simp only [basisVec, Pi.single_apply]

private abbrev p0 (n : ℕ) : (Fin (n + 2) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) 0

private lemma fd_u {n : ℕ} (c A t : ℝ) {p : Fin (n + 2) → ℝ} (hp : p 0 ≠ 0) :
    fderiv ℝ (fun q : Fin (n + 2) → ℝ => c * Real.log (q 0) - A * t) p =
      (c * (p 0)⁻¹) • p0 n :=
  (HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => c * Real.log x - A * t) p
    (by simpa [mul_comm] using ((Real.hasDerivAt_log hp).const_mul c).sub_const (A * t))
    (p0 n).hasFDerivAt).fderiv

private lemma gns {n : ℕ} (κ c t : ℝ) {p : Fin (n + 2) → ℝ} (hp : p 0 ≠ 0) :
    gradNormSq κ (fun q => c * Real.log (q 0) - (-κ) * c ^ 2 * t) p = (-κ) * c ^ 2 := by
  unfold gradNormSq
  have ht : ∀ i : Fin (n + 2),
      (fderiv ℝ (fun q => c * Real.log (q 0) - (-κ) * c ^ 2 * t) p (basisVec i)) ^ 2 =
        if i = 0 then (c * (p 0)⁻¹) ^ 2 else 0 := fun i => by
    rw [fd_u c _ t hp]; simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      basisVec, Pi.single_apply]
    by_cases h : i = 0
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl fun i _ => ht i, Finset.sum_ite_eq', if_pos (Finset.mem_univ 0)]
  field_simp [hp]

end M359887

theorem OMA.solution : type_of% @OMA.S_mo_359887.main := by
  intro n κ hκ ⟨lam, hlam⟩
  set c := (lam 1 + 1) / κ
  let u : ℝ → (Fin (n + 2) → ℝ) → ℝ := fun t q => c * Real.log (q 0) - (-κ) * c ^ 2 * t
  have hcont : ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin (n + 2) → ℝ) => u q.1 q.2)
      (Set.univ ×ˢ upperHalfSpace n) :=
    (contDiffOn_const.mul (((contDiff_apply ℝ ℝ (0 : Fin (n + 2))).comp
      contDiff_snd).contDiffOn.log fun _ h => ne_of_gt h.2)).sub
      (contDiffOn_const.mul contDiff_fst.contDiffOn)
  have hpde : ∀ t, ∀ p ∈ upperHalfSpace n, deriv (fun s => u s p) t + gradNormSq κ (u t) p = 0 := by
    intro t p hp
    have hd : HasDerivAt (fun s => u s p) (-((-κ) * c ^ 2)) t := by
      have h1 := (hasDerivAt_const t (c * Real.log (p 0))).sub
        ((hasDerivAt_id t).const_mul ((-κ) * c ^ 2))
      rwa [show 0 - (-κ) * c ^ 2 * 1 = -((-κ) * c ^ 2) by ring] at h1
    rw [hd.deriv, M359887.gns κ c t (ne_of_gt hp)]; ring
  have hlip : ∃ L, ∀ t, ∀ p ∈ upperHalfSpace n, gradNormSq κ (u t) p ≤ L ^ 2 :=
    ⟨Real.sqrt ((-κ) * c ^ 2), fun t p hp => by
      rw [M359887.gns κ c t (ne_of_gt hp), Real.sq_sqrt (mul_nonneg (by linarith) (sq_nonneg c))]⟩
  set p : Fin (n + 2) → ℝ := basisVec 0
  set v : Fin (n + 2) → ℝ := basisVec 1
  have hp0 : p 0 = 1 := by simp only [p, basisVec, Pi.single_apply, ↓reduceIte]
  have hbd := hlam u hcont hpde hlip 1 zero_lt_one p (by change 0 < p 0; linarith) v
  have hd2 : fderiv ℝ (fderiv ℝ (u 1)) p v v = 0 := by
    have heq : fderiv ℝ (u 1) =ᶠ[nhds p] fun q => (c * (q 0)⁻¹) • M359887.p0 n := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds
        (by change 0 < p 0; linarith)] with q hq
      exact M359887.fd_u c _ 1 (ne_of_gt hq)
    have hs : HasDerivAt (fun x : ℝ => c * x⁻¹) (c * (-(1 ^ 2)⁻¹)) (p 0) := by
      rw [hp0]; exact (hasDerivAt_inv one_ne_zero).const_mul c
    have hclm : HasFDerivAt (fun q : Fin (n + 2) → ℝ => (c * (q 0)⁻¹) • M359887.p0 n)
        (((c * (-(1 ^ 2)⁻¹)) • M359887.p0 n).smulRight (M359887.p0 n)) p :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => c * x⁻¹) p hs
        (M359887.p0 n).hasFDerivAt).smul_const (M359887.p0 n)
    rw [heq.fderiv_eq, hclm.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, v, basisVec, Pi.single_apply, if_neg (M359887.zne n), mul_zero, zero_smul,
      zero_apply]
  have hch : christoffel κ p 0 1 1 = 1 := by
    unfold christoffel
    have h10 : (fun q => metric κ q v p) = fun _ => (0 : ℝ) := funext fun q => by
      unfold metric; rw [M359887.sb, if_neg (M359887.zne n).symm, zero_div]
    have h11 : (fun q => metric κ q v v) = fun q => (-κ)⁻¹ * ((q 0) ^ 2)⁻¹ := funext fun q => by
      unfold metric; rw [M359887.sb, if_pos rfl]; ring
    rw [h10, h11, fderiv_const_apply, zero_apply]
    have hd : HasDerivAt (fun x : ℝ => (-κ)⁻¹ * (x ^ 2)⁻¹) ((-κ)⁻¹ * (-2)) (p 0) := by
      rw [hp0]
      have hm : HasDerivAt (fun x : ℝ => (-κ)⁻¹ * (x ^ 2)⁻¹)
          ((-κ)⁻¹ * (-(2 * (1 : ℝ) ^ (2 - 1)) / ((1 : ℝ) ^ 2) ^ 2)) 1 :=
        ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num)).const_mul (-κ)⁻¹
      rwa [show (-κ)⁻¹ * (-(2 * (1 : ℝ) ^ (2 - 1)) / ((1 : ℝ) ^ 2) ^ 2) = (-κ)⁻¹ * (-2) by norm_num] at hm
    have hfd : fderiv ℝ (fun q : Fin (n + 2) → ℝ => (-κ)⁻¹ * ((q 0) ^ 2)⁻¹) p =
        ((-κ)⁻¹ * (-2)) • M359887.p0 n :=
      (HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => (-κ)⁻¹ * (x ^ 2)⁻¹) p hd
        (M359887.p0 n).hasFDerivAt).fderiv
    rw [hfd]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hp0, basisVec, Pi.single_apply, ↓reduceIte]
    have hne : κ ≠ 0 := ne_of_lt hκ
    field_simp [hne]; ring
  have hhs : riemHessian κ (u 1) p v = -c := by
    unfold riemHessian; rw [hd2]
    have hs : ∀ k, (∑ i, ∑ j, christoffel κ p k i j * v i * v j) * fderiv ℝ (u 1) p (basisVec k) =
        if k = 0 then christoffel κ p 0 1 1 * c else 0 := fun k => by
      have hi : (∑ i, ∑ j, christoffel κ p k i j * v i * v j) = christoffel κ p k 1 1 := by
        have h1 : ∀ i, (∑ j, christoffel κ p k i j * v i * v j) = christoffel κ p k i 1 * v i := fun i => by
          have h2 : ∀ j, christoffel κ p k i j * v i * v j = if j = 1 then christoffel κ p k i 1 * v i else 0 := fun j => by
            by_cases h : j = 1
            · subst h; simp [v, basisVec]
            · simp [v, basisVec, h]
          rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_ite_eq', if_pos (Finset.mem_univ 1)]
        rw [Finset.sum_congr rfl fun i _ => h1 i]
        have h3 : ∀ i, christoffel κ p k i 1 * v i = if i = 1 then christoffel κ p k 1 1 else 0 := fun i => by
          by_cases h : i = 1
          · subst h; simp [v, basisVec]
          · simp [v, basisVec, h]
        rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_ite_eq', if_pos (Finset.mem_univ 1)]
      rw [hi, M359887.fd_u c _ 1 (by linarith)]
      simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, basisVec, Pi.single_apply, hp0, inv_one, mul_one]
      by_cases h : k = 0
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl fun k _ => hs k, Finset.sum_ite_eq', if_pos (Finset.mem_univ 0), hch]; ring
  have hmet : metric κ p v v = (-κ)⁻¹ := by
    unfold metric; rw [M359887.sb, if_pos rfl, hp0]; ring
  rw [hhs, hmet] at hbd
  have hmul := mul_le_mul_of_nonneg_right hbd (show (0 : ℝ) ≤ -κ by linarith)
  have hne : κ ≠ 0 := ne_of_lt hκ
  have h1 : (-c) * (-κ) = lam 1 + 1 := by simp only [c]; field_simp [hne]
  have h2 : lam 1 * (-κ)⁻¹ * (-κ) = lam 1 := by field_simp [show -κ ≠ 0 by linarith]
  linarith
