import OMAStatements.S_mo_288391

open OMA.S_mo_288391

lemma OMA.ray_normal {I : Set ℝ} {s : ℝ} {T N : ℝ → Plane} {t' n' : Plane}
    (hs : s ∈ I) (hu : UniqueDiffWithinAt ℝ I s)
    (hT : HasDerivWithinAt T t' I s) (hN : HasDerivWithinAt N n' I s)
    (ht : ‖T s‖ = 1) (hn : ∀ u ∈ I, ‖N u‖ = 1)
    (ho : ∀ u ∈ I, inner ℝ (T u) (N u) = 0) :
    n' = (- inner ℝ t' (N s)) • T s := by
  classical
  have h1 := hu.eq_deriv I (hT.inner ℝ hN)
    ((hasDerivWithinAt_const s I (0 : ℝ)).congr_of_mem ho hs)
  have h2 := hu.eq_deriv I (hN.inner ℝ hN)
    ((hasDerivWithinAt_const s I (1 : ℝ)).congr_of_mem
      (fun u hu' => by rw [real_inner_self_eq_norm_sq, hn u hu']; norm_num) hs)
  have h3 : inner ℝ (N s) n' = 0 := by
    rw [real_inner_comm (N s) n'] at h2
    linarith
  have hts : inner ℝ (T s) (T s) = 1 := by
    rw [real_inner_self_eq_norm_sq, ht]; norm_num
  have hos := ho s hs
  have hos' : inner ℝ (N s) (T s) = 0 := by rwa [real_inner_comm]
  let v : Fin 2 → Plane := ![T s, N s]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, ht, hn s hs, hos, hos']
  let B := basisOfOrthonormalOfCardEqFinrank hv (by simp : Fintype.card (Fin 2) = Module.finrank ℝ Plane)
  have hB : (B : Fin 2 → Plane) = v := coe_basisOfOrthonormalOfCardEqFinrank _ _
  let b := B.toOrthonormalBasis (by rw [hB]; exact hv)
  have hb : (b : Fin 2 → Plane) = v := by simp [b, hB]
  apply b.repr.injective
  apply WithLp.ofLp_injective
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply, hb]
  fin_cases i
  · change inner ℝ (T s) n' = inner ℝ (T s) ((- inner ℝ t' (N s)) • T s)
    rw [real_inner_smul_right, hts, mul_one]
    linarith
  · change inner ℝ (N s) n' = inner ℝ (N s) ((- inner ℝ t' (N s)) • T s)
    simp [h3, real_inner_smul_right, hos']

lemma OMA.ray_pullback {I : Set ℝ} {s n ds dn : ℝ} {γ N : ℝ → Plane} {t m : Plane}
    (hu : UniqueDiffWithinAt ℝ I s)
    (hγ : HasDerivWithinAt γ t I s) (hN : HasDerivWithinAt N m I s) :
    fderivWithin ℝ (fun p : ℝ × ℝ => γ p.1 + p.2 • N p.1)
      (Set.prod I (Set.univ : Set ℝ)) (s,n) (ds,dn) = ds • t + (n • (ds • m) + dn • N s) := by
  let J := Set.prod I (Set.univ : Set ℝ)
  have hp : Set.MapsTo (Prod.fst : ℝ × ℝ → ℝ) J I := fun _ hz => hz.1
  have hfst : HasFDerivWithinAt (Prod.fst : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) J (s,n) := hasFDerivWithinAt_fst
  have hsnd : HasFDerivWithinAt (Prod.snd : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) J (s,n) := hasFDerivWithinAt_snd
  have hg := hγ.hasFDerivWithinAt.comp (s,n) hfst hp
  have hM := hN.hasFDerivWithinAt.comp (s,n) hfst hp
  have h := hg.add (hsnd.smul hM)
  change HasFDerivWithinAt (fun p : ℝ × ℝ => γ p.1 + p.2 • N p.1) _ J (s,n) at h
  have huJ : UniqueDiffWithinAt ℝ J (s,n) := hu.prod (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := n))
  rw [h.fderivWithin huJ]
  simp

lemma OMA.ray_fermat {I : Set ℝ} {s : ℝ} {γ T : ℝ → Plane} {N t' : Plane}
    (hu : UniqueDiffWithinAt ℝ I s) (hγ : DifferentiableWithinAt ℝ γ I s)
    (hT : HasDerivWithinAt T t' I s) (ho : inner ℝ (T s) N = 0)
    {V : Plane → ℝ} (hv : V (γ s) ≠ 0) (hV : DifferentiableAt ℝ V (γ s))
    (hf : HasDerivWithinAt (fun u : ℝ => (V (γ u))⁻¹ • T u)
      (gradient (fun x : Plane => (V x)⁻¹) (γ s)) I s) :
    inner ℝ t' N = - deriv (fun a : ℝ => V (γ s + a • N)) 0 / V (γ s) := by
  have hInv : DifferentiableAt ℝ (fun x : Plane => (V x)⁻¹) (γ s) := hV.inv hv
  have hc := (hInv.comp_differentiableWithinAt s hγ).hasDerivWithinAt
  have hEq := hu.eq_deriv I (hc.smul hT) hf
  have hproj := congrArg (fun w : Plane => inner ℝ w N) hEq
  simp only [Function.comp_apply, inner_add_left, real_inner_smul_left, ho,
    mul_zero, add_zero] at hproj
  have hline : HasDerivAt (fun a : ℝ => γ s + a • N) N 0 := by
    apply (hasDerivAt_const_add_iff (γ s)).2
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const N
  have h0 : γ s = γ s + (0 : ℝ) • N := by simp
  have hlineV : DifferentiableAt ℝ (fun a : ℝ => V (γ s + a • N)) 0 :=
    (hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0).differentiableAt
  have hi := hlineV.hasDerivAt.inv (show V (γ s + (0 : ℝ) • N) ≠ 0 by simpa using hv)
  have hj := hInv.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline h0
  have hk := hi.unique hj
  simp only [zero_smul, add_zero, InnerProductSpace.toDual_apply_apply] at hk
  calc
    inner ℝ t' N = V (γ s) * ((V (γ s))⁻¹ * inner ℝ t' N) := by
      rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
    _ = - deriv (fun a : ℝ => V (γ s + a • N)) 0 / V (γ s) := by
      rw [hproj, ← hk]
      field_simp [hv] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_288391.main := by
  intro I γ N _ _ _ hu hγ hT hN ht hn ho
  dsimp only
  intro s hs n ds dn
  let T := derivWithin γ I
  let κ := inner ℝ (derivWithin T I s) (N s)
  have hun := hu s hs
  have hγs := (hγ s hs).hasDerivWithinAt
  have hTs : HasDerivWithinAt T (derivWithin T I s) I s := (hT s hs).hasDerivWithinAt
  have hNs := (hN s hs).hasDerivWithinAt
  have hD := OMA.ray_pullback (n := n) (ds := ds) (dn := dn) hun hγs hNs
  have hnormal : derivWithin N I s = (-κ) • T s := OMA.ray_normal hs hun hTs hNs (ht s hs) hn ho
  have hvec : ds • T s + (n • (ds • ((-κ) • T s)) + dn • N s) =
      ((1 - n * κ) * ds) • T s + dn • N s := by
    rw [← add_assoc, smul_smul, smul_smul, ← add_smul]
    congr 2
    ring
  have hmetric : ‖fderivWithin ℝ (fun p : ℝ × ℝ => γ p.1 + p.2 • N p.1)
      (Set.prod I (Set.univ : Set ℝ)) (s,n) (ds,dn)‖ ^ 2 = (1 - n * κ)^2 * ds^2 + dn^2 := by
    rw [hD, hnormal, hvec, ← real_inner_self_eq_norm_sq]
    have hTN : inner ℝ (T s) (N s) = 0 := ho s hs
    have hNT : inner ℝ (N s) (T s) = 0 := by rwa [real_inner_comm]
    have ht' : ‖T s‖ = 1 := ht s hs
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hTN, hNT, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, ht', hn s hs,
      mul_one, sq_abs, mul_zero, zero_add, add_zero]
    ring
  refine ⟨hmetric, ?_⟩
  intro V hv hV hf
  have hK : κ = - deriv (fun a : ℝ => V (γ s + a • N s)) 0 / V (γ s) :=
    OMA.ray_fermat hun (hγ s hs) hTs (ho s hs) hv hV hf
  rw [hmetric, hK]
  ring
