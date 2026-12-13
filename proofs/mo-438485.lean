import OMAStatements.S_mo_438485

open OMA.S_mo_438485 Set Filter
open scoped Topology ContDiff

lemma no_height_oma {n : ℕ} (h : CP n → ℝ) : ¬ HeightLike h := by
  rintro ⟨G, hd, hc, hG⟩
  have hconst (x : Fin (n + 1) → ℝ) (hx : ∀ j, 0 < x j) : G x = G 0 := by
    let z : Fin (n + 1) → ℂ := fun j => (x j : ℂ)
    have hz : z ≠ 0 := by
      intro he
      have hh := congrFun he 0
      change (x 0 : ℂ) = 0 at hh
      exact (hx 0).ne' (by exact_mod_cast hh)
    have hn : (fun j => ‖z j‖) = x := by
      funext j
      simp [z, abs_of_pos (hx j)]
    have hr (t : ℝ) (ht : 0 < t) : G (t • x) = G x := by
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      have htz : (t : ℂ) • z ≠ 0 := smul_ne_zero ht' hz
      have hp : Projectivization.mk ℂ ((t : ℂ) • z) htz = Projectivization.mk ℂ z hz :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(t : ℂ), rfl⟩
      have hn' : (fun j => ‖((t : ℂ) • z) j‖) = t • x := by
        funext j
        simp [z, Pi.smul_apply, smul_eq_mul, abs_of_pos ht, abs_of_pos (hx j)]
      rw [← hn', ← hG _ htz, hp, hG, hn]
    have hclosed : IsClosed {t : ℝ | G (t • x) = G x} :=
      isClosed_eq (hd.continuous.comp (continuous_id.smul continuous_const)) continuous_const
    have hsub : Ioi (0 : ℝ) ⊆ {t : ℝ | G (t • x) = G x} := fun t ht => hr t ht
    have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by
      rw [closure_Ioi, mem_Ici]
    have hh := (closure_minimal hsub hclosed) hzero
    change G ((0 : ℝ) • x) = G x at hh
    simpa using hh.symm
  let x : Fin (n + 1) → ℝ := fun _ => 1
  have hpos : ∀ᶠ y : Fin (n + 1) → ℝ in 𝓝 x, ∀ i, 0 < y i := by
    rw [Filter.eventually_all]
    intro i
    exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds (show 0 < x i by norm_num [x]))
  have he : G =ᶠ[𝓝 x] Function.const _ (G 0) := hpos.mono (fun y hy => hconst y hy)
  have hz : fderiv ℝ G x = 0 := by rw [he.fderiv_eq, fderiv_const, Pi.zero_apply]
  have hh := congrFun ((hc x).mp hz) 0
  change (1 : ℝ) = 0 at hh
  exact one_ne_zero hh

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def recipModel (x : E) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

lemma recipDenom {E' : Type*} [NormedAddCommGroup E'] (x : E') : 1 + ‖x‖ ^ 2 ≠ (0 : ℝ) := by positivity

lemma recip_smooth : ContDiff ℝ ∞ (recipModel : E → ℝ) := by
  exact (contDiff_const.add (contDiff_id.norm_sq ℝ)).inv recipDenom

noncomputable def recipCoeff (x : E) : ℝ := -((recipModel x) ^ 2)

lemma recip_deriv : fderiv ℝ (recipModel : E → ℝ) =
    fun x => recipCoeff x • ((2 : ℝ) • innerSL ℝ x) := by
  funext x
  have hh₀ : HasFDerivAt (fun y : E => 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have hh := (hasFDerivAt_const (1 : ℝ) x).add (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    change HasFDerivAt ((fun _ : E => (1 : ℝ)) + fun y => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x
    simpa [two_smul, two_nsmul] using hh
  have hh := (hasDerivAt_inv (recipDenom x)).comp_hasFDerivAt x hh₀
  change fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ (fun y : E => 1 + ‖y‖ ^ 2)) x = _
  simpa only [recipCoeff, recipModel, inv_pow] using hh.fderiv

lemma recip_critical (x : E) : fderiv ℝ recipModel x = 0 ↔ x = 0 := by
  rw [recip_deriv]
  have hc : recipCoeff x ≠ 0 := by simp [recipCoeff, recipModel, recipDenom]
  simp [hc, ← innerSL_inj (𝕜 := ℝ) (y := (0 : E))]

lemma recip_hess_eq : HasFDerivAt (fderiv ℝ (recipModel : E → ℝ))
    (-((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))) 0 := by
  rw [recip_deriv]
  let L : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ
  have hc : DifferentiableAt ℝ (recipCoeff : E → ℝ) 0 :=
    (((recip_smooth (E := E)).differentiable (by simp) 0).pow 2).neg
  have hh := hc.hasFDerivAt.smul (L.hasFDerivAt (x := (0 : E)))
  change HasFDerivAt ((recipCoeff : E → ℝ) • (L : E → E →L[ℝ] ℝ)) (-L) (0 : E)
  simpa [recipCoeff, recipModel] using hh

lemma recip_hess : Function.Injective
    (fun v : E => fderiv ℝ (fderiv ℝ (recipModel : E → ℝ)) 0 v) := by
  rw [recip_hess_eq.fderiv]
  intro a b h
  exact (innerSL_inj (𝕜 := ℝ) (x := a) (y := b)).mp (by
    simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, neg_inj,
      smul_right_inj (show (2 : ℝ) ≠ 0 by norm_num)] using h)

lemma recip_compl_deriv : fderiv ℝ (fun x : E => 1 - recipModel x) =
    - fderiv ℝ (recipModel : E → ℝ) := by
  funext x
  have hh := (hasFDerivAt_const (1 : ℝ) x).sub
    (((recip_smooth (E := E)).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ ((fun _ : E => 1) - recipModel) x = -fderiv ℝ recipModel x
  simpa only [zero_sub] using hh.fderiv

lemma recip_compl_hess : Function.Injective
    (fun v : E => fderiv ℝ (fderiv ℝ (fun x : E => 1 - recipModel x)) 0 v) := by
  rw [recip_compl_deriv, recip_hess_eq.neg.fderiv]
  intro a b h
  exact (innerSL_inj (𝕜 := ℝ) (x := a) (y := b)).mp (by
    simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, neg_inj,
      smul_right_inj (show (2 : ℝ) ≠ 0 by norm_num)] using h)
end

noncomputable def sphereF : CP 1 → ℝ :=
  Projectivization.lift (fun z => ‖z.val 1‖ ^ 2 / (‖z.val 0‖ ^ 2 + ‖z.val 1‖ ^ 2)) (by
    intro a b t hab
    have ht : t ≠ 0 := by
      rintro rfl
      exact a.property (by simpa using hab)
    simp only [hab, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)))

lemma unique_affine_fin (i j : Fin 2) (h : j ≠ i) (k : {k : Fin 2 // k ≠ i}) : k = ⟨j, h⟩ := by
  have hj : j.val ≠ i.val := fun he => h (Fin.ext he)
  have hk : k.val.val ≠ i.val := fun he => k.property (Fin.ext he)
  apply Subtype.ext
  apply Fin.ext
  change k.val.val = j.val
  omega

lemma norm_affine_fin (i j : Fin 2) (h : j ≠ i) (x : Affine i) : ‖x‖ ^ 2 = ‖x.ofLp ⟨j,h⟩‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_eq_single (s := Finset.univ) (f := fun k => ‖x.ofLp k‖ ^ 2) ⟨j,h⟩ ?_ ?_
  · intro k _ hk
    exact (hk (unique_affine_fin i j h k)).elim
  · simp

lemma sphereF_chart_zero : sphereF ∘ affinePoint (0 : Fin 2) =
    fun x => 1 - recipModel x := by
  funext x
  simp [sphereF, affinePoint, recipModel, norm_affine_fin 0 1 (by decide : (1 : Fin 2) ≠ 0)]
  have h : (1 + ‖x.ofLp ⟨1, by decide⟩‖ ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma sphereF_chart_one : sphereF ∘ affinePoint (1 : Fin 2) = recipModel := by
  funext x
  simp [sphereF, affinePoint, recipModel, norm_affine_fin 1 0 (by decide : (0 : Fin 2) ≠ 1), add_comm]

lemma distinct_poles : Function.Injective (fun i : Fin 2 => affinePoint i (0 : Affine i)) := by
  intro i j h
  by_contra hne
  unfold affinePoint at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
  have hh := congrFun ha i
  simp [hne] at hh

noncomputable instance omaRealAffine (i : Fin 2) : InnerProductSpace ℝ (Affine i) :=
  InnerProductSpace.rclikeToReal ℂ (Affine i)

lemma sphere_critical_chart (i : Fin 2) (x : Affine i) :
    fderiv ℝ (sphereF ∘ affinePoint i) x = 0 ↔ x = 0 := by
  fin_cases i
  · change fderiv ℝ (sphereF ∘ affinePoint (0 : Fin 2)) x = 0 ↔ x = 0
    rw [sphereF_chart_zero, recip_compl_deriv]
    simpa using recip_critical x
  · change fderiv ℝ (sphereF ∘ affinePoint (1 : Fin 2)) x = 0 ↔ x = 0
    rw [sphereF_chart_one, recip_critical]

lemma sphere_morse : IsMorse sphereF := by
  intro i
  constructor
  · fin_cases i
    · change ContDiff ℝ ∞ (sphereF ∘ affinePoint (0 : Fin 2))
      rw [sphereF_chart_zero]
      exact contDiff_const.sub recip_smooth
    · change ContDiff ℝ ∞ (sphereF ∘ affinePoint (1 : Fin 2))
      rw [sphereF_chart_one]
      exact recip_smooth
  · intro x hx
    rw [(sphere_critical_chart i x).mp hx]
    fin_cases i
    · change Function.Injective (fun v => fderiv ℝ (fderiv ℝ (sphereF ∘ affinePoint (0 : Fin 2))) 0 v)
      rw [sphereF_chart_zero]
      exact recip_compl_hess
    · change Function.Injective (fun v => fderiv ℝ (fderiv ℝ (sphereF ∘ affinePoint (1 : Fin 2))) 0 v)
      rw [sphereF_chart_one]
      exact recip_hess

lemma sphere_card : Nat.card ↥(criticalPoints sphereF) = 2 := by
  let g : Fin 2 → ↥(criticalPoints sphereF) := fun i =>
    ⟨affinePoint i 0, ⟨i, 0, rfl, (sphere_critical_chart i 0).mpr rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact distinct_poles (congrArg Subtype.val h)
    · rintro ⟨p, i, x, hp, hx⟩
      have hzero := (sphere_critical_chart i x).mp hx
      subst x
      exact ⟨i, Subtype.ext hp⟩
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm.trans (Nat.card_fin 2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438485.main) := by
  intro H
  obtain ⟨Φ, _, h⟩ := H 1 sphereF sphere_morse sphere_card
  exact no_height_oma _ h
