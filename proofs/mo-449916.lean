import OMAStatements.S_mo_449916

open scoped ContDiff
open OMA.S_mo_449916

namespace OMA.P_mo_449916

abbrev S : Set (Chart 0) := {x | (x 0).re ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)}

noncomputable abbrev q (x : Chart 0) : ℂ := (1 + x 0)⁻¹

noncomputable abbrev χ (x : Chart 0) : ℝ := 1 / 2 + (x 0).re

noncomputable abbrev zf (g : Chart 0 → ℂ) : Chart 0 → Numerator 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (Chart 0) (Fin 0) (g x)

lemma zs {g : Chart 0 → ℂ} (hg : ContDiffOn ℝ ∞ g S) : ContDiffOn ℝ ∞ (zf g) S :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Chart 0) ℂ (Fin 0)).contDiff.comp_contDiffOn hg

lemma zh {g : Chart 0 → ℂ} (hg : ContDiffOn ℂ ∞ g S) : IsHolomorphicNumerator S (zf g) :=
  ⟨fun x => ContinuousAlternatingMap.constOfIsEmpty ℂ (Chart 0) (Fin 0) (g x),
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Chart 0) ℂ (Fin 0)).contDiff.comp_contDiffOn hg,
    fun _ _ _ => rfl⟩

lemma zd(g : Chart 0 → ℂ) (x : Chart 0) (v : Fin 1 → Chart 0) :
    extDeriv (zf g) x v = fderiv ℝ g x (v 0) := by
  rw [extDeriv_constOfIsEmpty]
  rfl

lemma ne {x : Chart 0} (hx : x ∈ S) : 1 + x 0 ≠ 0 := fun h => by
  have := congrArg Complex.re h
  have := hx.1
  simp at *
  linarith

lemma wq {x : Chart 0} (hx : x ∈ S) : 1 - (1 + x 0)⁻¹ = x 0 / (1 + x 0) := by
  have := ne hx
  field_simp
  ring

lemma dq{x : Chart 0} (hx : x ∈ S) : HasFDerivAt q
    ((-((1 + x 0) ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) x :=
  (hasDerivAt_inv (ne hx)).comp_hasFDerivAt x ((hasFDerivAt_apply 0 x).const_add 1)

lemma qs : ContDiffOn ℂ ∞ q S :=
  (contDiff_const.add (contDiff_apply ℂ ℂ 0)).contDiffOn.inv fun _ => ne

lemma cs : ContDiff ℝ ∞ χ :=
  contDiff_const.add (Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ 0))

lemma eqn {w : Chart 0 → ℂ} (hw : ContDiffOn ℂ ∞ w S) (h0 : ∀ x ∈ S, (w x = 0 ↔ x 0 = 0))
    (hd : ∀ x ∈ S, fderiv ℂ w x (fun _ => 1) ≠ 0) : IsLocalEquation (· 0) S w :=
  ⟨hw, fun x hx => ⟨h0 x hx, fun _ h => hd x hx (by rw [h]; rfl)⟩⟩

lemma ez : IsLocalEquation (· 0) S (· 0) :=
  eqn (contDiff_apply ℂ ℂ 0).contDiffOn (fun _ _ => Iff.rfl)
    fun x _ => by simp [(hasFDerivAt_apply (𝕜 := ℂ) 0 x).fderiv]

end OMA.P_mo_449916

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449916.main) := by
  open OMA.P_mo_449916 in
  intro h
  have hf : affineValue (m := 0) (MvPolynomial.X 1) = (· 0) := by
    funext x
    simp [affineValue]
  obtain ⟨V, w, ρ, hV, h0, -, hq⟩ :=
    h 0 0 1 1 (by decide) (by decide) (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.isHomogeneous_X ℂ 0) (MvPolynomial.isHomogeneous_X ℂ 1)
      (fun _ _ _ => ⟨1, by simp⟩) S 0
      (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_apply 0)))
      (by norm_num) (by simp [hf])
      (fun x v => -(χ x : ℂ) * v 0 0 / (2 * x 0 ^ 2))
      (fun x v => -((v 0 0).re : ℂ) / (2 * x 0))
      (by
        rw [hf]
        have hi : ∀ (x : Chart 0) v, rationalTop (MvPolynomial.X 0) (MvPolynomial.X 1) 3 x v =
            v 0 0 / x 0 ^ 3 := fun x v => by
          change affineValue _ x / affineValue _ x ^ 3 *
            Matrix.det (Matrix.of fun i l : Fin 1 => v l i) = _
          rw [Matrix.det_eq_elem_of_subsingleton _ 0]
          simp [affineValue, div_eq_inv_mul]
        have dw : ∀ x ∈ S, ∀ v, fderiv ℂ (fun y => 1 - q y) x v = ((1 + x 0) ^ 2)⁻¹ * v 0 :=
          fun x hx v => by simp [((dq hx).const_sub 1).fderiv]
        refine ⟨2, ![(· 0), fun x => 1 - q x], ![zf 1, zf q], ![fun x => 1 - χ x, χ],
          ?_, fun _ => ?_, ?_, fun x hx => ?_, fun x hx hz v => ?_⟩
        · refine Fin.forall_fin_two.2 ⟨⟨ez, zs contDiffOn_const, fun x _ _ v => ?_⟩,
            ⟨eqn (contDiffOn_const.sub qs) (fun x hx => ?_) (fun x hx => ?_),
              zs (qs.restrict_scalars ℝ), fun x hx hz v => ?_⟩⟩
          · simp [hi, wedgeAt, (hasFDerivAt_apply (𝕜 := ℂ) 0 x).fderiv]
          · have := ne hx
            simp [sub_eq_zero, eq_comm (a := (1 : ℂ))]
          · simpa [dw x hx] using ne hx
          · have := ne hx
            change x 0 ≠ 0 at hz
            simp [hi, wedgeAt, dw x hx]
            rw [wq hx]
            field_simp
        · exact Fin.forall_fin_two.2 ⟨zh contDiffOn_const, zh qs⟩
        · exact Fin.forall_fin_two.2 ⟨(contDiff_const.sub cs).contDiffOn, cs.contDiffOn⟩
        · have := hx.1
          have := hx.2
          refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, by simp⟩
          all_goals
            simp [χ]
            linarith
        · have := ne hx
          change x 0 ≠ 0 at hz
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, zd]
          rw [((dq hx).restrictScalars ℝ).fderiv, wq hx]
          simp [Pi.one_def]
          field_simp
          ring)
      (by
        rw [hf]
        refine ⟨1, fun _ => (· 0), fun _ => zf fun x => -(χ x : ℂ) / 2, fun _ _ => 1,
          fun _ => ⟨ez, zs ?_, fun x _ _ v => ?_⟩, by simp, fun _ => contDiffOn_const,
          by simp, fun x _ _ v => ?_⟩
        · exact (Complex.ofRealCLM.contDiff.comp cs).neg.div_const 2 |>.contDiffOn
        · simp [wedgeAt, (hasFDerivAt_apply (𝕜 := ℂ) 0 x).fderiv]
          ring
        · have := (Complex.ofRealCLM.hasFDerivAt.comp x
            (((Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) 0 x)).const_add
              (1 / 2 : ℝ)))).neg.mul_const (2⁻¹ : ℂ)
          have e : HasFDerivAt (fun x => -(χ x : ℂ) / 2) _ x := this
          simp only [Fin.sum_univ_one, zd]
          rw [e.fderiv]
          simp
          ring)
  rw [hf] at hq
  obtain ⟨x, hx, hx0⟩ := (dense_compl_singleton (0 : Chart 0)).inter_open_nonempty V hV ⟨0, h0⟩
  have hz : x 0 ≠ 0 := fun e => hx0 <| funext <| Fin.forall_fin_one.2 e
  have h1 := hq.2.2 x hx hz fun _ _ => 1
  have h2 := hq.2.2 x hx hz fun _ => Complex.I • fun _ => 1
  have e : wedgeAt w ρ x (fun _ => Complex.I • fun _ => 1) =
      Complex.I * wedgeAt w ρ x fun _ _ => 1 := by
    simp [wedgeAt, Matrix.empty_eq, mul_assoc]
  rw [e, mul_div_assoc, ← h1] at h2
  simp [hz] at h2
