import OMAStatements.S_mo_281125
import Mathlib

open unitInterval CategoryTheory

namespace OMA_mo_281125_proof

private abbrev LS (X : Type*) [TopologicalSpace X] (x₀ : X) :=
  OMA.S_mo_281125.LoopSpace X x₀

private def toP {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : LS X x₀) : Path x₀ x₀ := γ
private def ofP {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : Path x₀ x₀) : LS X x₀ := γ

private lemma conj_part (G : Type*) [Group G] :
    (OMA.S_mo_281125.conjHom G).ker = Subgroup.center G ∧
    Nonempty ((G ⧸ Subgroup.center G) ≃* (OMA.S_mo_281125.conjHom G).range) := by
  have hker : (OMA.S_mo_281125.conjHom G).ker = Subgroup.center G := by
    ext g
    simp only [MonoidHom.mem_ker, OMA.S_mo_281125.conjHom, Subgroup.mem_center_iff]
    constructor
    · intro hg h
      have h1 : g * h * g⁻¹ = h := by
        simpa [MulAut.conj_apply] using congrArg (fun e : MulAut G => e h) hg
      calc h * g = (g * h * g⁻¹) * g := by rw [h1]
        _ = g * h := by group
    · intro hg
      ext h
      simp only [MulAut.conj_apply, MulAut.one_apply, ← hg h, mul_inv_cancel_right]
  refine ⟨hker, ?_⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange (OMA.S_mo_281125.conjHom G))⟩

section LoopSpaceProof

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

private lemma mem_I_of_bounds {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : r ∈ I := ⟨h0, h1⟩

private def clampI (r : ℝ) : I :=
  ⟨min 1 (max 0 r), ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩⟩

private lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _

private lemma clampI_val_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r).1 = r := by
  change min 1 (max 0 r) = r
  rw [max_eq_right h0, min_eq_right h1]

private lemma clampI_eq_zero {r : ℝ} (h : r ≤ 0) : clampI r = 0 := by
  apply Subtype.ext; change min 1 (max 0 r) = 0; rw [max_eq_left h]; norm_num

private lemma clampI_eq_one {r : ℝ} (h : 1 ≤ r) : clampI r = 1 := by
  apply Subtype.ext; change min 1 (max 0 r) = 1; rw [max_eq_right (by linarith), min_eq_left h]

private lemma continuous_toLS {A : Type*} [TopologicalSpace A]
    (f : A → Path x₀ x₀)
    (hf : Continuous (fun p : A × I => f p.1 p.2)) :
    Continuous (fun a : A => ofP (f a)) := by
  rw [continuous_induced_rng]
  exact ContinuousMap.continuous_of_continuous_uncurry (fun a => (f a).toContinuousMap) hf

private lemma continuous_eval_LS :
    Continuous (fun p : LS X x₀ × I => toP p.1 p.2) := by
  have h1 : Continuous (fun p : LS X x₀ × I => ((toP p.1).toContinuousMap, p.2)) :=
    continuous_induced_dom.prodMap continuous_id
  exact (continuous_eval : Continuous fun p : C(I, X) × I => p.1 p.2).comp h1

private lemma continuous_trans_family {A : Type*} [TopologicalSpace A]
    (f g : A → Path x₀ x₀)
    (hf : Continuous (fun p : A × I => f p.1 p.2))
    (hg : Continuous (fun p : A × I => g p.1 p.2)) :
    Continuous (fun p : A × I => (f p.1).trans (g p.1) p.2) := by
  have heq : (fun p : A × I => (f p.1).trans (g p.1) p.2) =
      fun p : A × I =>
        if p.2.1 ≤ (1 / 2 : ℝ) then f p.1 (clampI (2 * p.2.1))
        else g p.1 (clampI (2 * p.2.1 - 1)) := by
    funext p
    have hp0 : 0 ≤ p.2.1 := p.2.2.1
    have hp1 : p.2.1 ≤ 1 := p.2.2.2
    rw [Path.trans_apply]
    by_cases h : p.2.1 ≤ (1 / 2 : ℝ)
    · rw [dif_pos h, if_pos h]
      congr 1; apply Subtype.ext
      exact (clampI_val_eq (by linarith) (by linarith)).symm
    · rw [dif_neg h, if_neg h]
      congr 1; apply Subtype.ext
      exact (clampI_val_eq (by linarith) (by linarith)).symm
  rw [heq]
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
  · exact hf.comp (continuous_fst.prodMk
      (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  · exact hg.comp (continuous_fst.prodMk
      (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const)))
  · intro p hp
    have h1 : p.2.1 = 1 / 2 := hp
    rw [show 2 * p.2.1 = 1 by linarith, show (1 : ℝ) - 1 = 0 by ring,
      clampI_eq_one le_rfl, clampI_eq_zero le_rfl, Path.target, Path.source]

private noncomputable def pwTrans (γ₁ γ₂ : Path (ofP (Path.refl x₀)) (ofP (Path.refl x₀))) :
    Path (ofP (Path.refl x₀)) (ofP (Path.refl x₀)) where
  toFun s := ofP ((toP (γ₁ s)).trans (toP (γ₂ s)))
  continuous_toFun := continuous_toLS (fun s => (toP (γ₁ s)).trans (toP (γ₂ s)))
    (continuous_trans_family (fun s => toP (γ₁ s)) (fun s => toP (γ₂ s))
      (continuous_eval_LS.comp (γ₁.continuous.prodMap continuous_id))
      (continuous_eval_LS.comp (γ₂.continuous.prodMap continuous_id)))
  source' := by
    change (toP (γ₁ 0)).trans (toP (γ₂ 0)) = Path.refl x₀
    rw [show toP (γ₁ 0) = Path.refl x₀ from γ₁.source,
      show toP (γ₂ 0) = Path.refl x₀ from γ₂.source]
    ext u; simp
  target' := by
    change (toP (γ₁ 1)).trans (toP (γ₂ 1)) = Path.refl x₀
    rw [show toP (γ₁ 1) = Path.refl x₀ from γ₁.target,
      show toP (γ₂ 1) = Path.refl x₀ from γ₂.target]
    ext u; simp

private lemma pwTrans_homotopic
    {γ₁ γ₁' γ₂ γ₂' : Path (ofP (Path.refl x₀)) (ofP (Path.refl x₀))}
    (h₁ : Path.Homotopic γ₁ γ₁') (h₂ : Path.Homotopic γ₂ γ₂') :
    Path.Homotopic (pwTrans γ₁ γ₂) (pwTrans γ₁' γ₂') := by
  obtain ⟨H₁⟩ := h₁
  obtain ⟨H₂⟩ := h₂
  let H : ContinuousMap.Homotopy (pwTrans γ₁ γ₂).toContinuousMap
      (pwTrans γ₁' γ₂').toContinuousMap := {
    toFun := fun p => ofP ((toP (H₁ p)).trans (toP (H₂ p)))
    continuous_toFun := continuous_toLS (fun p => (toP (H₁ p)).trans (toP (H₂ p)))
      (continuous_trans_family (fun p => toP (H₁ p)) (fun p => toP (H₂ p))
        (continuous_eval_LS.comp (H₁.continuous.prodMap continuous_id))
        (continuous_eval_LS.comp (H₂.continuous.prodMap continuous_id)))
    map_zero_left := fun s => by
      change (toP (H₁ (0, s))).trans (toP (H₂ (0, s))) = (toP (γ₁ s)).trans (toP (γ₂ s))
      rw [show H₁ (0, s) = γ₁ s from H₁.apply_zero s, show H₂ (0, s) = γ₂ s from H₂.apply_zero s]
    map_one_left := fun s => by
      change (toP (H₁ (1, s))).trans (toP (H₂ (1, s))) = (toP (γ₁' s)).trans (toP (γ₂' s))
      rw [show H₁ (1, s) = γ₁' s from H₁.apply_one s, show H₂ (1, s) = γ₂' s from H₂.apply_one s] }
  refine ⟨⟨H, fun t s hs => ?_⟩⟩
  change (toP (H₁ (t, s))).trans (toP (H₂ (t, s))) = (toP (γ₁ s)).trans (toP (γ₂ s))
  rw [show H₁ (t, s) = γ₁ s from H₁.prop' t s hs, show H₂ (t, s) = γ₂ s from H₂.prop' t s hs]

private lemma pwTrans_refl_left (γ : Path (ofP (Path.refl x₀)) (ofP (Path.refl x₀))) :
    Path.Homotopic (pwTrans (Path.refl _) γ) γ := by
  let φ : I × I → I := fun q => clampI ((2 * q.2.1 - (1 - q.1.1)) / (1 + q.1.1))
  have hφ : Continuous φ :=
    continuous_clampI.comp (Continuous.div
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))
      (continuous_const.add (continuous_subtype_val.comp continuous_fst))
      (fun q => by linarith [show 0 ≤ q.1.1 from q.1.2.1]))
  have h0_src : ∀ t : I, φ (t, 0) = 0 := fun t =>
    clampI_eq_zero (div_nonpos_of_nonpos_of_nonneg
      (by have : t.1 ≤ 1 := t.2.2; simp only [Set.Icc.coe_zero]; linarith)
      (by have : 0 ≤ t.1 := t.2.1; linarith))
  have h1_tgt : ∀ t : I, φ (t, 1) = 1 := fun t => by
    have ht0 : 0 ≤ t.1 := t.2.1
    apply clampI_eq_one
    have hpos : (1 : ℝ) + t.1 ≠ 0 := by linarith
    simp only [Set.Icc.coe_one]
    rw [show (2 * (1 : ℝ) - (1 - t.1)) / (1 + t.1) = 1 by field_simp; ring]
  let Hfun : I × I → Path x₀ x₀ := fun p => {
    toFun := fun u => toP (γ p.2) (φ (p.1, u))
    continuous_toFun := (toP (γ p.2)).continuous.comp
      (hφ.comp (continuous_const.prodMk continuous_id))
    source' := by rw [h0_src p.1, Path.source]
    target' := by rw [h1_tgt p.1, Path.target] }
  let H : ContinuousMap.Homotopy (pwTrans (Path.refl _) γ).toContinuousMap γ.toContinuousMap := {
    toFun := fun p => ofP (Hfun p)
    continuous_toFun := continuous_toLS Hfun
      (continuous_eval_LS.comp
        ((γ.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (hφ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left := fun s => by
      change Hfun (0, s) = (Path.refl x₀).trans (toP (γ s))
      ext u
      change toP (γ s) (φ (0, u)) = (Path.refl x₀).trans (toP (γ s)) u
      have hu1 : u.1 ≤ 1 := u.2.2
      rw [Path.trans_apply]
      by_cases hu : u.1 ≤ (1 / 2 : ℝ)
      · rw [dif_pos hu]
        have : φ (0, u) = 0 := clampI_eq_zero (by
          simp only [Set.Icc.coe_zero]
          rw [show (2 * u.1 - (1 - (0 : ℝ))) / (1 + 0) = 2 * u.1 - 1 by ring]; linarith)
        rw [this, Path.source]; rfl
      · rw [dif_neg hu]
        congr 1; apply Subtype.ext
        change (clampI ((2 * u.1 - (1 - (0 : ℝ))) / (1 + 0))).1 = 2 * u.1 - 1
        rw [show (2 * u.1 - (1 - (0 : ℝ))) / (1 + 0) = 2 * u.1 - 1 by ring]
        exact clampI_val_eq (by linarith) (by linarith)
    map_one_left := fun s => by
      change Hfun (1, s) = toP (γ s)
      ext u
      change toP (γ s) (φ (1, u)) = toP (γ s) u
      congr 1; apply Subtype.ext
      change (clampI ((2 * u.1 - (1 - (1 : ℝ))) / (1 + 1))).1 = u.1
      rw [show (2 * u.1 - (1 - (1 : ℝ))) / (1 + 1) = u.1 by ring]
      exact clampI_val_eq u.2.1 u.2.2 }
  refine ⟨⟨H, fun t s hs => ?_⟩⟩
  change Hfun (t, s) = (Path.refl x₀).trans (toP (γ s))
  have hγs : toP (γ s) = Path.refl x₀ := by
    rcases hs with rfl | rfl
    · exact γ.source
    · exact γ.target
  ext u
  change toP (γ s) (φ (t, u)) = (Path.refl x₀).trans (toP (γ s)) u
  rw [hγs]; simp

private lemma pwTrans_refl_right (γ : Path (ofP (Path.refl x₀)) (ofP (Path.refl x₀))) :
    Path.Homotopic (pwTrans γ (Path.refl _)) γ := by
  let φ : I × I → I := fun q => clampI (2 * q.2.1 / (1 + q.1.1))
  have hφ : Continuous φ :=
    continuous_clampI.comp (Continuous.div
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
      (continuous_const.add (continuous_subtype_val.comp continuous_fst))
      (fun q => by linarith [show 0 ≤ q.1.1 from q.1.2.1]))
  have h0_src : ∀ t : I, φ (t, 0) = 0 := fun t =>
    clampI_eq_zero (by simp only [Set.Icc.coe_zero]; norm_num)
  have h1_tgt : ∀ t : I, φ (t, 1) = 1 := fun t => by
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    apply clampI_eq_one
    simp only [Set.Icc.coe_one]
    rw [one_le_div (by linarith)]; linarith
  let Hfun : I × I → Path x₀ x₀ := fun p => {
    toFun := fun u => toP (γ p.2) (φ (p.1, u))
    continuous_toFun := (toP (γ p.2)).continuous.comp
      (hφ.comp (continuous_const.prodMk continuous_id))
    source' := by rw [h0_src p.1, Path.source]
    target' := by rw [h1_tgt p.1, Path.target] }
  let H : ContinuousMap.Homotopy (pwTrans γ (Path.refl _)).toContinuousMap γ.toContinuousMap := {
    toFun := fun p => ofP (Hfun p)
    continuous_toFun := continuous_toLS Hfun
      (continuous_eval_LS.comp
        ((γ.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
          (hφ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
    map_zero_left := fun s => by
      change Hfun (0, s) = (toP (γ s)).trans (Path.refl x₀)
      ext u
      change toP (γ s) (φ (0, u)) = (toP (γ s)).trans (Path.refl x₀) u
      have hu0 : 0 ≤ u.1 := u.2.1
      rw [Path.trans_apply]
      by_cases hu : u.1 ≤ (1 / 2 : ℝ)
      · rw [dif_pos hu]
        congr 1; apply Subtype.ext
        change (clampI (2 * u.1 / (1 + (0 : ℝ)))).1 = 2 * u.1
        rw [show 2 * u.1 / (1 + (0 : ℝ)) = 2 * u.1 by ring]
        exact clampI_val_eq (by linarith) (by linarith)
      · rw [dif_neg hu]
        have : φ (0, u) = 1 := clampI_eq_one (by
          simp only [Set.Icc.coe_zero]
          rw [show 2 * u.1 / (1 + (0 : ℝ)) = 2 * u.1 by ring]; linarith)
        rw [this, Path.target]; rfl
    map_one_left := fun s => by
      change Hfun (1, s) = toP (γ s)
      ext u
      change toP (γ s) (φ (1, u)) = toP (γ s) u
      congr 1; apply Subtype.ext
      change (clampI (2 * u.1 / (1 + (1 : ℝ)))).1 = u.1
      rw [show 2 * u.1 / (1 + (1 : ℝ)) = u.1 by ring]
      exact clampI_val_eq u.2.1 u.2.2 }
  refine ⟨⟨H, fun t s hs => ?_⟩⟩
  change Hfun (t, s) = (toP (γ s)).trans (Path.refl x₀)
  have hγs : toP (γ s) = Path.refl x₀ := by
    rcases hs with rfl | rfl
    · exact γ.source
    · exact γ.target
  ext u
  change toP (γ s) (φ (t, u)) = (toP (γ s)).trans (Path.refl x₀) u
  rw [hγs]; simp

private lemma fundamentalGroup_LS_refl_comm (x₀ : X)
    (α β : FundamentalGroup (LS X x₀) (ofP (Path.refl x₀))) :
    α * β = β * α := by
  let m₂ : FundamentalGroup (LS X x₀) (ofP (Path.refl x₀)) →
      FundamentalGroup (LS X x₀) (ofP (Path.refl x₀)) →
      FundamentalGroup (LS X x₀) (ofP (Path.refl x₀)) :=
    fun p q =>
      Quotient.liftOn₂ p q (fun γ₁ γ₂ => Quotient.mk'' (pwTrans γ₁ γ₂))
        (fun _ _ _ _ h₁ h₂ => Quotient.sound (pwTrans_homotopic h₁ h₂))
  have h2 : EckmannHilton.IsUnital m₂ (1 : FundamentalGroup (LS X x₀) (ofP (Path.refl x₀))) :=
    { left_id := fun p => Quotient.inductionOn p fun γ =>
        Quotient.sound (pwTrans_refl_left γ)
      right_id := fun p => Quotient.inductionOn p fun γ =>
        Quotient.sound (pwTrans_refl_right γ) }
  have hdist : ∀ a b c d : FundamentalGroup (LS X x₀) (ofP (Path.refl x₀)),
      m₂ (a * b) (c * d) = m₂ a c * m₂ b d := by
    intro a b c d
    induction a using Quotient.inductionOn with | _ γa =>
    induction b using Quotient.inductionOn with | _ γb =>
    induction c using Quotient.inductionOn with | _ γc =>
    induction d using Quotient.inductionOn with | _ γd =>
    apply congrArg Quotient.mk''
    ext s
    change (toP ((γb.trans γa) s)).trans (toP ((γd.trans γc) s)) =
      toP ((pwTrans γb γd).trans (pwTrans γa γc) s)
    rw [Path.trans_apply, Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl
  let : CommGroup (FundamentalGroup (LS X x₀) (ofP (Path.refl x₀))) :=
    EckmannHilton.commGroup (G := inferInstance) (m₁ := m₂) h2 hdist
  exact mul_comm α β

private lemma fundamentalGroup_LS_comm (x₀ : X) (ω : LS X x₀)
    (α β : FundamentalGroup (LS X x₀) ω) :
    α * β = β * α := by
  let ωp : Path x₀ x₀ := toP ω
  let toF : C(LS X x₀, LS X x₀) :=
    ⟨fun γ => ofP ((toP γ).trans ωp.symm),
      continuous_toLS (fun γ : LS X x₀ => (toP γ).trans ωp.symm)
        (continuous_trans_family (fun γ : LS X x₀ => toP γ) (fun _ => ωp.symm)
          continuous_eval_LS (ωp.symm.continuous.comp continuous_snd))⟩
  let invF : C(LS X x₀, LS X x₀) :=
    ⟨fun γ => ofP ((toP γ).trans ωp),
      continuous_toLS (fun γ : LS X x₀ => (toP γ).trans ωp)
        (continuous_trans_family (fun γ : LS X x₀ => toP γ) (fun _ => ωp)
          continuous_eval_LS (ωp.continuous.comp continuous_snd))⟩
  have hcancel : ∀ η : Path x₀ x₀,
      ContinuousMap.Homotopy
        (⟨fun γ : LS X x₀ => ofP (((toP γ).trans η).trans η.symm),
          continuous_toLS (fun γ : LS X x₀ => ((toP γ).trans η).trans η.symm)
            (continuous_trans_family
              (fun γ : LS X x₀ => (toP γ).trans η) (fun _ => η.symm)
              (continuous_trans_family (fun γ : LS X x₀ => toP γ) (fun _ => η)
                continuous_eval_LS (η.continuous.comp continuous_snd))
              (η.symm.continuous.comp continuous_snd))⟩)
        (ContinuousMap.id (LS X x₀)) := by
    intro η
    let qfun : I × LS X x₀ → I → X := fun p u =>
      let t := p.1.1
      let γ : Path x₀ x₀ := toP p.2
      if u.1 ≤ (1 + 3 * t) / 4 then
        γ (clampI (4 * u.1 / (1 + 3 * t)))
      else if u.1 ≤ (2 + 2 * t) / 4 then
        η (clampI (4 * u.1 - (1 + 3 * t)))
      else
        η (clampI (2 * (1 - u.1)))
    have hq_cont : Continuous (fun q : (I × LS X x₀) × I => qfun q.1 q.2) := by
      let t := fun q : (I × LS X x₀) × I => q.1.1.1
      let u := fun q : (I × LS X x₀) × I => q.2.1
      have ht : Continuous t := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      have hu : Continuous u := continuous_subtype_val.comp continuous_snd
      have hγ : Continuous (fun q : (I × LS X x₀) × I => q.1.2) :=
        continuous_snd.comp continuous_fst
      have hc1 : Continuous (fun q => (1 + 3 * t q) / 4) :=
        (continuous_const.add (continuous_const.mul ht)).div_const 4
      have hc2 : Continuous (fun q => (2 + 2 * t q) / 4) :=
        (continuous_const.add (continuous_const.mul ht)).div_const 4
      refine Continuous.if_le ?_ ?_ hu hc1 ?_
      · exact continuous_eval_LS.comp (hγ.prodMk (continuous_clampI.comp
          ((continuous_const.mul hu).div (continuous_const.add (continuous_const.mul ht))
            (fun q => by change 1 + 3 * t q ≠ 0; linarith [show 0 ≤ t q from q.1.1.2.1]))))
      · refine Continuous.if_le ?_ ?_ hu hc2 ?_
        · exact η.continuous.comp (continuous_clampI.comp
            ((continuous_const.mul hu).sub (continuous_const.add (continuous_const.mul ht))))
        · exact η.continuous.comp (continuous_clampI.comp
            (continuous_const.mul (continuous_const.sub hu)))
        · intro q hq
          have heq : 4 * u q - (1 + 3 * t q) = 2 * (1 - u q) := by
            change u q = (2 + 2 * t q) / 4 at hq; linarith
          change η (clampI (4 * u q - (1 + 3 * t q))) = η (clampI (2 * (1 - u q)))
          rw [heq]
      · intro q hq
        have ht0 : 0 ≤ t q := q.1.1.2.1
        have ht1 : t q ≤ 1 := q.1.1.2.2
        have hq' : u q = (1 + 3 * t q) / 4 := hq
        have hpos : (1 : ℝ) + 3 * t q ≠ 0 := by linarith
        have ha : clampI (4 * u q / (1 + 3 * t q)) = 1 :=
          clampI_eq_one (by rw [hq', show 4 * ((1 + 3 * t q) / 4) / (1 + 3 * t q) = 1 by field_simp])
        have hb : clampI (4 * u q - (1 + 3 * t q)) = 0 :=
          clampI_eq_zero (by rw [hq']; linarith)
        have hle : u q ≤ (2 + 2 * t q) / 4 := by linarith
        rw [if_pos hle, ha, hb, Path.target, Path.source]
    let pfun : I × LS X x₀ → Path x₀ x₀ := fun p => {
      toFun := qfun p
      continuous_toFun := hq_cont.comp (continuous_const.prodMk continuous_id)
      source' := by
        have ht0 : 0 ≤ p.1.1 := p.1.2.1
        have hle : (0 : ℝ) ≤ (1 + 3 * p.1.1) / 4 := by linarith
        simp only [qfun, Set.Icc.coe_zero, if_pos hle, mul_zero, zero_div,
          clampI_eq_zero le_rfl, Path.source]
      target' := by
        have ht1 : p.1.1 ≤ 1 := p.1.2.2
        by_cases h1 : p.1.1 = 1
        · have hle : (1 : ℝ) ≤ (1 + 3 * p.1.1) / 4 := by linarith
          simp only [qfun, Set.Icc.coe_one, if_pos hle]
          rw [show 4 * (1 : ℝ) / (1 + 3 * p.1.1) = 1 by norm_num [h1],
            clampI_eq_one le_rfl, Path.target]
        · have hlt : p.1.1 < 1 := lt_of_le_of_ne ht1 h1
          have hnot1 : ¬ ((1 : ℝ) ≤ (1 + 3 * p.1.1) / 4) := by linarith
          have hnot2 : ¬ ((1 : ℝ) ≤ (2 + 2 * p.1.1) / 4) := by linarith
          simp only [qfun, Set.Icc.coe_one, if_neg hnot1, if_neg hnot2,
            sub_self, mul_zero, clampI_eq_zero le_rfl, Path.source] }
    exact {
      toFun := fun p => ofP (pfun p)
      continuous_toFun := continuous_toLS pfun hq_cont
      map_zero_left := fun γ => by
        change pfun (0, γ) = ((toP γ).trans η).trans η.symm
        ext u
        change qfun (0, γ) u = ((toP γ).trans η).trans η.symm u
        have hu0 : 0 ≤ u.1 := u.2.1
        have hu1 : u.1 ≤ 1 := u.2.2
        simp only [qfun, Set.Icc.coe_zero, Path.trans_apply, Path.symm_apply]
        by_cases h1 : u.1 ≤ (1 / 4 : ℝ)
        · have h1' : u.1 ≤ (1 + 3 * (0 : ℝ)) / 4 := by linarith
          have h2' : u.1 ≤ (1 / 2 : ℝ) := by linarith
          have h3' : 2 * u.1 ≤ (1 / 2 : ℝ) := by linarith
          rw [if_pos h1', dif_pos h2', dif_pos h3']
          congr 1; apply Subtype.ext
          rw [show 4 * u.1 / (1 + 3 * (0 : ℝ)) = 4 * u.1 by ring,
            clampI_val_eq (by linarith) (by linarith)]; ring
        · by_cases h2 : u.1 ≤ (1 / 2 : ℝ)
          · have h1' : ¬ (u.1 ≤ (1 + 3 * (0 : ℝ)) / 4) := by linarith
            have h2' : u.1 ≤ (2 + 2 * (0 : ℝ)) / 4 := by linarith
            have h3' : ¬ (2 * u.1 ≤ (1 / 2 : ℝ)) := by linarith
            rw [if_neg h1', if_pos h2', dif_pos h2, dif_neg h3']
            congr 1; apply Subtype.ext
            rw [show 4 * u.1 - (1 + 3 * (0 : ℝ)) = 4 * u.1 - 1 by ring,
              clampI_val_eq (by linarith) (by linarith)]; ring
          · have h1' : ¬ (u.1 ≤ (1 + 3 * (0 : ℝ)) / 4) := by linarith
            have h2' : ¬ (u.1 ≤ (2 + 2 * (0 : ℝ)) / 4) := by linarith
            rw [if_neg h1', if_neg h2', dif_neg h2]
            congr 1; apply Subtype.ext
            rw [clampI_val_eq (by linarith) (by linarith), unitInterval.coe_symm_eq]; change 2 * (1 - u.1) = 1 - (2 * u.1 - 1); ring
      map_one_left := fun γ => by
        change pfun (1, γ) = toP γ
        ext u
        change qfun (1, γ) u = toP γ u
        have hu0 : 0 ≤ u.1 := u.2.1
        have hu1 : u.1 ≤ 1 := u.2.2
        have hle : u.1 ≤ (1 + 3 * (1 : ℝ)) / 4 := by linarith
        simp only [qfun, Set.Icc.coe_one, if_pos hle]
        congr 1; apply Subtype.ext
        rw [show 4 * u.1 / (1 + 3 * (1 : ℝ)) = u.1 by ring, clampI_val_eq hu0 hu1] }
  let heq : ContinuousMap.HomotopyEquiv (LS X x₀) (LS X x₀) := {
    toFun := toF
    invFun := invF
    left_inv := ⟨{
      toFun := (hcancel ωp.symm).toFun
      continuous_toFun := (hcancel ωp.symm).continuous_toFun
      map_zero_left := fun γ => by
        have h := (hcancel ωp.symm).apply_zero γ
        simp only [Path.symm_symm, ContinuousMap.coe_mk] at h
        change (hcancel ωp.symm) (0, γ) = ofP ((toP (ofP ((toP γ).trans ωp.symm))).trans ωp)
        exact h
      map_one_left := fun γ => (hcancel ωp.symm).apply_one γ }⟩
    right_inv := ⟨hcancel ωp⟩ }
  let pathFun : I → Path x₀ x₀ := fun t => {
    toFun := fun u =>
      if u.1 ≤ (1 / 2 : ℝ) then
        ωp (clampI (2 * u.1 * (1 - t.1)))
      else
        ωp (clampI (2 * (1 - u.1) * (1 - t.1)))
    continuous_toFun := by
      refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
      · exact ωp.continuous.comp (continuous_clampI.comp
          ((continuous_const.mul continuous_subtype_val).mul continuous_const))
      · exact ωp.continuous.comp (continuous_clampI.comp
          ((continuous_const.mul (continuous_const.sub continuous_subtype_val)).mul continuous_const))
      · intro u hu
        have h : u.1 = 1 / 2 := hu
        rw [show 2 * u.1 * (1 - t.1) = 2 * (1 - u.1) * (1 - t.1) by rw [h]; ring]
    source' := by
      simp only [Set.Icc.coe_zero, if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_zero, zero_mul, clampI_eq_zero le_rfl, Path.source]
    target' := by
      simp only [Set.Icc.coe_one, if_neg (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2)),
        sub_self, mul_zero, zero_mul, clampI_eq_zero le_rfl, Path.source] }
  let pathToRefl : Path (toF ω) (ofP (Path.refl x₀)) := {
    toFun := fun t => ofP (pathFun t)
    continuous_toFun := continuous_toLS pathFun (by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      · exact ωp.continuous.comp (continuous_clampI.comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))
      · exact ωp.continuous.comp (continuous_clampI.comp
          ((continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))).mul
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))
      · intro p hp
        have h : p.2.1 = 1 / 2 := hp
        rw [show 2 * p.2.1 * (1 - p.1.1) = 2 * (1 - p.2.1) * (1 - p.1.1) by rw [h]; ring])
    source' := by
      change pathFun 0 = ωp.trans ωp.symm
      ext u
      have hu0 : 0 ≤ u.1 := u.2.1
      have hu1 : u.1 ≤ 1 := u.2.2
      change (if u.1 ≤ (1 / 2 : ℝ) then ωp (clampI (2 * u.1 * (1 - 0)))
        else ωp (clampI (2 * (1 - u.1) * (1 - 0)))) = ωp.trans ωp.symm u
      rw [Path.trans_apply]
      by_cases hu : u.1 ≤ (1 / 2 : ℝ)
      · rw [if_pos hu, dif_pos hu]
        congr 1; apply Subtype.ext
        rw [show 2 * u.1 * (1 - (0 : ℝ)) = 2 * u.1 by ring,
          clampI_val_eq (by linarith) (by linarith)]
      · rw [if_neg hu, dif_neg hu, Path.symm_apply]
        congr 1; apply Subtype.ext
        rw [show 2 * (1 - u.1) * (1 - (0 : ℝ)) = 2 * (1 - u.1) by ring,
          clampI_val_eq (by linarith) (by linarith)]
        change 2 * (1 - u.1) = 1 - (2 * u.1 - 1); ring
    target' := by
      change pathFun 1 = Path.refl x₀
      ext u
      change (if u.1 ≤ (1 / 2 : ℝ) then ωp (clampI (2 * u.1 * (1 - 1)))
        else ωp (clampI (2 * (1 - u.1) * (1 - 1)))) = x₀
      split_ifs <;> simp [clampI_eq_zero le_rfl, Path.source] }
  let eCat := FundamentalGroupoidFunctor.equivOfHomotopyEquiv heq
  let e1 : FundamentalGroup (LS X x₀) ω ≃* FundamentalGroup (LS X x₀) (toF ω) :=
    MulEquiv.ofBijective (eCat.functor.mapEnd (FundamentalGroupoid.mk ω))
      ⟨fun a b h => eCat.functor.map_injective h, fun b => eCat.functor.map_surjective b⟩
  let e2 : FundamentalGroup (LS X x₀) (toF ω) ≃*
      FundamentalGroup (LS X x₀) (ofP (Path.refl x₀)) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath pathToRefl
  let e := e1.trans e2
  apply e.injective
  rw [map_mul, map_mul, fundamentalGroup_LS_refl_comm]

end LoopSpaceProof

end OMA_mo_281125_proof

theorem OMA.solution : type_of% @OMA.S_mo_281125.main := by
  refine ⟨OMA_mo_281125_proof.conj_part,
    fun X _ x₀ ω α β => OMA_mo_281125_proof.fundamentalGroup_LS_comm x₀ ω α β, ?_⟩
  intro G _ BG _ b₀ X _ x₀ ⟨eG⟩ ⟨heq⟩ a b
  let eCat := FundamentalGroupoidFunctor.equivOfHomotopyEquiv heq
  let e1 : FundamentalGroup BG b₀ ≃*
      FundamentalGroup (OMA.S_mo_281125.LoopSpace X x₀) (heq.toFun b₀) :=
    MulEquiv.ofBijective (eCat.functor.mapEnd (FundamentalGroupoid.mk b₀))
      ⟨fun p q h => eCat.functor.map_injective h, fun q => eCat.functor.map_surjective q⟩
  let e := eG.symm.trans e1
  apply e.injective
  rw [map_mul, map_mul, OMA_mo_281125_proof.fundamentalGroup_LS_comm]
