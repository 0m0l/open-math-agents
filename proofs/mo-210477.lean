import OMAStatements.S_mo_210477
open Set Topology Filter
open OMA.S_mo_210477
namespace OMA.TorusProof

def splitLast (n : ℕ) (A : Type*) [TopologicalSpace A] :
    (Fin (n+1) → A) ≃ₜ ((Fin n → A) × A) where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv := by rintro ⟨x,t⟩; simp
  continuous_toFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply _)
  continuous_invFun := Continuous.finSnoc (A := fun _ : Fin (n+1) => A) continuous_fst continuous_snd

lemma normSnoc {n : ℕ} (x : Coordinates n) (t : ℝ) : ‖(Fin.snoc x t : Coordinates (n+1))‖ = max ‖x‖ |t| := by
  have h (r : ℝ) (hr : 0 ≤ r) : ‖(Fin.snoc x t : Coordinates (n+1))‖ ≤ r ↔ max ‖x‖ |t| ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr, max_le_iff, pi_norm_le_iff_of_nonneg hr]
    constructor
    · intro h
      exact ⟨fun i => by simpa using h i.castSucc, by simpa [Real.norm_eq_abs] using h (Fin.last n)⟩
    · rintro ⟨h,ht⟩ i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [Real.norm_eq_abs] using ht
      · simpa using h j
  exact le_antisymm ((h _ (le_trans (norm_nonneg _) (le_max_left _ _))).2 le_rfl) ((h _ (norm_nonneg _)).1 le_rfl)

lemma normSplit {n : ℕ} (x : Coordinates (n+1)) : ‖x‖ = max ‖Fin.init x‖ |x (Fin.last n)| := by
  simpa only [Fin.snoc_init_self] using normSnoc (Fin.init x) (x (Fin.last n))

noncomputable def rad (j : ℕ) : ℝ := (1 / 2) ^ j
lemma radpos (j : ℕ) : 0 < rad j := by unfold rad; positivity
lemma radle (j : ℕ) : rad j ≤ 1 := by unfold rad; exact pow_le_one₀ (by norm_num) (by norm_num)
lemma radstep (j : ℕ) : rad (j+1) = rad j / 2 := by unfold rad; rw [pow_succ]; ring

lemma sphereNorm {E : Type*} [NormedAddCommGroup E] (x : Metric.sphere (0 : E) 1) : ‖(x : E)‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using x.property

noncomputable def tube {n : ℕ} (r : ℝ) (hr : r ≤ 1) :
    {x : CubeSphere (n+1) // |x.val (Fin.last n)| < r} ≃ₜ (CubeSphere n × Ioo (-r) r) where
  toFun x := (⟨Fin.init x.val.val, by
      have h := sphereNorm x.val
      rw [normSplit] at h
      have ht := lt_of_lt_of_le x.property hr
      rw [Metric.mem_sphere, dist_zero_right]
      rcases max_choice ‖Fin.init x.val.val‖ |x.val.val (Fin.last n)| with hh | hh <;> linarith⟩,
    ⟨_, abs_lt.mp x.property⟩)
  invFun p := ⟨⟨Fin.snoc p.1.val p.2.val, by
      rw [Metric.mem_sphere, dist_zero_right, normSnoc, sphereNorm p.1, max_eq_left]
      exact le_trans (le_of_lt (abs_lt.mpr p.2.property)) hr⟩,
    by simpa only [Fin.snoc_last] using abs_lt.mpr p.2.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; exact Fin.snoc_init_self _
  right_inv p := by apply Prod.ext <;> apply Subtype.ext <;> simp
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact continuous_pi fun i => (continuous_apply i.castSucc).comp (continuous_subtype_val.comp continuous_subtype_val)
    · exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact Continuous.finSnoc (A := fun _ : Fin (n+1) => ℝ)
      (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)

def narrow {X : Type*} [TopologicalSpace X] {p q : X → Prop} (h : ∀ x, q x → p x) :
    {x // q x} ≃ₜ {x : {x // p x} // q x.val} where
  toFun x := ⟨⟨x.val, h _ x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def firstSub {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (p : A → Prop) :
    {x : A × B // p x.1} ≃ₜ ({a // p a} × B) where
  toFun x := (⟨x.val.1, x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val, x.2), x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

def secondSub {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (p : B → Prop) :
    {x : A × B // p x.2} ≃ₜ (A × {b // p b}) where
  toFun x := (x.val.1, ⟨x.val.2, x.property⟩)
  invFun x := ⟨(x.1, x.2.val), x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

lemma cw (j : ℕ) : Continuous (wall j) := by
  induction j with
  | zero => exact continuous_apply _
  | succ j ih =>
    exact ((ih.comp (continuous_pi fun i => continuous_apply i.castSucc)).abs.max (continuous_apply _).abs).sub continuous_const

abbrev Band (j : ℕ) := {x : CubeSphere (j+3) // |wall j x.val| < rad j}
abbrev BoxArea (j : ℕ) := {x : CubeSphere (j+4) // |wall j (Fin.init x.val)| < rad j ∧ |x.val (Fin.last (j+3))| < rad j}

noncomputable def block (j : ℕ) : BoxArea j ≃ₜ (Band j × Ioo (-rad j) (rad j)) :=
  (narrow (fun _ h => h.2)).trans <| ((tube (rad j) (radle j)).subtype
    (q := fun p => |wall j p.1.val| < rad j) (fun x => ⟨And.left, fun h => ⟨h,x.property⟩⟩)).trans <|
    firstSub (fun x : CubeSphere (j+3) => |wall j x.val| < rad j)

noncomputable def grid (r : ℝ) : (Ioo (-r) r × Ioo (-r) r) ≃ₜ {p : ℝ × ℝ // ‖p‖ < r} :=
  (Homeomorph.Set.prod (Ioo (-r) r) (Ioo (-r) r)).symm.trans <| Homeomorph.setCongr (by
    ext p
    change (p.1 ∈ Ioo (-r) r ∧ p.2 ∈ Ioo (-r) r) ↔ ‖p‖ < r
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, abs_lt, abs_lt]
    rfl)

lemma gridVal (r : ℝ) (p : Ioo (-r) r × Ioo (-r) r) : (grid r p).val = (p.1.val,p.2.val) := by rfl

section NormChange
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma imageNormPos (e : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) : 0 < ‖e x.val‖ := by
  have hx : x.val ≠ 0 := by intro h; have := sphereNorm x; simp [h] at this
  exact norm_pos_iff.mpr (by simpa using hx)

noncomputable def sphereFun (e : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) : Metric.sphere (0 : F) 1 :=
  ⟨‖e x.val‖⁻¹ • e x.val, by have h := imageNormPos e x; simp [norm_smul, h.ne']⟩

lemma sphereInv (e : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) : sphereFun e.symm (sphereFun e x) = x := by
  apply Subtype.ext
  have h := imageNormPos e x
  change ‖e.symm (‖e x.val‖⁻¹ • e x.val)‖⁻¹ • e.symm (‖e x.val‖⁻¹ • e x.val) = x.val
  rw [e.symm.map_smul, e.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), sphereNorm x,
      mul_one, inv_inv, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

lemma sphereCont (e : E ≃L[ℝ] F) : Continuous (sphereFun e) := by
  have hc : Continuous fun x : Metric.sphere (0 : E) 1 => e x.val := e.continuous.comp continuous_subtype_val
  exact ((hc.norm.inv₀ fun x => (imageNormPos e x).ne').smul hc).subtype_mk _

noncomputable def sphereChange (e : E ≃L[ℝ] F) : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 :=
  ⟨⟨sphereFun e, sphereFun e.symm, sphereInv e, sphereInv e.symm⟩, sphereCont e, sphereCont e.symm⟩
end NormChange

noncomputable def twoLinear : Coordinates 2 ≃L[ℝ] ℝ × ℝ :=
  (show Coordinates 2 ≃ₗ[ℝ] ℝ × ℝ from {
    toEquiv := (splitLast 1 ℝ).toEquiv.trans ((Equiv.funUnique (Fin 1) ℝ).prodCongr (Equiv.refl ℝ))
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }).toContinuousLinearEquiv

noncomputable def squareCircle : Metric.sphere (0 : ℝ × ℝ) 1 ≃ₜ Circle := sphereChange Complex.equivRealProdCLM.symm
noncomputable def cubeCircle : CubeSphere 2 ≃ₜ Circle := (sphereChange twoLinear).trans squareCircle

noncomputable def annulus (r : ℝ) :
    {p : ℝ × ℝ // |‖p‖ - r| < r} ≃ₜ (Metric.sphere (0 : ℝ × ℝ) 1 × Ioo (-r) r) where
  toFun x := (⟨‖x.val‖⁻¹ • x.val, by
      have hn : 0 < ‖x.val‖ := by have := (abs_lt.mp x.property).1; linarith
      simp [norm_smul, hn.ne']⟩, ⟨‖x.val‖ - r, abs_lt.mp x.property⟩)
  invFun p := ⟨(p.2.val+r) • p.1.val, by
    have hp : 0 < p.2.val + r := by have := p.2.property.1; change -r < p.2.val at this; linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, sphereNorm p.1, mul_one, add_sub_cancel_right]
    exact abs_lt.mpr p.2.property⟩
  left_inv x := by
    apply Subtype.ext
    have hn : 0 < ‖x.val‖ := by have := (abs_lt.mp x.property).1; linarith
    change (‖x.val‖ - r + r) • (‖x.val‖⁻¹ • x.val) = x.val
    rw [sub_add_cancel, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  right_inv p := by
    have hp : 0 < p.2.val + r := by have := p.2.property.1; change -r < p.2.val at this; linarith
    have hn : ‖(p.2.val+r) • p.1.val‖ = p.2.val+r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, sphereNorm p.1, mul_one]
    apply Prod.ext <;> apply Subtype.ext
    · change ‖(p.2.val+r) • p.1.val‖⁻¹ • ((p.2.val+r) • p.1.val) = p.1.val
      rw [hn, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    · change ‖(p.2.val+r) • p.1.val‖ - r = p.2.val
      rw [hn, add_sub_cancel_right]
  continuous_toFun := by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · have h : Continuous fun x : {p : ℝ × ℝ // |‖p‖ - r| < r} => ‖x.val‖⁻¹ := by
        apply continuous_subtype_val.norm.inv₀
        intro x
        have := (abs_lt.mp x.property).1
        exact ne_of_gt (by linarith)
      exact h.smul continuous_subtype_val
    · exact continuous_subtype_val.norm.sub continuous_const
  continuous_invFun := (((continuous_subtype_val.comp continuous_snd).add continuous_const).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

abbrev Tor (j : ℕ) := Fin (j+1) → Circle
abbrev Chart (j : ℕ) := Band j ≃ₜ Tor j × Ioo (-rad j) (rad j)

noncomputable def crossChart (j : ℕ) (e : Chart j) : BoxArea j ≃ₜ Tor j × {p : ℝ × ℝ // ‖p‖ < rad j} :=
  (block j).trans <| (e.prodCongr (Homeomorph.refl _)).trans <|
    (Homeomorph.prodAssoc _ _ _).trans <| (Homeomorph.refl _).prodCongr (grid _)

lemma crossWall (j : ℕ) (e : Chart j) (he : ∀ x, (e x).2.val = wall j x.val.val) (x : BoxArea j) :
    wall (j+1) x.val.val = ‖(crossChart j e x).2.val‖ - rad (j+1) := by
  let y := (block j x).1
  have h := he y
  change (e y).2.val = wall j (Fin.init x.val.val) at h
  change max |wall j (Fin.init x.val.val)| |x.val.val (Fin.last (j+3))| - rad (j+1) =
    ‖(grid (rad j) ((e y).2, ⟨_,abs_lt.mp x.property.2⟩)).val‖ - rad (j+1)
  rw [gridVal, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, h]

lemma insideBox (j : ℕ) (x : CubeSphere (j+4)) (h : wall (j+1) x.val < rad (j+1)) :
    |wall j (Fin.init x.val)| < rad j ∧ |x.val (Fin.last (j+3))| < rad j := by
  change max |wall j (Fin.init x.val)| |x.val (Fin.last (j+3))| - rad (j+1) < rad (j+1) at h
  rw [radstep] at h
  exact max_lt_iff.mp (by linarith)

lemma collars (j : ℕ) : ∃ e : Chart j, ∀ x, (e x).2.val = wall j x.val.val := by
  induction j with
  | zero =>
    let e := (tube (n := 2) (rad 0) (radle 0)).trans <|
      (cubeCircle.trans (Homeomorph.piUnique (fun _ : Fin 1 => Circle)).symm).prodCongr (Homeomorph.refl _)
    exact ⟨e, fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨e,he⟩ := ih
    let r := rad (j+1)
    let h := (narrow (p := fun x : CubeSphere (j+4) => _ ∧ _) (q := fun x => |wall (j+1) x.val| < r)
      (fun x hx => insideBox j x (abs_lt.mp hx).2)).trans <|
      (crossChart j e).subtype (q := fun p => |‖p.2.val‖ - r| < r) (fun x => by rw [crossWall j e he x])
    let i := (secondSub (A := Tor j) (B := {p : ℝ × ℝ // ‖p‖ < rad j}) (fun p => |‖p.val‖ - r| < r)).trans <|
      (Homeomorph.refl _).prodCongr (narrow (p := fun p : ℝ × ℝ => ‖p‖ < rad j)
        (q := fun p => |‖p‖ - r| < r) (fun p hp => by have h' := (abs_lt.mp hp).2; dsimp [r] at h'; rw [radstep j] at h'; linarith)).symm
    let a := (annulus r).trans (squareCircle.prodCongr (Homeomorph.refl _))
    let b := ((Homeomorph.refl (Tor j)).prodCongr a).trans <|
      (Homeomorph.prodAssoc _ _ _).symm.trans <| (splitLast (j+1) Circle).symm.prodCongr (Homeomorph.refl _)
    refine ⟨h.trans (i.trans b), ?_⟩
    intro x
    exact (crossWall j e he ⟨x.val, insideBox j x.val (abs_lt.mp x.property).2⟩).symm

noncomputable def ballDisc (r : ℝ) (hr : 0 < r) : {p : ℝ × ℝ // ‖p‖ < r} ≃ₜ Complex.UnitDisc := by
  let e : (ℝ × ℝ) ≃ₜ ℝ × ℝ :=
    { toFun := fun p => r⁻¹ • p, invFun := fun p => r • p
      left_inv := fun p => by change r • (r⁻¹ • p) = p; rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
      right_inv := fun p => by change r⁻¹ • (r • p) = p; rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
      continuous_toFun := (show Continuous fun _ : ℝ × ℝ => r⁻¹ from continuous_const).smul continuous_id
      continuous_invFun := (show Continuous fun _ : ℝ × ℝ => r from continuous_const).smul continuous_id }
  let h := e.subtype (p := fun p => ‖p‖ < r) (q := fun p => p ∈ Metric.ball (0 : ℝ × ℝ) 1) (fun p => by
    change ‖p‖ < r ↔ dist (r⁻¹ • p) 0 < 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← div_eq_inv_mul,div_lt_iff₀ hr,one_mul])
  exact h.trans ((Homeomorph.unitBall (E := ℝ × ℝ)).symm.trans (Complex.equivRealProdCLM.symm.toHomeomorph.trans (Homeomorph.unitBall (E := ℂ))))

lemma innerHomeo (j : ℕ) : Nonempty ({x : CubeSphere (j+4) // wall (j+1) x.val < 0} ≃ₜ Tor j × Complex.UnitDisc) := by
  obtain ⟨e,he⟩ := collars j
  let r := rad (j+1)
  refine ⟨(narrow (fun x hx => insideBox j x (lt_trans hx (radpos _)))).trans ?_⟩
  refine ((crossChart j e).subtype (q := fun p => ‖p.2.val‖ < r) (fun x => by rw [crossWall j e he x]; exact sub_neg)).trans ?_
  refine (secondSub (fun p : {p : ℝ × ℝ // ‖p‖ < rad j} => ‖p.val‖ < r)).trans ?_
  exact (Homeomorph.refl _).prodCongr ((narrow (p := fun p : ℝ × ℝ => ‖p‖ < rad j)
    (q := fun p => ‖p‖ < r) (fun _ h => lt_trans h (by dsimp [r]; rw [radstep]; linarith [radpos j]))).symm.trans (ballDisc r (radpos _)))

section Stitch
variable {X : Type*} [TopologicalSpace X]
variable {p q u v : X → Prop} [DecidablePred u]

noncomputable def patch (e : {x // p x ∧ u x} ≃ₜ {x // q x ∧ u x})
    (out : ∀ x, ¬ u x → p x → q x) (x : {x // p x}) : {x // q x} :=
  if h : u x.val then ⟨(e ⟨x.val,x.property,h⟩).val, (e ⟨x.val,x.property,h⟩).property.1⟩
  else ⟨x.val,out _ h x.property⟩

lemma patchInv (e : {x // p x ∧ u x} ≃ₜ {x // q x ∧ u x})
    (out : ∀ x, ¬ u x → p x → q x) (out' : ∀ x, ¬ u x → q x → p x)
    (x : {x // p x}) : patch e.symm out' (patch e out x) = x := by
  by_cases h : u x.val
  · let y := e ⟨x.val,x.property,h⟩
    have eh : patch e out x = ⟨y.val,y.property.1⟩ := by unfold patch; rw [dif_pos h]
    rw [eh, patch]
    have hy : u (⟨y.val,y.property.1⟩ : {x // q x}).val := y.property.2
    rw [dif_pos hy]
    have hy' : (⟨y.val,y.property.1,hy⟩ : {x // q x ∧ u x}) = y := Subtype.eta _ _
    change (⟨(e.symm ⟨y.val,y.property.1,hy⟩).val,_⟩ : {x // p x}) = x
    apply Subtype.ext
    change (e.symm ⟨y.val,y.property.1,hy⟩).val = x.val
    rw [hy', show y = e ⟨x.val,x.property,h⟩ from rfl, e.symm_apply_apply]
  · have eh : patch e out x = ⟨x.val,out _ h x.property⟩ := by unfold patch; rw [dif_neg h]
    rw [eh,patch]
    have hn : ¬ u (⟨x.val,out _ h x.property⟩ : {x // q x}).val := h
    rw [dif_neg hn]

lemma patchCont (e : {x // p x ∧ u x} ≃ₜ {x // q x ∧ u x})
    (out : ∀ x, ¬ u x → p x → q x)
    (hu : IsOpen {x | u x}) (hv : IsOpen {x | v x}) (cover : ∀ x, p x → u x ∨ v x)
    (fix : ∀ x : {x // p x ∧ u x}, v x.val → (e x).val = x.val) : Continuous (patch e out) := by
  have hc : Continuous fun x => (patch e out x).val := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases cover x.val x.property with hx | hx
    · let U : Set {x // p x} := {x | u x.val}
      have hU : IsOpen U := hu.preimage continuous_subtype_val
      have hc' : ContinuousOn (fun x => (patch e out x).val) U := by
        apply continuousOn_iff_continuous_domRestrict.mpr
        let i : U → {x // p x ∧ u x} := fun z => ⟨z.val.val,z.val.property,z.property⟩
        have hi : Continuous i := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        have hfun : U.domRestrict (fun x => (patch e out x).val) = fun z => (e (i z)).val := by
          funext z
          change (patch e out z.val).val = _
          have hz : u z.val.val := z.property
          rw [patch, dif_pos hz]
        rw [hfun]
        exact continuous_subtype_val.comp (e.continuous.comp hi)
      exact hc'.continuousAt (hU.mem_nhds hx)
    · have hV : IsOpen {x : {x // p x} | v x.val} := hv.preimage continuous_subtype_val
      apply continuous_subtype_val.continuousAt.congr_of_eventuallyEq
      filter_upwards [hV.mem_nhds hx] with y hy
      change (patch e out y).val = y.val
      unfold patch
      split
      · exact fix _ hy
      · rfl
  exact hc.subtype_mk _
end Stitch

noncomputable def bump (r : ℝ) (hr : 0 < r) : Ioo (-r) r ≃ₜ Ioo (0 : ℝ) r where
  toFun x := ⟨max x.val ((x.val+r)/3), by
    have hx := x.property
    change -r < x.val ∧ x.val < r at hx
    exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt hx.2 (by linarith)⟩⟩
  invFun x := ⟨min x.val (3*x.val-r), by
    have hx := x.property
    change 0 < x.val ∧ x.val < r at hx
    exact ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) hx.2⟩⟩
  left_inv x := by
    apply Subtype.ext
    change min (max x.val ((x.val+r)/3)) (3*max x.val ((x.val+r)/3)-r) = x.val
    by_cases h : x.val ≤ r/2
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith [lt_of_not_ge h]), min_eq_left (by linarith [lt_of_not_ge h])]
  right_inv x := by
    apply Subtype.ext
    change max (min x.val (3*x.val-r)) ((min x.val (3*x.val-r)+r)/3) = x.val
    by_cases h : x.val ≤ r/2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith [lt_of_not_ge h]), max_eq_left (by linarith [lt_of_not_ge h])]
  continuous_toFun := (continuous_subtype_val.max ((continuous_subtype_val.add continuous_const).div_const _)).subtype_mk _
  continuous_invFun := (continuous_subtype_val.min ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

def subIoo (r a : ℝ) (ha : -r ≤ a) : {t : Ioo (-r) r // a < t.val} ≃ₜ Ioo a r where
  toFun t := ⟨t.val.val,t.property,t.val.property.2⟩
  invFun t := ⟨⟨t.val,lt_of_le_of_lt ha t.property.1,t.property.2⟩,t.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

section Push
variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
variable {w : X → ℝ} {r : ℝ}

noncomputable def localChart (e : {x // |w x| < r} ≃ₜ T × Ioo (-r) r)
    (he : ∀ x, (e x).2.val = w x.val) (a : ℝ) (ha : -r ≤ a) : {x // a < w x ∧ w x < r} ≃ₜ T × Ioo a r :=
  (narrow (p := fun x => |w x| < r) (q := fun x => a < w x ∧ w x < r)
    (fun x h => abs_lt.mpr ⟨lt_of_le_of_lt ha h.1,h.2⟩)).trans <|
  (e.subtype (q := fun y => a < y.2.val) (fun x => by rw [he]; exact ⟨And.left,fun h => ⟨h,(abs_lt.mp x.property).2⟩⟩)).trans <|
  (secondSub (B := Ioo (-r) r) (A := T) (fun y => a < y.val)).trans <|
  (Homeomorph.refl T).prodCongr (subIoo r a ha)

lemma localChartVal (e : {x // |w x| < r} ≃ₜ T × Ioo (-r) r)
    (he : ∀ x, (e x).2.val = w x.val) (a : ℝ) (ha : -r ≤ a) (x : {x // a < w x ∧ w x < r}) :
    (localChart e he a ha x).2.val = w x.val := he ⟨x.val,abs_lt.mpr ⟨lt_of_le_of_lt ha x.property.1,x.property.2⟩⟩

noncomputable def push (e : {x // |w x| < r} ≃ₜ T × Ioo (-r) r)
    (he : ∀ x, (e x).2.val = w x.val) (hw : Continuous w) (hr : 0 < r) :
    {x // -r < w x} ≃ₜ {x // 0 < w x} := by
  let d := localChart e he (-r) le_rfl
  let t := localChart e he 0 (by linarith)
  let b := (Homeomorph.refl T).prodCongr (bump r hr)
  let f := (d.trans b).trans t.symm
  have out (x : X) (hx : ¬ w x < r) (_ : -r < w x) : 0 < w x := lt_of_lt_of_le hr (le_of_not_gt hx)
  have out' (x : X) (_ : ¬ w x < r) (hx : 0 < w x) : -r < w x := by linarith
  have hu : IsOpen {x | w x < r} := isOpen_lt hw continuous_const
  have hv : IsOpen {x | r/2 < w x} := isOpen_lt continuous_const hw
  have cover (x : X) : w x < r ∨ r/2 < w x := by by_cases h : w x < r; exact Or.inl h; exact Or.inr (by linarith [le_of_not_gt h])
  have fixAux (x : {x // -r < w x ∧ w x < r}) (y : {x // 0 < w x ∧ w x < r})
      (hxy : x.val = y.val) (hx : r/2 < w x.val) : f x = y := by
    apply t.injective
    change t (t.symm (b (d x))) = t y
    rw [t.apply_symm_apply]
    apply Prod.ext
    · change (d x).1 = (t y).1
      change (e ⟨x.val,_⟩).1 = (e ⟨y.val,_⟩).1
      exact congrArg (fun z => (e z).1) (Subtype.ext hxy)
    · apply Subtype.ext
      change max (d x).2.val (((d x).2.val+r)/3) = (t y).2.val
      rw [localChartVal,localChartVal,← hxy,max_eq_left (by linarith)]
  have fix (x : {x // -r < w x ∧ w x < r}) (hx : r/2 < w x.val) : (f x).val = x.val :=
    congrArg Subtype.val (fixAux x ⟨x.val,by linarith,x.property.2⟩ rfl hx)
  have fix' (y : {x // 0 < w x ∧ w x < r}) (hy : r/2 < w y.val) : (f.symm y).val = y.val := by
    let x : {x // -r < w x ∧ w x < r} := ⟨y.val,by linarith [y.property.1], y.property.2⟩
    have eq := fixAux x y rfl hy
    calc
      (f.symm y).val = (f.symm (f x)).val := congrArg (fun z => (f.symm z).val) eq.symm
      _ = x.val := by rw [f.symm_apply_apply]
  exact ⟨⟨patch f out,patch f.symm out',patchInv f out out',patchInv f.symm out' out⟩,
    patchCont f out hu hv (fun x _ => cover x) fix,
    patchCont f.symm out' hu hv (fun x _ => cover x) fix'⟩
end Push

section Double
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (P : E → Prop)

abbrev Cut (P : E → Prop) := {x : E // x ∈ Metric.closedBall 0 1 ∧ (‖x‖ = 1 → P x)}
abbrev Punct (P : E → Prop) := {p : E × ℝ // max ‖p.1‖ |p.2| = 1 ∧ (p.2 ≠ 0 ∨ P p.1)}

def glueRel (P : E → Prop) : Cut P ⊕ Cut P → Cut P ⊕ Cut P → Prop
  | Sum.inl x, Sum.inr y => x = y ∧ ‖x.val‖ = 1
  | _, _ => False

noncomputable def scale (s : ℝ) : ℝ := max s (1-s)
lemma scalePos (s : ℝ) : 0 < scale s := by
  have h : s ≤ scale s := le_max_left s (1-s)
  have h' : 1-s ≤ scale s := le_max_right s (1-s)
  linarith

noncomputable def hemi (c : ℝ) (hc : |c| = 1) (x : Cut P) : Punct P := by
  let a := scale ‖x.val‖
  have ha : 0 < a := scalePos _
  have hx : ‖x.val‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using x.property.1
  have h1 : ‖a⁻¹ • x.val‖ = a⁻¹ * ‖x.val‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  have h2 : |c * (a⁻¹ * (1-‖x.val‖))| = a⁻¹ * (1-‖x.val‖) := by
    rw [abs_mul, hc, one_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (by linarith))]
  refine ⟨(a⁻¹ • x.val, c * (a⁻¹ * (1-‖x.val‖))), ?_, ?_⟩
  · rw [h1,h2, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr ha.le)]
    exact inv_mul_cancel₀ ha.ne'
  · by_cases hz : c * (a⁻¹ * (1-‖x.val‖)) = 0
    · right
      have h := congrArg abs hz
      rw [h2, abs_zero] at h
      have hn : ‖x.val‖ = 1 := by
        rcases mul_eq_zero.mp h with h | h
        · simp [ha.ne'] at h
        · linarith
      have hax : a = 1 := by simp [a,scale,hn]
      simpa [hax] using x.property.2 hn
    · exact Or.inl hz

lemma hemiHeight (c : ℝ) (hc : |c| = 1) (x : Cut P) :
    |(hemi P c hc x).val.2| = (scale ‖x.val‖)⁻¹ * (1-‖x.val‖) := by
  have hx : ‖x.val‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using x.property.1
  change |c * ((scale ‖x.val‖)⁻¹ * (1-‖x.val‖))| = _
  rw [abs_mul, hc, one_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (scalePos _).le) (by linarith))]

noncomputable def back (p : Punct P) : E := (‖p.val.1‖ + |p.val.2|)⁻¹ • p.val.1

lemma backHemi (c : ℝ) (hc : |c| = 1) (x : Cut P) : back P (hemi P c hc x) = x.val := by
  let a := scale ‖x.val‖
  have ha : 0 < a := scalePos _
  have h1 : ‖(hemi P c hc x).val.1‖ = a⁻¹ * ‖x.val‖ := by
    change ‖a⁻¹ • x.val‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
  unfold back
  rw [h1, hemiHeight]
  change (a⁻¹ * ‖x.val‖ + a⁻¹ * (1-‖x.val‖))⁻¹ • (a⁻¹ • x.val) = x.val
  rw [← mul_add, show ‖x.val‖ + (1-‖x.val‖) = 1 by ring, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

lemma sumPos (p : Punct P) : 0 < ‖p.val.1‖ + |p.val.2| := by
  rcases max_choice ‖p.val.1‖ |p.val.2| with h | h
  · linarith [p.property.1, abs_nonneg p.val.2]
  · linarith [p.property.1, norm_nonneg p.val.1]

noncomputable def mkBack (p : Punct P) : Cut P := by
  let b := ‖p.val.1‖ + |p.val.2|
  have hb : 0 < b := sumPos P p
  have hn : ‖back P p‖ = ‖p.val.1‖ / b := by
    rw [back, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), div_eq_inv_mul]
  refine ⟨back P p, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, hn, div_le_one hb]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · intro h
    have h' : ‖p.val.1‖ = b := (div_eq_iff hb.ne').mp (hn.symm.trans h) |>.trans (one_mul b)
    have hz : p.val.2 = 0 := abs_eq_zero.mp (by dsimp [b] at h'; linarith)
    have h1 : b = 1 := by simpa [b,hz] using p.property.1
    have he : back P p = p.val.1 := by change b⁻¹ • p.val.1 = p.val.1; simp [h1]
    rw [he]
    exact p.property.2.resolve_left (not_not_intro hz)

lemma hemiBack (c : ℝ) (hc : |c| = 1) (p : Punct P) (hs : c * |p.val.2| = p.val.2) :
    hemi P c hc (mkBack P p) = p := by
  let b := ‖p.val.1‖ + |p.val.2|
  have hb : 0 < b := sumPos P p
  have hn : ‖back P p‖ = b⁻¹ * ‖p.val.1‖ := by
    rw [back, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
  have h1 : 1 - ‖back P p‖ = b⁻¹ * |p.val.2| := by
    rw [hn, sub_eq_iff_eq_add, ← mul_add, add_comm |p.val.2|]
    exact (inv_mul_cancel₀ hb.ne').symm
  have ha : scale ‖back P p‖ = b⁻¹ := by
    rw [scale, h1, hn, ← mul_max_of_nonneg _ _ (inv_nonneg.mpr hb.le), p.property.1, mul_one]
  apply Subtype.ext
  apply Prod.ext
  · change (scale ‖back P p‖)⁻¹ • (b⁻¹ • p.val.1) = p.val.1
    rw [ha, inv_inv, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  · change c * ((scale ‖back P p‖)⁻¹ * (1-‖back P p‖)) = p.val.2
    rw [ha, inv_inv, h1, ← mul_assoc b, mul_inv_cancel₀ hb.ne', one_mul, hs]

lemma hemiCont (c : ℝ) (hc : |c| = 1) : Continuous (hemi P c hc) := by
  have hn : Continuous fun x : Cut P => ‖x.val‖ := continuous_subtype_val.norm
  have ha : Continuous fun x : Cut P => (scale ‖x.val‖)⁻¹ :=
    (hn.max (continuous_const.sub hn)).inv₀ fun _ => (scalePos _).ne'
  exact ((ha.smul continuous_subtype_val).prodMk
    (continuous_const.mul (ha.mul (continuous_const.sub hn)))).subtype_mk _

lemma backCont : Continuous (mkBack P) := by
  have h₁ : Continuous fun p : Punct P => p.val.1 := continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous fun p : Punct P => p.val.2 := continuous_snd.comp continuous_subtype_val
  exact (((h₁.norm.add h₂.abs).inv₀ fun p => (sumPos P p).ne').smul h₁).subtype_mk _

lemma hemiClosed (c : ℝ) (hc : |c| = 1) : IsClosedMap (hemi P c hc) := by
  intro s hs
  have h : hemi P c hc '' s = {p | c * |p.val.2| = p.val.2} ∩ (mkBack P) ⁻¹' s := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hb : mkBack P (hemi P c hc x) = x := Subtype.ext (backHemi P c hc x)
      refine ⟨?_, ?_⟩
      · change c * |(hemi P c hc x).val.2| = _
        rw [hemiHeight]
        rfl
      · change mkBack P (hemi P c hc x) ∈ s
        rwa [hb]
    · rintro ⟨hp,hb⟩
      exact ⟨mkBack P p,hb,hemiBack P c hc p hp⟩
  rw [h]
  have h₂ : Continuous fun p : Punct P => p.val.2 := continuous_snd.comp continuous_subtype_val
  exact (isClosed_eq (continuous_const.mul h₂.abs) h₂).inter (hs.preimage (backCont P))

lemma sameHemi (x : Cut P) (hx : ‖x.val‖ = 1) : hemi P 1 (by norm_num) x = hemi P (-1) (by norm_num) x := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change 1 * ((scale ‖x.val‖)⁻¹ * (1-‖x.val‖)) = -1 * ((scale ‖x.val‖)⁻¹ * (1-‖x.val‖))
    simp [hx]

noncomputable def doubleMap : Quot (glueRel P) → Punct P :=
  Quot.lift (Sum.elim (hemi P 1 (by norm_num)) (hemi P (-1) (by norm_num))) (by
    intro a b hab
    cases a <;> cases b
    all_goals try exact False.elim hab
    rcases hab with ⟨rfl,h⟩
    exact sameHemi P _ h)

lemma doubleInj : Function.Injective (doubleMap P) := by
  have inj (c) (hc) : Function.Injective (hemi P c hc) := by
    intro a b h
    exact Subtype.ext (by rw [← backHemi P c hc a, ← backHemi P c hc b,h])
  have cross (a b : Cut P) (h : hemi P 1 (by norm_num) a = hemi P (-1) (by norm_num) b) :
      Quot.mk (glueRel P) (Sum.inl a) = Quot.mk (glueRel P) (Sum.inr b) := by
    have e : a = b := Subtype.ext (by rw [← backHemi P 1 (by norm_num) a, ← backHemi P (-1) (by norm_num) b,h])
    subst b
    apply Quot.sound
    refine ⟨rfl, ?_⟩
    have he := congrArg (fun p : Punct P => p.val.2) h
    let u := (scale ‖a.val‖)⁻¹ * (1-‖a.val‖)
    change 1 * u = -1 * u at he
    have hf : u = 0 := by linarith
    rcases mul_eq_zero.mp hf with hf | hf
    · exact False.elim ((inv_pos.mpr (scalePos _)).ne' hf)
    · linarith
  intro a b h
  induction a using Quot.ind with | mk a =>
  induction b using Quot.ind with | mk b =>
  cases a <;> cases b
  · exact congrArg (fun x => Quot.mk (glueRel P) (Sum.inl x)) (inj 1 (by norm_num) h)
  · exact cross _ _ h
  · exact (cross _ _ h.symm).symm
  · exact congrArg (fun x => Quot.mk (glueRel P) (Sum.inr x)) (inj (-1) (by norm_num) h)

noncomputable def doubleHomeo : Quot (glueRel P) ≃ₜ Punct P := by
  let f := doubleMap P
  have hf : Function.Surjective f := by
    intro p
    by_cases h : 0 ≤ p.val.2
    · exact ⟨Quot.mk _ (Sum.inl (mkBack P p)),hemiBack P 1 (by norm_num) p (by rw [abs_of_nonneg h,one_mul])⟩
    · exact ⟨Quot.mk _ (Sum.inr (mkBack P p)),hemiBack P (-1) (by norm_num) p (by rw [abs_of_neg (lt_of_not_ge h)]; ring)⟩
  have hsum : Continuous (Sum.elim (hemi P 1 (by norm_num)) (hemi P (-1) (by norm_num))) :=
    continuous_sum_dom.mpr ⟨hemiCont P 1 (by norm_num), hemiCont P (-1) (by norm_num)⟩
  have hc : Continuous f := continuous_quot_lift _ hsum
  have hcl : IsClosedMap f := by
    intro s hs
    have hh := isClosedMap_sumElim.mpr ⟨hemiClosed P 1 (by norm_num), hemiClosed P (-1) (by norm_num)⟩
    have he : f '' s = Sum.elim (hemi P 1 (by norm_num)) (hemi P (-1) (by norm_num)) '' (Quot.mk (glueRel P) ⁻¹' s) := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        induction q using Quot.ind with | mk x => exact ⟨x,hq,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨Quot.mk _ x,hx,rfl⟩
    rw [he]
    exact hh _ (hs.preimage continuous_quot_mk)
  exact (Equiv.ofBijective f ⟨doubleInj P,hf⟩).toHomeomorphOfContinuousClosed hc hcl

lemma cutConnected : ConnectedSpace (Cut P) := by
  let s : Set E := {x | x ∈ Metric.closedBall 0 1 ∧ (‖x‖ = 1 → P x)}
  have h0 : (0 : E) ∈ s := by simp [s]
  have hs : StarConvex ℝ (0 : E) s := by
    intro y hy a b ha hb hab
    rw [smul_zero,zero_add]
    by_cases h : b = 1
    · simpa [h] using hy
    · have hlt : b < 1 := by exact lt_of_le_of_ne (by linarith) h
      have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hy.1
      have hn : ‖b • y‖ < 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hb hy') hlt
      exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hn.le, fun he => False.elim (hn.ne he)⟩
  exact isConnected_iff_connectedSpace.mp (hs.isPathConnected h0).isConnected

lemma doubleConnected (x : Cut P) (hx : ‖x.val‖ = 1) : ConnectedSpace (Quot (glueRel P)) := by
  letI := cutConnected P
  let f : Cut P → Quot (glueRel P) := Quot.mk _ ∘ Sum.inl
  let g : Cut P → Quot (glueRel P) := Quot.mk _ ∘ Sum.inr
  have h₁ : IsConnected (range f) := isConnected_range (continuous_quot_mk.comp continuous_inl)
  have h₂ : IsConnected (range g) := isConnected_range (continuous_quot_mk.comp continuous_inr)
  have hi : (range f ∩ range g).Nonempty := ⟨f x,mem_range_self x,⟨x,(Quot.sound ⟨rfl,hx⟩).symm⟩⟩
  have hu : range f ∪ range g = univ := eq_univ_of_forall fun q => by
    induction q using Quot.ind with | mk a => cases a with
    | inl y => exact Or.inl (mem_range_self (f := f) y)
    | inr y => exact Or.inr (mem_range_self (f := g) y)
  exact connectedSpace_iff_univ.mpr (hu ▸ h₁.union hi h₂)
end Double

lemma seamEq (k : ℕ) : seamRel k = glueRel (fun x => wall k x ≠ 0) := by
  funext a b
  cases a <;> cases b <;> rfl

noncomputable def qCongr {X : Type*} [TopologicalSpace X] {r s : X → X → Prop} (h : r = s) : Quot r ≃ₜ Quot s := by
  subst s
  exact Homeomorph.refl _

lemma weakWall (k : ℕ) (x : Coordinates (k+4)) :
    -rad (k+1) < wall (k+1) x ↔ x (Fin.last (k+3)) ≠ 0 ∨ wall k (Fin.init x) ≠ 0 := by
  change -rad (k+1) < max |wall k (Fin.init x)| |x (Fin.last (k+3))| - rad (k+1) ↔ _
  rw [lt_sub_iff_add_lt, neg_add_cancel, lt_max_iff, abs_pos, abs_pos, or_comm]

noncomputable def punctCube (k : ℕ) : {x : CubeSphere (k+4) // -rad (k+1) < wall (k+1) x.val} ≃ₜ Exterior k := by
  let e := (splitLast (k+3) ℝ).subtype (p := fun x => x ∈ Metric.sphere (0 : Coordinates (k+4)) 1)
    (q := fun p => max ‖p.1‖ |p.2| = 1) (fun x => by
      change dist x 0 = 1 ↔ max ‖Fin.init x‖ |x (Fin.last (k+3))| = 1
      rw [dist_zero_right, normSplit])
  let h := e.subtype (q := fun p => p.val.2 ≠ 0 ∨ wall k p.val.1 ≠ 0) (fun x => weakWall k x.val)
  let t := narrow (p := fun p : Coordinates (k+3) × ℝ => max ‖p.1‖ |p.2| = 1)
    (q := fun p => max ‖p.1‖ |p.2| = 1 ∧ (p.2 ≠ 0 ∨ wall k p.1 ≠ 0)) (fun _ hp => hp.1)
  let c := Homeomorph.setCongr (show {p : {p : Coordinates (k+3) × ℝ // max ‖p.1‖ |p.2| = 1} |
      p.val.2 ≠ 0 ∨ wall k p.val.1 ≠ 0} = {p | max ‖p.val.1‖ |p.val.2| = 1 ∧ (p.val.2 ≠ 0 ∨ wall k p.val.1 ≠ 0)} from
    Set.ext fun p => ⟨fun h => ⟨p.property,h⟩,And.right⟩)
  exact h.trans (c.trans (t.symm.trans ((doubleHomeo (fun x => wall k x ≠ 0)).symm.trans (qCongr (seamEq k)).symm)))

lemma cutSeam (k : ℕ) : ∃ x : CutDisk k, ‖x.val‖ = 1 := by
  let z : Coordinates (k+3) := fun _ => 1
  have hn : ‖z‖ = 1 := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (by intro i; simp [z])
    · simpa [z] using norm_le_pi_norm z (Fin.last (k+2))
  have h : wall k z ≠ 0 := by
    cases k with
    | zero => change (1 : ℝ) ≠ 0; norm_num
    | succ j =>
      change max |wall j (Fin.init z)| |(1 : ℝ)| - rad (j+1) ≠ 0
      have hl := le_max_right |wall j (Fin.init z)| |(1 : ℝ)|
      rw [abs_one,radstep]
      rw [abs_one] at hl
      linarith [radle j]
  exact ⟨⟨z,by simp [Metric.mem_closedBall,dist_zero_right,hn],fun _ => h⟩,hn⟩

lemma outerHomeo (k : ℕ) : Nonempty ({x : CubeSphere (k+4) // 0 < wall (k+1) x.val} ≃ₜ Exterior k) := by
  obtain ⟨e,he⟩ := collars (k+1)
  have h : Continuous (fun x : CubeSphere (k+4) => wall (k+1) x.val) := (cw (k+1)).comp continuous_subtype_val
  exact ⟨(push e he h (radpos (k+1))).symm.trans (punctCube k)⟩

lemma exteriorConnected (k : ℕ) : ConnectedSpace (Exterior k) := by
  obtain ⟨x,hx⟩ := cutSeam k
  exact (qCongr (seamEq k)).connectedSpace_iff.mpr (doubleConnected (fun x => wall k x ≠ 0) x hx)

lemma parts (X : Type*) [TopologicalSpace X] (s t : Set X) (hu : s ∪ t = univ) (hd : Disjoint s t)
    (hs : IsOpen s) (ht : IsOpen t) [ConnectedSpace s] [ConnectedSpace t] :
    ∃ x y : X, connectedComponent x = s ∧ connectedComponent y = t := by
  have hc : sᶜ = t := by
    ext x
    have h : x ∈ s ∪ t := by rw [hu]; exact mem_univ x
    exact ⟨fun hn => h.resolve_left hn, fun hr hl => Set.disjoint_left.mp hd hl hr⟩
  have hs' : IsClopen s := ⟨isOpen_compl_iff.mp (hc ▸ ht), hs⟩
  have ht' : IsClopen t := hc ▸ hs'.compl
  obtain ⟨x⟩ := (inferInstance : Nonempty s)
  obtain ⟨y⟩ := (inferInstance : Nonempty t)
  exact ⟨x.val,y.val,subset_antisymm (hs'.connectedComponent_subset x.property)
    ((isPreconnected_iff_preconnectedSpace.mpr inferInstance).subset_connectedComponent x.property),
    subset_antisymm (ht'.connectedComponent_subset y.property)
    ((isPreconnected_iff_preconnectedSpace.mpr inferInstance).subset_connectedComponent y.property)⟩
end OMA.TorusProof

open OMA.TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_210477.main := by
  intro k K h
  obtain ⟨e,he⟩ := h
  obtain ⟨l⟩ := innerHomeo k
  obtain ⟨r⟩ := outerHomeo k
  let W := fun x : CubeSphere (k+4) => wall (k+1) x.val
  have hW : Continuous W := (cw _).comp continuous_subtype_val
  let D := e.symm.subtype (p := fun x => x ∈ Kᶜ) (q := fun x => W x ≠ 0) (fun x => by
    change x ∉ K ↔ e.symm x ∉ standardTorus (k+1)
    rw [← he]
    constructor
    · intro h hx
      exact h ⟨e.symm x,hx,e.apply_symm_apply x⟩
    · rintro h ⟨y,hy,hyx⟩
      exact h (by rw [← hyx,e.symm_apply_apply]; exact hy))
  let F : ↥(Kᶜ) → ℝ := fun x => W (D x).val
  let L : Set ↥(Kᶜ) := {x | F x < 0}
  let R : Set ↥(Kᶜ) := {x | 0 < F x}
  have hF : Continuous F := hW.comp (continuous_subtype_val.comp D.continuous)
  have hu : L ∪ R = univ := eq_univ_of_forall fun x => lt_or_gt_of_ne (D x).property
  have hd : Disjoint L R := Set.disjoint_left.mpr fun x h₁ h₂ => lt_asymm (show F x < 0 from h₁) h₂
  let l' : L ≃ₜ Tor k × Complex.UnitDisc :=
    (D.subtype (q := fun x => W x.val < 0) (fun _ => Iff.rfl)).trans
      ((narrow (p := fun x => W x ≠ 0) (q := fun x => W x < 0) (fun _ h => ne_of_lt h)).symm.trans l)
  let r' : R ≃ₜ Exterior k :=
    (D.subtype (q := fun x => 0 < W x.val) (fun _ => Iff.rfl)).trans
      ((narrow (p := fun x => W x ≠ 0) (q := fun x => 0 < W x) (fun _ h => ne_of_gt h)).symm.trans r)
  letI : ConnectedSpace Complex.UnitDisc := (Homeomorph.unitBall (E := ℂ)).connectedSpace_iff.mp inferInstance
  letI : ConnectedSpace L := l'.connectedSpace_iff.mpr inferInstance
  letI : ConnectedSpace R := r'.connectedSpace_iff.mpr (exteriorConnected k)
  obtain ⟨x,y,hx,hy⟩ := parts _ L R hu hd (isOpen_lt hF continuous_const) (isOpen_lt continuous_const hF)
  exact ⟨x,y,hx.symm ▸ hy.symm ▸ hd,hx.symm ▸ hy.symm ▸ hu,hx.symm ▸ ⟨l'⟩,hy.symm ▸ ⟨r'⟩⟩
