import OMAStatements.S_mo_211961
import Mathlib

-- Problem: mo-211961
-- Upstream: https://mathoverflow.net/questions/211961
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_211961
open OMA.S_mo_211961 Matrix
noncomputable section

lemma realdet {n : ℕ} (M : U n) : (realify n M.val).det = 1 := by
  let A := (M.val.map Complex.re).map Complex.ofReal
  let B := (M.val.map Complex.im).map Complex.ofReal
  let Iₙ : Matrix (Fin n) (Fin n) ℂ := 1
  let S := fromBlocks Iₙ (Complex.I • Iₙ) 0 Iₙ
  have hs : S.det = 1 := by simp [S, Iₙ]
  have hr : Complex.ofRealHom.mapMatrix (realify n M.val) = fromBlocks A (-B) B A := by
    ext i j : 1
    cases i <;> cases j <;> simp [realify, A, B, RingHom.mapMatrix_apply]
  have hp : A + Complex.I • B = M.val := by
    ext i j
    apply Complex.ext <;> simp [A, B]
  have hm : Complex.I • B + (starRingEnd ℂ).mapMatrix M.val = A := by
    ext i j
    apply Complex.ext <;> simp [A, B, RingHom.mapMatrix_apply]
  have he : S * fromBlocks A (-B) B A =
      fromBlocks M.val 0 B ((starRingEnd ℂ).mapMatrix M.val) * S := by
    simp only [S, fromBlocks_multiply, hm, Iₙ, one_mul, mul_one, zero_mul,
      mul_zero, zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, hp]
    rw [← hp, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_comm (-B)]
  apply Complex.ofReal_injective
  change Complex.ofRealHom _ = Complex.ofRealHom _
  rw [map_one, RingHom.map_det, hr, ← one_mul (fromBlocks A (-B) B A).det,
    ← hs, ← det_mul, he, det_mul, hs, mul_one, det_fromBlocks_zero₁₂, ← RingHom.map_det]
  exact (det_of_mem_unitary M.property).2

lemma stabdet {n : ℕ} (A : O n) : (stabMatrix n A.val).det = A.val.det := by
  let e : ((Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit)) ≃ (Fin (n+1) ⊕ Fin (n+1)) :=
    { toFun := Sum.elim (Sum.map Fin.castSucc Fin.castSucc)
        (Sum.map (fun _ => Fin.last n) (fun _ => Fin.last n))
      invFun := Sum.elim
        (fun i => Fin.lastCases (Sum.inr (.inl ())) (fun j => Sum.inl (.inl j)) i)
        (fun i => Fin.lastCases (Sum.inr (.inr ())) (fun j => Sum.inl (.inr j)) i)
      left_inv := by
        rintro ((i|i)|(_|_)) <;> simp
      right_inv := by
        rintro (i|i) <;> induction i using Fin.lastCases <;> simp }
  have h : (stabMatrix n A.val).submatrix e e =
      fromBlocks A.val 0 0 (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) := by
    ext i j
    rcases i with ((i|i)|(_|_)) <;> rcases j with ((j|j)|(_|_)) <;>
      simp [e, stabMatrix]
  rw [← det_submatrix_equiv_self e, h, det_fromBlocks_zero₂₁, det_one, mul_one]

lemma reflectDet {n : ℕ} (hn : 1 ≤ n) : ∃ A : O n, A.val.det = -1 := by
  let i : Fin n ⊕ Fin n := .inl ⟨0, hn⟩
  let d := fun j => if j = i then (-1 : ℝ) else 1
  have h : diagonal d ∈ Matrix.orthogonalGroup _ ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    have hd : (fun j => d j * d j) = fun _ => (1 : ℝ) := by
      funext j
      simp only [d]
      split <;> simp
    rw [hd, diagonal_one]
  exact ⟨⟨_, h⟩, by simp [det_diagonal, d]⟩

lemma separate {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (d : Y → ℝ) (hd : Continuous d) (hn : ∀ y, d y ≠ 0)
    (a b : X) (ha : d (f a) = -1) (hb : d (f b) = 1) :
    (∃ x y, ConnectedComponents.mk (f x) ≠ ConnectedComponents.mk (f y)) ∧
    (∀ y, ¬ ContinuousMap.Homotopic f (ContinuousMap.const X y)) := by
  have ne : ConnectedComponents.mk (f a) ≠ ConnectedComponents.mk (f b) := by
    intro h
    have hm : f b ∈ connectedComponent (f a) := by
      rw [ConnectedComponents.coe_eq_coe.mp h]
      exact mem_connectedComponent
    obtain ⟨z, _, hz⟩ := isPreconnected_connectedComponent.intermediate_value
      mem_connectedComponent hm hd.continuousOn (show (0 : ℝ) ∈ Set.Icc (d (f a)) (d (f b)) by
        simp [ha, hb])
    exact hn z hz
  refine ⟨⟨a,b,ne⟩, ?_⟩
  rintro y ⟨H⟩
  have eq (x : X) : ConnectedComponents.mk (f x) = ConnectedComponents.mk y := by
    let p : Path (f x) y := H.evalAt x
    apply ConnectedComponents.coe_eq_coe.mpr
    apply connectedComponent_eq
    exact (isPreconnected_range p.continuous).subset_connectedComponent
      ⟨0, p.source⟩ ⟨1, p.target⟩
  exact ne ((eq a).trans (eq b).symm)

lemma rightdet {n : ℕ} (A B : O n) (M : U n)
    (h : A.val * realify n M.val = B.val) : A.val.det = B.val.det := by
  rw [← h, det_mul, realdet, mul_one]

lemma nonzero {n : ℕ} (A : O n) : A.val.det ≠ 0 :=
  (Matrix.UnitaryGroup.det_isUnit A).ne_zero

open Quaternion

def qi : Quaternion ℝ := ⟨0,1,0,0⟩
def qj : Quaternion ℝ := ⟨0,0,1,0⟩

lemma rev {x : Quaternion ℝ} (h : x * star x = 1) : star x * x = 1 := by
  rwa [star_mul_self, ← self_mul_star]

lemma prodUnit {x y : Quaternion ℝ} (hx : x * star x = 1) (hy : y * star y = 1) :
    x * y * star (x * y) = 1 := by
  rw [star_mul, ← mul_assoc, mul_assoc x y, hy, mul_one, hx]

def hop (p : Sp1) : PureUnitQuat :=
  ⟨hopfVal p.val, by
    constructor
    · change (p.val * qi * star p.val).re = 0
      simp only [re_mul, imI_mul, imJ_mul, imK_mul]
      simp [qi]
      ring
    · have hi : qi * star qi = 1 := by ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star] <;> norm_num [qi]
      exact prodUnit (prodUnit p.property hi) (by rw [star_star]; exact rev p.property)⟩

lemma fiber (p q : Sp1) : hop p = hop q ↔ sp1Rel p q := by
  constructor
  · intro h
    have he : p.val * qi * star p.val = q.val * qi * star q.val :=
      congrArg Subtype.val h
    let u := star p.val * q.val
    have hc : qi * u = u * qi := by
      have hh := congrArg (fun z => star p.val * z * q.val) he
      simp only [← mul_assoc, rev p.property, one_mul] at hh
      rw [mul_assoc _ (star q.val), rev q.property, mul_one] at hh
      exact (mul_assoc _ _ _).symm.trans hh
    have hj := congrArg (fun z : Quaternion ℝ => z.imK) hc
    have hk := congrArg (fun z : Quaternion ℝ => z.imJ) hc
    simp only [imK_mul, imJ_mul] at hj hk
    simp [qi] at hj hk
    refine ⟨⟨u, prodUnit (by rw [star_star]; exact rev p.property) q.property,
      by linarith, by linarith⟩, ?_⟩
    change p.val * (star p.val * q.val) = q.val
    rw [← mul_assoc, p.property, one_mul]
  · rintro ⟨u, hu⟩
    have hc : u.val * qi = qi * u.val := by
      ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> simp [qi, u.property.2.1, u.property.2.2]
    apply Subtype.ext
    change p.val * qi * star p.val = q.val * qi * star q.val
    rw [← hu, star_mul, mul_assoc p.val u.val, hc, ← mul_assoc, ← mul_assoc,
      mul_assoc _ u.val, u.property.1, mul_one]

lemma unitNorm (x : Quaternion ℝ) : x * star x = 1 ↔ ‖x‖ = 1 := by
  rw [self_mul_star, ← Quaternion.coe_one, Quaternion.coe_inj, normSq_eq_norm_mul_self]
  constructor
  · intro h
    nlinarith [norm_nonneg x]
  · intro h
    rw [h, one_mul]

lemma ontoHop : Function.Surjective hop := by
  intro v
  have hv : star v.val = -v.val := by ext <;> simp [v.property.1]
  have hvv : v.val * v.val = -1 := by
    have h := v.property.2
    rw [hv, mul_neg, neg_eq_iff_eq_neg] at h
    exact h
  have ex : ∃ w : Quaternion ℝ, w ≠ 0 ∧ w * qi = v.val * w := by
    by_cases h : v.val + qi = 0
    · rw [eq_neg_of_add_eq_zero_left h]
      refine ⟨qj, ?_, ?_⟩
      · intro he
        have := congrArg (fun z : Quaternion ℝ => z.imJ) he
        norm_num [qj] at this
      · rw [neg_mul]
        ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul] <;> norm_num [qi, qj]
    · exact ⟨v.val + qi, h, by
        have hi : qi * qi = -1 := by ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> norm_num [qi]
        rw [add_mul, mul_add, hvv, hi, add_comm]⟩
  obtain ⟨w, hw, he⟩ := ex
  let x := ‖w‖⁻¹ • w
  have hx : x * star x = 1 := by
    rw [unitNorm, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  refine ⟨⟨x,hx⟩, Subtype.ext ?_⟩
  change x * qi * star x = v.val
  have hc : x * qi = v.val * x := by unfold x; rw [smul_mul_assoc, he, mul_smul_comm]
  rw [hc, mul_assoc, hx, mul_one]

lemma hopfHomeo :
    ∃ e : Sp1ModU1 ≃ₜ PureUnitQuat, ∀ q : Sp1, (e (sp1QuotMap q)).1 = hopfVal q.1 := by
  have : CompactSpace Sp1 := by
    apply isCompact_iff_compactSpace.mp
    have hs : {x : Quaternion ℝ | x * star x = 1} = Metric.sphere 0 1 := by
      ext x
      simp [unitNorm]
    change IsCompact {x : Quaternion ℝ | x * star x = 1}
    rw [hs]
    exact isCompact_sphere _ _
  have : CompactSpace Sp1ModU1 := by
    constructor
    have hr : Set.range sp1QuotMap = Set.univ :=
      Set.range_eq_univ.mpr (fun x => Quot.inductionOn x (fun p => ⟨p,rfl⟩))
    rw [← hr]
    exact isCompact_range sp1QuotMap.continuous
  have : T2Space PureUnitQuat := by unfold PureUnitQuat; infer_instance
  let f : Sp1ModU1 → PureUnitQuat := Quot.lift hop (fun p q => (fiber p q).mpr)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quot.inductionOn a ?_
      intro p
      refine Quot.inductionOn b ?_
      intro q h
      exact Quot.sound ((fiber p q).mp h)
    · intro v
      obtain ⟨p,hp⟩ := ontoHop v
      exact ⟨sp1QuotMap p,hp⟩
  let e := Equiv.ofBijective f hf
  have hc : Continuous e := by
    apply continuous_coinduced_dom.mpr
    change Continuous hop
    unfold hop hopfVal Sp1 PureUnitQuat
    fun_prop
  exact ⟨hc.homeoOfEquivCompactToT2, fun _ => rfl⟩

end
end OMA.Aux_mo_211961

open OMA.S_mo_211961 OMA.Aux_mo_211961

theorem OMA.solution : type_of% @OMA.S_mo_211961.main := by
  refine ⟨?_, ?_, hopfHomeo⟩
  · intro n hn
    obtain ⟨A,hA⟩ := reflectDet hn
    let d : OU n → ℝ := Quot.lift (fun B : O n => B.val.det)
      (fun B C ⟨M,h⟩ => rightdet B C M h)
    refine separate (quotMap n) d (continuous_coinduced_dom.mpr ?_) ?_ A 1 hA Matrix.det_one
    · exact (continuous_subtype_val (p := fun B => B ∈ Matrix.orthogonalGroup
        (Fin n ⊕ Fin n) ℝ)).matrix_det
    · exact fun y => Quot.inductionOn y (fun B => nonzero B)
  · obtain ⟨A,hA⟩ := reflectDet (n := 1) le_rfl
    let d : BottOU → ℝ := Quot.lift (fun B : Σ n, O n => B.2.val.det) (by
      intro x y h
      cases h with
      | step B C h => exact (stabdet B).symm.trans (congrArg Matrix.det h)
      | rightU B C M h => exact rightdet B C M h)
    refine separate bottQuotMap d (continuous_coinduced_dom.mpr ?_) ?_
      (Quot.mk stabRel ⟨1,A⟩) (Quot.mk stabRel ⟨1,1⟩) hA Matrix.det_one
    · apply continuous_sigma_iff.mpr
      intro n
      exact (continuous_subtype_val (p := fun B => B ∈ Matrix.orthogonalGroup
        (Fin n ⊕ Fin n) ℝ)).matrix_det
    · exact fun y => Quot.inductionOn y (fun B => nonzero B.2)
