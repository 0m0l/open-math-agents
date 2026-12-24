import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R2
import Mathlib

/-! Regularize the component path by contracting small homogeneous displacements and composing their angular isotopies. The unit-direction extension lemma comes from the merged R3 reduction. -/
-- Credit: @para1lel

open scoped ContDiff

namespace OMA.ConeNormalize
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def PosHom (f : E → E) : Prop := ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x

private theorem zero_of_hom {f : E → E} (h : PosHom f) : f 0 = 0 := by simpa using h 0 le_rfl 0

private theorem inv_hom (g : E ≃ E) (h : PosHom g) : PosHom g.symm := by
  intro r hr x
  apply g.injective
  rw [g.apply_symm_apply, h r hr, g.apply_symm_apply]

noncomputable def radial (g : E → E) (x : E) : E := (‖x‖ / ‖g x‖) • g x

private theorem nonzero {g : E ≃ E} (h : PosHom g) {x : E} (hx : x ≠ 0) : g x ≠ 0 := by
  intro hg
  exact hx (g.injective (hg.trans (zero_of_hom h).symm))

theorem radial_norm (g : E ≃ E) (h : PosHom g) (x : E) : ‖radial g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, radial]
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (nonzero h hx))]

private theorem leftInv (g : E ≃ E) (h : PosHom g) : Function.LeftInverse (radial g.symm) (radial g) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, radial]
  have hv : g.symm (radial g x) = (‖x‖ / ‖g x‖) • x := by
    rw [radial, inv_hom g h _ (div_nonneg (norm_nonneg _) (norm_nonneg _)), g.symm_apply_apply]
  change (‖radial g x‖ / ‖g.symm (radial g x)‖) • g.symm (radial g x) = x
  rw [radial_norm g h, hv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), smul_smul]
  have hscalar : ‖x‖ / (‖x‖ / ‖g x‖ * ‖x‖) * (‖x‖ / ‖g x‖) = 1 := by
    field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr (nonzero h hx)]
  rw [hscalar, one_smul]

noncomputable def equiv (g : E ≃ E) (h : PosHom g) : E ≃ E where
  toFun := radial g
  invFun := radial g.symm
  left_inv := leftInv g h
  right_inv := leftInv g.symm (inv_hom g h)

theorem radial_hom (g : E ≃ E) (h : PosHom g) : PosHom (radial g) := by
  intro r hr x
  by_cases hz : r = 0
  · simp [hz, radial]
  by_cases hx : x = 0
  · simp [hx, radial]
  simp only [radial, h r hr, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, smul_smul]
  congr 1
  field_simp [hz, norm_ne_zero_iff.mpr (nonzero h hx)]

theorem smooth_radial {G : ℝ → E ≃ E} (h : ∀ s, PosHom (G s)) {s : ℝ} {x : E} (hx : x ≠ 0)
    (hd : ContDiffAt ℝ ∞ (fun z : ℝ × E => G z.1 z.2) (s,x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => (equiv (G z.1) (h z.1)) z.2) (s,x) := by
  exact ((contDiffAt_snd.norm ℝ hx).div (hd.norm ℝ (nonzero (h s) hx))
    (norm_ne_zero_iff.mpr (nonzero (h s) hx))).smul hd

theorem smooth_radial_inv {G : ℝ → E ≃ E} (h : ∀ s, PosHom (G s)) {s : ℝ} {x : E} (hx : x ≠ 0)
    (hd : ContDiffAt ℝ ∞ (fun z : ℝ × E => (G z.1).symm z.2) (s,x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => (equiv (G z.1) (h z.1)).symm z.2) (s,x) :=
  smooth_radial (G := fun t => (G t).symm) (fun t => inv_hom (G t) (h t)) hx hd

end OMA.ConeNormalize

open Filter Set
open scoped NNReal Topology ContDiff

noncomputable section

namespace ConePerturb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : ℝ≥0} {t : E → E}

theorem valid_of_mem_Icc (hc : c < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |s| * (c : ℝ) < 1 := by
  rw [abs_of_nonneg hs.1]
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  calc
    s * (c : ℝ) ≤ 1 * (c : ℝ) := mul_le_mul_of_nonneg_right hs.2 c.coe_nonneg
    _ < 1 := by simpa using hc'

variable [CompleteSpace E]

omit [NormedSpace ℝ E] in
private theorem perturb_bijective {u : E → E} {k : ℝ≥0}
    (hu : LipschitzWith k u) (hk : k < 1) :
    Function.Bijective (fun x ↦ x + u x) := by
  have contract (y : E) : ContractingWith k (fun x ↦ y - u x) :=
    ⟨hk, by simpa using (LipschitzWith.const y : LipschitzWith 0 (fun _ : E ↦ y)).sub hu⟩
  have fixed_iff (y x : E) : Function.IsFixedPt (fun z ↦ y - u z) x ↔ x + u x = y := by
    change y - u x = x ↔ x + u x = y
    rw [sub_eq_iff_eq_add, eq_comm]
  constructor
  · intro x z hz
    exact (contract (z + u z)).fixedPoint_unique' ((fixed_iff _ _).2 hz)
      ((fixed_iff _ _).2 rfl)
  · intro y
    exact ⟨_, (fixed_iff _ _).1 (contract y).fixedPoint_isFixedPt⟩

omit [CompleteSpace E] in
private theorem scaled_lipschitz (hlip : LipschitzWith c (fun x ↦ t x - x)) (s : ℝ) :
    LipschitzWith (‖s‖₊ * c) (fun x ↦ s • (t x - x)) := by
  apply lipschitzWith_iff_norm_sub_le.2
  intro x y
  rw [← smul_sub, norm_smul, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((lipschitzWith_iff_norm_sub_le.1 hlip) x y) (norm_nonneg s)

/-- The perturbation of the identity, extended by the identity outside the open parameter set
where the perturbation is a contraction. -/
def G (hlip : LipschitzWith c (fun x ↦ t x - x)) (s : ℝ) : E ≃ E :=
  if hs : |s| * (c : ℝ) < 1 then
    Equiv.ofBijective (fun x ↦ x + s • (t x - x))
      (perturb_bijective (scaled_lipschitz hlip s) (by
        exact_mod_cast (show ((‖s‖₊ * c : ℝ≥0) : ℝ) < 1 by
          simpa [Real.norm_eq_abs] using hs)))
  else Equiv.refl E

theorem G_apply (hlip : LipschitzWith c (fun x ↦ t x - x)) {s : ℝ}
    (hs : |s| * (c : ℝ) < 1) (x : E) :
    G hlip s x = x + s • (t x - x) := by
  rw [G, dif_pos hs]
  rfl

theorem G_apply_of_mem_Icc (hlip : LipschitzWith c (fun x ↦ t x - x)) (hc : c < 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : E) :
    G hlip s x = x + s • (t x - x) :=
  G_apply hlip (valid_of_mem_Icc hc hs) x

@[simp] theorem G_zero (hlip : LipschitzWith c (fun x ↦ t x - x)) (hzero : t 0 = 0) (s : ℝ) :
    G hlip s 0 = 0 := by
  by_cases hs : |s| * (c : ℝ) < 1
  · simp [G_apply hlip hs, hzero]
  · simp [G, hs]

theorem G_smul (hlip : LipschitzWith c (fun x ↦ t x - x))
    (ht : ∀ (r : ℝ) (x : E), 0 < r → t (r • x) = r • t x)
    (s : ℝ) {r : ℝ} (hr : 0 < r) (x : E) :
    G hlip s (r • x) = r • G hlip s x := by
  by_cases hs : |s| * (c : ℝ) < 1
  · simp only [G_apply hlip hs, ht r x hr, ← smul_sub, smul_add]
    rw [smul_comm s r]
  · simp [G, hs]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem eventually_valid {p : ℝ × E} (hp : |p.1| * (c : ℝ) < 1) :
    ∀ᶠ q : ℝ × E in 𝓝 p, |q.1| * (c : ℝ) < 1 :=
  ((continuous_fst.abs.mul_const (c : ℝ)).continuousAt.eventually_lt continuousAt_const hp)

omit [CompleteSpace E] in
private theorem contDiffAt_formula (ht : ∀ x ≠ 0, ContDiffAt ℝ ∞ t x) {p : ℝ × E}
    (hx : p.2 ≠ 0) : ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ q.2 + q.1 • (t q.2 - q.2)) p := by
  have hsnd : ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ q.2) p := contDiff_snd.contDiffAt
  have hfst : ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ q.1) p := contDiff_fst.contDiffAt
  exact hsnd.add (hfst.smul (((ht p.2 hx).comp p hsnd).sub hsnd))

theorem contDiffAt_G (hlip : LipschitzWith c (fun x ↦ t x - x))
    (ht : ∀ x ≠ 0, ContDiffAt ℝ ∞ t x) {p : ℝ × E}
    (hp : |p.1| * (c : ℝ) < 1) (hx : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ G hlip q.1 q.2) p :=
  (contDiffAt_formula ht hx).congr_of_eventuallyEq
    ((eventually_valid hp).mono fun q hq ↦ G_apply hlip hq q.2)

private theorem exists_joint_derivative_equiv
    (hlip : LipschitzWith c (fun x ↦ t x - x))
    (ht : ∀ x ≠ 0, ContDiffAt ℝ ∞ t x) {p : ℝ × E}
    (hp : |p.1| * (c : ℝ) < 1) (hx : p.2 ≠ 0) :
    ∃ D : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt (fun q : ℝ × E ↦ (q.1, q.2 + q.1 • (t q.2 - q.2)))
        (D : (ℝ × E) →L[ℝ] (ℝ × E)) p := by
  let u : E → E := fun x ↦ t x - x
  let A := fderiv ℝ u p.2
  have hu : HasFDerivAt u A p.2 :=
    (((ht p.2 hx).sub contDiffAt_id).differentiableAt (by simp)).hasFDerivAt
  have hA : ‖A‖ ≤ (c : ℝ) := norm_fderiv_le_of_lipschitz ℝ hlip
  have hnorm : ‖-(p.1 • A)‖ < 1 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans_lt hp
  obtain ⟨v, hv⟩ := isUnit_one_sub_of_norm_lt_one hnorm
  let B := ContinuousLinearEquiv.unitsEquiv ℝ E v
  have hB (x : E) : B x = x + p.1 • A x := by
    change ContinuousLinearEquiv.unitsEquiv ℝ E v x = _
    rw [ContinuousLinearEquiv.unitsEquiv_apply, hv]
    simp
  let D := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd B
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (u p.2))
  refine ⟨D, ?_⟩
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  let P := ContinuousLinearMap.fst ℝ ℝ E
  let Q := ContinuousLinearMap.snd ℝ ℝ E
  have hD : (D : (ℝ × E) →L[ℝ] (ℝ × E)) =
      P.prod (Q + (p.1 • (A.comp Q) + P.smulRight (u p.2))) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [D, hB, P, Q, add_assoc]
  rw [hD]
  exact hfst.prodMk (hsnd.add (hfst.smul (hu.comp p hsnd)))

theorem contDiffAt_G_symm (hlip : LipschitzWith c (fun x ↦ t x - x)) (hzero : t 0 = 0)
    (ht : ∀ x ≠ 0, ContDiffAt ℝ ∞ t x) {p : ℝ × E}
    (hp : |p.1| * (c : ℝ) < 1) (hy : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ (G hlip q.1).symm q.2) p := by
  let a : ℝ × E := (p.1, (G hlip p.1).symm p.2)
  have ha : |a.1| * (c : ℝ) < 1 := hp
  have hx : a.2 ≠ 0 := by
    intro h
    apply hy
    have he := congrArg (G hlip p.1) h
    simpa [a, G_zero hlip hzero] using he
  let F : ℝ × E → ℝ × E := fun q ↦ (q.1, q.2 + q.1 • (t q.2 - q.2))
  have hFa : F a = p := by
    change (p.1, a.2 + p.1 • (t a.2 - a.2)) = p
    rw [← G_apply hlip hp]
    simp [a]
  have hf : ContDiffAt ℝ ∞ F a :=
    contDiff_fst.contDiffAt.prodMk (contDiffAt_formula ht hx)
  obtain ⟨D, hD⟩ := exists_joint_derivative_equiv hlip ht ha hx
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let I : ℝ × E → ℝ × E := fun q ↦ (q.1, (G hlip q.1).symm q.2)
  have hI : ∀ᶠ q in 𝓝 a, I (F q) = q := by
    filter_upwards [eventually_valid ha] with q hq
    change (q.1, (G hlip q.1).symm (q.2 + q.1 • (t q.2 - q.2))) = q
    rw [← G_apply hlip hq, Equiv.symm_apply_apply]
  have hIsmooth : ContDiffAt ℝ ∞ I (F a) :=
    (hf.to_localInverse hD hn).congr_of_eventuallyEq
      ((hf.hasStrictFDerivAt' hD hn).localInverse_unique hI)
  rw [hFa] at hIsmooth
  exact contDiff_snd.contDiffAt.comp p hIsmooth

theorem contDiffAt_G_of_mem_Icc (hlip : LipschitzWith c (fun x ↦ t x - x)) (hc : c < 1)
    (ht : ∀ x ≠ 0, ContDiffAt ℝ ∞ t x) {p : ℝ × E}
    (hp : p.1 ∈ Icc (0 : ℝ) 1) (hx : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ G hlip q.1 q.2) p :=
  contDiffAt_G hlip ht (valid_of_mem_Icc hc hp) hx

theorem contDiffAt_G_symm_of_mem_Icc (hlip : LipschitzWith c (fun x ↦ t x - x)) (hc : c < 1)
    (hzero : t 0 = 0) (ht : ∀ x ≠ 0, ContDiffAt ℝ ∞ t x) {p : ℝ × E}
    (hp : p.1 ∈ Icc (0 : ℝ) 1) (hy : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ (G hlip q.1).symm q.2) p :=
  contDiffAt_G_symm hlip hzero ht (valid_of_mem_Icc hc hp) hy

end ConePerturb
end

open Filter Set
open scoped ContDiff Convex NNReal Topology


namespace OMA.ConeDerivative

open OMA.ConeNormalize (PosHom)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : E → E} {K : ℝ≥0}

/-- The Fréchet derivative of a positively homogeneous map is constant along positive rays. -/
theorem fderiv_smul (hf : PosHom f) {r : ℝ} (hr : 0 < r) (x : E) :
    fderiv ℝ f (r • x) = fderiv ℝ f x := by
  let := invertibleOfNonzero hr.ne'
  have h : (fun y => f (r • y)) = r • f := funext (hf r hr.le)
  apply smul_right_injective (E →L[ℝ] E) hr.ne'
  change r • fderiv ℝ f (r • x) = r • fderiv ℝ f x
  rw [← fderiv_comp_smul, h, fderiv_const_smul_of_invertible]

/-- The derivative in the radial direction recovers the value of a homogeneous map. -/
theorem fderiv_apply_self (hf : PosHom f) {x : E} (hd : DifferentiableAt ℝ f x) :
    fderiv ℝ f x x = f x := by
  have hline : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h₁ : HasDerivAt (fun r : ℝ => f (r • x)) (fderiv ℝ f x x) 1 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hline (one_smul ℝ x).symm
  have h₂ : HasDerivAt (fun r : ℝ => f (r • x)) (f x) 1 := by
    have hlinear : HasDerivAt (fun r : ℝ => r • f x) (f x) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (f x)
    apply hlinear.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact hf r hr.le x
  exact h₁.deriv.symm.trans h₂.deriv

/-- An operator-norm bound on the unit sphere gives the same global Lipschitz bound. -/
theorem lipschitzWith_of_norm_fderiv_le (hf : PosHom f)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ f x)
    (hK : ∀ x, ‖x‖ = 1 → ‖fderiv ℝ f x‖ ≤ (K : ℝ)) : LipschitzWith K f := by
  have hderiv (x : E) (hx : x ≠ 0) : ‖fderiv ℝ f x‖ ≤ (K : ℝ) := by
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    rw [← fderiv_smul hf (inv_pos.mpr hn) x]
    exact hK _ hu
  have hzero : f 0 = 0 := by simpa using hf 0 le_rfl 0
  have hradial (x : E) : ‖f x‖ ≤ (K : ℝ) * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx, hzero]
    · rw [← fderiv_apply_self hf (hd x hx)]
      exact ((fderiv ℝ f x).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hderiv x hx) (norm_nonneg x))
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  by_cases hz : (0 : E) ∈ segment ℝ x y
  · calc
      dist (f x) (f y) ≤ dist (f x) 0 + dist 0 (f y) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist x 0 + (K : ℝ) * dist 0 y := by
        simpa only [dist_zero_right, dist_zero_left] using add_le_add (hradial x) (hradial y)
      _ = (K : ℝ) * dist x y := by
        rw [← mul_add, dist_add_dist_of_mem_segment hz]
  · rw [dist_eq_norm, dist_eq_norm]
    exact (convex_segment (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz' => hd z (fun h => hz (h ▸ hz')))
      (fun z hz' => hderiv z (fun h => hz (h ▸ hz')))
      (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

/-- The sphere derivative bound is also necessary, so the Lipschitz estimate is sharp. -/
theorem lipschitzWith_iff_norm_fderiv_le (hf : PosHom f)
    (hd : ∀ x ≠ 0, DifferentiableAt ℝ f x) :
    LipschitzWith K f ↔ ∀ x, ‖x‖ = 1 → ‖fderiv ℝ f x‖ ≤ (K : ℝ) :=
  ⟨fun h _x _hx => norm_fderiv_le_of_lipschitz ℝ h, lipschitzWith_of_norm_fderiv_le hf hd⟩

/-- Uniform closeness of the derivatives on the unit sphere controls the global Lipschitz
constant of the difference of two homogeneous maps. -/
theorem lipschitzWith_sub_of_norm_fderiv_sub_le (hf : PosHom f) (hg : PosHom g)
    (hdf : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hdg : ∀ x ≠ 0, DifferentiableAt ℝ g x)
    (hK : ∀ x, ‖x‖ = 1 → ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ (K : ℝ)) :
    LipschitzWith K (fun x => f x - g x) := by
  apply lipschitzWith_of_norm_fderiv_le
    (fun r hr x => by
      change f (r • x) - g (r • x) = r • (f x - g x)
      rw [hf r hr, hg r hr, smul_sub])
    (fun x hx => (hdf x hx).sub (hdg x hx))
  intro x hx
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [(hdf x hx₀).hasFDerivAt.sub (hdg x hx₀).hasFDerivAt |>.fderiv]
  exact hK x hx

/-- A family with jointly continuous spatial derivatives is locally continuous in the
Lipschitz seminorm when the unit sphere is compact. -/
theorem eventually_lipschitzWith_sub {P : Type*} [TopologicalSpace P]
    {F : P → E → E} {p₀ : P} (hK : 0 < K)
    (hs : IsCompact (Metric.sphere (0 : E) 1))
    (hh : ∀ p, PosHom (F p))
    (hd : ∀ p x, x ≠ 0 → DifferentiableAt ℝ (F p) x)
    (hc : ∀ x, ‖x‖ = 1 → ContinuousAt (fun z : P × E => fderiv ℝ (F z.1) z.2) (p₀, x)) :
    ∀ᶠ p in 𝓝 p₀, LipschitzWith K (fun x => F p x - F p₀ x) := by
  have hu : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ Metric.sphere (0 : E) 1,
      ‖fderiv ℝ (F p) x - fderiv ℝ (F p₀) x‖ < (K : ℝ) := by
    apply hs.eventually_forall_of_forall_eventually
    intro x hx
    have hc₀ := hc x (by simpa [Metric.mem_sphere] using hx)
    have hfixed : ContinuousAt (fun z : P × E => fderiv ℝ (F p₀) z.2) (p₀, x) :=
      hc₀.comp_of_eq (continuous_const.prodMk continuous_snd).continuousAt rfl
    exact (hc₀.sub hfixed).norm.eventually_lt continuousAt_const (by simpa using hK)
  filter_upwards [hu] with p hp
  exact lipschitzWith_sub_of_norm_fderiv_sub_le (hh p) (hh p₀) (hd p) (hd p₀)
    (fun x hx => (hp x (by simpa [Metric.mem_sphere] using hx)).le)

/-- Joint `C¹` regularity away from the origin implies local Lipschitz closeness of the slices. -/
theorem eventually_lipschitzWith_sub_of_contDiffAt {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → E → E} {p₀ : P} (hK : 0 < K)
    (hs : IsCompact (Metric.sphere (0 : E) 1))
    (hh : ∀ p, PosHom (F p))
    (hc : ∀ p x, x ≠ 0 → ContDiffAt ℝ 1 (fun z : P × E => F z.1 z.2) (p, x)) :
    ∀ᶠ p in 𝓝 p₀, LipschitzWith K (fun x => F p x - F p₀ x) := by
  let G (z : P × E) := F z.1 z.2
  let L := ContinuousLinearMap.inr ℝ P E
  have hslice (p : P) (x : E) (hx : x ≠ 0) :
      HasFDerivAt (F p) ((fderiv ℝ G (p, x)).comp L) x := by
    have hparam : HasFDerivAt (fun y : E => (p, y)) L x :=
      (hasFDerivAt_const p x).prodMk (hasFDerivAt_id x)
    exact ((hc p x hx).differentiableAt one_ne_zero).hasFDerivAt.comp x hparam
  refine eventually_lipschitzWith_sub hK hs hh (fun p x hx => (hslice p x hx).differentiableAt) ?_
  intro x hx
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hcont : ContinuousAt (fun z : P × E => (fderiv ℝ G z).comp L) (p₀, x) :=
    ((hc p₀ x hx₀).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  apply hcont.congr_of_eventuallyEq
  have hnonzero : ∀ᶠ z : P × E in 𝓝 (p₀, x), z.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually_ne hx₀
  exact hnonzero.mono fun z hz => (hslice z.1 z.2 hz).fderiv

end OMA.ConeDerivative

/-! Angular isotopies of homogeneous permutations and their restriction to unit directions. -/


open Set
open scoped ContDiff

namespace OMA.ConeAngularProduct

open ConeNormalize
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positively homogeneous family that preserves norms on the parameter interval and
is jointly smooth there, in both directions, away from the origin. -/
structure IsAngularPath (A : ℝ → Equiv.Perm E) : Prop where
  hom : ∀ s, PosHom (A s)
  norm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ‖A s x‖ = ‖x‖
  smooth : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ≠ 0 →
    ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s, x) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s, x)

namespace IsAngularPath

variable {A B : ℝ → Equiv.Perm E}

protected theorem const (a : E ≃ₗᵢ[ℝ] E) : IsAngularPath (fun _ => a.toEquiv) where
  hom := fun _ r _ x => a.map_smul r x
  norm := fun _ _ => a.norm_map
  smooth := fun _ _ _ _ =>
    ⟨a.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ contDiffAt_snd,
      a.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ contDiffAt_snd⟩

theorem norm_symm (hA : IsAngularPath A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : E) :
    ‖(A s).symm x‖ = ‖x‖ := by
  simpa only [Equiv.apply_symm_apply] using (hA.norm s hs ((A s).symm x)).symm

protected theorem symm (hA : IsAngularPath A) : IsAngularPath (fun s => (A s).symm) where
  hom := fun s => inverse_positive_homogeneous (A s) (hA.hom s)
  norm := fun _ hs => hA.norm_symm hs
  smooth := fun s hs x hx => (hA.smooth s hs x hx).symm

protected theorem trans (hA : IsAngularPath A) (hB : IsAngularPath B) :
    IsAngularPath (fun s => (A s).trans (B s)) where
  hom := by
    intro s r hr x
    change B s (A s (r • x)) = r • B s (A s x)
    rw [hA.hom s r hr, hB.hom s r hr]
  norm := fun s hs x => (hB.norm s hs (A s x)).trans (hA.norm s hs x)
  smooth := by
    intro s hs x hx
    have hAx : A s x ≠ 0 := norm_ne_zero_iff.mp <| by
      rw [hA.norm s hs x]
      exact norm_ne_zero_iff.mpr hx
    have hBx : (B s).symm x ≠ 0 := norm_ne_zero_iff.mp <| by
      rw [hB.norm_symm hs x]
      exact norm_ne_zero_iff.mpr hx
    exact ⟨(hB.smooth s hs (A s x) hAx).1.comp
        (f := fun z : ℝ × E => (z.1, A z.1 z.2)) (s, x)
        (contDiffAt_fst.prodMk (hA.smooth s hs x hx).1),
      (hA.smooth s hs ((B s).symm x) hBx).2.comp
        (f := fun z : ℝ × E => (z.1, (B z.1).symm z.2)) (s, x)
        (contDiffAt_fst.prodMk (hB.smooth s hs x hx).2)⟩

end IsAngularPath

/-- A permutation that can be joined to a linear isometry by an angular isotopy. -/
def HasAngularIsotopy (t : Equiv.Perm E) : Prop :=
  ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → Equiv.Perm E), IsAngularPath A ∧ A 0 = a.toEquiv ∧ A 1 = t

namespace HasAngularIsotopy

variable {t u : Equiv.Perm E}

theorem of_linearIsometry (a : E ≃ₗᵢ[ℝ] E) : HasAngularIsotopy a.toEquiv :=
  ⟨a, fun _ => a.toEquiv, IsAngularPath.const a, rfl, rfl⟩

protected theorem trans (ht : HasAngularIsotopy t) (hu : HasAngularIsotopy u) :
    HasAngularIsotopy (t.trans u) := by
  obtain ⟨a, A, hA, hA0, hA1⟩ := ht
  obtain ⟨b, B, hB, hB0, hB1⟩ := hu
  exact ⟨a.trans b, fun s => (A s).trans (B s), hA.trans hB,
    congrArg₂ Equiv.trans hA0 hB0, congrArg₂ Equiv.trans hA1 hB1⟩

protected theorem symm (ht : HasAngularIsotopy t) : HasAngularIsotopy t.symm := by
  obtain ⟨a, A, hA, hA0, hA1⟩ := ht
  exact ⟨a.symm, fun s => (A s).symm, hA.symm, congrArg Equiv.symm hA0, congrArg Equiv.symm hA1⟩

end HasAngularIsotopy

/-- The subgroup of permutations admitting an angular isotopy from a linear isometry. -/
def angularSubgroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subgroup (Equiv.Perm E) where
  carrier := {t | HasAngularIsotopy t}
  one_mem' := HasAngularIsotopy.of_linearIsometry (LinearIsometryEquiv.refl ℝ E)
  mul_mem' := fun ht hu => hu.trans ht
  inv_mem' := fun ht => ht.symm

@[simp] theorem mem_angularSubgroup {t : Equiv.Perm E} :
    t ∈ angularSubgroup E ↔ HasAngularIsotopy t := Iff.rfl

theorem mem_of_linearIsometry (a : E ≃ₗᵢ[ℝ] E) : a.toEquiv ∈ angularSubgroup E :=
  HasAngularIsotopy.of_linearIsometry a

theorem mem_of_isotopy {t : Equiv.Perm E} (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → Equiv.Perm E)
    (hA : IsAngularPath A) (hzero : A 0 = a.toEquiv) (hone : A 1 = t) :
    t ∈ angularSubgroup E :=
  ⟨a, A, hA, hzero, hone⟩

/-- The angular isotopy conclusion of `H3`, expressed on the unit sphere. -/
abbrev SphereIsotopy (t : E → E) : Prop :=
  ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
    (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
    (∀ u, ‖u‖ = 1 → A 0 u = a u ∧ A 1 u = t u) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 →
      ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s, u) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s, u))

theorem sphere_isotopy_of_mem {t : Equiv.Perm E} (ht : t ∈ angularSubgroup E) :
    SphereIsotopy t := by
  obtain ⟨a, A, hA, hzero, hone⟩ := mem_angularSubgroup.mp ht
  refine ⟨a, A, hA.hom, ?_, ?_, ?_⟩
  · intro s hs u hu
    exact (hA.norm s hs u).trans hu
  · intro u _
    exact ⟨congrArg (fun e : Equiv.Perm E => e u) hzero,
      congrArg (fun e : Equiv.Perm E => e u) hone⟩
  · intro s hs u hu
    exact hA.smooth s hs u (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))

/-- Restriction of subgroup membership to the literal conclusion of `H3`. -/
theorem h3_of_mem (t : E ≃ₜ E) (ht : t.toEquiv ∈ angularSubgroup E) : SphereIsotopy t :=
  sphere_isotopy_of_mem ht

end OMA.ConeAngularProduct

/-! Smooth radial fillings for twists with small displacement on the unit sphere. -/

namespace OMA.ConeSmallFilling
open Set ConeNormalize ConePerturb
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3
open scoped ContDiff NNReal Manifold

/-- Small Lipschitz displacement gives a smooth angular path from the identity. -/
theorem path_of_lipschitz {n : ℕ} (t : (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n))) (hh : PosHom t)
    (hn : ∀ x, ‖t x‖ = ‖x‖) (hs : ∀ u, ‖u‖ = 1 → ContDiffAt ℝ ∞ t u)
    {c : ℝ≥0} (hc : c < 1) (hlip : LipschitzWith c (fun x => t x - x)) :
    ∃ A : ℝ → Equiv.Perm ((EuclideanSpace ℝ (Fin n))), (∀ s, PosHom (A s)) ∧
      (∀ x, A 0 x = x) ∧ (∀ x, A 1 x = t x) ∧ (∀ s, ∀ x, ‖A s x‖ = ‖x‖) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ x, x ≠ 0 →
        ContDiffAt ℝ ∞ (fun z : ℝ × (EuclideanSpace ℝ (Fin n)) => A z.1 z.2) (s,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × (EuclideanSpace ℝ (Fin n)) => (A z.1).symm z.2) (s,x)) := by
  have hz : t 0 = 0 := by simpa using hh 0 le_rfl 0
  have hG (s : ℝ) : PosHom (G hlip s) := by
    intro r hr x
    rcases hr.eq_or_lt with h | h
    · simp [← h, G_zero hlip hz]
    · exact G_smul hlip (fun r x hr => hh r hr.le x) s h x
  let A := fun s => ConeNormalize.equiv (G hlip s) (hG s)
  have endpoint (s : ℝ) (h : ∀ x, ‖G hlip s x‖ = ‖x‖) (x : (EuclideanSpace ℝ (Fin n))) : A s x = G hlip s x := by
    change (‖x‖ / ‖G hlip s x‖) • G hlip s x = _
    by_cases hx : x = 0
    · simp [hx, G_zero hlip hz]
    · rw [h, div_self (norm_ne_zero_iff.mpr hx), one_smul]
  have h0 (x : (EuclideanSpace ℝ (Fin n))) : G hlip 0 x = x := by simp [G_apply_of_mem_Icc hlip hc (by constructor <;> norm_num : (0:ℝ) ∈ Icc 0 1)]
  have h1 (x : (EuclideanSpace ℝ (Fin n))) : G hlip 1 x = t x := by simp [G_apply_of_mem_Icc hlip hc (by constructor <;> norm_num : (1:ℝ) ∈ Icc 0 1)]
  have ht (x : (EuclideanSpace ℝ (Fin n))) (hx : x ≠ 0) : ContDiffAt ℝ ∞ t x := by
    have h := jointly_smooth_of_unit_directions (fun _ z => t z) (fun _ => hh) 0
      (fun u hu => (hs u hu).comp (0,u) contDiffAt_snd) hx
    exact h.comp x (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨A, fun s => radial_hom (G hlip s) (hG s),
    (fun x => (endpoint 0 (fun y => by rw [h0]) x).trans (h0 x)),
    (fun x => (endpoint 1 (fun y => by rw [h1, hn]) x).trans (h1 x)),
    (fun s x => radial_norm (G hlip s) (hG s) x), ?_⟩
  intro s hs' x hx
  exact ⟨smooth_radial hG hx (contDiffAt_G_of_mem_Icc hlip hc ht hs' hx),
    smooth_radial_inv hG hx (contDiffAt_G_symm_of_mem_Icc hlip hc hz ht hs' hx)⟩

end OMA.ConeSmallFilling

namespace OMA.ConeComponent
open Filter Set
open scoped Topology

/-- A family whose nearby increments belong to a subgroup stays in a single right coset. -/
theorem mem_of_local_increments {P G : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    [Group G] (S : Subgroup G) (f : P → G)
    (h : ∀ p, ∀ᶠ q in 𝓝 p, f q * (f p)⁻¹ ∈ S) {p₀ : P} (h₀ : f p₀ ∈ S) (p : P) : f p ∈ S := by
  let U : Set P := {q | f q ∈ S}
  have he (x : P) : ∀ᶠ q in 𝓝 x, (f q ∈ S ↔ f x ∈ S) := by
    filter_upwards [h x] with q hq
    constructor
    · intro m
      simpa only [mul_inv_rev, inv_inv, inv_mul_cancel_right] using S.mul_mem (S.inv_mem hq) m
    · intro m
      simpa only [inv_mul_cancel_right] using S.mul_mem hq m
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx => (he x).mono fun _ e => e.mpr hx
  have hc : IsOpen Uᶜ := isOpen_iff_mem_nhds.mpr fun x hx => (he x).mono fun _ e => mt e.mp hx
  exact (show p ∈ U from (IsClopen.eq_univ ⟨isOpen_compl_iff.mp hc, ho⟩ ⟨p₀,h₀⟩) ▸ mem_univ p)

end OMA.ConeComponent

/-! Regularization of connected families of smooth homogeneous sphere maps. -/

namespace OMA.ConeRegularize
open Set Filter Metric ConeNormalize ConeAngularProduct ConeDerivative ConeSmallFilling ConeComponent
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3
open scoped ContDiff NNReal Topology

/-- Joint continuity of the spatial derivative suffices. No parameter derivative is assumed. -/
theorem regularize {P : Type*} [TopologicalSpace P] [PreconnectedSpace P] {n : ℕ}
    (T : P → (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n))) (hh : ∀ p, PosHom (T p)) (hn : ∀ p x, ‖T p x‖ = ‖x‖)
    (hs : ∀ p x, x ≠ 0 → ContDiffAt ℝ ∞ (T p) x ∧ ContDiffAt ℝ ∞ (T p).symm x)
    (hc : ∀ p u, ‖u‖ = 1 → ContinuousAt (fun z : P × (EuclideanSpace ℝ (Fin n)) => fderiv ℝ (T z.1) z.2) (p,u))
    (p₀ : P) (a : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n))) (h₀ : (T p₀).toEquiv = a.toEquiv) (p : P) :
    SphereIsotopy (T p) := by
  apply h3_of_mem
  apply mem_of_local_increments (angularSubgroup ((EuclideanSpace ℝ (Fin n)))) (fun q => (T q).toEquiv) _
    (h₀ ▸ mem_of_linearIsometry a)
  intro s
  have invNorm (x : (EuclideanSpace ℝ (Fin n))) : ‖(T s).symm x‖ = ‖x‖ := by
    simpa only [Homeomorph.apply_symm_apply] using (hn s ((T s).symm x)).symm
  have invHom : PosHom (T s).symm := inverse_positive_homogeneous (T s).toEquiv (hh s)
  have bounded := (isCompact_sphere (0 : (EuclideanSpace ℝ (Fin n))) 1).bddAbove_image
    (f := fun x => ‖fderiv ℝ (T s).symm x‖₊) (by
      intro x hx
      have hunit : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
      exact ((hs s x (norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero))).2.continuousAt_fderiv
        (by simp)).nnnorm.continuousWithinAt)
  obtain ⟨K, hK⟩ := bounded
  have hI : LipschitzWith K (T s).symm := lipschitzWith_of_norm_fderiv_le invHom
    (fun x hx => (hs s x hx).2.differentiableAt (by simp))
    (fun x hx => by exact_mod_cast hK (mem_image_of_mem _ (by simpa [Metric.mem_sphere] using hx)))
  let ε : ℝ≥0 := (K+1)⁻¹
  have ep : 0 < ε := inv_pos.mpr (by positivity)
  have small : ε*K < 1 := by
    rw [show ε = (K+1)⁻¹ from rfl, inv_mul_lt_one₀ (by positivity : 0 < K+1)]
    exact lt_add_one K
  filter_upwards [eventually_lipschitzWith_sub (F := fun q x => T q x) ep (isCompact_sphere _ _)
    hh (fun q x hx => (hs q x hx).1.differentiableAt (by simp)) (hc s)] with q hq
  let d := (T s).symm.trans (T q)
  have hd : PosHom d := fun r hr x => by change T q ((T s).symm (r • x)) = _; rw [invHom r hr, hh q r hr]; rfl
  have hdNorm (x : (EuclideanSpace ℝ (Fin n))) : ‖d x‖ = ‖x‖ := (hn q _).trans (invNorm x)
  have hdSmooth (x : (EuclideanSpace ℝ (Fin n))) (hx : ‖x‖ = 1) : ContDiffAt ℝ ∞ d x := by
    have hzero := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    exact ((hs q _ (norm_ne_zero_iff.mp ((invNorm x).trans_ne (norm_ne_zero_iff.mpr hzero)))).1).comp x
      (hs s x hzero).2
  have hdLip : LipschitzWith (ε*K) (fun x => d x - x) := by
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply, d, Homeomorph.trans_apply] using hq.comp hI
  obtain ⟨A, HA, H0, H1, HN, HS⟩ := path_of_lipschitz d hd hdNorm hdSmooth small hdLip
  exact mem_of_isotopy (LinearIsometryEquiv.refl ℝ _) A ⟨HA, fun j _ => HN j, HS⟩
    (Equiv.ext H0) (Equiv.ext H1)

end OMA.ConeRegularize

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R2.H2 := by
  intro n T a h h₀
  exact OMA.ConeRegularize.regularize T h.1 h.2.1 h.2.2.1 h.2.2.2 0 a h₀ 1
