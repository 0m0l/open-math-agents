import OMAStatements.S_arxiv_2508_16152
import Mathlib

-- Credit: @dynamicwebpaige
/- Unconditional reduction for arxiv-2508.16152 (Conjecture 1: the magnetic Dirichlet ground
   state on unit-area rectangles is minimized by the square):
   1. Time-reversal symmetry: lowestEigenvalue a (-B) = lowestEigenvalue a B, proved via
      complex conjugation u |-> star o u.
   2. Aspect-ratio symmetry: lowestEigenvalue a⁻¹ B = lowestEigenvalue a B for a > 0, proved
      via 90-degree rotation (x, y) |-> (-y, x) on the unit square.
   3. Trivial case a = 1 (reflexivity).
   These symmetries unconditionally reduce Conjecture 1 to the quadrant 1 < a, 0 <= B, which
   is split along the magnetic Poincare curve B^2 <= 8 * pi^2 * (a - a⁻¹)^2 into H1 and H2. -/

namespace OMA.R_arxiv_2508_16152_R1

open MeasureTheory
open scoped ContDiff

theorem mem_rayleigh_neg_B (a B r : ℝ)
    (hr : r ∈ {r | ∃ u : OMA.S_arxiv_2508_16152.Plane → ℂ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ OMA.S_arxiv_2508_16152.unitSquare ∧
        0 < OMA.S_arxiv_2508_16152.mass u ∧
        r = OMA.S_arxiv_2508_16152.quadraticForm a B u / OMA.S_arxiv_2508_16152.mass u}) :
    r ∈ {r | ∃ u : OMA.S_arxiv_2508_16152.Plane → ℂ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ OMA.S_arxiv_2508_16152.unitSquare ∧
        0 < OMA.S_arxiv_2508_16152.mass u ∧
        r = OMA.S_arxiv_2508_16152.quadraticForm a (-B) u / OMA.S_arxiv_2508_16152.mass u} := by
  rcases hr with ⟨u, hu_smooth, hu_supp, hu_tsupp, hu_mass, rfl⟩
  let v : OMA.S_arxiv_2508_16152.Plane → ℂ := fun p => Complex.conjCLE (u p)
  have hv_smooth : ContDiff ℝ ∞ v := Complex.conjCLE.contDiff.comp hu_smooth
  have hv_supp : HasCompactSupport v := hu_supp.comp_left (map_zero Complex.conjCLE)
  have hv_tsupp : tsupport v ⊆ OMA.S_arxiv_2508_16152.unitSquare :=
    (tsupport_comp_subset (map_zero Complex.conjCLE) u).trans hu_tsupp
  have hv_mass : OMA.S_arxiv_2508_16152.mass v = OMA.S_arxiv_2508_16152.mass u := by
    unfold OMA.S_arxiv_2508_16152.mass
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change ‖Complex.conjCLE (u p)‖ ^ 2 = ‖u p‖ ^ 2
    simp
  have hv_fderiv : ∀ p w, fderiv ℝ v p w = Complex.conjCLE (fderiv ℝ u p w) := by
    intro p w
    have hdu : HasFDerivAt u (fderiv ℝ u p) p :=
      (hu_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hdv : HasFDerivAt v (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u p)) p :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := u p)).comp p hdu
    rw [hdv.fderiv]
    rfl
  have hv_magX : ∀ p, OMA.S_arxiv_2508_16152.magneticX (-B) v p =
      Complex.conjCLE (OMA.S_arxiv_2508_16152.magneticX B u p) := by
    intro p
    unfold OMA.S_arxiv_2508_16152.magneticX
    rw [hv_fderiv p (1, 0)]
    simp only [v, Complex.conjCLE_apply, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hv_magY : ∀ p, OMA.S_arxiv_2508_16152.magneticY (-B) v p =
      Complex.conjCLE (OMA.S_arxiv_2508_16152.magneticY B u p) := by
    intro p
    unfold OMA.S_arxiv_2508_16152.magneticY
    rw [hv_fderiv p (0, 1)]
    simp only [v, Complex.conjCLE_apply, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have hv_quad : OMA.S_arxiv_2508_16152.quadraticForm a (-B) v =
      OMA.S_arxiv_2508_16152.quadraticForm a B u := by
    unfold OMA.S_arxiv_2508_16152.quadraticForm
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hv_magX p, hv_magY p]
    simp
  refine ⟨v, hv_smooth, hv_supp, hv_tsupp, ?_, ?_⟩
  · rw [hv_mass]
    exact hu_mass
  · rw [hv_quad, hv_mass]

theorem lowestEigenvalue_neg_B (a B : ℝ) :
    OMA.S_arxiv_2508_16152.lowestEigenvalue a (-B) =
      OMA.S_arxiv_2508_16152.lowestEigenvalue a B := by
  unfold OMA.S_arxiv_2508_16152.lowestEigenvalue
  congr 1
  apply Set.Subset.antisymm
  · intro r hr
    have h := mem_rayleigh_neg_B a (-B) r hr
    rwa [neg_neg] at h
  · intro r hr
    exact mem_rayleigh_neg_B a B r hr

theorem mem_rayleigh_inv_a (a B r : ℝ)
    (hr : r ∈ {r | ∃ u : OMA.S_arxiv_2508_16152.Plane → ℂ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ OMA.S_arxiv_2508_16152.unitSquare ∧
        0 < OMA.S_arxiv_2508_16152.mass u ∧
        r = OMA.S_arxiv_2508_16152.quadraticForm a B u / OMA.S_arxiv_2508_16152.mass u}) :
    r ∈ {r | ∃ u : OMA.S_arxiv_2508_16152.Plane → ℂ,
      ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ OMA.S_arxiv_2508_16152.unitSquare ∧
        0 < OMA.S_arxiv_2508_16152.mass u ∧
        r = OMA.S_arxiv_2508_16152.quadraticForm a⁻¹ B u / OMA.S_arxiv_2508_16152.mass u} := by
  rcases hr with ⟨u, hu_smooth, hu_supp, hu_tsupp, hu_mass, rfl⟩
  let rotLM : OMA.S_arxiv_2508_16152.Plane ≃ₗ[ℝ] OMA.S_arxiv_2508_16152.Plane :=
    { toFun := fun p => (-p.2, p.1)
      invFun := fun p => (p.2, -p.1)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => Prod.ext (by simp; ring) (by simp)
      map_smul' := fun c ⟨x, y⟩ => by ext <;> simp }
  let rotCLE : OMA.S_arxiv_2508_16152.Plane ≃L[ℝ] OMA.S_arxiv_2508_16152.Plane :=
    rotLM.toContinuousLinearEquiv
  let rotME : OMA.S_arxiv_2508_16152.Plane ≃ᵐ OMA.S_arxiv_2508_16152.Plane :=
    MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ))
  have hrot_eq : ∀ p : OMA.S_arxiv_2508_16152.Plane, rotCLE p = rotME p := by
    rintro ⟨x, y⟩
    rfl
  have hrot_mp : MeasurePreserving rotME volume volume := by
    have h1 : MeasurePreserving (MeasurableEquiv.prodComm :
        OMA.S_arxiv_2508_16152.Plane → OMA.S_arxiv_2508_16152.Plane) volume volume :=
      Measure.measurePreserving_swap
    have h2 : MeasurePreserving
        (MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.refl ℝ))
        volume volume :=
      (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    exact h2.comp h1
  have hrot_preimage : rotME ⁻¹' OMA.S_arxiv_2508_16152.unitSquare =
      OMA.S_arxiv_2508_16152.unitSquare := by
    ext ⟨x, y⟩
    have hval : rotME (x, y) = (-y, x) := rfl
    simp only [Set.mem_preimage, hval, OMA.S_arxiv_2508_16152.unitSquare, Set.mem_prod, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> constructor <;> linarith
  have hrot_integral : ∀ g : OMA.S_arxiv_2508_16152.Plane → ℝ,
      ∫ p, g (rotCLE p) ∂(volume.restrict OMA.S_arxiv_2508_16152.unitSquare) =
        ∫ p, g p ∂(volume.restrict OMA.S_arxiv_2508_16152.unitSquare) := by
    intro g
    have heq : (fun p => g (rotCLE p)) = (fun p => g (rotME p)) := by
      funext p
      rw [hrot_eq p]
    rw [heq]
    have h := hrot_mp.setIntegral_preimage_emb rotME.measurableEmbedding g
      OMA.S_arxiv_2508_16152.unitSquare
    rw [hrot_preimage] at h
    exact h
  let v : OMA.S_arxiv_2508_16152.Plane → ℂ := fun p => u (rotCLE p)
  have hv_smooth : ContDiff ℝ ∞ v := hu_smooth.comp rotCLE.contDiff
  have hv_supp : HasCompactSupport v := hu_supp.comp_homeomorph rotCLE.toHomeomorph
  have hv_tsupp : tsupport v ⊆ OMA.S_arxiv_2508_16152.unitSquare := by
    have hsub : tsupport v ⊆ rotCLE ⁻¹' tsupport u := by
      refine closure_minimal ?_ (isClosed_tsupport u |>.preimage rotCLE.continuous)
      intro p hp
      exact subset_closure hp
    refine hsub.trans ?_
    intro p hp
    have hmem : rotME p ∈ OMA.S_arxiv_2508_16152.unitSquare := by
      rw [← hrot_eq p]
      exact hu_tsupp hp
    have hpre : p ∈ rotME ⁻¹' OMA.S_arxiv_2508_16152.unitSquare := hmem
    rwa [hrot_preimage] at hpre
  have hv_mass : OMA.S_arxiv_2508_16152.mass v = OMA.S_arxiv_2508_16152.mass u := by
    unfold OMA.S_arxiv_2508_16152.mass
    exact hrot_integral (fun p => ‖u p‖ ^ 2)
  have hv_fderiv : ∀ p w, fderiv ℝ v p w = fderiv ℝ u (rotCLE p) (rotCLE w) := by
    intro p w
    have hdu : HasFDerivAt u (fderiv ℝ u (rotCLE p)) (rotCLE p) :=
      (hu_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hdv : HasFDerivAt v ((fderiv ℝ u (rotCLE p)).comp rotCLE.toContinuousLinearMap) p :=
      hdu.comp p (rotCLE.toContinuousLinearMap.hasFDerivAt (x := p))
    rw [hdv.fderiv]
    rfl
  have hv_magX : ∀ p, OMA.S_arxiv_2508_16152.magneticX B v p =
      OMA.S_arxiv_2508_16152.magneticY B u (rotCLE p) := by
    rintro ⟨x, y⟩
    unfold OMA.S_arxiv_2508_16152.magneticX OMA.S_arxiv_2508_16152.magneticY
    rw [hv_fderiv (x, y) (1, 0)]
    have h10 : rotCLE (1, 0) = (0, 1) := by
      change (-(0 : ℝ), (1 : ℝ)) = (0, 1)
      simp
    rw [h10]
    have hxy : rotCLE (x, y) = (-y, x) := rfl
    rw [hxy]
    change fderiv ℝ u (-y, x) (0, 1) + Complex.I * ((B * y / 2 : ℝ) : ℂ) * u (-y, x) =
      fderiv ℝ u (-y, x) (0, 1) - Complex.I * ((B * (-y) / 2 : ℝ) : ℂ) * u (-y, x)
    push_cast
    ring
  have hv_magY : ∀ p, OMA.S_arxiv_2508_16152.magneticY B v p =
      -OMA.S_arxiv_2508_16152.magneticX B u (rotCLE p) := by
    rintro ⟨x, y⟩
    unfold OMA.S_arxiv_2508_16152.magneticX OMA.S_arxiv_2508_16152.magneticY
    rw [hv_fderiv (x, y) (0, 1)]
    have h01 : rotCLE (0, 1) = -(1, 0) := by
      change (-(1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ))
      simp
    rw [h01, map_neg]
    have hxy : rotCLE (x, y) = (-y, x) := rfl
    rw [hxy]
    change -fderiv ℝ u (-y, x) (1, 0) - Complex.I * ((B * x / 2 : ℝ) : ℂ) * u (-y, x) =
      -(fderiv ℝ u (-y, x) (1, 0) + Complex.I * ((B * x / 2 : ℝ) : ℂ) * u (-y, x))
    ring
  have hv_quad : OMA.S_arxiv_2508_16152.quadraticForm a⁻¹ B v =
      OMA.S_arxiv_2508_16152.quadraticForm a B u := by
    unfold OMA.S_arxiv_2508_16152.quadraticForm
    have hpt : ∀ p,
        (a⁻¹)⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticX B v p‖ ^ 2 +
          a⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticY B v p‖ ^ 2 =
        a⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticX B u (rotCLE p)‖ ^ 2 +
          a ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticY B u (rotCLE p)‖ ^ 2 := by
      intro p
      rw [hv_magX p, hv_magY p, norm_neg, inv_inv]
      ring
    calc
      ∫ p, (a⁻¹)⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticX B v p‖ ^ 2 +
          a⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticY B v p‖ ^ 2
          ∂(volume.restrict OMA.S_arxiv_2508_16152.unitSquare)
        = ∫ p, a⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticX B u (rotCLE p)‖ ^ 2 +
            a ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticY B u (rotCLE p)‖ ^ 2
            ∂(volume.restrict OMA.S_arxiv_2508_16152.unitSquare) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∫ p, a⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticX B u p‖ ^ 2 +
            a ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticY B u p‖ ^ 2
            ∂(volume.restrict OMA.S_arxiv_2508_16152.unitSquare) :=
          hrot_integral (fun p =>
            a⁻¹ ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticX B u p‖ ^ 2 +
              a ^ 2 * ‖OMA.S_arxiv_2508_16152.magneticY B u p‖ ^ 2)
  refine ⟨v, hv_smooth, hv_supp, hv_tsupp, ?_, ?_⟩
  · rw [hv_mass]
    exact hu_mass
  · rw [hv_quad, hv_mass]

theorem lowestEigenvalue_inv_a (a B : ℝ) (_ha : 0 < a) :
    OMA.S_arxiv_2508_16152.lowestEigenvalue a⁻¹ B =
      OMA.S_arxiv_2508_16152.lowestEigenvalue a B := by
  unfold OMA.S_arxiv_2508_16152.lowestEigenvalue
  congr 1
  apply Set.Subset.antisymm
  · intro r hr
    have h := mem_rayleigh_inv_a a⁻¹ B r hr
    rwa [inv_inv] at h
  · intro r hr
    exact mem_rayleigh_inv_a a B r hr

def H1 : Prop :=
  ∀ a B : ℝ, 1 < a → 0 ≤ B → B ^ 2 ≤ 8 * Real.pi ^ 2 * (a - a⁻¹) ^ 2 →
    OMA.S_arxiv_2508_16152.lowestEigenvalue 1 B ≤ OMA.S_arxiv_2508_16152.lowestEigenvalue a B

def H2 : Prop :=
  ∀ a B : ℝ, 1 < a → 0 ≤ B → 8 * Real.pi ^ 2 * (a - a⁻¹) ^ 2 < B ^ 2 →
    OMA.S_arxiv_2508_16152.lowestEigenvalue 1 B ≤ OMA.S_arxiv_2508_16152.lowestEigenvalue a B

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2508_16152.main := by
  intro h1 h2 a B ha
  have hnonneg : ∀ a' B' : ℝ, 0 < a' → 0 ≤ B' →
      OMA.S_arxiv_2508_16152.lowestEigenvalue 1 B' ≤
        OMA.S_arxiv_2508_16152.lowestEigenvalue a' B' := by
    intro a' B' ha' hB'
    rcases lt_trichotomy a' 1 with hlt | rfl | hgt
    · rw [← lowestEigenvalue_inv_a a' B' ha']
      have hinv : 1 < a'⁻¹ := one_lt_inv_iff₀.mpr ⟨ha', hlt⟩
      rcases le_or_gt (B' ^ 2) (8 * Real.pi ^ 2 * (a'⁻¹ - (a'⁻¹)⁻¹) ^ 2) with hle | hgt'
      · exact h1 a'⁻¹ B' hinv hB' hle
      · exact h2 a'⁻¹ B' hinv hB' hgt'
    · exact le_rfl
    · rcases le_or_gt (B' ^ 2) (8 * Real.pi ^ 2 * (a' - a'⁻¹) ^ 2) with hle | hgt'
      · exact h1 a' B' hgt hB' hle
      · exact h2 a' B' hgt hB' hgt'
  rcases le_total 0 B with hB | hB
  · exact hnonneg a B ha hB
  · rw [← lowestEigenvalue_neg_B 1 B, ← lowestEigenvalue_neg_B a B]
    exact hnonneg a (-B) ha (neg_nonneg.mpr hB)

end OMA.R_arxiv_2508_16152_R1
