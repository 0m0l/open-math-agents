import OMAStatements.S_mo_315224
import Mathlib

namespace Mo315224Proof

open Set Topology

private noncomputable def myExp (x : ℝ) : Circle :=
  ⟨Complex.exp (x * Complex.I), by
    change Complex.exp (x * Complex.I) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I x⟩

private lemma continuous_myExp : Continuous myExp :=
  (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).subtype_mk _

private lemma myExp_zero : myExp 0 = 1 := by
  apply Subtype.ext
  change Complex.exp ((0 : ℝ) * Complex.I) = 1
  simp

private lemma myExp_add (x y : ℝ) : myExp (x + y) = myExp x * myExp y := by
  apply Subtype.ext
  change Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) =
    Complex.exp (x * Complex.I) * Complex.exp (y * Complex.I)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma myExp_neg (x : ℝ) : myExp (-x) = (myExp x)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← myExp_add, add_neg_cancel, myExp_zero]

private lemma myExp_sub (x y : ℝ) : myExp (x - y) = myExp x * (myExp y)⁻¹ := by
  rw [sub_eq_add_neg, myExp_add, myExp_neg]

private lemma myExp_two_pi : myExp (2 * Real.pi) = 1 := by
  apply Subtype.ext
  change Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1
  push_cast
  exact Complex.exp_two_pi_mul_I

private lemma myExp_pi : myExp Real.pi = -1 := by
  apply Subtype.ext
  change Complex.exp ((Real.pi : ℂ) * Complex.I) = -1
  exact Complex.exp_pi_mul_I

private def HasContinuousLift (f : C(Circle, Circle)) : Prop :=
  ∃ θ : C(Circle, ℝ), ∀ z : Circle, myExp (θ z) = f z

private lemma hasContinuousLift_one : HasContinuousLift (1 : C(Circle, Circle)) :=
  ⟨ContinuousMap.const Circle 0, fun _ => myExp_zero⟩

private lemma hasContinuousLift_mul {f g : C(Circle, Circle)}
    (hf : HasContinuousLift f) (hg : HasContinuousLift g) :
    HasContinuousLift (f * g) := by
  rcases hf with ⟨θf, hθf⟩
  rcases hg with ⟨θg, hθg⟩
  refine ⟨θf + θg, fun z => ?_⟩
  change myExp (θf z + θg z) = f z * g z
  rw [myExp_add, hθf z, hθg z]

private lemma hasContinuousLift_inv {f : C(Circle, Circle)}
    (hf : HasContinuousLift f) : HasContinuousLift f⁻¹ := by
  rcases hf with ⟨θf, hθf⟩
  refine ⟨-θf, fun z => ?_⟩
  change myExp (-θf z) = (f z)⁻¹
  rw [myExp_neg, hθf z]

private lemma not_hasContinuousLift_id : ¬ HasContinuousLift (ContinuousMap.id Circle) := by
  rintro ⟨θ, hθ⟩
  let φ : ℝ → ℝ := fun x => θ (myExp x) - x
  have hφ_cont : Continuous φ :=
    (θ.continuous.comp continuous_myExp).sub continuous_id
  have hφ_exp : ∀ x : ℝ, myExp (φ x) = 1 := by
    intro x
    dsimp [φ]
    rw [myExp_sub, hθ (myExp x), ContinuousMap.id_apply, mul_inv_cancel]
  have hφ_per : φ (2 * Real.pi) = φ 0 - 2 * Real.pi := by
    dsimp [φ]
    rw [myExp_two_pi, ← myExp_zero]
    ring
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmem : φ 0 - Real.pi ∈ Set.Icc (φ (2 * Real.pi)) (φ 0) := by
    rw [hφ_per]
    constructor <;> linarith [Real.pi_pos]
  have ⟨x, _, hx⟩ := intermediate_value_Icc' hle hφ_cont.continuousOn hmem
  have h1 : myExp (φ x) = 1 := hφ_exp x
  rw [hx, myExp_sub, hφ_exp 0, one_mul, myExp_pi] at h1
  have h1c : ((-1 : Circle)⁻¹ : ℂ) = (1 : ℂ) := congrArg Subtype.val h1
  simp at h1c
  norm_num at h1c

private lemma mem_slitPlane_of_ne_neg_one (z : Circle) (hz : z ≠ -1) :
    (z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (z : ℂ).im = 0
  · left
    have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    have hsq : (z : ℂ).re ^ 2 = 1 := by
      have h1 : Complex.normSq (z : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
      rw [Complex.normSq_apply, him] at h1
      nlinarith
    have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
      have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hre with hre | hre
    · linarith
    · exfalso
      apply hz
      apply Subtype.ext
      apply Complex.ext
      · simp [hre]
      · simp [him]
  · right; exact him

private lemma hasContinuousLift_of_ne_neg_one (h : C(Circle, Circle))
    (hh : ∀ z : Circle, h z ≠ -1) : HasContinuousLift h := by
  have hcont : Continuous (fun z : Circle => Complex.arg (h z : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have h1 : ContinuousAt Complex.arg (h z : ℂ) :=
      Complex.continuousAt_arg (mem_slitPlane_of_ne_neg_one (h z) (hh z))
    have h2 : ContinuousAt (fun w : Circle => (h w : ℂ)) z :=
      (continuous_subtype_val.comp h.continuous).continuousAt
    exact ContinuousAt.comp (g := Complex.arg) (f := fun w : Circle => (h w : ℂ)) h1 h2
  refine ⟨⟨fun z => Complex.arg (h z : ℂ), hcont⟩, fun z => ?_⟩
  apply Subtype.ext
  change Complex.exp (Complex.arg (h z : ℂ) * Complex.I) = (h z : ℂ)
  have hmul := Complex.norm_mul_exp_arg_mul_I (h z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at hmul
  exact hmul

private lemma isOpen_avoid_neg_one :
    IsOpen {h : C(Circle, Circle) | ∀ z : Circle, h z ≠ -1} := by
  have hopen : IsOpen ({(-1 : Circle)}ᶜ : Set Circle) := isClosed_singleton.isOpen_compl
  have hco := ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ : IsCompact (Set.univ : Set Circle)) hopen
  convert hco using 1
  ext h
  simp [Set.MapsTo]

private lemma isClopen_hasContinuousLift :
    IsClopen {f : C(Circle, Circle) | HasContinuousLift f} := by
  have hopen_nbhd : ∀ f₀ : C(Circle, Circle),
      ∃ U : Set C(Circle, Circle), IsOpen U ∧ f₀ ∈ U ∧
        ∀ f ∈ U, HasContinuousLift f ↔ HasContinuousLift f₀ := by
    intro f₀
    let V : Set C(Circle, Circle) := {h | ∀ z : Circle, h z ≠ -1}
    let U : Set C(Circle, Circle) := (fun f : C(Circle, Circle) => f * f₀⁻¹) ⁻¹' V
    refine ⟨U, isOpen_avoid_neg_one.preimage (continuous_mul_const f₀⁻¹), ?_, ?_⟩
    · intro z
      change f₀ z * (f₀ z)⁻¹ ≠ -1
      rw [mul_inv_cancel]
      intro h1
      have h1c := congrArg Subtype.val h1
      simp at h1c
      norm_num at h1c
    · intro f hf
      have hlift : HasContinuousLift (f * f₀⁻¹) := hasContinuousLift_of_ne_neg_one _ hf
      constructor
      · intro hfl
        have := hasContinuousLift_mul (hasContinuousLift_inv hlift) hfl
        simpa [mul_assoc] using this
      · intro hf0l
        have := hasContinuousLift_mul hlift hf0l
        simpa [mul_assoc] using this
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro f₀ hf₀
    rcases hopen_nbhd f₀ with ⟨U, hUopen, hf₀U, hUiff⟩
    refine ⟨U, fun f hf => ?_, hUopen, hf₀U⟩
    exact fun hfl => hf₀ ((hUiff f hf).mp hfl)
  · rw [isOpen_iff_forall_mem_open]
    intro f₀ hf₀
    rcases hopen_nbhd f₀ with ⟨U, hUopen, hf₀U, hUiff⟩
    exact ⟨U, fun f hf => (hUiff f hf).mpr hf₀, hUopen, hf₀U⟩

private lemma id_not_mem_connectedComponent_one :
    ContinuousMap.id Circle ∉ connectedComponent (1 : C(Circle, Circle)) := by
  intro hid
  have hsub : connectedComponent (1 : C(Circle, Circle)) ⊆
      {f : C(Circle, Circle) | HasContinuousLift f} :=
    isClopen_hasContinuousLift.connectedComponent_subset hasContinuousLift_one
  exact not_hasContinuousLift_id (hsub hid)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def U : TopologicalSpace.Opens E2 :=
  ⟨{x : E2 | x ≠ 0}, isOpen_ne⟩

private def toComplex (x : E2) : ℂ :=
  ⟨x 0, x 1⟩

private lemma continuous_toComplex : Continuous toComplex := by
  have h : Continuous (fun x : E2 => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).add
      ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (1 : Fin 2)).continuous).mul
        continuous_const)
  convert h using 1
  ext x
  apply Complex.ext <;> simp [toComplex]

private lemma toComplex_ne_zero (x : U) : toComplex x.1 ≠ 0 := by
  intro h
  apply x.2
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private noncomputable def radialMap : C(U, Circle) where
  toFun x := ⟨toComplex x.1 / ‖toComplex x.1‖, by
    change toComplex x.1 / ‖toComplex x.1‖ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (toComplex_ne_zero x))]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_toComplex.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_toComplex.comp continuous_subtype_val)))
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toComplex_ne_zero x)))

private def inclCircle : C(Circle, U) where
  toFun z := ⟨WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im], by
    intro h
    have h0 : (z : ℂ).re = 0 := congrArg (fun v : E2 => v 0) h
    have h1 : (z : ℂ).im = 0 := congrArg (fun v : E2 => v 1) h
    have hz0 : (z : ℂ) = 0 := Complex.ext h0 h1
    have hnorm := Circle.norm_coe z
    rw [hz0, norm_zero] at hnorm
    norm_num at hnorm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (PiLp.continuous_toLp 2 _).comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val

private lemma radialMap_comp_inclCircle : radialMap.comp inclCircle = ContinuousMap.id Circle := by
  ext z
  change toComplex (WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im]) /
    ‖toComplex (WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im])‖ = (z : ℂ)
  have htc : toComplex (WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im]) = (z : ℂ) := by
    apply Complex.ext <;> rfl
  rw [htc, Circle.norm_coe, Complex.ofReal_one, div_one]

end Mo315224Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro hmain
  rcases hmain 2 Mo315224Proof.U with ⟨t, ht⟩
  have hmem := ht Mo315224Proof.radialMap
  let Φ : C(Mo315224Proof.U, Circle) → C(Circle, Circle) :=
    fun f => f.comp Mo315224Proof.inclCircle * (t.comp Mo315224Proof.inclCircle)⁻¹
  have hΦ_cont : Continuous Φ :=
    (ContinuousMap.continuous_precomp Mo315224Proof.inclCircle).mul continuous_const
  have hcomp := hΦ_cont.mapsTo_connectedComponent t hmem
  have hΦt : Φ t = 1 := by
    dsimp [Φ]
    exact mul_inv_cancel _
  have hΦgt : Φ (Mo315224Proof.radialMap * t) = ContinuousMap.id Circle := by
    dsimp [Φ]
    rw [mul_inv_cancel_right, Mo315224Proof.radialMap_comp_inclCircle]
  rw [hΦt, hΦgt] at hcomp
  exact Mo315224Proof.id_not_mem_connectedComponent_one hcomp
