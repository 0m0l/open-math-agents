import OMAStatements.S_mo_408164

/-!
# Disproof of MathOverflow #408164

We construct a counterexample using the 5-dimensional connected solvable Mautner Lie group
`N = ℂ² ⋊_{√2} ℝ`, the compact abelian connected Lie group `K = Circle` (`S¹`), and the
6-dimensional connected solvable Lie group `G = N ⋊ K`.

The irreducible unitary representation `σ` of `N` on `L²(ℝ, ℂ)` is given by
`(σ (z₁, z₂, t) f)(s) = exp(i * Re(z₁ * e^{2πis} + z₂ * e^{2πi√2 s})) * f(s + t)`.
Its induced representation `ρ = Ind_N^G(σ)` on `L²(Circle, L²(ℝ, ℂ))` commutes with the unitary
operator `(U F)(u)(s) = F(e^{-2πi/√2} u)(s + 1/√2)`, which has no nonzero eigenvectors.
By Schur's Lemma, any orthogonal direct sum decomposition of `ρ` into irreducibles with finite
multiplicity would force `U` to leave invariant a finite-dimensional isotypic multiplicity space
and therefore possess a nonzero eigenvector, yielding a contradiction.
-/

open scoped Manifold ContDiff ComplexInnerProductSpace

namespace MO408164Disproof

noncomputable section

open OMA.S_mo_408164 MeasureTheory

/-! ## Section 1: The Lie groups `MautnerN`, `MautnerG`, `Circle` and the split exact sequence -/

/-- The circle rotation `t ↦ e^{2π i t}`. -/
def rot1 (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * t * Complex.I)

/-- The irrational-frequency rotation `t ↦ e^{2π i √2 t}`. -/
def rot2 (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Real.sqrt 2 * t * Complex.I)

lemma rot1_zero : rot1 0 = 1 := by
  simp [rot1]

lemma rot2_zero : rot2 0 = 1 := by
  simp [rot2]

lemma rot1_add (t t' : ℝ) : rot1 (t + t') = rot1 t * rot1 t' := by
  unfold rot1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rot2_add (t t' : ℝ) : rot2 (t + t') = rot2 t * rot2 t' := by
  unfold rot2
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rot1_neg (t : ℝ) : rot1 (-t) = (rot1 t)⁻¹ := by
  unfold rot1
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma rot2_neg (t : ℝ) : rot2 (-t) = (rot2 t)⁻¹ := by
  unfold rot2
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma rot1_mul_neg (t : ℝ) : rot1 (-t) * rot1 t = 1 := by
  rw [← rot1_add, neg_add_cancel, rot1_zero]

lemma rot2_mul_neg (t : ℝ) : rot2 (-t) * rot2 t = 1 := by
  rw [← rot2_add, neg_add_cancel, rot2_zero]

lemma norm_rot1 (t : ℝ) : ‖rot1 t‖ = 1 := by
  unfold rot1
  have h : (2 * Real.pi * t * Complex.I : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_rot2 (t : ℝ) : ‖rot2 t‖ = 1 := by
  unfold rot2
  have h : (2 * Real.pi * Real.sqrt 2 * t * Complex.I : ℂ) =
      ((2 * Real.pi * Real.sqrt 2 * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma contDiff_rot1 : ContDiff ℝ ∞ rot1 := by
  unfold rot1
  refine Complex.contDiff_exp.comp ?_
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

lemma contDiff_rot2 : ContDiff ℝ ∞ rot2 := by
  unfold rot2
  refine Complex.contDiff_exp.comp ?_
  have h : (fun t : ℝ => (2 * Real.pi * Real.sqrt 2 : ℂ) * (t : ℂ) * Complex.I) =
      fun t : ℝ => 2 * Real.pi * Real.sqrt 2 * (t : ℂ) * Complex.I := by
    ext t; ring
  rw [← h]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)

/-- The model normed space for the 5-dimensional Mautner group `N`. -/
abbrev EN : Type := ℂ × ℂ × ℝ

/-- The model normed space for `Circle`. -/
abbrev EK : Type := EuclideanSpace ℝ (Fin 1)

/-- The model normed space for `G = N ⋊ Circle`. -/
abbrev EG : Type := EN × EK

/-- The 5-dimensional connected solvable Mautner Lie group `N = ℂ² ⋊_{√2} ℝ`. -/
def MautnerN : Type := EN

/-- The 6-dimensional connected solvable Lie group `G = N ⋊ Circle`. -/
def MautnerG : Type := EN × Circle

local instance instMeasurableSpaceCircle : MeasurableSpace Circle := borel Circle
local instance instBorelSpaceCircle : BorelSpace Circle := ⟨rfl⟩

local instance instTopMautnerN : TopologicalSpace MautnerN :=
  inferInstanceAs (TopologicalSpace EN)
local instance instT2MautnerN : T2Space MautnerN :=
  inferInstanceAs (T2Space EN)
local instance instSecondCountableMautnerN : SecondCountableTopology MautnerN :=
  inferInstanceAs (SecondCountableTopology EN)
local instance instMeasurableMautnerN : MeasurableSpace MautnerN :=
  inferInstanceAs (MeasurableSpace EN)
local instance instBorelMautnerN : BorelSpace MautnerN :=
  inferInstanceAs (BorelSpace EN)
local instance instChartedMautnerN : ChartedSpace EN MautnerN :=
  chartedSpaceSelf EN
local instance instIsManifoldMautnerN : IsManifold 𝓘(ℝ, EN) ∞ MautnerN :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EN) ∞ EN)

def mulN (a b : EN) : EN :=
  (a.1 + rot1 a.2.2 * b.1, a.2.1 + rot2 a.2.2 * b.2.1, a.2.2 + b.2.2)

def invN (a : EN) : EN :=
  (-(rot1 (-a.2.2) * a.1), -(rot2 (-a.2.2) * a.2.1), -a.2.2)

local instance instGroupMautnerN : Group MautnerN where
  mul := mulN
  one := ((0, 0, 0) : EN)
  inv := invN
  mul_assoc a b c := by
    change mulN (mulN a b) c = mulN a (mulN b c)
    apply Prod.ext
    · simp only [mulN, rot1_add]; ring
    · apply Prod.ext
      · simp only [mulN, rot2_add]; ring
      · simp only [mulN]; ring
  one_mul a := by
    change mulN (0, 0, 0) a = a
    apply Prod.ext
    · simp only [mulN, rot1_zero]; ring
    · apply Prod.ext
      · simp only [mulN, rot2_zero]; ring
      · simp only [mulN]; ring
  mul_one a := by
    change mulN a (0, 0, 0) = a
    apply Prod.ext
    · simp only [mulN]; ring
    · apply Prod.ext
      · simp only [mulN]; ring
      · simp only [mulN]; ring
  inv_mul_cancel a := by
    change mulN (invN a) a = (0, 0, 0)
    apply Prod.ext
    · simp only [mulN, invN]; ring
    · apply Prod.ext
      · simp only [mulN, invN]; ring
      · simp only [mulN, invN]; ring

lemma contDiff_mulN : ContDiff ℝ ∞ (fun p : EN × EN => mulN p.1 p.2) := by
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact (contDiff_fst.comp contDiff_fst).add
      ((contDiff_rot1.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).mul
        (contDiff_fst.comp contDiff_snd))
  · exact (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).add
      ((contDiff_rot2.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).mul
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  · exact (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).add
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

lemma contDiff_invN : ContDiff ℝ ∞ invN := by
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact ((contDiff_rot1.comp (contDiff_snd.comp contDiff_snd).neg).mul contDiff_fst).neg
  · exact ((contDiff_rot2.comp (contDiff_snd.comp contDiff_snd).neg).mul
      (contDiff_fst.comp contDiff_snd)).neg
  · exact (contDiff_snd.comp contDiff_snd).neg

lemma contMDiff_of_contDiff_prod {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : E₁ × E₂ → E₃} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₃) ∞ f := by
  have hid : ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁ × E₂) ∞ (fun p : E₁ × E₂ => p) := by
    rw [contMDiff_iff]
    refine ⟨continuous_id, fun x y => ?_⟩
    exact contDiffOn_id
  exact hf.contMDiff.comp hid

lemma contMDiff_prodMk_space {M EM HM E₁ E₂ : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
    {IM : ModelWithCorners ℝ EM HM}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : M → E₁} {g : M → E₂}
    (hf : ContMDiff IM 𝓘(ℝ, E₁) ∞ f) (hg : ContMDiff IM 𝓘(ℝ, E₂) ∞ g) :
    ContMDiff IM 𝓘(ℝ, E₁ × E₂) ∞ (fun x => (f x, g x)) :=
  (contMDiff_of_contDiff_prod (f := id) contDiff_id).comp (hf.prodMk hg)

local instance instLieGroupMautnerN : LieGroup 𝓘(ℝ, EN) ∞ MautnerN where
  contMDiff_mul := contMDiff_of_contDiff_prod contDiff_mulN
  contMDiff_inv := contDiff_invN.contMDiff

local instance instTopMautnerG : TopologicalSpace MautnerG :=
  inferInstanceAs (TopologicalSpace (EN × Circle))
local instance instT2MautnerG : T2Space MautnerG :=
  inferInstanceAs (T2Space (EN × Circle))
local instance instSecondCountableMautnerG : SecondCountableTopology MautnerG :=
  inferInstanceAs (SecondCountableTopology (EN × Circle))
local instance instMeasurableMautnerG : MeasurableSpace MautnerG :=
  inferInstanceAs (MeasurableSpace (EN × Circle))
local instance instBorelMautnerG : BorelSpace MautnerG :=
  inferInstanceAs (BorelSpace (EN × Circle))
local instance instChartedMautnerG : ChartedSpace EG MautnerG :=
  prodChartedSpace EN EN EK Circle

lemma isManifold_prod_EG :
    @IsManifold ℝ _ EG _ _ EG _ 𝓘(ℝ, EG) ∞ (EN × Circle) _
      (prodChartedSpace EN EN EK Circle) := by
  have h := (inferInstance : IsManifold (𝓘(ℝ, EN).prod (𝓡 1)) ∞ (EN × Circle))
  rwa [← modelWithCornersSelf_prod] at h

local instance instIsManifoldMautnerG : IsManifold 𝓘(ℝ, EG) ∞ MautnerG :=
  isManifold_prod_EG

def mulG (a b : EN × Circle) : EN × Circle :=
  ((a.1.1 + (a.2 : ℂ) * rot1 a.1.2.2 * b.1.1,
    a.1.2.1 + rot2 a.1.2.2 * b.1.2.1,
    a.1.2.2 + b.1.2.2),
   a.2 * b.2)

def invG (a : EN × Circle) : EN × Circle :=
  ((-(((a.2⁻¹ : Circle) : ℂ) * rot1 (-a.1.2.2) * a.1.1),
    -(rot2 (-a.1.2.2) * a.1.2.1),
    -a.1.2.2),
   a.2⁻¹)

local instance instGroupMautnerG : Group MautnerG where
  mul := mulG
  one := (((0, 0, 0) : EN), (1 : Circle))
  inv := invG
  mul_assoc a b c := by
    change mulG (mulG a b) c = mulG a (mulG b c)
    apply Prod.ext
    · apply Prod.ext
      · simp only [mulG, rot1_add, Circle.coe_mul]; ring
      · apply Prod.ext
        · simp only [mulG, rot2_add]; ring
        · simp only [mulG]; ring
    · exact mul_assoc a.2 b.2 c.2
  one_mul a := by
    change mulG ((0, 0, 0), 1) a = a
    apply Prod.ext
    · apply Prod.ext
      · simp only [mulG, rot1_zero, Circle.coe_one]; ring
      · apply Prod.ext
        · simp only [mulG, rot2_zero]; ring
        · simp only [mulG]; ring
    · exact one_mul a.2
  mul_one a := by
    change mulG a ((0, 0, 0), 1) = a
    apply Prod.ext
    · apply Prod.ext
      · simp only [mulG]; ring
      · apply Prod.ext
        · simp only [mulG]; ring
        · simp only [mulG]; ring
    · exact mul_one a.2
  inv_mul_cancel a := by
    change mulG (invG a) a = ((0, 0, 0), 1)
    apply Prod.ext
    · apply Prod.ext
      · simp only [mulG, invG]; ring
      · apply Prod.ext
        · simp only [mulG, invG]; ring
        · simp only [mulG, invG]; ring
    · exact inv_mul_cancel a.2

lemma contMDiff_circle_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle => (u : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere

lemma contMDiff_complex_mul {M EM HM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] [TopologicalSpace M] [ChartedSpace HM M]
    {IM : ModelWithCorners ℝ EM HM} {f g : M → ℂ}
    (hf : ContMDiff IM 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff IM 𝓘(ℝ, ℂ) ∞ g) :
    ContMDiff IM 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) := by
  have hm : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
    contMDiff_of_contDiff_prod (contDiff_fst.mul contDiff_snd)
  exact hm.comp (hf.prodMk hg)

lemma contMDiff_mulG_prod :
    ContMDiff ((𝓘(ℝ, EN).prod (𝓡 1)).prod (𝓘(ℝ, EN).prod (𝓡 1))) (𝓘(ℝ, EN).prod (𝓡 1)) ∞
      (fun p : (EN × Circle) × (EN × Circle) => mulG p.1 p.2) := by
  have ha1 : ContMDiff ((𝓘(ℝ, EN).prod (𝓡 1)).prod (𝓘(ℝ, EN).prod (𝓡 1))) 𝓘(ℝ, EN) ∞
      (fun p : (EN × Circle) × (EN × Circle) => p.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have ha2 : ContMDiff ((𝓘(ℝ, EN).prod (𝓡 1)).prod (𝓘(ℝ, EN).prod (𝓡 1))) (𝓡 1) ∞
      (fun p : (EN × Circle) × (EN × Circle) => p.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hb1 : ContMDiff ((𝓘(ℝ, EN).prod (𝓡 1)).prod (𝓘(ℝ, EN).prod (𝓡 1))) 𝓘(ℝ, EN) ∞
      (fun p : (EN × Circle) × (EN × Circle) => p.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have hb2 : ContMDiff ((𝓘(ℝ, EN).prod (𝓡 1)).prod (𝓘(ℝ, EN).prod (𝓡 1))) (𝓡 1) ∞
      (fun p : (EN × Circle) × (EN × Circle) => p.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  refine ContMDiff.prodMk ?_ (ha2.mul hb2)
  have hz1 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : (EN × Circle) × (EN × Circle) => p.1.1.1) :=
    contDiff_fst.contMDiff.comp ha1
  have hz2 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : (EN × Circle) × (EN × Circle) => p.1.1.2.1) :=
    (contDiff_fst.comp contDiff_snd).contMDiff.comp ha1
  have ht : ContMDiff _ 𝓘(ℝ, ℝ) ∞ (fun p : (EN × Circle) × (EN × Circle) => p.1.1.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff.comp ha1
  have hw1 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : (EN × Circle) × (EN × Circle) => p.2.1.1) :=
    contDiff_fst.contMDiff.comp hb1
  have hw2 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : (EN × Circle) × (EN × Circle) => p.2.1.2.1) :=
    (contDiff_fst.comp contDiff_snd).contMDiff.comp hb1
  have ht' : ContMDiff _ 𝓘(ℝ, ℝ) ∞ (fun p : (EN × Circle) × (EN × Circle) => p.2.1.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff.comp hb1
  have hu : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : (EN × Circle) × (EN × Circle) => (p.1.2 : ℂ)) :=
    contMDiff_circle_coe.comp ha2
  have hrot1 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : (EN × Circle) × (EN × Circle) => rot1 p.1.1.2.2) :=
    contDiff_rot1.contMDiff.comp ht
  have hrot2 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : (EN × Circle) × (EN × Circle) => rot2 p.1.1.2.2) :=
    contDiff_rot2.contMDiff.comp ht
  have h1 := hz1.add (contMDiff_complex_mul (contMDiff_complex_mul hu hrot1) hw1)
  have h2 := hz2.add (contMDiff_complex_mul hrot2 hw2)
  have h3 := ht.add ht'
  exact contMDiff_prodMk_space h1 (contMDiff_prodMk_space h2 h3)

lemma contMDiff_invG_prod :
    ContMDiff (𝓘(ℝ, EN).prod (𝓡 1)) (𝓘(ℝ, EN).prod (𝓡 1)) ∞ invG := by
  have ha1 : ContMDiff (𝓘(ℝ, EN).prod (𝓡 1)) 𝓘(ℝ, EN) ∞ (fun p : EN × Circle => p.1) :=
    contMDiff_fst
  have ha2 : ContMDiff (𝓘(ℝ, EN).prod (𝓡 1)) (𝓡 1) ∞ (fun p : EN × Circle => p.2) :=
    contMDiff_snd
  refine ContMDiff.prodMk ?_ ha2.inv
  have hz1 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : EN × Circle => p.1.1) :=
    contDiff_fst.contMDiff.comp ha1
  have hz2 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : EN × Circle => p.1.2.1) :=
    (contDiff_fst.comp contDiff_snd).contMDiff.comp ha1
  have ht : ContMDiff _ 𝓘(ℝ, ℝ) ∞ (fun p : EN × Circle => p.1.2.2) :=
    (contDiff_snd.comp contDiff_snd).contMDiff.comp ha1
  have huinv : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : EN × Circle => ((p.2⁻¹ : Circle) : ℂ)) :=
    contMDiff_circle_coe.comp ha2.inv
  have hrot1 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : EN × Circle => rot1 (-p.1.2.2)) :=
    contDiff_rot1.contMDiff.comp ht.neg
  have hrot2 : ContMDiff _ 𝓘(ℝ, ℂ) ∞ (fun p : EN × Circle => rot2 (-p.1.2.2)) :=
    contDiff_rot2.contMDiff.comp ht.neg
  have h1 := (contMDiff_complex_mul (contMDiff_complex_mul huinv hrot1) hz1).neg
  have h2 := (contMDiff_complex_mul hrot2 hz2).neg
  have h3 := ht.neg
  exact contMDiff_prodMk_space h1 (contMDiff_prodMk_space h2 h3)

local instance instLieGroupMautnerG : LieGroup 𝓘(ℝ, EG) ∞ MautnerG where
  contMDiff_mul := by
    have h := contMDiff_mulG_prod
    rwa [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := EN) (F := EK)] at h
  contMDiff_inv := by
    have h := contMDiff_invG_prod
    rwa [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := EN) (F := EK)] at h

def mautnerIota : MautnerN →* MautnerG where
  toFun n := ((n : EN), (1 : Circle))
  map_one' := rfl
  map_mul' a b := by
    change (mulN a b, (1 : Circle)) = mulG (a, 1) (b, 1)
    apply Prod.ext
    · apply Prod.ext
      · simp only [mulN, mulG, Circle.coe_one]; ring
      · apply Prod.ext <;> simp only [mulN, mulG]
    · simp only [mulG, mul_one]

def mautnerPi : MautnerG →* Circle where
  toFun g := g.2
  map_one' := rfl
  map_mul' _ _ := rfl

def mautnerEta : Circle →* MautnerG where
  toFun u := (((0, 0, 0) : EN), u)
  map_one' := rfl
  map_mul' u v := by
    change (((0, 0, 0) : EN), u * v) = mulG ((0, 0, 0), u) ((0, 0, 0), v)
    apply Prod.ext
    · apply Prod.ext
      · simp only [mulG]; ring
      · apply Prod.ext <;> simp only [mulG] <;> ring
    · rfl

lemma mautner_splitExact : IsSplitExactLieSeq EN EG EK mautnerIota mautnerPi mautnerEta := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ContMDiff 𝓘(ℝ, EN) (𝓘(ℝ, EN).prod (𝓡 1)) ∞ (fun n : EN => (n, (1 : Circle))) :=
      contMDiff_id.prodMk contMDiff_const
    rwa [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := EN) (F := EK)] at h
  · have h : ContMDiff (𝓘(ℝ, EN).prod (𝓡 1)) (𝓡 1) ∞ (fun g : EN × Circle => g.2) :=
      contMDiff_snd
    rwa [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := EN) (F := EK)] at h
  · have h : ContMDiff (𝓡 1) (𝓘(ℝ, EN).prod (𝓡 1)) ∞ (fun u : Circle => (((0, 0, 0) : EN), u)) :=
      contMDiff_const.prodMk contMDiff_id
    rwa [← modelWithCornersSelf_prod (𝕜 := ℝ) (E := EN) (F := EK)] at h
  · intro a b hab
    exact congrArg Prod.fst hab
  · intro u
    exact ⟨mautnerEta u, rfl⟩
  · intro g
    constructor
    · intro hg
      refine ⟨g.1, ?_⟩
      exact Prod.ext rfl hg.symm
    · rintro ⟨n, rfl⟩
      rfl
  · intro u
    rfl

/-! ## Section 5: Schur's Lemma and the finite-multiplicity contradiction -/

section Schur

variable {G H : Type} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restrict a unitary representation to a complete invariant subspace. -/
def subrep (ρ : UnitaryRep G H) (W : Submodule ℂ H) [CompleteSpace W]
    (hW_inv : ρ.IsInvariant W) : UnitaryRep G W where
  toHom :=
    { toFun := fun g =>
        { toFun := fun x => ⟨ρ.toHom g x.1, hW_inv g x.1 x.2⟩
          invFun := fun x => ⟨ρ.toHom g⁻¹ x.1, hW_inv g⁻¹ x.1 x.2⟩
          left_inv := fun x => Subtype.ext <| by
            have := congrArg (fun U : H ≃ₗᵢ[ℂ] H => U x.1)
              (by rw [← map_mul, inv_mul_cancel, map_one] : ρ.toHom g⁻¹ * ρ.toHom g = 1)
            exact this
          right_inv := fun x => Subtype.ext <| by
            have := congrArg (fun U : H ≃ₗᵢ[ℂ] H => U x.1)
              (by rw [← map_mul, mul_inv_cancel, map_one] : ρ.toHom g * ρ.toHom g⁻¹ = 1)
            exact this
          map_add' := fun x y => Subtype.ext (map_add (ρ.toHom g) x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul (ρ.toHom g) c x.1)
          norm_map' := fun x => (ρ.toHom g).norm_map x.1 }
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp }
  continuous_apply := fun x => (ρ.continuous_apply x.1).subtype_mk _

lemma subrep_apply (ρ : UnitaryRep G H) (W : Submodule ℂ H) [CompleteSpace W]
    (hW_inv : ρ.IsInvariant W) (g : G) (x : W) :
    ((subrep ρ W hW_inv).toHom g x : H) = ρ.toHom g x.1 :=
  rfl

/-- Conjugating bounded operators on `H` by a unitary equivalence `U : H ≃ₗᵢ[ℂ] H` is a
continuous `ℂ`-star-algebra endomorphism. -/
def conjStarAlgHom (U : H ≃ₗᵢ[ℂ] H) : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun A := (U.toContinuousLinearEquiv.toContinuousLinearMap.comp A).comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by ext x; simp
  map_mul' A B := by ext x; simp
  map_zero' := by ext x; simp
  map_add' A B := by ext x; simp
  commutes' c := by ext x; simp [Algebra.algebraMap_eq_smul_one]
  map_star' A := by
    ext x
    apply ext_inner_right ℂ
    intro y
    change inner ℂ (U ((star A) (U.symm x))) y =
      inner ℂ (star ((U.toContinuousLinearEquiv.toContinuousLinearMap.comp A).comp
        U.symm.toContinuousLinearEquiv.toContinuousLinearMap) x) y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.adjoint_inner_left]
    rw [← U.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
    rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    rfl

lemma continuous_conjStarAlgHom (U : H ≃ₗᵢ[ℂ] H) : Continuous (conjStarAlgHom U) := by
  have h1 : Continuous (fun A : H →L[ℂ] H =>
      U.toContinuousLinearEquiv.toContinuousLinearMap.comp A) :=
    (ContinuousLinearMap.compL ℂ H H H U.toContinuousLinearEquiv.toContinuousLinearMap).continuous
  have h2 : Continuous (fun B : H →L[ℂ] H =>
      B.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
    ((ContinuousLinearMap.compL ℂ H H H).flip
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous
  exact h2.comp h1

/-- A self-adjoint bounded intertwiner of an irreducible unitary representation is a real
scalar multiple of the identity. -/
lemma schur_selfAdjoint {ρ : UnitaryRep G H} (hρ : ρ.IsIrreducible)
    (A : H →L[ℂ] H) (hA_sa : IsSelfAdjoint A)
    (hA_comm : ∀ g : G, ∀ v : H, A (ρ.toHom g v) = ρ.toHom g (A v)) :
    ∃ r : ℝ, A = (r : ℂ) • ContinuousLinearMap.id ℂ H := by
  have : Nontrivial H := hρ.1
  have : Nontrivial (H →L[ℂ] H) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h
    have := congrArg (fun T : H →L[ℂ] H => T x) h
    exact hx this
  obtain ⟨r, hr⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA_sa
  refine ⟨r, ?_⟩
  have hspec : ∀ s ∈ spectrum ℝ A, s = r := by
    intro s hs
    by_contra hsr
    set d : ℝ := |s - r|
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hsr)
    let f : ℝ → ℝ := fun x => max 0 (1 - 2 * |x - r| / d)
    let g : ℝ → ℝ := fun x => max 0 (1 - 2 * |x - s| / d)
    have hf_cont : Continuous f := by fun_prop
    have hg_cont : Continuous g := by fun_prop
    have hf_r : f r = 1 := by simp [f]
    have hg_s : g s = 1 := by simp [g]
    have hfg : ∀ x : ℝ, f x * g x = 0 := by
      intro x
      by_cases hxr : 2 * |x - r| < d
      · have hxs : d ≤ 2 * |x - s| := by
          have htri : d ≤ |x - r| + |x - s| := by
            have : s - r = (x - r) - (x - s) := by ring
            calc d = |s - r| := rfl
              _ = |(x - r) - (x - s)| := by rw [this]
              _ ≤ |x - r| + |x - s| := abs_sub _ _
          linarith
        have hgx : g x = 0 := by
          simp only [g, max_eq_left_iff]
          have : 1 ≤ 2 * |x - s| / d := (one_le_div hd).mpr hxs
          linarith
        simp [hgx]
      · push Not at hxr
        have hfx : f x = 0 := by
          simp only [f, max_eq_left_iff]
          have : 1 ≤ 2 * |x - r| / d := (one_le_div hd).mpr hxr
          linarith
        simp [hfx]
    have hmul : cfc f A * cfc g A = 0 := by
      rw [← cfc_mul f g A hf_cont.continuousOn hg_cont.continuousOn]
      have : (fun x => f x * g x) = (fun _ => (0 : ℝ)) := funext hfg
      rw [this, cfc_const (0 : ℝ) A, map_zero]
    have hcf_ne : cfc f A ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) ∈ spectrum ℝ (cfc f A) := by
        rw [cfc_map_spectrum f A hA_sa hf_cont.continuousOn]
        exact ⟨r, hr, hf_r⟩
      rw [h0, spectrum.zero_eq] at h1
      exact one_ne_zero h1
    have hcg_ne : cfc g A ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) ∈ spectrum ℝ (cfc g A) := by
        rw [cfc_map_spectrum g A hA_sa hg_cont.continuousOn]
        exact ⟨s, hs, hg_s⟩
      rw [h0, spectrum.zero_eq] at h1
      exact one_ne_zero h1
    have hcf_comm : ∀ u : G, ∀ v : H, (cfc f A) (ρ.toHom u v) = ρ.toHom u ((cfc f A) v) := by
      intro u v
      have hconjA : conjStarAlgHom (ρ.toHom u) A = A := by
        ext x
        change (ρ.toHom u) (A ((ρ.toHom u).symm x)) = A x
        rw [← hA_comm u ((ρ.toHom u).symm x), LinearIsometryEquiv.apply_symm_apply]
      have hconj := StarAlgHom.map_cfc (conjStarAlgHom (ρ.toHom u)) f A
        hf_cont.continuousOn (continuous_conjStarAlgHom (ρ.toHom u)) hA_sa (by rw [hconjA]; exact hA_sa)
      rw [hconjA] at hconj
      have hv := congrArg (fun T : H →L[ℂ] H => T (ρ.toHom u v)) hconj
      change (ρ.toHom u) ((cfc f A) ((ρ.toHom u).symm (ρ.toHom u v))) = (cfc f A) (ρ.toHom u v) at hv
      rw [LinearIsometryEquiv.symm_apply_apply] at hv
      exact hv.symm
    let W : Submodule ℂ H := LinearMap.ker (cfc f A).toLinearMap
    have hW_closed : IsClosed (W : Set H) := by
      change IsClosed ((⇑(cfc f A)) ⁻¹' {0})
      exact isClosed_singleton.preimage (cfc f A).continuous
    have hW_inv : ρ.IsInvariant W := by
      intro u v hv
      change (cfc f A) (ρ.toHom u v) = 0
      rw [hcf_comm u v, show (cfc f A) v = 0 from hv, map_zero]
    rcases hρ.2 W hW_closed hW_inv with hbot | htop
    · have : ∃ v : H, (cfc g A) v ≠ 0 := by
        by_contra h
        push Not at h
        exact hcg_ne (ContinuousLinearMap.ext h)
      obtain ⟨v, hv⟩ := this
      have hmem : (cfc g A) v ∈ W := by
        change (cfc f A) ((cfc g A) v) = 0
        have := congrArg (fun T : H →L[ℂ] H => T v) hmul
        exact this
      rw [hbot] at hmem
      exact hv hmem
    · apply hcf_ne
      ext v
      have hv : v ∈ W := by rw [htop]; trivial
      exact hv
  have hEq : cfc (id : ℝ → ℝ) A = cfc (fun _ : ℝ => r) A :=
    cfc_congr (fun s hs => hspec s hs)
  rw [cfc_id ℝ A hA_sa, cfc_const r A] at hEq
  rw [hEq]
  ext v
  simp [Algebra.algebraMap_eq_smul_one]

/-- Every bounded intertwiner of an irreducible unitary representation is a complex scalar
multiple of the identity. -/
lemma schur_end {ρ : UnitaryRep G H} (hρ : ρ.IsIrreducible)
    (T : H →L[ℂ] H)
    (hT_comm : ∀ g : G, ∀ v : H, T (ρ.toHom g v) = ρ.toHom g (T v)) :
    ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ H := by
  have hTstar_comm : ∀ g : G, ∀ v : H, (star T) (ρ.toHom g v) = ρ.toHom g ((star T) v) := by
    intro g v
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [← (ρ.toHom g⁻¹).inner_map_map (ρ.toHom g v) (T w)]
    have h1 : (ρ.toHom g⁻¹) ((ρ.toHom g) v) = v := by
      have := congrArg (fun U : H ≃ₗᵢ[ℂ] H => U v)
        (by rw [← map_mul, inv_mul_cancel, map_one] : ρ.toHom g⁻¹ * ρ.toHom g = 1)
      exact this
    rw [h1, ← hT_comm g⁻¹ w, ← ContinuousLinearMap.adjoint_inner_left]
    rw [← (ρ.toHom g).inner_map_map ((ContinuousLinearMap.adjoint T) v) ((ρ.toHom g⁻¹) w)]
    have h2 : (ρ.toHom g) ((ρ.toHom g⁻¹) w) = w := by
      have := congrArg (fun U : H ≃ₗᵢ[ℂ] H => U w)
        (by rw [← map_mul, mul_inv_cancel, map_one] : ρ.toHom g * ρ.toHom g⁻¹ = 1)
      exact this
    rw [h2]
  let A : H →L[ℂ] H := (2 : ℂ)⁻¹ • (T + star T)
  let B : H →L[ℂ] H := (2 * Complex.I)⁻¹ • (T - star T)
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hB_sa : IsSelfAdjoint B := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, RCLike.star_def, map_inv₀, map_mul, map_ofNat, Complex.conj_I]
    rw [← neg_sub (T v) ((star T) v), smul_neg, ← neg_smul]
    congr 1
    field_simp
  have hA_comm : ∀ g v, A (ρ.toHom g v) = ρ.toHom g (A v) := by
    intro g v
    simp only [A, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
      Pi.add_apply, hT_comm, hTstar_comm, map_smul, map_add]
  have hB_comm : ∀ g v, B (ρ.toHom g v) = ρ.toHom g (B v) := by
    intro g v
    simp only [B, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, hT_comm, hTstar_comm, map_smul, map_sub]
  obtain ⟨a, ha⟩ := schur_selfAdjoint hρ A hA_sa hA_comm
  obtain ⟨b, hb⟩ := schur_selfAdjoint hρ B hB_sa hB_comm
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
  ext v
  have hT_eq : T v = A v + Complex.I • B v := by
    simp only [A, B, FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_smul]
    have h1 : Complex.I * (2 * Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp
    rw [h1, ← smul_add]
    have h2 : (T v + (star T) v) + (T v - (star T) v) = (2 : ℂ) • T v := by
      rw [two_smul]; abel
    rw [h2, smul_smul]
    simp
  rw [hT_eq, ha, hb]
  simp [add_smul, mul_smul]

/-- A nonzero bounded intertwiner between two irreducible unitary representations yields a
unitary equivalence. -/
lemma schur_hom {H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ρ₁ : UnitaryRep G H₁} {ρ₂ : UnitaryRep G H₂}
    (hρ₁ : ρ₁.IsIrreducible) (hρ₂ : ρ₂.IsIrreducible)
    (T : H₁ →L[ℂ] H₂) (hT_ne : T ≠ 0)
    (hT_comm : ∀ g : G, ∀ v : H₁, T (ρ₁.toHom g v) = ρ₂.toHom g (T v)) :
    ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, ∀ g : G, ∀ v : H₁, U (ρ₁.toHom g v) = ρ₂.toHom g (U v) := by
  let S : H₂ →L[ℂ] H₁ := ContinuousLinearMap.adjoint T
  have hS_comm : ∀ g : G, ∀ w : H₂, S (ρ₂.toHom g w) = ρ₁.toHom g (S w) := by
    intro g w
    apply ext_inner_right ℂ
    intro v
    change inner ℂ (ContinuousLinearMap.adjoint T (ρ₂.toHom g w)) v = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    rw [← (ρ₂.toHom g⁻¹).inner_map_map (ρ₂.toHom g w) (T v)]
    have h1 : (ρ₂.toHom g⁻¹) ((ρ₂.toHom g) w) = w := by
      have := congrArg (fun U : H₂ ≃ₗᵢ[ℂ] H₂ => U w)
        (by rw [← map_mul, inv_mul_cancel, map_one] : ρ₂.toHom g⁻¹ * ρ₂.toHom g = 1)
      exact this
    rw [h1, ← hT_comm g⁻¹ v, ← ContinuousLinearMap.adjoint_inner_left]
    rw [← (ρ₁.toHom g).inner_map_map (S w) ((ρ₁.toHom g⁻¹) v)]
    have h2 : (ρ₁.toHom g) ((ρ₁.toHom g⁻¹) v) = v := by
      have := congrArg (fun U : H₁ ≃ₗᵢ[ℂ] H₁ => U v)
        (by rw [← map_mul, mul_inv_cancel, map_one] : ρ₁.toHom g * ρ₁.toHom g⁻¹ = 1)
      exact this
    rw [h2]
  let A : H₁ →L[ℂ] H₁ := S.comp T
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint T ∘L T) =
      ContinuousLinearMap.adjoint T ∘L T
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hA_comm : ∀ g v, A (ρ₁.toHom g v) = ρ₁.toHom g (A v) := by
    intro g v
    simp only [A, ContinuousLinearMap.comp_apply, hT_comm, hS_comm]
  obtain ⟨r, hr⟩ := schur_selfAdjoint hρ₁ A hA_sa hA_comm
  have hnorm_sq : ∀ v : H₁, r * ‖v‖ ^ 2 = ‖T v‖ ^ 2 := by
    intro v
    have h1 : inner ℂ (A v) v = (‖T v‖ : ℂ) ^ 2 := by
      change inner ℂ (ContinuousLinearMap.adjoint T (T v)) v = _
      rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
      simp
    have h2 : inner ℂ (A v) v = (r : ℂ) * (‖v‖ : ℂ) ^ 2 := by
      rw [hr]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp
    have h := congrArg Complex.re (h2.symm.trans h1)
    simpa [Complex.mul_re, sq] using h
  have hr_pos : 0 < r := by
    have : ∃ v : H₁, T v ≠ 0 := by
      by_contra h
      push Not at h
      exact hT_ne (ContinuousLinearMap.ext h)
    obtain ⟨v, hv⟩ := this
    have hv_pos : 0 < ‖v‖ ^ 2 := by
      have hv0 : v ≠ 0 := fun h0 => hv (by simp [h0])
      exact sq_pos_of_pos (norm_pos_iff.mpr hv0)
    have hTv_pos : 0 < ‖T v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith [hnorm_sq v]
  let c : ℝ := (Real.sqrt r)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hr_pos)
  let V : H₁ →ₗᵢ[ℂ] H₂ :=
    { toLinearMap := ((c : ℂ) • T).toLinearMap
      norm_map' := fun v => by
        have hsq : ‖((c : ℂ) • T) v‖ ^ 2 = ‖v‖ ^ 2 := by
          simp only [FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg hc_pos.le, mul_pow, c, inv_pow, Real.sq_sqrt hr_pos.le]
          rw [← hnorm_sq v]
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp
        change ‖((c : ℂ) • T) v‖ = ‖v‖
        nlinarith [norm_nonneg (((c : ℂ) • T) v), norm_nonneg v] }
  have hV_comm : ∀ g v, V (ρ₁.toHom g v) = ρ₂.toHom g (V v) := by
    intro g v
    change (c : ℂ) • T (ρ₁.toHom g v) = ρ₂.toHom g ((c : ℂ) • T v)
    rw [hT_comm g v, map_smul]
  have hrange_closed : IsClosed (LinearMap.range V.toLinearMap : Set H₂) :=
    V.isometry.isClosedEmbedding.isClosed_range
  have hrange_inv : ρ₂.IsInvariant (LinearMap.range V.toLinearMap) := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨ρ₁.toHom g v, hV_comm g v⟩
  have hrange_ne : LinearMap.range V.toLinearMap ≠ ⊥ := by
    intro hbot
    have : Nontrivial H₁ := hρ₁.1
    obtain ⟨v, hv⟩ := exists_ne (0 : H₁)
    have hmem : V v ∈ LinearMap.range V.toLinearMap := ⟨v, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm : ‖V v‖ = 0 := by simp [hmem]
    rw [V.norm_map] at hnorm
    exact hv (norm_eq_zero.mp hnorm)
  have hrange_top : LinearMap.range V.toLinearMap = ⊤ :=
    (hρ₂.2 _ hrange_closed hrange_inv).resolve_left hrange_ne
  have hV_surj : Function.Surjective V := by
    intro w
    have hw : w ∈ LinearMap.range V.toLinearMap := by rw [hrange_top]; trivial
    exact hw
  refine ⟨LinearIsometryEquiv.ofSurjective V hV_surj, fun g v => ?_⟩
  exact hV_comm g v

/-- The orthogonal projection onto a complete `ρ`-invariant subspace commutes with `ρ`. -/
lemma starProjection_comm_unitaryRep (ρ : UnitaryRep G H) (W : Submodule ℂ H) [CompleteSpace W]
    (hW_inv : ρ.IsInvariant W) (g : G) (v : H) :
    W.starProjection (ρ.toHom g v) = ρ.toHom g (W.starProjection v) := by
  have hmem : ρ.toHom g (W.starProjection v) ∈ W :=
    hW_inv g _ (W.starProjection_apply_mem v)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw => ?_
  rw [← map_sub, ← (ρ.toHom g⁻¹).inner_map_map]
  have h1 : (ρ.toHom g⁻¹) ((ρ.toHom g) (v - W.starProjection v)) = v - W.starProjection v := by
    have := congrArg (fun T : H ≃ₗᵢ[ℂ] H => T (v - W.starProjection v))
      (by rw [← map_mul, inv_mul_cancel, map_one] : ρ.toHom g⁻¹ * ρ.toHom g = 1)
    exact this
  rw [h1]
  have hsub : v - W.starProjection v ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have h0 := (Submodule.mem_orthogonal W _).mp hsub _ (hW_inv g⁻¹ w hw)
  exact inner_eq_zero_symm.mp h0

/-- If a unitary representation `ρ` on a nontrivial Hilbert space `H` commutes with a unitary
operator `U` that has no nonzero eigenvectors, then `ρ` is NOT an orthogonal direct sum of
irreducibles with finite multiplicity. -/
lemma not_finiteMultDirectSum_of_no_eigenvector {ρ : UnitaryRep G H} [Nontrivial H]
    (U : H ≃ₗᵢ[ℂ] H)
    (hU_comm : ∀ g : G, ∀ v : H, U (ρ.toHom g v) = ρ.toHom g (U v))
    (hU_no_eig : ∀ (lam : ℂ) (v : H), U v = lam • v → v = 0) :
    ¬ ρ.IsFiniteMultiplicityDirectSumOfIrreducibles := by
  classical
  rintro ⟨ι, W, hW_irr, hW_ortho, hW_dense, hW_fin⟩
  have hι_ne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsup : (⨆ i : ι, W i) = ⊥ := by simp
    have hbot : (⨆ i : ι, W i)ᗮ = ⊥ :=
      (Submodule.topologicalClosure_eq_top_iff).mp hW_dense
    rw [hsup] at hbot
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hx_orth : x ∈ (⊥ : Submodule ℂ H)ᗮ := by
      rw [Submodule.mem_orthogonal]; simp
    rw [hbot, Submodule.mem_bot] at hx_orth
    exact hx hx_orth
  obtain ⟨i₀⟩ := hι_ne
  have hW_complete : ∀ i : ι, CompleteSpace (W i) := fun i => (hW_irr i).1.completeSpace_coe
  have hsub_irr : ∀ (i : ι), have := hW_complete i;
      (subrep ρ (W i) (hW_irr i).2.1).IsIrreducible := by
    intro i
    have := hW_complete i
    refine ⟨?_, ?_⟩
    · rw [Submodule.nontrivial_iff_ne_bot]
      exact (hW_irr i).2.2.1
    · intro Usub hU_cl hU_inv
      let Uamb : Submodule ℂ H := Usub.map (W i).subtype
      have hUamb_le : Uamb ≤ W i := Submodule.map_subtype_le (W i) Usub
      have hUamb_cl : IsClosed (Uamb : Set H) := by
        have himg : (Uamb : Set H) = Subtype.val '' (Usub : Set (W i)) := rfl
        rw [himg]
        exact (hW_irr i).1.isClosedMap_subtype_val _ hU_cl
      have hUamb_inv : ρ.IsInvariant Uamb := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨(subrep ρ (W i) (hW_irr i).2.1).toHom g x, hU_inv g x hx, rfl⟩
      rcases (hW_irr i).2.2.2 Uamb hUamb_le hUamb_cl hUamb_inv with hbot | htop
      · left
        rw [eq_bot_iff]
        intro x hx
        have : (x : H) ∈ Uamb := ⟨x, hx, rfl⟩
        rw [hbot] at this
        exact Subtype.ext this
      · right
        rw [eq_top_iff]
        intro x _
        have : (x : H) ∈ Uamb := by rw [htop]; exact x.2
        rcases this with ⟨y, hy, hyx⟩
        have hxy : y = x := Subtype.ext hyx
        rwa [← hxy]
  let Fset : Set ι := { j : ι | ρ.SubspaceEquiv (W i₀) (W j) }
  have hF_fin : Fset.Finite := hW_fin i₀
  let F : Finset ι := hF_fin.toFinset
  have hi₀_mem : i₀ ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨LinearIsometryEquiv.refl ℂ (W i₀), fun _ _ _ => rfl⟩
  have hΦ_ex : ∀ i : { x // x ∈ F },
      ∃ Φ : W i₀ ≃ₗᵢ[ℂ] W i.1,
        ∀ (g : G) (v : W i₀) (hv : ρ.toHom g v.1 ∈ W i₀),
          (Φ ⟨ρ.toHom g v.1, hv⟩ : H) = ρ.toHom g (Φ v : H) :=
    fun i => (Set.Finite.mem_toFinset hF_fin).mp i.2
  let Φ : ∀ i : { x // x ∈ F }, W i₀ ≃ₗᵢ[ℂ] W i.1 := fun i => Classical.choose (hΦ_ex i)
  have hΦ_comm : ∀ (i : { x // x ∈ F }) (g : G) (v : W i₀) (hv : ρ.toHom g v.1 ∈ W i₀),
      (Φ i ⟨ρ.toHom g v.1, hv⟩ : H) = ρ.toHom g (Φ i v : H) :=
    fun i => Classical.choose_spec (hΦ_ex i)
  have hProj_zero_outside : ∀ (i : { x // x ∈ F }) (k : ι), k ∉ F →
      ∀ (v : W i₀),
        have := hW_complete k
        (W k).starProjection (U (Φ i v : H)) = 0 := by
    intro i k hk
    have := hW_complete i₀
    have := hW_complete k
    let T : W i₀ →L[ℂ] W k :=
      ((W k).orthogonalProjectionOnto.comp U.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((W i.1).subtypeL.comp (Φ i).toContinuousLinearEquiv.toContinuousLinearMap)
    have hT_comm : ∀ (g : G) (v : W i₀),
        T ((subrep ρ (W i₀) (hW_irr i₀).2.1).toHom g v) =
          (subrep ρ (W k) (hW_irr k).2.1).toHom g (T v) := by
      intro g v
      apply Subtype.ext
      change (W k).starProjection (U (Φ i ⟨ρ.toHom g v.1, (hW_irr i₀).2.1 g v.1 v.2⟩ : H)) =
        ρ.toHom g ((W k).starProjection (U (Φ i v : H)))
      rw [hΦ_comm i g v ((hW_irr i₀).2.1 g v.1 v.2), hU_comm g,
        starProjection_comm_unitaryRep ρ (W k) (hW_irr k).2.1 g]
    have hT_zero : T = 0 := by
      by_contra hT_ne
      obtain ⟨V, hV⟩ := schur_hom (hsub_irr i₀) (hsub_irr k) T hT_ne hT_comm
      apply hk
      rw [Set.Finite.mem_toFinset]
      refine ⟨V, fun g v hv => ?_⟩
      exact congrArg Subtype.val (hV g v)
    intro v
    have h0 := congrArg (fun f : W i₀ →L[ℂ] W k => (f v : H)) hT_zero
    simpa [T, Submodule.coe_orthogonalProjectionOnto_apply] using h0
  have hScalar : ∀ (j i : { x // x ∈ F }),
      ∃ m : ℂ, ∀ v : W i₀,
        have := hW_complete j.1
        (W j.1).starProjection (U (Φ i v : H)) = m • (Φ j v : H) := by
    intro j i
    have := hW_complete i₀
    have := hW_complete j.1
    let T : W i₀ →L[ℂ] W i₀ :=
      ((Φ j).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((W j.1).orthogonalProjectionOnto.comp U.toContinuousLinearEquiv.toContinuousLinearMap)).comp
        ((W i.1).subtypeL.comp (Φ i).toContinuousLinearEquiv.toContinuousLinearMap)
    have hstep : ∀ w : W i₀, (Φ j (T w) : H) = (W j.1).starProjection (U (Φ i w : H)) := by
      intro w
      simp only [T, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.apply_symm_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    have hT_comm : ∀ (g : G) (v : W i₀),
        T ((subrep ρ (W i₀) (hW_irr i₀).2.1).toHom g v) =
          (subrep ρ (W i₀) (hW_irr i₀).2.1).toHom g (T v) := by
      intro g v
      apply (Φ j).injective
      apply Subtype.ext
      rw [hstep]
      change (W j.1).starProjection (U (Φ i ⟨ρ.toHom g v.1, (hW_irr i₀).2.1 g v.1 v.2⟩ : H)) =
        (Φ j ⟨ρ.toHom g (T v).1, (hW_irr i₀).2.1 g (T v).1 (T v).2⟩ : H)
      rw [hΦ_comm j g (T v) ((hW_irr i₀).2.1 g (T v).1 (T v).2), hstep]
      rw [hΦ_comm i g v ((hW_irr i₀).2.1 g v.1 v.2), hU_comm g,
        starProjection_comm_unitaryRep ρ (W j.1) (hW_irr j.1).2.1 g]
    obtain ⟨m, hm⟩ := schur_end (hsub_irr i₀) T hT_comm
    refine ⟨m, fun v => ?_⟩
    have hv := congrArg (fun f : W i₀ →L[ℂ] W i₀ => (Φ j (f v) : H)) hm
    rw [hstep] at hv
    simpa using hv
  let M : Matrix { x // x ∈ F } { x // x ∈ F } ℂ := fun j i => Classical.choose (hScalar j i)
  have hM : ∀ (j i : { x // x ∈ F }) (v : W i₀),
      have := hW_complete j.1
      (W j.1).starProjection (U (Φ i v : H)) = M j i • (Φ j v : H) :=
    fun j i => Classical.choose_spec (hScalar j i)
  have hU_expand : ∀ (i : { x // x ∈ F }) (v : W i₀),
      U (Φ i v : H) = ∑ j : { x // x ∈ F }, M j i • (Φ j v : H) := by
    intro i v
    set diff : H := U (Φ i v : H) - ∑ j : { x // x ∈ F }, M j i • (Φ j v : H)
    have hall : ∀ k : ι, diff ∈ (W k)ᗮ := by
      intro k
      have := hW_complete k
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hsum_inner : inner ℂ u (∑ j : { x // x ∈ F }, M j i • (Φ j v : H)) =
          inner ℂ u (U (Φ i v : H)) := by
        rw [inner_sum]
        by_cases hk : k ∈ F
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · rw [← hM ⟨k, hk⟩ i v]
            have hsub := Submodule.sub_starProjection_mem_orthogonal (K := W k) (U (Φ i v : H))
            have h0 := (Submodule.mem_orthogonal (W k) _).mp hsub u hu
            rw [inner_sub_right] at h0
            exact (sub_eq_zero.mp h0).symm
          · intro j _ hjk
            have hne : k ≠ j.1 := fun heq => hjk (Subtype.ext heq.symm)
            rw [inner_smul_right, hW_ortho hne.symm (Φ j v).2 u hu, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · have hzero_sum : ∑ j : { x // x ∈ F }, inner ℂ u (M j i • (Φ j v : H)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : k ≠ j.1 := fun heq => hk (heq ▸ j.2)
            rw [inner_smul_right, hW_ortho hne.symm (Φ j v).2 u hu, mul_zero]
          rw [hzero_sum]
          have hproj0 := hProj_zero_outside i k hk v
          have hsub := Submodule.sub_starProjection_mem_orthogonal (K := W k) (U (Φ i v : H))
          have h0 := (Submodule.mem_orthogonal (W k) _).mp hsub u hu
          rw [hproj0] at h0
          simpa using h0.symm
      change inner ℂ u (U (Φ i v : H) - ∑ j : { x // x ∈ F }, M j i • (Φ j v : H)) = 0
      rw [inner_sub_right, hsum_inner, sub_self]
    have hdiff_orth : diff ∈ (⨆ k : ι, W k)ᗮ := by
      have hle : (⨆ k : ι, W k) ≤ (Submodule.span ℂ {diff})ᗮ := by
        refine iSup_le fun k => ?_
        intro u hu
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨a, rfl⟩
        rw [inner_smul_left]
        have h0 : inner ℂ u diff = 0 := (Submodule.mem_orthogonal (W k) diff).mp (hall k) u hu
        rw [inner_eq_zero_symm.mp h0, mul_zero]
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hmem := hle hw
      have h0 := (Submodule.mem_orthogonal _ _).mp hmem diff (Submodule.subset_span (Set.mem_singleton diff))
      exact inner_eq_zero_symm.mp h0
    have hbot : (⨆ k : ι, W k)ᗮ = ⊥ :=
      (Submodule.topologicalClosure_eq_top_iff).mp hW_dense
    rw [hbot] at hdiff_orth
    exact sub_eq_zero.mp hdiff_orth
  have : Nonempty { x // x ∈ F } := ⟨⟨i₀, hi₀_mem⟩⟩
  have : Nontrivial ({ x // x ∈ F } → ℂ) := Function.nontrivial
  let fM : Module.End ℂ ({ x // x ∈ F } → ℂ) := Matrix.toLin' M
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue fM
  obtain ⟨c, hc_mem, hc_ne⟩ := hlam.exists_hasEigenvector
  have hc_eig : ∀ j : { x // x ∈ F }, ∑ i : { x // x ∈ F }, M j i * c i = lam * c j := by
    intro j
    have h := congrFun (Module.End.mem_eigenspace_iff.mp hc_mem) j
    simpa [fM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
  have hw₀_ex : ∃ w₀ : W i₀, w₀ ≠ 0 := by
    have : Nontrivial (W i₀) := (Submodule.nontrivial_iff_ne_bot).mpr (hW_irr i₀).2.2.1
    exact exists_ne 0
  obtain ⟨w₀, hw₀⟩ := hw₀_ex
  let x : H := ∑ i : { x // x ∈ F }, c i • (Φ i w₀ : H)
  have hx_eig : U x = lam • x := by
    simp only [x, map_sum, map_smul, hU_expand, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i : { x // x ∈ F }, c i • (M j i • (Φ j w₀ : H))
        = ∑ i : { x // x ∈ F }, (M j i * c i) • (Φ j w₀ : H) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm]
      _ = (∑ i : { x // x ∈ F }, M j i * c i) • (Φ j w₀ : H) := by
          rw [Finset.sum_smul]
      _ = (lam * c j) • (Φ j w₀ : H) := by rw [hc_eig j]
      _ = lam • (c j • (Φ j w₀ : H)) := by rw [mul_smul]
  have hx_zero : x = 0 := hU_no_eig lam x hx_eig
  have hc_ex : ∃ i₁ : { x // x ∈ F }, c i₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc_ne (funext h)
  obtain ⟨i₁, hi₁⟩ := hc_ex
  have hinner0 : inner ℂ (Φ i₁ w₀ : H) x = 0 := by rw [hx_zero, inner_zero_right]
  have hinner_val : inner ℂ (Φ i₁ w₀ : H) x = c i₁ * (‖(Φ i₁ w₀ : H)‖ : ℂ) ^ 2 := by
    simp only [x, inner_sum]
    rw [Finset.sum_eq_single i₁]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp
    · intro i _ hii₁
      have hne : i₁.1 ≠ i.1 := fun heq => hii₁ (Subtype.ext heq.symm)
      rw [inner_smul_right, hW_ortho hne.symm (Φ i w₀).2 (Φ i₁ w₀).1 (Φ i₁ w₀).2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hinner_val] at hinner0
  have hnorm_ne : ((‖(Φ i₁ w₀ : H)‖ : ℂ) ^ 2) ≠ 0 := by
    have hw_ne : (Φ i₁ w₀ : H) ≠ 0 := by
      intro h0
      apply hw₀
      apply (Φ i₁).injective
      exact Subtype.ext (by simpa using h0)
    have hpos : (0 : ℝ) < ‖(Φ i₁ w₀ : H)‖ := norm_pos_iff.mpr hw_ne
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne')
  exact (mul_ne_zero hi₁ hnorm_ne) hinner0

end Schur


/-! ## Section 2: Irreducible unitary representation σ of MautnerN on L²(ℝ, ℂ) -/

/-- The Hilbert space `V_σ = L²(ℝ, ℂ)`. -/
abbrev Vσ : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- General `L²` norm squared as an integral of pointwise squared norm. -/
lemma L2_norm_sq_eq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ a, ‖(f : α → E) a‖ ^ 2 ∂μ := by
  have hinner : inner ℂ f f = ∫ a, inner ℂ ((f : α → E) a) ((f : α → E) a) ∂μ :=
    L2.inner_def f f
  have hre := congrArg (RCLike.re (K := ℂ)) hinner
  have hlhs : RCLike.re (inner ℂ f f) = ‖f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖f‖ : ℂ) ^ 2).re = ‖f‖ ^ 2
    norm_cast
  have hrhs : RCLike.re (∫ a, inner ℂ ((f : α → E) a) ((f : α → E) a) ∂μ) =
      ∫ a, ‖(f : α → E) a‖ ^ 2 ∂μ := by
    have hint : Integrable (fun a => inner ℂ ((f : α → E) a) ((f : α → E) a)) μ :=
      L2.integrable_inner f f
    rw [← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖(f : α → E) a‖ : ℂ) ^ 2).re = ‖(f : α → E) a‖ ^ 2
    norm_cast
  exact hlhs.symm.trans (hre.trans hrhs)

/-- For any `f ∈ L²(μ)`, `a ↦ ‖f a‖ ^ 2` is integrable. -/
lemma L2_integrable_norm_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : Lp E 2 μ) :
    Integrable (fun a => ‖(f : α → E) a‖ ^ 2) μ := by
  have hint := L2.integrable_inner (𝕜 := ℂ) f f
  have hre := hint.re
  refine hre.congr (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖(f : α → E) a‖ : ℂ) ^ 2).re = ‖(f : α → E) a‖ ^ 2
  norm_cast

/-- Translation unitary operator `(shiftOp t f)(s) = f(s + t)` on `L²(ℝ, ℂ)`. -/
def shiftOp (t : ℝ) : Vσ ≃ₗᵢ[ℂ] Vσ where
  toFun := Lp.compMeasurePreserving (fun s : ℝ => s + t) (measurePreserving_add_right volume t)
  invFun := Lp.compMeasurePreserving (fun s : ℝ => s + (-t)) (measurePreserving_add_right volume (-t))
  map_add' f g := map_add _ f g
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (measurePreserving_add_right volume t),
      Lp.coeFn_smul c (Lp.compMeasurePreserving (fun s => s + t) (measurePreserving_add_right volume t) f),
      Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume t),
      (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)]
      with s h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  left_inv f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun s : ℝ => s + t) (measurePreserving_add_right volume t) f)
      (measurePreserving_add_right volume (-t))
    have h2 := (measurePreserving_add_right volume (-t)).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume t))
    filter_upwards [h1, h2] with s hs1 hs2
    simp only [Function.comp_apply] at hs1 hs2
    rw [hs1, hs2, neg_add_cancel_right]
  right_inv f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun s : ℝ => s + (-t)) (measurePreserving_add_right volume (-t)) f)
      (measurePreserving_add_right volume t)
    have h2 := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume (-t)))
    filter_upwards [h1, h2] with s hs1 hs2
    simp only [Function.comp_apply] at hs1 hs2
    rw [hs1, hs2, add_neg_cancel_right]
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume t)

lemma shiftOp_coeFn (t : ℝ) (f : Vσ) :
    ((shiftOp t f : Vσ) : ℝ → ℂ) =ᵐ[volume] fun s => (f : ℝ → ℂ) (s + t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume t)

lemma shiftOp_zero : shiftOp 0 = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [shiftOp_coeFn 0 f] with s hs
  simpa using hs

lemma shiftOp_add (t t' : ℝ) : shiftOp (t + t') = shiftOp t * shiftOp t' := by
  ext1 f
  apply Lp.ext
  have h1 := shiftOp_coeFn (t + t') f
  have h2 := shiftOp_coeFn t (shiftOp t' f)
  have h3 := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
    (shiftOp_coeFn t' f)
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  simp only [Function.comp_apply] at hs3
  change ((shiftOp (t + t') f : Vσ) : ℝ → ℂ) s = ((shiftOp t (shiftOp t' f) : Vσ) : ℝ → ℂ) s
  rw [hs1, hs2, hs3, add_assoc]

/-- Strong continuity of translations on `L²(ℝ, ℂ)`. -/
lemma continuous_shiftOp (f : Vσ) : Continuous (fun t : ℝ => shiftOp t f) := by
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  have hε3_ne : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hε3).ne'
  obtain ⟨g, hg_cs, hg_dist, hg_cont, hg_memLp⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε3_ne
  let gLp : Vσ := hg_memLp.toLp g
  have hfg_dist : ‖f - gLp‖ ≤ ε / 3 := by
    have hcoe : ((f - gLp : Vσ) : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) - g := by
      filter_upwards [Lp.coeFn_sub f gLp, hg_memLp.coeFn_toLp] with s h1 h2
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2]
    have hnorm : ‖f - gLp‖ = (eLpNorm ((f : ℝ → ℂ) - g) 2 volume).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    rw [hnorm]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
    rwa [ENNReal.toReal_ofReal hε3.le] at hle
  obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : ℝ)
  set R' : ℝ := max R 0 + |t₀| + 1
  have hR'_pos : 0 < R' := by positivity
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at hg_uc
  set η : ℝ := (ε / 3) / Real.sqrt (2 * R' + 1)
  have hη_pos : 0 < η := div_pos hε3 (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc η hη_pos
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun t ht => ?_⟩
  have ht_δ : dist t t₀ < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht_1 : |t - t₀| ≤ 1 := by
    rw [Real.dist_eq] at ht
    exact le_of_lt (lt_of_lt_of_le ht (min_le_right _ _))
  have hg_shift_dist : ‖shiftOp t gLp - shiftOp t₀ gLp‖ < ε / 3 := by
    have hsq : ‖shiftOp t gLp - shiftOp t₀ gLp‖ ^ 2 =
        ∫ s, ‖g (s + t) - g (s + t₀)‖ ^ 2 ∂volume := by
      rw [L2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (shiftOp t gLp) (shiftOp t₀ gLp),
        shiftOp_coeFn t gLp, shiftOp_coeFn t₀ gLp,
        (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp hg_memLp.coeFn_toLp,
        (measurePreserving_add_right volume t₀).quasiMeasurePreserving.ae_eq_comp hg_memLp.coeFn_toLp]
        with s h1 h2 h3 h4 h5
      simp only [Pi.sub_apply, Function.comp_apply] at h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]
    have hsupp : ∀ s : ℝ, s ∉ Set.Icc (-R') R' → ‖g (s + t) - g (s + t₀)‖ ^ 2 = 0 := by
      intro s hs
      have hgt : g (s + t) = 0 := by
        by_contra hne
        have hmem : s + t ∈ tsupport g := subset_tsupport g hne
        have hball := hR hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
        have hb := abs_le.mp hball
        have ht1 := abs_le.mp ht_1
        have hmax := le_max_left R 0
        have ht0a := le_abs_self t₀
        have ht0b := neg_abs_le t₀
        apply hs
        exact ⟨by linarith, by linarith⟩
      have hgt0 : g (s + t₀) = 0 := by
        by_contra hne
        have hmem : s + t₀ ∈ tsupport g := subset_tsupport g hne
        have hball := hR hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
        have hb := abs_le.mp hball
        have hmax := le_max_left R 0
        have ht0a := le_abs_self t₀
        have ht0b := neg_abs_le t₀
        apply hs
        exact ⟨by linarith, by linarith⟩
      simp [hgt, hgt0]
    have hle_ind : ∀ s : ℝ, ‖g (s + t) - g (s + t₀)‖ ^ 2 ≤
        (Set.Icc (-R') R').indicator (fun _ => η ^ 2) s := by
      intro s
      by_cases hs : s ∈ Set.Icc (-R') R'
      · simp only [Set.indicator_of_mem hs]
        have hdist_pt : dist (s + t) (s + t₀) < δ := by
          simpa [Real.dist_eq] using ht_δ
        have hlt := hδ hdist_pt
        rw [dist_eq_norm] at hlt
        exact sq_le_sq' (by linarith [norm_nonneg (g (s + t) - g (s + t₀))]) hlt.le
      · simp only [Set.indicator_of_notMem hs, hsupp s hs, le_refl]
    have hint_lhs : Integrable (fun s => ‖g (s + t) - g (s + t₀)‖ ^ 2) volume := by
      have h := L2_integrable_norm_sq (shiftOp t gLp - shiftOp t₀ gLp)
      refine h.congr ?_
      filter_upwards [Lp.coeFn_sub (shiftOp t gLp) (shiftOp t₀ gLp),
        shiftOp_coeFn t gLp, shiftOp_coeFn t₀ gLp,
        (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp hg_memLp.coeFn_toLp,
        (measurePreserving_add_right volume t₀).quasiMeasurePreserving.ae_eq_comp hg_memLp.coeFn_toLp]
        with s h1 h2 h3 h4 h5
      simp only [Pi.sub_apply, Function.comp_apply] at h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]
    have hint_rhs : Integrable ((Set.Icc (-R') R').indicator (fun _ => η ^ 2)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hint_le : ∫ s, ‖g (s + t) - g (s + t₀)‖ ^ 2 ∂volume ≤
        ∫ s, (Set.Icc (-R') R').indicator (fun _ => η ^ 2) s ∂volume :=
      integral_mono hint_lhs hint_rhs hle_ind
    have hval : ∫ s, (Set.Icc (-R') R').indicator (fun _ => η ^ 2) s ∂volume =
        (2 * R') * η ^ 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp only [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ R' - -R'),
        smul_eq_mul]
      ring
    have hlt_sq : ‖shiftOp t gLp - shiftOp t₀ gLp‖ ^ 2 < (ε / 3) ^ 2 := by
      rw [hsq]
      calc ∫ s, ‖g (s + t) - g (s + t₀)‖ ^ 2 ∂volume
          ≤ 2 * R' * η ^ 2 := hval ▸ hint_le
        _ < (2 * R' + 1) * η ^ 2 := by nlinarith [sq_pos_of_pos hη_pos]
        _ = (ε / 3) ^ 2 := by
            simp only [η, div_pow, Real.sq_sqrt (show 0 ≤ 2 * R' + 1 by linarith)]
            field_simp
    nlinarith [norm_nonneg (shiftOp t gLp - shiftOp t₀ gLp)]
  rw [dist_eq_norm]
  calc ‖shiftOp t f - shiftOp t₀ f‖
      = ‖(shiftOp t (f - gLp) + (shiftOp t gLp - shiftOp t₀ gLp)) - shiftOp t₀ (f - gLp)‖ := by
          congr 1; simp only [map_sub]; abel
    _ ≤ ‖shiftOp t (f - gLp) + (shiftOp t gLp - shiftOp t₀ gLp)‖ + ‖shiftOp t₀ (f - gLp)‖ :=
          norm_sub_le _ _
    _ ≤ ‖shiftOp t (f - gLp)‖ + ‖shiftOp t gLp - shiftOp t₀ gLp‖ + ‖shiftOp t₀ (f - gLp)‖ := by
          linarith [norm_add_le (shiftOp t (f - gLp)) (shiftOp t gLp - shiftOp t₀ gLp)]
    _ = ‖f - gLp‖ + ‖shiftOp t gLp - shiftOp t₀ gLp‖ + ‖f - gLp‖ := by
          rw [(shiftOp t).norm_map, (shiftOp t₀).norm_map]
    _ < ε := by linarith

/-- Multiplication by a bounded measurable function `φ : ℝ → ℂ` on `L²(ℝ, ℂ)`. -/
lemma memLp_mul_of_bdd {φ : ℝ → ℂ} (hφ_meas : AEStronglyMeasurable φ volume)
    {C : ℝ} (hφ_bdd : ∀ s, ‖φ s‖ ≤ C) (f : Vσ) :
    MemLp (fun s => φ s * (f : ℝ → ℂ) s) 2 volume := by
  have h1 : MemLp (fun s => C * ‖(f : ℝ → ℂ) s‖) 2 volume :=
    (Lp.memLp f).norm.const_mul C
  refine h1.mono' (hφ_meas.mul (Lp.aestronglyMeasurable f)) (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hφ_bdd s) (norm_nonneg _)

def mulOp (φ : ℝ → ℂ) (hφ_meas : AEStronglyMeasurable φ volume)
    (C : ℝ) (hC : 0 ≤ C) (hφ_bdd : ∀ s, ‖φ s‖ ≤ C) : Vσ →L[ℂ] Vσ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp (fun s => φ s * (f : ℝ → ℂ) s)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_bdd hφ_meas hφ_bdd (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp (fun s => φ s * (f : ℝ → ℂ) s))
            ((memLp_mul_of_bdd hφ_meas hφ_bdd g).toLp (fun s => φ s * (g : ℝ → ℂ) s)),
          (memLp_mul_of_bdd hφ_meas hφ_bdd f).coeFn_toLp,
          (memLp_mul_of_bdd hφ_meas hφ_bdd g).coeFn_toLp,
          Lp.coeFn_add f g] with s h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_mul_of_bdd hφ_meas hφ_bdd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp (fun s => φ s * (f : ℝ → ℂ) s)),
          (memLp_mul_of_bdd hφ_meas hφ_bdd f).coeFn_toLp,
          Lp.coeFn_smul c f] with s h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    C
    (fun f => by
      change ‖(memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp (fun s => φ s * (f : ℝ → ℂ) s)‖ ≤ C * ‖f‖
      have hsq : ‖(memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp (fun s => φ s * (f : ℝ → ℂ) s)‖ ^ 2 ≤
          (C * ‖f‖) ^ 2 := by
        rw [L2_norm_sq_eq, mul_pow, L2_norm_sq_eq, ← integral_const_mul]
        have h1 : ∫ s, ‖((memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp
            (fun s => φ s * (f : ℝ → ℂ) s) : ℝ → ℂ) s‖ ^ 2 ∂volume =
            ∫ s, ‖φ s * (f : ℝ → ℂ) s‖ ^ 2 ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_mul_of_bdd hφ_meas hφ_bdd f).coeFn_toLp] with s hs
          rw [hs]
        rw [h1]
        have hint1 : Integrable (fun s => ‖φ s * (f : ℝ → ℂ) s‖ ^ 2) volume := by
          have h := L2_integrable_norm_sq
            ((memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp (fun s => φ s * (f : ℝ → ℂ) s))
          refine h.congr ?_
          filter_upwards [(memLp_mul_of_bdd hφ_meas hφ_bdd f).coeFn_toLp] with s hs
          rw [hs]
        have hint2 : Integrable (fun s => C ^ 2 * ‖(f : ℝ → ℂ) s‖ ^ 2) volume :=
          (L2_integrable_norm_sq f).const_mul (C ^ 2)
        refine integral_mono hint1 hint2 fun s => ?_
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (φ s)]) (hφ_bdd s))
          (sq_nonneg _)
      nlinarith [norm_nonneg ((memLp_mul_of_bdd hφ_meas hφ_bdd f).toLp
        (fun s => φ s * (f : ℝ → ℂ) s)), mul_nonneg hC (norm_nonneg f)])

lemma mulOp_coeFn {φ : ℝ → ℂ} (hφ_meas : AEStronglyMeasurable φ volume)
    (C : ℝ) (hC : 0 ≤ C) (hφ_bdd : ∀ s, ‖φ s‖ ≤ C) (f : Vσ) :
    ((mulOp φ hφ_meas C hC hφ_bdd f : Vσ) : ℝ → ℂ) =ᵐ[volume] fun s => φ s * (f : ℝ → ℂ) s :=
  (memLp_mul_of_bdd hφ_meas hφ_bdd f).coeFn_toLp

/-- The phase function `s ↦ exp(i * Re(z₁ e^{2πis} + z₂ e^{2πi√2 s}))`. -/
def phase (z1 z2 : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((z1 * rot1 s + z2 * rot2 s).re : ℂ))

lemma norm_phase (z1 z2 : ℂ) (s : ℝ) : ‖phase z1 z2 s‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma continuous_phase_s (z1 z2 : ℂ) : Continuous (phase z1 z2) := by
  unfold phase rot1 rot2
  fun_prop

lemma phase_zero (s : ℝ) : phase 0 0 s = 1 := by simp [phase]

lemma phase_mul_shift (z1 z2 w1 w2 : ℂ) (s t : ℝ) :
    phase z1 z2 s * phase w1 w2 (s + t) =
      phase (z1 + rot1 t * w1) (z2 + rot2 t * w2) s := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  have h1 : (z1 * rot1 s + z2 * rot2 s).re + (w1 * rot1 (s + t) + w2 * rot2 (s + t)).re =
      ((z1 + rot1 t * w1) * rot1 s + (z2 + rot2 t * w2) * rot2 s).re := by
    rw [← Complex.add_re]
    congr 1
    rw [rot1_add, rot2_add]
    ring
  rw [← mul_add, ← Complex.ofReal_add, h1]

lemma phase_add (z1 z2 w1 w2 : ℂ) (s : ℝ) :
    phase z1 z2 s * phase w1 w2 s = phase (z1 + w1) (z2 + w2) s := by
  have h := phase_mul_shift z1 z2 w1 w2 s 0
  simpa [rot1_zero, rot2_zero] using h

def phaseOp (z1 z2 : ℂ) : Vσ ≃ₗᵢ[ℂ] Vσ where
  toFun := mulOp (phase z1 z2) (continuous_phase_s z1 z2).aestronglyMeasurable 1 zero_le_one
    (fun s => (norm_phase z1 z2 s).le)
  invFun := mulOp (phase (-z1) (-z2)) (continuous_phase_s (-z1) (-z2)).aestronglyMeasurable 1
    zero_le_one (fun s => (norm_phase (-z1) (-z2) s).le)
  map_add' f g := map_add _ f g
  map_smul' c f := map_smul _ c f
  left_inv f := by
    apply Lp.ext
    filter_upwards [mulOp_coeFn (continuous_phase_s (-z1) (-z2)).aestronglyMeasurable 1 zero_le_one
        (fun s => (norm_phase (-z1) (-z2) s).le) _,
      mulOp_coeFn (continuous_phase_s z1 z2).aestronglyMeasurable 1 zero_le_one
        (fun s => (norm_phase z1 z2 s).le) f] with s h1 h2
    rw [h1, h2, ← mul_assoc, phase_add]
    simp [phase_zero]
  right_inv f := by
    apply Lp.ext
    filter_upwards [mulOp_coeFn (continuous_phase_s z1 z2).aestronglyMeasurable 1 zero_le_one
        (fun s => (norm_phase z1 z2 s).le) _,
      mulOp_coeFn (continuous_phase_s (-z1) (-z2)).aestronglyMeasurable 1 zero_le_one
        (fun s => (norm_phase (-z1) (-z2) s).le) f] with s h1 h2
    rw [h1, h2, ← mul_assoc, phase_add]
    simp [phase_zero]
  norm_map' f := by
    change ‖mulOp (phase z1 z2) (continuous_phase_s z1 z2).aestronglyMeasurable 1 zero_le_one
      (fun s => (norm_phase z1 z2 s).le) f‖ = ‖f‖
    have hsq : ‖mulOp (phase z1 z2) (continuous_phase_s z1 z2).aestronglyMeasurable 1 zero_le_one
        (fun s => (norm_phase z1 z2 s).le) f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [L2_norm_sq_eq, L2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [mulOp_coeFn (continuous_phase_s z1 z2).aestronglyMeasurable 1 zero_le_one
        (fun s => (norm_phase z1 z2 s).le) f] with s hs
      rw [hs, norm_mul, norm_phase, one_mul]
    nlinarith [norm_nonneg (mulOp (phase z1 z2) (continuous_phase_s z1 z2).aestronglyMeasurable 1
      zero_le_one (fun s => (norm_phase z1 z2 s).le) f), norm_nonneg f]

lemma phaseOp_coeFn (z1 z2 : ℂ) (f : Vσ) :
    ((phaseOp z1 z2 f : Vσ) : ℝ → ℂ) =ᵐ[volume] fun s => phase z1 z2 s * (f : ℝ → ℂ) s :=
  mulOp_coeFn (continuous_phase_s z1 z2).aestronglyMeasurable 1 zero_le_one
    (fun s => (norm_phase z1 z2 s).le) f

lemma continuous_phaseOp (f : Vσ) : Continuous (fun p : ℂ × ℂ => phaseOp p.1 p.2 f) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hsq : Filter.Tendsto (fun p : ℂ × ℂ => ‖phaseOp p.1 p.2 f - phaseOp p₀.1 p₀.2 f‖ ^ 2)
      (nhds p₀) (nhds 0) := by
    have heq : (fun p : ℂ × ℂ => ‖phaseOp p.1 p.2 f - phaseOp p₀.1 p₀.2 f‖ ^ 2) =
        fun p : ℂ × ℂ => ∫ s, ‖(phase p.1 p.2 s - phase p₀.1 p₀.2 s) * (f : ℝ → ℂ) s‖ ^ 2 ∂volume := by
      ext p
      rw [L2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (phaseOp p.1 p.2 f) (phaseOp p₀.1 p₀.2 f),
        phaseOp_coeFn p.1 p.2 f, phaseOp_coeFn p₀.1 p₀.2 f] with s h1 h2 h3
      simp only [Pi.sub_apply] at h1
      rw [h1, h2, h3, sub_mul]
    rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂volume := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => 4 * ‖(f : ℝ → ℂ) s‖ ^ 2) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun p => ?_
      have hsub := L2_integrable_norm_sq (phaseOp p.1 p.2 f - phaseOp p₀.1 p₀.2 f)
      have hae : (fun s => ‖((phaseOp p.1 p.2 f - phaseOp p₀.1 p₀.2 f : Vσ) : ℝ → ℂ) s‖ ^ 2) =ᵐ[volume]
          fun s => ‖(phase p.1 p.2 s - phase p₀.1 p₀.2 s) * (f : ℝ → ℂ) s‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (phaseOp p.1 p.2 f) (phaseOp p₀.1 p₀.2 f),
          phaseOp_coeFn p.1 p.2 f, phaseOp_coeFn p₀.1 p₀.2 f] with s h1 h2 h3
        simp only [Pi.sub_apply] at h1
        rw [h1, h2, h3, sub_mul]
      exact (hsub.congr hae).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => Filter.Eventually.of_forall fun s => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hb : ‖phase p.1 p.2 s - phase p₀.1 p₀.2 s‖ ≤ 2 := by
        calc ‖phase p.1 p.2 s - phase p₀.1 p₀.2 s‖
            ≤ ‖phase p.1 p.2 s‖ + ‖phase p₀.1 p₀.2 s‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_phase, norm_phase]; norm_num
      have hb2 : ‖phase p.1 p.2 s - phase p₀.1 p₀.2 s‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (phase p.1 p.2 s - phase p₀.1 p₀.2 s)]
      exact mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
    · exact (L2_integrable_norm_sq f).const_mul 4
    · refine Filter.Eventually.of_forall fun s => ?_
      have hcont : Continuous (fun p : ℂ × ℂ => ‖(phase p.1 p.2 s - phase p₀.1 p₀.2 s) * (f : ℝ → ℂ) s‖ ^ 2) := by
        unfold phase
        fun_prop
      simpa using hcont.tendsto p₀
  have hnorm : Filter.Tendsto (fun p : ℂ × ℂ => ‖phaseOp p.1 p.2 f - phaseOp p₀.1 p₀.2 f‖)
      (nhds p₀) (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-! ### Section 2b: Irreducibility of `σ` -/

/-- The irrational-slope winding map `γ(s) = (e^{2πis}, e^{2πi√2 s})` into `Circle × Circle`. -/
def gamma (s : ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * Real.sqrt 2 * s))

lemma continuous_gamma : Continuous gamma := by
  unfold gamma
  fun_prop

lemma gamma_fst_coe (s : ℝ) : ((gamma s).1 : ℂ) = rot1 s := by
  simp only [gamma, Circle.coe_exp, rot1]
  congr 1; push_cast; ring

lemma gamma_snd_coe (s : ℝ) : ((gamma s).2 : ℂ) = rot2 s := by
  simp only [gamma, Circle.coe_exp, rot2]
  congr 1; push_cast; ring

lemma gamma_injective : Function.Injective gamma := by
  intro s₁ s₂ h
  have h1 : rot1 s₁ = rot1 s₂ := by
    rw [← gamma_fst_coe, ← gamma_fst_coe, h]
  have h2 : rot2 s₁ = rot2 s₂ := by
    rw [← gamma_snd_coe, ← gamma_snd_coe, h]
  unfold rot1 at h1
  unfold rot2 at h2
  rw [Complex.exp_eq_exp_iff_exists_int] at h1 h2
  rcases h1 with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk_real : s₁ - s₂ = (k : ℝ) := by
    have hc : ((s₁ - s₂ : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        ((k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination hk
    exact Complex.ofReal_injective (mul_right_cancel₀ h2piI hc)
  have hm_real : Real.sqrt 2 * (s₁ - s₂) = (m : ℝ) := by
    have hc : ((Real.sqrt 2 * (s₁ - s₂) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        ((m : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; linear_combination hm
    exact Complex.ofReal_injective (mul_right_cancel₀ h2piI hc)
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero] at hk_real
    linarith
  · exfalso
    have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hq : ((m / k : ℚ) : ℝ) = Real.sqrt 2 := by
      push_cast
      rw [← hm_real, hk_real]
      field_simp
    exact irrational_sqrt_two ⟨m / k, hq⟩

/-- Trigonometric generator `E_{z1, z2} ∈ C(Circle × Circle, ℂ)`. -/
def trigElem (z1 z2 : ℂ) : C(Circle × Circle, ℂ) :=
  ⟨fun p => Complex.exp (Complex.I * ((z1 * (p.1 : ℂ) + z2 * (p.2 : ℂ)).re : ℂ)),
    by fun_prop⟩

lemma trigElem_comp_gamma (z1 z2 : ℂ) (s : ℝ) : trigElem z1 z2 (gamma s) = phase z1 z2 s := by
  simp only [trigElem, ContinuousMap.coe_mk, gamma_fst_coe, gamma_snd_coe, phase]

/-- The `StarSubalgebra` generated by `{ trigElem z1 z2 }` separates points on `Circle × Circle`. -/
lemma trigStarSubalgebra_dense :
    (StarAlgebra.adjoin ℂ (Set.range (fun p : ℂ × ℂ => trigElem p.1 p.2))).topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro p q hpq
  have hexpI_ne : Complex.exp Complex.I ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have h1 : (1 : ℝ) = (k : ℝ) * (2 * Real.pi) := by
      have hc : ((1 : ℝ) : ℂ) * Complex.I = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination hk
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hc)
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rcases lt_trichotomy k 0 with hklt | rfl | hkgt
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hklt
      nlinarith
    · simp at h1
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgt
      nlinarith
  by_cases h1 : p.1 ≠ q.1
  · have hd : (p.1 : ℂ) - (q.1 : ℂ) ≠ 0 := sub_ne_zero.mpr (fun heq => h1 (Subtype.ext heq))
    let z1 : ℂ := ((p.1 : ℂ) - (q.1 : ℂ))⁻¹
    refine ⟨trigElem z1 0, ⟨trigElem z1 0, StarAlgebra.subset_adjoin ℂ _ (Set.mem_range.mpr ⟨(z1, 0), rfl⟩), rfl⟩, ?_⟩
    intro heq
    have hre : (z1 * (p.1 : ℂ) + 0 * (p.2 : ℂ)).re = (z1 * (q.1 : ℂ) + 0 * (q.2 : ℂ)).re + 1 := by
      simp only [zero_mul, add_zero]
      have hsub : z1 * (p.1 : ℂ) - z1 * (q.1 : ℂ) = 1 := by
        rw [← mul_sub]; exact inv_mul_cancel₀ hd
      have hre_sub := congrArg Complex.re hsub
      simp only [Complex.sub_re, Complex.one_re] at hre_sub
      linarith
    simp only [trigElem, ContinuousMap.coe_mk] at heq
    rw [hre, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add] at heq
    have hne0 : Complex.exp (Complex.I * ((z1 * (q.1 : ℂ) + 0 * (q.2 : ℂ)).re : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hmul : Complex.exp (Complex.I * ((z1 * (q.1 : ℂ) + 0 * (q.2 : ℂ)).re : ℂ)) *
        Complex.exp Complex.I =
        Complex.exp (Complex.I * ((z1 * (q.1 : ℂ) + 0 * (q.2 : ℂ)).re : ℂ)) * 1 := by
      simpa using heq
    exact hexpI_ne (mul_left_cancel₀ hne0 hmul)
  · push Not at h1
    have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    have hd : (p.2 : ℂ) - (q.2 : ℂ) ≠ 0 := sub_ne_zero.mpr (fun heq => h2 (Subtype.ext heq))
    let z2 : ℂ := ((p.2 : ℂ) - (q.2 : ℂ))⁻¹
    refine ⟨trigElem 0 z2, ⟨trigElem 0 z2, StarAlgebra.subset_adjoin ℂ _ (Set.mem_range.mpr ⟨(0, z2), rfl⟩), rfl⟩, ?_⟩
    intro heq
    have hre : (0 * (p.1 : ℂ) + z2 * (p.2 : ℂ)).re = (0 * (q.1 : ℂ) + z2 * (q.2 : ℂ)).re + 1 := by
      simp only [zero_mul, zero_add]
      have hsub : z2 * (p.2 : ℂ) - z2 * (q.2 : ℂ) = 1 := by
        rw [← mul_sub]; exact inv_mul_cancel₀ hd
      have hre_sub := congrArg Complex.re hsub
      simp only [Complex.sub_re, Complex.one_re] at hre_sub
      linarith
    simp only [trigElem, ContinuousMap.coe_mk] at heq
    rw [hre, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add] at heq
    have hne0 : Complex.exp (Complex.I * ((0 * (q.1 : ℂ) + z2 * (q.2 : ℂ)).re : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have hmul : Complex.exp (Complex.I * ((0 * (q.1 : ℂ) + z2 * (q.2 : ℂ)).re : ℂ)) *
        Complex.exp Complex.I =
        Complex.exp (Complex.I * ((0 * (q.1 : ℂ) + z2 * (q.2 : ℂ)).re : ℂ)) * 1 := by
      simpa using heq
    exact hexpI_ne (mul_left_cancel₀ hne0 hmul)

/-- Multiplication operator on `L²(ℝ, ℂ)` associated with `h ∈ C(Circle × Circle, ℂ)` pulled back
along `gamma`. -/
def mulGammaOp (h : C(Circle × Circle, ℂ)) : Vσ →L[ℂ] Vσ :=
  mulOp (fun s => h (gamma s)) (h.continuous.comp continuous_gamma).aestronglyMeasurable
    ‖h‖ (norm_nonneg h) (fun s => ContinuousMap.norm_coe_le_norm h (gamma s))

lemma mulGammaOp_coeFn (h : C(Circle × Circle, ℂ)) (f : Vσ) :
    ((mulGammaOp h f : Vσ) : ℝ → ℂ) =ᵐ[volume] fun s => h (gamma s) * (f : ℝ → ℂ) s :=
  mulOp_coeFn _ _ _ _ f

lemma mulGammaOp_trigElem (z1 z2 : ℂ) (f : Vσ) :
    mulGammaOp (trigElem z1 z2) f = phaseOp z1 z2 f := by
  apply Lp.ext
  filter_upwards [mulGammaOp_coeFn (trigElem z1 z2) f, phaseOp_coeFn z1 z2 f] with s h1 h2
  rw [h1, h2, trigElem_comp_gamma]

lemma norm_mulOp_le {φ : ℝ → ℂ} (hφ_meas : AEStronglyMeasurable φ volume)
    (C : ℝ) (hC : 0 ≤ C) (hφ_bdd : ∀ s, ‖φ s‖ ≤ C) (f : Vσ) :
    ‖mulOp φ hφ_meas C hC hφ_bdd f‖ ≤ C * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ hC _ |> fun h =>
    le_trans ((mulOp φ hφ_meas C hC hφ_bdd).le_opNorm f) (mul_le_mul_of_nonneg_right h (norm_nonneg f))

lemma norm_mulGammaOp_sub_le (h₁ h₂ : C(Circle × Circle, ℂ)) (f : Vσ) :
    ‖mulGammaOp h₁ f - mulGammaOp h₂ f‖ ≤ ‖h₁ - h₂‖ * ‖f‖ := by
  have heq : mulGammaOp h₁ f - mulGammaOp h₂ f = mulGammaOp (h₁ - h₂) f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (mulGammaOp h₁ f) (mulGammaOp h₂ f),
      mulGammaOp_coeFn h₁ f, mulGammaOp_coeFn h₂ f, mulGammaOp_coeFn (h₁ - h₂) f]
      with s ha hb hc hd
    simp only [Pi.sub_apply, ContinuousMap.coe_sub] at ha hd ⊢
    rw [ha, hb, hc, hd, sub_mul]
  rw [heq]
  exact norm_mulOp_le _ _ _ _ f

/-- If a self-adjoint operator `P : Vσ →L[ℂ] Vσ` commutes with all `phaseOp z1 z2`, then `P`
commutes with `mulGammaOp h` for EVERY `h ∈ C(Circle × Circle, ℂ)`. -/
lemma comm_mulGammaOp_of_comm_phaseOp (P : Vσ →L[ℂ] Vσ) (hP_sa : IsSelfAdjoint P)
    (hP_phase : ∀ z1 z2 : ℂ, ∀ f : Vσ, P (phaseOp z1 z2 f) = phaseOp z1 z2 (P f)) :
    ∀ (h : C(Circle × Circle, ℂ)) (f : Vσ), P (mulGammaOp h f) = mulGammaOp h (P f) := by
  let CommSet : StarSubalgebra ℂ C(Circle × Circle, ℂ) :=
    { carrier := { h | ∀ f : Vσ, P (mulGammaOp h f) = mulGammaOp h (P f) }
      mul_mem' := fun {h₁ h₂} hh₁ hh₂ f => by
        have hmul : ∀ g : Vσ, mulGammaOp (h₁ * h₂) g = mulGammaOp h₁ (mulGammaOp h₂ g) := by
          intro g
          apply Lp.ext
          filter_upwards [mulGammaOp_coeFn (h₁ * h₂) g,
            mulGammaOp_coeFn h₁ (mulGammaOp h₂ g), mulGammaOp_coeFn h₂ g] with s ha hb hc
          simp only [ContinuousMap.coe_mul, Pi.mul_apply] at ha
          rw [ha, hb, hc, mul_assoc]
        rw [hmul, hh₁, hh₂, ← hmul]
      add_mem' := fun {h₁ h₂} hh₁ hh₂ f => by
        have hadd : ∀ g : Vσ, mulGammaOp (h₁ + h₂) g = mulGammaOp h₁ g + mulGammaOp h₂ g := by
          intro g
          apply Lp.ext
          filter_upwards [mulGammaOp_coeFn (h₁ + h₂) g,
            Lp.coeFn_add (mulGammaOp h₁ g) (mulGammaOp h₂ g),
            mulGammaOp_coeFn h₁ g, mulGammaOp_coeFn h₂ g] with s ha hb hc hd
          simp only [ContinuousMap.coe_add, Pi.add_apply] at ha hb
          rw [ha, hb, hc, hd, add_mul]
        rw [hadd, map_add, hh₁, hh₂, ← hadd]
      algebraMap_mem' := fun c f => by
        have hsmul : ∀ g : Vσ, mulGammaOp (algebraMap ℂ C(Circle × Circle, ℂ) c) g = c • g := by
          intro g
          apply Lp.ext
          filter_upwards [mulGammaOp_coeFn (algebraMap ℂ C(Circle × Circle, ℂ) c) g,
            Lp.coeFn_smul c g] with s ha hb
          simp only [Algebra.algebraMap_eq_smul_one, ContinuousMap.coe_smul, ContinuousMap.coe_one,
            Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at ha hb ⊢
          rw [ha, hb]
        rw [hsmul, map_smul, hsmul]
      star_mem' := fun {h} hh f => by
        have hadj : ∀ g₁ g₂ : Vσ, inner ℂ (mulGammaOp (star h) g₁) g₂ =
            inner ℂ g₁ (mulGammaOp h g₂) := by
          intro g₁ g₂
          rw [L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [mulGammaOp_coeFn (star h) g₁, mulGammaOp_coeFn h g₂] with s ha hb
          rw [ha, hb]
          simp only [ContinuousMap.star_apply, RCLike.star_def, inner, mul_comm, map_mul,
            starRingEnd_self_apply]
          ring
        have hP_inner : ∀ g₁ g₂ : Vσ, inner ℂ (P g₁) g₂ = inner ℂ g₁ (P g₂) := by
          intro g₁ g₂
          have h1 := ContinuousLinearMap.adjoint_inner_left P g₂ g₁
          rw [← ContinuousLinearMap.star_eq_adjoint, hP_sa.star_eq] at h1
          exact h1
        apply ext_inner_right ℂ
        intro g
        rw [hP_inner, hadj, ← hh g, ← hP_inner, ← hadj] }
  have hle : StarAlgebra.adjoin ℂ (Set.range (fun p : ℂ × ℂ => trigElem p.1 p.2)) ≤ CommSet := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨⟨z1, z2⟩, rfl⟩ f
    change P (mulGammaOp (trigElem z1 z2) f) = mulGammaOp (trigElem z1 z2) (P f)
    rw [mulGammaOp_trigElem, mulGammaOp_trigElem, hP_phase]
  have hclosed : IsClosed (CommSet : Set C(Circle × Circle, ℂ)) := by
    have hset : (CommSet : Set C(Circle × Circle, ℂ)) =
        ⋂ f : Vσ, { h : C(Circle × Circle, ℂ) | P (mulGammaOp h f) = mulGammaOp h (P f) } := by
      ext h; simp [CommSet]
    rw [hset]
    refine isClosed_iInter fun f => ?_
    have hcont : ∀ g : Vσ, Continuous (fun h : C(Circle × Circle, ℂ) => mulGammaOp h g) := by
      intro g
      rw [Metric.continuous_iff]
      intro h₀ ε hε
      refine ⟨ε / (‖g‖ + 1), div_pos hε (by positivity), fun h hh => ?_⟩
      rw [dist_eq_norm] at hh ⊢
      calc ‖mulGammaOp h g - mulGammaOp h₀ g‖
          ≤ ‖h - h₀‖ * ‖g‖ := norm_mulGammaOp_sub_le h h₀ g
        _ < (ε / (‖g‖ + 1)) * (‖g‖ + 1) := by
            have h1 : ‖h - h₀‖ * ‖g‖ ≤ ‖h - h₀‖ * (‖g‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            have h2 : ‖h - h₀‖ * (‖g‖ + 1) < (ε / (‖g‖ + 1)) * (‖g‖ + 1) :=
              mul_lt_mul_of_pos_right hh (by positivity)
            linarith
        _ = ε := div_mul_cancel₀ ε (by positivity)
    exact isClosed_eq (P.continuous.comp (hcont f)) (hcont (P f))
  have htop : CommSet = ⊤ := by
    rw [eq_top_iff]
    have hcl := SetLike.coe_subset_coe.mp (Subalgebra.topologicalClosure_minimal (s := _)
      (show (StarAlgebra.adjoin ℂ (Set.range (fun p : ℂ × ℂ => trigElem p.1 p.2))).toSubalgebra ≤
        CommSet.toSubalgebra from hle) hclosed)
    intro h _
    have hmem : h ∈ (StarAlgebra.adjoin ℂ (Set.range (fun p : ℂ × ℂ => trigElem p.1 p.2))).topologicalClosure := by
      rw [trigStarSubalgebra_dense]; trivial
    exact hcl hmem
  intro h f
  have hh : h ∈ CommSet := by rw [htop]; trivial
  exact hh f

/-- From `C(Circle × Circle, ℂ)` via Tietze extension on `[-R, R]`, `P` commutes with
multiplication by any continuous compactly supported function `φ : ℝ → ℝ` taking values in `[0, 1]`. -/
lemma comm_mulOp_cc01_of_comm_mulGammaOp (P : Vσ →L[ℂ] Vσ)
    (hP_gamma : ∀ (h : C(Circle × Circle, ℂ)) (f : Vσ), P (mulGammaOp h f) = mulGammaOp h (P f))
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hφ_01 : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1) :
    ∀ f : Vσ,
      P (mulOp (fun s => (φ s : ℂ)) (Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable
        1 zero_le_one (fun s => by rw [Complex.norm_real, Real.norm_of_nonneg (hφ_01 s).1]; exact (hφ_01 s).2) f) =
      mulOp (fun s => (φ s : ℂ)) (Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable
        1 zero_le_one (fun s => by rw [Complex.norm_real, Real.norm_of_nonneg (hφ_01 s).1]; exact (hφ_01 s).2) (P f) := by
  obtain ⟨R₀, hR₀⟩ := hφ_cs.isBounded.subset_closedBall (0 : ℝ)
  set Mφ : Vσ →L[ℂ] Vσ := mulOp (fun s => (φ s : ℂ))
    (Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable 1 zero_le_one
    (fun s => by rw [Complex.norm_real, Real.norm_of_nonneg (hφ_01 s).1]; exact (hφ_01 s).2)
  -- For each `n : ℕ`, build `h_n : C(Circle × Circle, ℂ)` bounded by `1` agreeing with `φ` on `[-R_n, R_n]`.
  have hex_hn : ∀ n : ℕ, ∃ h : C(Circle × Circle, ℂ),
      (∀ p, ‖h p‖ ≤ 1) ∧ (∀ s ∈ Set.Icc (-(max R₀ 0 + (n : ℝ))) (max R₀ 0 + (n : ℝ)), h (gamma s) = (φ s : ℂ)) := by
    intro n
    set R : ℝ := max R₀ 0 + (n : ℝ)
    let K : Set ℝ := Set.Icc (-R) R
    have hK_compact : IsCompact K := isCompact_Icc
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    let S : Set (Circle × Circle) := gamma '' K
    have hS_closed : IsClosed S := (hK_compact.image continuous_gamma).isClosed
    let e : K ≃ S := Equiv.Set.imageOfInjOn gamma K (gamma_injective.injOn)
    have he_cont : Continuous e := continuous_gamma.subtype_map (fun _ hx => Set.mem_image_of_mem gamma hx)
    let homeo : K ≃ₜ S := he_cont.homeoOfEquivCompactToT2
    let fS : C(S, ℝ) := ⟨fun y => φ (homeo.symm y).1, hφ_cont.comp (continuous_subtype_val.comp homeo.symm.continuous)⟩
    obtain ⟨g_ext, hg_ext⟩ := ContinuousMap.exists_restrict_eq hS_closed fS
    let h_clamped : C(Circle × Circle, ℝ) :=
      ⟨fun p => max 0 (min 1 (g_ext p)), by fun_prop⟩
    let hC : C(Circle × Circle, ℂ) :=
      ⟨fun p => (h_clamped p : ℂ), Complex.continuous_ofReal.comp h_clamped.continuous⟩
    refine ⟨hC, ?_, ?_⟩
    · intro p
      simp only [hC, h_clamped, ContinuousMap.coe_mk, Complex.norm_real]
      have h0 : 0 ≤ max (0 : ℝ) (min 1 (g_ext p)) := le_max_left _ _
      have h1 : max (0 : ℝ) (min 1 (g_ext p)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.norm_of_nonneg h0]
      exact h1
    · intro s hs
      have hmemS : gamma s ∈ S := ⟨s, hs, rfl⟩
      have hg_val : g_ext (gamma s) = φ s := by
        have h1 := congrArg (fun u : C(S, ℝ) => u ⟨gamma s, hmemS⟩) hg_ext
        have h2 : homeo.symm ⟨gamma s, hmemS⟩ = ⟨s, hs⟩ := by
          apply homeo.injective
          simp only [Homeomorph.apply_symm_apply]
          rfl
        simpa [ContinuousMap.restrict_apply, fS, h2] using h1
      simp only [hC, h_clamped, ContinuousMap.coe_mk, hg_val]
      rw [min_eq_right (hφ_01 s).2, max_eq_right (hφ_01 s).1]
  let hn : ℕ → C(Circle × Circle, ℂ) := fun n => Classical.choose (hex_hn n)
  have hn_bdd : ∀ n p, ‖hn n p‖ ≤ 1 := fun n => (Classical.choose_spec (hex_hn n)).1
  have hn_eq : ∀ (n : ℕ), ∀ s ∈ Set.Icc (-(max R₀ 0 + (n : ℝ))) (max R₀ 0 + (n : ℝ)), hn n (gamma s) = (φ s : ℂ) :=
    fun n => (Classical.choose_spec (hex_hn n)).2
  have htend : ∀ g : Vσ, Filter.Tendsto (fun n : ℕ => mulGammaOp (hn n) g) Filter.atTop (nhds (Mφ g)) := by
    intro g
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Filter.Tendsto (fun n : ℕ => ‖mulGammaOp (hn n) g - Mφ g‖ ^ 2) Filter.atTop (nhds 0) := by
      have heq : (fun n : ℕ => ‖mulGammaOp (hn n) g - Mφ g‖ ^ 2) =
          fun n : ℕ => ∫ s, ‖(hn n (gamma s) - (φ s : ℂ)) * (g : ℝ → ℂ) s‖ ^ 2 ∂volume := by
        ext n
        rw [L2_norm_sq_eq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (mulGammaOp (hn n) g) (Mφ g),
          mulGammaOp_coeFn (hn n) g, mulOp_coeFn _ _ _ _ g] with s h1 h2 h3
        simp only [Pi.sub_apply] at h1
        rw [h1, h2, h3, sub_mul]
      rw [heq]
      have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂volume := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun s => 4 * ‖(g : ℝ → ℂ) s‖ ^ 2) ?_ ?_ ?_ ?_
      · intro n
        have hsub := L2_integrable_norm_sq (mulGammaOp (hn n) g - Mφ g)
        have hae : (fun s => ‖((mulGammaOp (hn n) g - Mφ g : Vσ) : ℝ → ℂ) s‖ ^ 2) =ᵐ[volume]
            fun s => ‖(hn n (gamma s) - (φ s : ℂ)) * (g : ℝ → ℂ) s‖ ^ 2 := by
          filter_upwards [Lp.coeFn_sub (mulGammaOp (hn n) g) (Mφ g),
            mulGammaOp_coeFn (hn n) g, mulOp_coeFn _ _ _ _ g] with s h1 h2 h3
          simp only [Pi.sub_apply] at h1
          rw [h1, h2, h3, sub_mul]
        exact (hsub.congr hae).aestronglyMeasurable
      · exact (L2_integrable_norm_sq g).const_mul 4
      · intro n
        refine Filter.Eventually.of_forall fun s => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hb : ‖hn n (gamma s) - (φ s : ℂ)‖ ≤ 2 := by
          calc ‖hn n (gamma s) - (φ s : ℂ)‖
              ≤ ‖hn n (gamma s)‖ + ‖(φ s : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by
                rw [Complex.norm_real, Real.norm_of_nonneg (hφ_01 s).1]
                exact add_le_add (hn_bdd n (gamma s)) (hφ_01 s).2
            _ = 2 := by norm_num
        have hb2 : ‖hn n (gamma s) - (φ s : ℂ)‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg (hn n (gamma s) - (φ s : ℂ))]
        exact mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
      · refine Filter.Eventually.of_forall fun s => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |s|)] with n hn_ge
        have hs_mem : s ∈ Set.Icc (-(max R₀ 0 + n)) (max R₀ 0 + n) := by
          have h1 : |s| ≤ (n : ℝ) := le_trans (Nat.le_ceil |s|) (by exact_mod_cast hn_ge)
          have h2 : 0 ≤ max R₀ 0 := le_max_right R₀ 0
          have h3 := abs_le.mp h1
          exact ⟨by linarith, by linarith⟩
        rw [hn_eq n s hs_mem, sub_self, zero_mul, norm_zero, zero_pow two_ne_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  intro f
  have h1 : Filter.Tendsto (fun n => P (mulGammaOp (hn n) f)) Filter.atTop (nhds (P (Mφ f))) :=
    (P.continuous.tendsto (Mφ f)).comp (htend f)
  have h2 : Filter.Tendsto (fun n => mulGammaOp (hn n) (P f)) Filter.atTop (nhds (Mφ (P f))) :=
    htend (P f)
  have heq : (fun n => P (mulGammaOp (hn n) f)) = (fun n => mulGammaOp (hn n) (P f)) :=
    funext fun n => hP_gamma (hn n) f
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Piecewise-linear trapezoid function: `1` on `[b, c]`, `0` outside `(a, d)`, values in `[0, 1]`. -/
def trap (a b c d : ℝ) (s : ℝ) : ℝ :=
  max 0 (min 1 (min ((s - a) / (b - a)) ((d - s) / (d - c))))

lemma continuous_trap (a b c d : ℝ) : Continuous (trap a b c d) := by
  unfold trap; fun_prop

lemma trap_01 (a b c d s : ℝ) : 0 ≤ trap a b c d s ∧ trap a b c d s ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma trap_eq_one {a b c d s : ℝ} (hab : a < b) (hcd : c < d) (hs1 : b ≤ s) (hs2 : s ≤ c) :
    trap a b c d s = 1 := by
  unfold trap
  have h1 : 1 ≤ (s - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  have h2 : 1 ≤ (d - s) / (d - c) := (one_le_div (by linarith)).mpr (by linarith)
  have h3 : 1 ≤ min ((s - a) / (b - a)) ((d - s) / (d - c)) := le_min h1 h2
  rw [min_eq_left h3, max_eq_right zero_le_one]

lemma trap_eq_zero_of_le {a b c d s : ℝ} (hab : a < b) (hs : s ≤ a) :
    trap a b c d s = 0 := by
  unfold trap
  have h1 : (s - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h2 : min 1 (min ((s - a) / (b - a)) ((d - s) / (d - c))) ≤ 0 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1)
  exact max_eq_left h2

lemma trap_eq_zero_of_ge {a b c d s : ℝ} (hcd : c < d) (hs : d ≤ s) :
    trap a b c d s = 0 := by
  unfold trap
  have h1 : (d - s) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h2 : min 1 (min ((s - a) / (b - a)) ((d - s) / (d - c))) ≤ 0 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h1)
  exact max_eq_left h2

lemma hasCompactSupport_trap {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    HasCompactSupport (trap a b c d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := d)) fun s hs => ?_
  rw [Function.mem_support] at hs
  constructor
  · by_contra hlt; push Not at hlt; exact hs (trap_eq_zero_of_le hab hlt.le)
  · by_contra hgt; push Not at hgt; exact hs (trap_eq_zero_of_ge hcd hgt.le)

/-- A real continuous compactly supported function taking values in `[0, 1]` as an element of `Vσ`. -/
def cc01ToLp (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) : Vσ :=
  ((Complex.continuous_ofReal.comp hφ_cont).memLp_of_hasCompactSupport
    (hφ_cs.comp_left Complex.ofReal_zero)).toLp (fun s => (φ s : ℂ))

lemma cc01ToLp_coeFn (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ((cc01ToLp φ hφ_cont hφ_cs : Vσ) : ℝ → ℂ) =ᵐ[volume] fun s => (φ s : ℂ) :=
  ((Complex.continuous_ofReal.comp hφ_cont).memLp_of_hasCompactSupport
    (hφ_cs.comp_left Complex.ofReal_zero)).coeFn_toLp

lemma Lp_coeFn_finset_sum {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : α → E) =ᵐ[μ] fun a => ∑ i ∈ s, (f i : α → E) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with a ha
    simpa using ha
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks]
    filter_upwards [Lp.coeFn_add (f k) (∑ i ∈ s, f i), ih] with a ha hih
    simp only [Pi.add_apply, Finset.sum_insert hks] at ha ⊢
    rw [ha, hih]

/-- Key lemma for irreducibility: if an orthogonal projection `P : Vσ →L[ℂ] Vσ` (`P^2 = P`,
`P* = P`) commutes with all `phaseOp z1 z2` and all `shiftOp t`, then `P = 0` or `P = id`. -/
lemma proj_eq_zero_or_id (P : Vσ →L[ℂ] Vσ) (hP_sa : IsSelfAdjoint P)
    (hP_idem : ∀ f : Vσ, P (P f) = P f)
    (hP_phase : ∀ z1 z2 : ℂ, ∀ f : Vσ, P (phaseOp z1 z2 f) = phaseOp z1 z2 (P f))
    (hP_shift : ∀ t : ℝ, ∀ f : Vσ, P (shiftOp t f) = shiftOp t (P f)) :
    P = 0 ∨ P = ContinuousLinearMap.id ℂ Vσ := by
  have hP_gamma := comm_mulGammaOp_of_comm_phaseOp P hP_sa hP_phase
  have hP_cc01 : ∀ (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
      (hφ_01 : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1) (f : Vσ),
      P (mulOp (fun s => (φ s : ℂ)) (Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable
        1 zero_le_one (fun s => by rw [Complex.norm_real, Real.norm_of_nonneg (hφ_01 s).1]; exact (hφ_01 s).2) f) =
      mulOp (fun s => (φ s : ℂ)) (Complex.continuous_ofReal.comp hφ_cont).aestronglyMeasurable
        1 zero_le_one (fun s => by rw [Complex.norm_real, Real.norm_of_nonneg (hφ_01 s).1]; exact (hφ_01 s).2) (P f) :=
    comm_mulOp_cc01_of_comm_mulGammaOp P hP_gamma
  -- Fix `ψ = trap (-1) 0 1 2` (`1` on `[0, 1]`), and let `h := P ψLp`.
  let ψ : ℝ → ℝ := trap (-1) 0 1 2
  have hψ_cont : Continuous ψ := continuous_trap _ _ _ _
  have hψ_cs : HasCompactSupport ψ := hasCompactSupport_trap (by norm_num) (by norm_num)
  have hψ_01 : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1 := fun s => trap_01 _ _ _ _ s
  let ψLp : Vσ := cc01ToLp ψ hψ_cont hψ_cs
  let h : Vσ := P ψLp
  let h₀ : ℝ → ℂ := (Lp.aestronglyMeasurable h).mk h
  have hh₀_meas : StronglyMeasurable h₀ := (Lp.aestronglyMeasurable h).stronglyMeasurable_mk
  have hh₀_ae : (h : ℝ → ℂ) =ᵐ[volume] h₀ := (Lp.aestronglyMeasurable h).ae_eq_mk
  -- For any `g : ℝ → ℝ` continuous in `[0, 1]` supported in `[0, 1]`, `P gLp =ᵐ g * h₀`.
  have hP_on_unit : ∀ (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
      (hg_01 : ∀ s, 0 ≤ g s ∧ g s ≤ 1) (hg_supp : ∀ s, s ∉ Set.Icc (0 : ℝ) 1 → g s = 0),
      ((P (cc01ToLp g hg_cont hg_cs) : Vσ) : ℝ → ℂ) =ᵐ[volume] fun s => (g s : ℂ) * h₀ s := by
    intro g hg_cont hg_cs hg_01 hg_supp
    have hmul_eq : mulOp (fun s => (g s : ℂ)) (Complex.continuous_ofReal.comp hg_cont).aestronglyMeasurable
        1 zero_le_one (fun s => by rw [Complex.norm_real, Real.norm_of_nonneg (hg_01 s).1]; exact (hg_01 s).2) ψLp =
        cc01ToLp g hg_cont hg_cs := by
      apply Lp.ext
      filter_upwards [mulOp_coeFn _ _ _ _ ψLp,
        cc01ToLp_coeFn ψ hψ_cont hψ_cs,
        cc01ToLp_coeFn g hg_cont hg_cs] with s h1 h2 h3
      rw [h1, h2, h3]
      by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
      · have hψ1 : ψ s = 1 := trap_eq_one (by norm_num) (by norm_num) hs.1 hs.2
        rw [hψ1, Complex.ofReal_one, mul_one]
      · rw [hg_supp s hs, Complex.ofReal_zero, zero_mul]
    rw [← hmul_eq, hP_cc01 g hg_cont hg_cs hg_01 ψLp]
    filter_upwards [mulOp_coeFn _ _ _ _ h, hh₀_ae] with s h1 h2
    rw [h1, h2]
  -- Take `φ = trap (1/8) (1/4) (3/4) (7/8)` and deduce `h₀ (s + t) = h₀ s` a.e. on `[3/8, 5/8]` for `|t| ≤ 1/8`.
  let φ : ℝ → ℝ := trap (1 / 8) (1 / 4) (3 / 4) (7 / 8)
  have hφ_cont : Continuous φ := continuous_trap _ _ _ _
  have hφ_cs : HasCompactSupport φ := hasCompactSupport_trap (by norm_num) (by norm_num)
  have hφ_01 : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1 := fun s => trap_01 _ _ _ _ s
  have hφ_supp : ∀ s, s ∉ Set.Icc (0 : ℝ) 1 → φ s = 0 := by
    intro s hs
    by_cases h1 : s ≤ 1 / 8
    · exact trap_eq_zero_of_le (by norm_num) h1
    · push Not at h1
      have h2 : 7 / 8 ≤ s := by
        by_contra hlt; push Not at hlt
        exact hs ⟨by linarith, by linarith⟩
      exact trap_eq_zero_of_ge (by norm_num) h2
  have hh₀_shift : ∀ t : ℝ, |t| ≤ 1 / 8 →
      ∀ᵐ s ∂volume, s ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) → h₀ (s + t) = h₀ s := by
    intro t ht
    let φt : ℝ → ℝ := fun s => φ (s + t)
    have hφt_cont : Continuous φt := hφ_cont.comp (continuous_id.add continuous_const)
    have hφt_cs : HasCompactSupport φt := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs => ?_
      rw [Function.mem_support] at hs
      have ht_b := abs_le.mp ht
      constructor
      · by_contra hlt; push Not at hlt
        exact hs (trap_eq_zero_of_le (by norm_num) (by linarith))
      · by_contra hgt; push Not at hgt
        exact hs (trap_eq_zero_of_ge (by norm_num) (by linarith))
    have hφt_01 : ∀ s, 0 ≤ φt s ∧ φt s ≤ 1 := fun s => hφ_01 (s + t)
    have hφt_supp : ∀ s, s ∉ Set.Icc (0 : ℝ) 1 → φt s = 0 := by
      intro s hs
      have ht_b := abs_le.mp ht
      by_cases h1 : s < 0
      · exact trap_eq_zero_of_le (by norm_num) (by linarith)
      · push Not at h1
        have h2 : 1 < s := by
          by_contra hle; push Not at hle; exact hs ⟨h1, hle⟩
        exact trap_eq_zero_of_ge (by norm_num) (by linarith)
    have hshift_eq : shiftOp t (cc01ToLp φ hφ_cont hφ_cs) = cc01ToLp φt hφt_cont hφt_cs := by
      apply Lp.ext
      filter_upwards [shiftOp_coeFn t (cc01ToLp φ hφ_cont hφ_cs),
        (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
          (cc01ToLp_coeFn φ hφ_cont hφ_cs),
        cc01ToLp_coeFn φt hφt_cont hφt_cs] with s h1 h2 h3
      simp only [Function.comp_apply] at h2
      rw [h1, h2, h3]
    have hP1 := hP_on_unit φt hφt_cont hφt_cs hφt_01 hφt_supp
    have hP2 : ((P (cc01ToLp φt hφt_cont hφt_cs) : Vσ) : ℝ → ℂ) =ᵐ[volume]
        fun s => (φt s : ℂ) * h₀ (s + t) := by
      rw [← hshift_eq, hP_shift t]
      filter_upwards [shiftOp_coeFn t (P (cc01ToLp φ hφ_cont hφ_cs)),
        (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
          (hP_on_unit φ hφ_cont hφ_cs hφ_01 hφ_supp)] with s h1 h2
      simp only [Function.comp_apply] at h2
      rw [h1, h2]
    filter_upwards [hP1, hP2] with s h1 h2 hs
    have heq : (φt s : ℂ) * h₀ s = (φt s : ℂ) * h₀ (s + t) := h1.symm.trans h2
    have ht_b := abs_le.mp ht
    have hφt1 : φt s = 1 := trap_eq_one (by norm_num) (by norm_num) (by linarith [hs.1]) (by linarith [hs.2])
    rw [hφt1, Complex.ofReal_one, one_mul, one_mul] at heq
    exact heq.symm
  -- Fubini on `[3/8, 5/8] × [0, 1/16]` shows `h₀ s = 16 * ∫ u in s..(s + 1/16), h₀ u` a.e. on `[3/8, 5/8]`.
  let μI : Measure ℝ := volume.restrict (Set.Icc (3 / 8 : ℝ) (5 / 8))
  let μJ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) (1 / 16))
  have hswap : ∫⁻ s, (∫⁻ t, ‖h₀ (s + t) - h₀ s‖ₑ ∂μJ) ∂μI = 0 := by
    have hmeas : Measurable (Function.uncurry fun s t : ℝ => ‖h₀ (s + t) - h₀ s‖ₑ) :=
      ((hh₀_meas.measurable.comp (measurable_fst.add measurable_snd)).sub
        (hh₀_meas.measurable.comp measurable_fst)).enorm
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have hinner0 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 16),
        ∫⁻ s, ‖h₀ (s + t) - h₀ s‖ₑ ∂μI = 0 := by
      intro t ht
      have htabs : |t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hae : (fun s => ‖h₀ (s + t) - h₀ s‖ₑ) =ᵐ[μI] 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hh₀_shift t htabs] with s hs hmem
        simp [hs hmem]
      rw [lintegral_congr_ae hae]; simp
    have hae_t : (fun t => ∫⁻ s, ‖h₀ (s + t) - h₀ s‖ₑ ∂μI) =ᵐ[μJ] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall hinner0
    rw [lintegral_congr_ae hae_t]; simp
  have hae_s_lint : (fun s => ∫⁻ t, ‖h₀ (s + t) - h₀ s‖ₑ ∂μJ) =ᵐ[μI] 0 := by
    have hmeas_int : Measurable (fun s => ∫⁻ t, ‖h₀ (s + t) - h₀ s‖ₑ ∂μJ) := by
      have hmeas : Measurable (Function.uncurry fun s t : ℝ => ‖h₀ (s + t) - h₀ s‖ₑ) :=
        ((hh₀_meas.measurable.comp (measurable_fst.add measurable_snd)).sub
          (hh₀_meas.measurable.comp measurable_fst)).enorm
      exact hmeas.lintegral_prod_right'
    exact (lintegral_eq_zero_iff hmeas_int).mp hswap
  -- Continuous moving average `H s = 16 * ∫ u in s..(s + 1/16), h₀ u`.
  have hh₀_locInt : ∀ a b : ℝ, IntervalIntegrable h₀ volume a b := by
    intro a b
    have hmem : MemLp h₀ 2 volume := (Lp.memLp h).ae_eq hh₀_ae
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    exact intervalIntegrable_iff.mpr ((hmem.restrict (Set.uIoc a b)).integrable one_le_two)
  let H : ℝ → ℂ := fun s => (16 : ℂ) * ∫ u in s..(s + 1 / 16), h₀ u
  have hH_cont : Continuous H := by
    have hprim : Continuous (fun b : ℝ => ∫ u in (0 : ℝ)..b, h₀ u) :=
      intervalIntegral.continuous_primitive hh₀_locInt 0
    have heq : H = fun s => (16 : ℂ) * ((∫ u in (0 : ℝ)..(s + 1 / 16), h₀ u) -
        (∫ u in (0 : ℝ)..s, h₀ u)) := by
      ext s
      rw [← intervalIntegral.integral_add_adjacent_intervals (hh₀_locInt 0 s)
        (hh₀_locInt s (s + 1 / 16))]
      ring
    rw [heq]
    exact continuous_const.mul ((hprim.comp (continuous_id.add continuous_const)).sub hprim)
  have hH_ae : ∀ᵐ s ∂volume, s ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) → h₀ s = H s := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae_s_lint
    filter_upwards [hae_s_lint] with s hs hmem
    have hlint0 : ∫⁻ t, ‖h₀ (s + t) - h₀ s‖ₑ ∂μJ = 0 := hs hmem
    have hmeas_t : Measurable (fun t : ℝ => ‖h₀ (s + t) - h₀ s‖ₑ) :=
      ((hh₀_meas.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).enorm
    have hae_t : (fun t => ‖h₀ (s + t) - h₀ s‖ₑ) =ᵐ[μJ] 0 :=
      (lintegral_eq_zero_iff hmeas_t).mp hlint0
    have hae_eq_t : (fun t => h₀ (s + t)) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (1 / 16))] fun _ => h₀ s := by
      have hsub : Set.Ioc (0 : ℝ) (1 / 16) ⊆ Set.Icc (0 : ℝ) (1 / 16) := Set.Ioc_subset_Icc_self
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub hae_t
      filter_upwards [h1] with t ht
      exact sub_eq_zero.mp (enorm_eq_zero.mp ht)
    have hint1 : ∫ t in (0 : ℝ)..(1 / 16), h₀ (s + t) = ∫ t in (0 : ℝ)..(1 / 16), h₀ s := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num)]
      exact integral_congr_ae hae_eq_t
    have hint2 : ∫ t in (0 : ℝ)..(1 / 16), h₀ (s + t) = ∫ u in s..(s + 1 / 16), h₀ u := by
      have hcomp := intervalIntegral.integral_comp_add_left h₀ s (a := (0 : ℝ)) (b := 1 / 16)
      simp only [add_zero] at hcomp
      exact hcomp
    have hint3 : ∫ t in (0 : ℝ)..(1 / 16), h₀ s = ((1 / 16 : ℝ) : ℂ) * h₀ s := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have hcomb : ∫ u in s..(s + 1 / 16), h₀ u = ((1 / 16 : ℝ) : ℂ) * h₀ s := by
      rw [← hint2, hint1, hint3]
    simp only [H, hcomb]
    push_cast; ring
  -- `H` is constant on `[7/16, 8/16]`: for any `s₁, s₂ ∈ [7/16, 8/16]`, `H s₁ = H s₂`.
  let c : ℂ := H (7 / 16)
  have hH_const : ∀ s ∈ Set.Icc (7 / 16 : ℝ) (8 / 16), H s = c := by
    intro s hs
    set t : ℝ := s - 7 / 16 with ht_def
    have ht_abs : |t| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hs.1, ht_def], by linarith [hs.2, ht_def]⟩
    have hae_H : ∀ᵐ x ∂volume, x ∈ Set.Icc (7 / 16 : ℝ) (8 / 16) → H (x + t) = H x := by
      have hH_shift : ∀ᵐ x ∂volume, x + t ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) → h₀ (x + t) = H (x + t) :=
        (measurePreserving_add_right volume t).quasiMeasurePreserving.ae hH_ae
      filter_upwards [hH_ae, hH_shift, hh₀_shift t ht_abs] with x hx1 hx2 hx3 hxmem
      have h1 : x ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) := ⟨by linarith [hxmem.1], by linarith [hxmem.2]⟩
      have h2 : x + t ∈ Set.Icc (3 / 8 : ℝ) (5 / 8) :=
        ⟨by linarith [hxmem.1, hs.1, ht_def], by linarith [hxmem.2, hs.2, ht_def]⟩
      rw [← hx2 h2, hx3 h1, hx1 h1]
    -- A continuous function agreeing a.e. on `[7/16, 8/16]` agrees everywhere on `[7/16, 8/16]`.
    have hcont_diff : Continuous (fun x => H (x + t) - H x) :=
      (hH_cont.comp (continuous_id.add continuous_const)).sub hH_cont
    have hzero_at : H ((7 / 16 : ℝ) + t) - H (7 / 16) = 0 := by
      by_contra hne
      have hopen : IsOpen { x : ℝ | H (x + t) - H x ≠ 0 } :=
        isClosed_singleton.isOpen_compl.preimage hcont_diff
      have hmem : (7 / 16 : ℝ) ∈ { x : ℝ | H (x + t) - H x ≠ 0 } := hne
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen (7 / 16) hmem
      set r : ℝ := min (δ / 2) (1 / 16)
      have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
      have hpos_vol : 0 < volume (Set.Ioo (7 / 16 : ℝ) (7 / 16 + r)) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hnull : volume { x : ℝ | x ∈ Set.Icc (7 / 16 : ℝ) (8 / 16) ∧ H (x + t) ≠ H x } = 0 := by
        have hset : { x : ℝ | x ∈ Set.Icc (7 / 16 : ℝ) (8 / 16) ∧ H (x + t) ≠ H x } =
            { x : ℝ | ¬ (x ∈ Set.Icc (7 / 16 : ℝ) (8 / 16) → H (x + t) = H x) } := by
          ext x; simp only [Set.mem_ofPred_eq]; tauto
        rw [hset, ← ae_iff]
        exact hae_H
      have hsub : Set.Ioo (7 / 16 : ℝ) (7 / 16 + r) ⊆
          { x : ℝ | x ∈ Set.Icc (7 / 16 : ℝ) (8 / 16) ∧ H (x + t) ≠ H x } := by
        intro x hx
        refine ⟨⟨hx.1.le, by linarith [hx.2, min_le_right (δ / 2) (1 / 16 : ℝ)]⟩, ?_⟩
        have hball : x ∈ Metric.ball (7 / 16 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1])]
          linarith [hx.2, min_le_left (δ / 2) (1 / 16 : ℝ)]
        exact sub_ne_zero.mp (hδ hball)
      have hle := measure_mono (μ := volume) hsub
      rw [hnull] at hle
      exact (not_le_of_gt hpos_vol) hle
    have hs_eq : (7 / 16 : ℝ) + t = s := by simp [t]
    rw [hs_eq] at hzero_at
    exact sub_eq_zero.mp hzero_at
  have hh₀_const_ae : ∀ᵐ s ∂volume, s ∈ Set.Icc (7 / 16 : ℝ) (8 / 16) → h₀ s = c := by
    filter_upwards [hH_ae] with s hs hmem
    rw [hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, hH_const s hmem]
  -- Hence `P gLp = c • gLp` for any `g ∈ C_c(ℝ, [0, 1])` supported in `[7/16, 8/16]`.
  have hP_small : ∀ (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
      (hg_01 : ∀ s, 0 ≤ g s ∧ g s ≤ 1) (hg_supp : ∀ s, s ∉ Set.Icc (7 / 16 : ℝ) (8 / 16) → g s = 0),
      P (cc01ToLp g hg_cont hg_cs) = c • cc01ToLp g hg_cont hg_cs := by
    intro g hg_cont hg_cs hg_01 hg_supp
    have hg_supp01 : ∀ s, s ∉ Set.Icc (0 : ℝ) 1 → g s = 0 :=
      fun s hs => hg_supp s (fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩)
    apply Lp.ext
    filter_upwards [hP_on_unit g hg_cont hg_cs hg_01 hg_supp01, hh₀_const_ae,
      Lp.coeFn_smul c (cc01ToLp g hg_cont hg_cs),
      cc01ToLp_coeFn g hg_cont hg_cs] with s h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    rw [h1, h3, h4]
    by_cases hs : s ∈ Set.Icc (7 / 16 : ℝ) (8 / 16)
    · rw [h2 hs, mul_comm]
    · rw [hg_supp s hs, Complex.ofReal_zero, zero_mul, mul_zero]
  -- Deduce `c = 0 ∨ c = 1` by testing on a nonzero trapezoid supported in `[7/16, 8/16]`.
  have hc_01 : c = 0 ∨ c = 1 := by
    let θ : ℝ → ℝ := trap (7 / 16) (15 / 32) (15 / 32) (8 / 16)
    have hθ_cont : Continuous θ := continuous_trap _ _ _ _
    have hθ_cs : HasCompactSupport θ := hasCompactSupport_trap (by norm_num) (by norm_num)
    have hθ_01 : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1 := fun s => trap_01 _ _ _ _ s
    have hθ_supp : ∀ s, s ∉ Set.Icc (7 / 16 : ℝ) (8 / 16) → θ s = 0 := by
      intro s hs
      by_cases h1 : s ≤ 7 / 16
      · exact trap_eq_zero_of_le (by norm_num) h1
      · push Not at h1
        have h2 : 8 / 16 ≤ s := by
          by_contra hlt; push Not at hlt; exact hs ⟨h1.le, hlt.le⟩
        exact trap_eq_zero_of_ge (by norm_num) h2
    let θLp : Vσ := cc01ToLp θ hθ_cont hθ_cs
    have hθ_ne : θLp ≠ 0 := by
      intro h0
      have hae : (fun s => (θ s : ℂ)) =ᵐ[volume] 0 := by
        filter_upwards [cc01ToLp_coeFn θ hθ_cont hθ_cs, Lp.coeFn_zero ℂ 2 volume] with s h1 h2
        change (θ s : ℂ) = 0
        rw [← h1]
        change (θLp : ℝ → ℂ) s = 0
        rw [h0]; exact h2
      have hpos : (0 : ℝ) < θ (15 / 32) := by
        have h1 : θ (15 / 32) = 1 := trap_eq_one (by norm_num) (by norm_num) le_rfl le_rfl
        linarith
      have hopen : IsOpen { s : ℝ | (θ s : ℂ) ≠ 0 } :=
        isClosed_singleton.isOpen_compl.preimage (Complex.continuous_ofReal.comp hθ_cont)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen (15 / 32) (Complex.ofReal_ne_zero.mpr hpos.ne')
      have hpos_vol : 0 < volume (Metric.ball (15 / 32 : ℝ) δ) := by
        rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith)
      have hnull : volume { s : ℝ | (θ s : ℂ) ≠ 0 } = 0 := by
        have hset : { s : ℝ | (θ s : ℂ) ≠ 0 } = { s : ℝ | ¬ ((θ s : ℂ) = 0) } := rfl
        rw [hset, ← ae_iff]
        exact hae
      exact (not_le_of_gt hpos_vol) (hnull ▸ measure_mono hδ)
    have hPθ : P θLp = c • θLp := hP_small θ hθ_cont hθ_cs hθ_01 hθ_supp
    have hidem : (c * c) • θLp = c • θLp := by
      rw [mul_smul, ← hPθ, ← map_smul, ← hPθ, hP_idem]
    have hsub0 : (c * c - c) • θLp = 0 := by rw [sub_smul, hidem, sub_self]
    rcases smul_eq_zero.mp hsub0 with hcc | h0
    · have : c * (c - 1) = 0 := by linear_combination hcc
      rcases mul_eq_zero.mp this with h0' | h1'
      · exact Or.inl h0'
      · exact Or.inr (sub_eq_zero.mp h1')
    · exact absurd h0 hθ_ne
  -- By translation invariance, `P gLp = c • gLp` for any `g ∈ C_c(ℝ, [0, 1])` supported in any interval of length `≤ 1/16`.
  have hP_any_small : ∀ (a : ℝ) (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
      (hg_01 : ∀ s, 0 ≤ g s ∧ g s ≤ 1) (hg_supp : ∀ s, s ∉ Set.Icc a (a + 1 / 16) → g s = 0),
      P (cc01ToLp g hg_cont hg_cs) = c • cc01ToLp g hg_cont hg_cs := by
    intro a g hg_cont hg_cs hg_01 hg_supp
    set t : ℝ := a - 7 / 16 with ht_def
    let g_sh : ℝ → ℝ := fun s => g (s + t)
    have hgsh_cont : Continuous g_sh := hg_cont.comp (continuous_id.add continuous_const)
    have hgsh_cs : HasCompactSupport g_sh := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (7 / 16 : ℝ)) (b := 8 / 16)) fun s hs => ?_
      rw [Function.mem_support] at hs
      by_contra hnot
      exact hs (hg_supp (s + t) (fun h => hnot ⟨by linarith [h.1, ht_def], by linarith [h.2, ht_def]⟩))
    have hgsh_01 : ∀ s, 0 ≤ g_sh s ∧ g_sh s ≤ 1 := fun s => hg_01 (s + t)
    have hgsh_supp : ∀ s, s ∉ Set.Icc (7 / 16 : ℝ) (8 / 16) → g_sh s = 0 :=
      fun s hs => hg_supp (s + t) (fun h => hs ⟨by linarith [h.1, ht_def], by linarith [h.2, ht_def]⟩)
    have hshift : shiftOp t (cc01ToLp g hg_cont hg_cs) = cc01ToLp g_sh hgsh_cont hgsh_cs := by
      apply Lp.ext
      filter_upwards [shiftOp_coeFn t (cc01ToLp g hg_cont hg_cs),
        (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp
          (cc01ToLp_coeFn g hg_cont hg_cs),
        cc01ToLp_coeFn g_sh hgsh_cont hgsh_cs] with s h1 h2 h3
      simp only [Function.comp_apply] at h2
      rw [h1, h2, h3]
    apply (shiftOp t).injective
    rw [← hP_shift t, hshift, hP_small g_sh hgsh_cont hgsh_cs hgsh_01 hgsh_supp, map_smul, hshift]
  -- Tent partition of unity `τ k s = max 0 (1 - |64 s - k|)` proves `P gLp = c • gLp` for EVERY `g ∈ C_c(ℝ, ℂ)`.
  have hP_cc : ∀ (g : ℝ → ℂ) (hg_cont : Continuous g) (hg_cs : HasCompactSupport g),
      let hg_mem := hg_cont.memLp_of_hasCompactSupport hg_cs (p := 2) (μ := volume)
      P (hg_mem.toLp g) = c • hg_mem.toLp g := by
    intro g hg_cont hg_cs
    dsimp only
    obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : ℝ)
    set N : ℕ := Nat.ceil (64 * max R 0) + 2
    let idx : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let τ : ℤ → ℝ → ℝ := fun k s => max 0 (1 - |64 * s - (k : ℝ)|)
    have hτ_cont : ∀ k, Continuous (τ k) := fun k => by unfold τ; fun_prop
    have hτ_01 : ∀ k s, 0 ≤ τ k s ∧ τ k s ≤ 1 := fun k s =>
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (64 * s - (k : ℝ))])⟩
    have hτ_supp : ∀ (k : ℤ) (s : ℝ), s ∉ Set.Icc (((k : ℝ) - 1) / 64) (((k : ℝ) - 1) / 64 + 1 / 16) → τ k s = 0 := by
      intro k s hs
      unfold τ
      rw [max_eq_left_iff]
      have hge : 1 ≤ |64 * s - (k : ℝ)| := by
        by_contra hlt; push Not at hlt
        have hb := abs_lt.mp hlt
        exact hs ⟨by linarith, by linarith⟩
      linarith
    have hτ_sum : ∀ s : ℝ, |s| ≤ max R 0 → ∑ k ∈ idx, τ k s = 1 := by
      intro s hs
      set m : ℤ := Int.floor (64 * s)
      have hm1 : (m : ℝ) ≤ 64 * s := Int.floor_le (64 * s)
      have hm2 : 64 * s < (m : ℝ) + 1 := Int.lt_floor_add_one (64 * s)
      have hm_in : m ∈ idx := by
        simp only [idx, Finset.mem_Icc]
        have hN : 64 * max R 0 ≤ (Nat.ceil (64 * max R 0) : ℝ) := Nat.le_ceil _
        have hsb := abs_le.mp hs
        constructor
        · have : -(N : ℝ) ≤ (m : ℝ) := by simp only [N]; push_cast; linarith
          exact_mod_cast this
        · have : (m : ℝ) ≤ (N : ℝ) := by simp only [N]; push_cast; linarith
          exact_mod_cast this
      have hm1_in : m + 1 ∈ idx := by
        simp only [idx, Finset.mem_Icc]
        have hN : 64 * max R 0 ≤ (Nat.ceil (64 * max R 0) : ℝ) := Nat.le_ceil _
        have hsb := abs_le.mp hs
        constructor
        · have : -(N : ℝ) ≤ ((m + 1 : ℤ) : ℝ) := by simp only [N]; push_cast; linarith
          exact_mod_cast this
        · have : ((m + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by simp only [N]; push_cast; linarith
          exact_mod_cast this
      have hzero_other : ∀ k ∈ idx, k ≠ m → k ≠ m + 1 → τ k s = 0 := by
        intro k _ hkm hkm1
        unfold τ
        rw [max_eq_left_iff]
        have hge : 1 ≤ |64 * s - (k : ℝ)| := by
          rcases lt_or_gt_of_ne hkm with hlt | hgt
          · have hk1 : (k : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hk2 : (m : ℝ) + 2 ≤ (k : ℝ) := by
              have : m + 2 ≤ k := by omega
              exact_mod_cast this
            rw [abs_of_nonpos (by linarith)]; linarith
        linarith
      have hsum2 : ∑ k ∈ idx, τ k s = τ m s + τ (m + 1) s := by
        rw [← Finset.sum_subset (s₁ := ({m, m + 1} : Finset ℤ))
          (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> assumption)
          (fun k hk hnot => hzero_other k hk (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])))]
        rw [Finset.sum_pair (by omega)]
      rw [hsum2]
      have h1 : τ m s = 1 - (64 * s - (m : ℝ)) := by
        unfold τ
        rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      have h2 : τ (m + 1) s = 64 * s - (m : ℝ) := by
        unfold τ
        push_cast
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      linarith
    -- On each small piece `k ∈ idx`, split `τ k * g` into 4 nonnegative bounded real parts!
    have hpiece : ∀ k : ℤ,
        let fk : ℝ → ℂ := fun s => (τ k s : ℂ) * g s
        let hfk_mem := ((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
          (hg_cs.mul_left) (p := 2) (μ := volume)
        P (hfk_mem.toLp fk) = c • hfk_mem.toLp fk := by
      intro k
      dsimp only
      -- Bound `‖g s‖ ≤ M` with `M > 0`.
      have hg_bdd : ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, ‖g s‖ ≤ M := by
        obtain ⟨M, hM⟩ := hg_cs.exists_bound_of_continuous hg_cont
        exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s => le_trans (hM s) (le_max_left _ _)⟩
      obtain ⟨M, hM_pos, hM⟩ := hg_bdd
      have hpart : ∀ (r : ℝ → ℝ), Continuous r → (∀ s, 0 ≤ r s ∧ r s ≤ M) →
          let q : ℝ → ℝ := fun s => τ k s * r s / M
          ∃ hq_cont : Continuous q, ∃ hq_cs : HasCompactSupport q,
            P (cc01ToLp q hq_cont hq_cs) = c • cc01ToLp q hq_cont hq_cs := by
        intro r hr_cont hr_bdd
        let q : ℝ → ℝ := fun s => τ k s * r s / M
        have hq_cont : Continuous q := ((hτ_cont k).mul hr_cont).div_const M
        have hq_supp : ∀ s : ℝ, s ∉ Set.Icc (((k : ℝ) - 1) / 64) (((k : ℝ) - 1) / 64 + 1 / 16) → q s = 0 := by
          intro s hs; simp only [q, hτ_supp k s hs, zero_mul, zero_div]
        have hq_cs : HasCompactSupport q :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun s hs => by
            by_contra hnot; exact (Function.mem_support.mp hs) (hq_supp s hnot)
        have hq_01 : ∀ s, 0 ≤ q s ∧ q s ≤ 1 := by
          intro s
          constructor
          · exact div_nonneg (mul_nonneg (hτ_01 k s).1 (hr_bdd s).1) hM_pos.le
          · rw [div_le_one hM_pos]
            calc τ k s * r s ≤ 1 * M := mul_le_mul (hτ_01 k s).2 (hr_bdd s).2 (hr_bdd s).1 zero_le_one
              _ = M := one_mul M
        exact ⟨hq_cont, hq_cs, hP_any_small (((k : ℝ) - 1) / 64) q hq_cont hq_cs hq_01 hq_supp⟩
      obtain ⟨h1c, h1s, h1P⟩ := hpart (fun s => max 0 (g s).re) (by fun_prop) (fun s =>
        ⟨le_max_left _ _, max_le hM_pos.le (le_trans (Complex.re_le_norm (g s)) (hM s))⟩)
      obtain ⟨h2c, h2s, h2P⟩ := hpart (fun s => max 0 (-(g s).re)) (by fun_prop) (fun s =>
        ⟨le_max_left _ _, max_le hM_pos.le (le_trans (by simpa using Complex.re_le_norm (-(g s))) (by simpa using hM s))⟩)
      obtain ⟨h3c, h3s, h3P⟩ := hpart (fun s => max 0 (g s).im) (by fun_prop) (fun s =>
        ⟨le_max_left _ _, max_le hM_pos.le (le_trans (Complex.im_le_norm (g s)) (hM s))⟩)
      obtain ⟨h4c, h4s, h4P⟩ := hpart (fun s => max 0 (-(g s).im)) (by fun_prop) (fun s =>
        ⟨le_max_left _ _, max_le hM_pos.le (le_trans (by simpa using Complex.im_le_norm (-(g s))) (by simpa using hM s))⟩)
      have hdecomp : (((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
            (hg_cs.mul_left) (p := 2) (μ := volume)).toLp (fun s => (τ k s : ℂ) * g s) =
          (M : ℂ) • (cc01ToLp _ h1c h1s - cc01ToLp _ h2c h2s +
            Complex.I • (cc01ToLp _ h3c h3s - cc01ToLp _ h4c h4s)) := by
        apply Lp.ext
        have hfk_coe : ((((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
            (hg_cs.mul_left) (p := 2) (μ := volume)).toLp (fun s => (τ k s : ℂ) * g s) : ℝ → ℂ) =ᵐ[volume]
            fun s => (τ k s : ℂ) * g s :=
          (((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
            (hg_cs.mul_left) (p := 2) (μ := volume)).coeFn_toLp
        filter_upwards [hfk_coe,
          Lp.coeFn_smul (M : ℂ) (cc01ToLp _ h1c h1s - cc01ToLp _ h2c h2s +
            Complex.I • (cc01ToLp _ h3c h3s - cc01ToLp _ h4c h4s)),
          Lp.coeFn_add (cc01ToLp _ h1c h1s - cc01ToLp _ h2c h2s)
            (Complex.I • (cc01ToLp _ h3c h3s - cc01ToLp _ h4c h4s)),
          Lp.coeFn_sub (cc01ToLp _ h1c h1s) (cc01ToLp _ h2c h2s),
          Lp.coeFn_smul Complex.I (cc01ToLp _ h3c h3s - cc01ToLp _ h4c h4s),
          Lp.coeFn_sub (cc01ToLp _ h3c h3s) (cc01ToLp _ h4c h4s),
          cc01ToLp_coeFn _ h1c h1s,
          cc01ToLp_coeFn _ h2c h2s,
          cc01ToLp_coeFn _ h3c h3s,
          cc01ToLp_coeFn _ h4c h4s]
          with s ha hb hc hd he hf h1v h2v h3v h4v
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hb hc hd he hf
        rw [ha, hb, hc, hd, he, hf, h1v, h2v, h3v, h4v]
        have hre : max (0 : ℝ) (g s).re - max 0 (-(g s).re) = (g s).re := by
          rcases le_total 0 (g s).re with h | h
          · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
          · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
        have him : max (0 : ℝ) (g s).im - max 0 (-(g s).im) = (g s).im := by
          rcases le_total 0 (g s).im with h | h
          · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
          · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
        have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
        have hgs : g s = ((g s).re : ℂ) + Complex.I * ((g s).im : ℂ) := by
          rw [mul_comm]; exact (Complex.re_add_im (g s)).symm
        conv_lhs => rw [hgs, ← hre, ← him]
        push_cast
        have hdiv : ∀ a : ℂ, (M : ℂ) * (a / (M : ℂ)) = a := fun a => mul_div_cancel₀ a hM_ne
        have hdivI : ∀ a : ℂ, (M : ℂ) * (Complex.I * (a / (M : ℂ))) = Complex.I * a := fun a => by
          rw [mul_left_comm, mul_div_cancel₀ a hM_ne]
        ring_nf
        simp only [mul_assoc, mul_inv_cancel₀ hM_ne, mul_one]
      rw [hdecomp]
      simp only [map_smul, map_add, map_sub, h1P, h2P, h3P, h4P]
      module
    -- Sum `hpiece k` over `k ∈ idx`!
    have hsum_Lp : (hg_cont.memLp_of_hasCompactSupport hg_cs (p := 2) (μ := volume)).toLp g =
        ∑ k ∈ idx, (((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
          (hg_cs.mul_left) (p := 2) (μ := volume)).toLp (fun s => (τ k s : ℂ) * g s) := by
      apply Lp.ext
      have hfin_ae : ((∑ k ∈ idx, (((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
            (hg_cs.mul_left) (p := 2) (μ := volume)).toLp (fun s => (τ k s : ℂ) * g s) : Vσ) : ℝ → ℂ) =ᵐ[volume]
          fun s => ∑ k ∈ idx, (τ k s : ℂ) * g s := by
        have h1 := Lp_coeFn_finset_sum idx (fun k =>
          (((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
            (hg_cs.mul_left) (p := 2) (μ := volume)).toLp (fun s => (τ k s : ℂ) * g s))
        have h2 : ∀ k ∈ idx, ((((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
            (hg_cs.mul_left) (p := 2) (μ := volume)).toLp (fun s => (τ k s : ℂ) * g s) : ℝ → ℂ) =ᵐ[volume]
            fun s => (τ k s : ℂ) * g s := fun k _ => MemLp.coeFn_toLp _
        have h3 : ∀ᵐ s ∂volume, ∀ k ∈ idx,
            ((((Complex.continuous_ofReal.comp (hτ_cont k)).mul hg_cont).memLp_of_hasCompactSupport
              (hg_cs.mul_left) (p := 2) (μ := volume)).toLp (fun s => (τ k s : ℂ) * g s) : ℝ → ℂ) s =
            (τ k s : ℂ) * g s := (ae_ball_iff (Finset.countable_toSet idx)).mpr h2
        filter_upwards [h1, h3] with s hs1 hs3
        rw [hs1]
        exact Finset.sum_congr rfl fun k hk => hs3 k hk
      filter_upwards [(hg_cont.memLp_of_hasCompactSupport hg_cs (p := 2) (μ := volume)).coeFn_toLp, hfin_ae]
        with s h1 h2
      rw [h1, h2, ← Finset.sum_mul]
      by_cases hg0 : g s = 0
      · simp [hg0]
      · have hmem : s ∈ tsupport g := subset_tsupport g hg0
        have hball := hR hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
        have hle : |s| ≤ max R 0 := le_trans hball (le_max_left R 0)
        have hsum1 : ∑ k ∈ idx, (τ k s : ℂ) = 1 := by
          rw [← Complex.ofReal_sum, hτ_sum s hle, Complex.ofReal_one]
        rw [hsum1, one_mul]
    rw [hsum_Lp, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => hpiece k
  -- By density of `C_c(ℝ, ℂ)` in `Vσ`, `P f = c • f` for all `f : Vσ`!
  have hP_all : ∀ f : Vσ, P f = c • f := by
    intro f
    apply eq_of_forall_dist_le
    intro ε hε
    set δ : ℝ := ε / (‖P‖ + ‖c‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨g, hg_cs, hg_dist, hg_cont, hg_memLp⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hδ).ne'
    let gLp : Vσ := (hg_cont.memLp_of_hasCompactSupport hg_cs (p := 2) (μ := volume)).toLp g
    have hfg : ‖f - gLp‖ ≤ δ := by
      have hcoe : ((f - gLp : Vσ) : ℝ → ℂ) =ᵐ[volume] (f : ℝ → ℂ) - g := by
        filter_upwards [Lp.coeFn_sub f gLp,
          (hg_cont.memLp_of_hasCompactSupport hg_cs (p := 2) (μ := volume)).coeFn_toLp] with s h1 h2
        simp only [Pi.sub_apply] at h1 ⊢
        rw [h1, h2]
      rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
      rwa [ENNReal.toReal_ofReal hδ.le] at hle
    have hPg : P gLp = c • gLp := hP_cc g hg_cont hg_cs
    rw [dist_eq_norm]
    calc ‖P f - c • f‖
        = ‖P (f - gLp) - c • (f - gLp)‖ := by
            congr 1; rw [map_sub, smul_sub, hPg]; abel
      _ ≤ ‖P (f - gLp)‖ + ‖c • (f - gLp)‖ := norm_sub_le _ _
      _ ≤ ‖P‖ * ‖f - gLp‖ + ‖c‖ * ‖f - gLp‖ := by
            rw [norm_smul]; exact add_le_add (P.le_opNorm _) le_rfl
      _ = (‖P‖ + ‖c‖) * ‖f - gLp‖ := by ring
      _ ≤ (‖P‖ + ‖c‖ + 1) * δ := by
            nlinarith [norm_nonneg (f - gLp), norm_nonneg P, norm_nonneg c]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rcases hc_01 with hc0 | hc1
  · left; ext f; rw [hP_all f, hc0, zero_smul]; rfl
  · right; ext f; rw [hP_all f, hc1, one_smul]; rfl


/-! ### Section 2c: Assembling `mautnerSigma` and proving irreducibility -/

def toEN (n : MautnerN) : EN := n
def ofEN (n : EN) : MautnerN := n
def projG1 (g : MautnerG) : EN := g.1
def projG2 (g : MautnerG) : Circle := g.2

/-- The unitary action of `n ∈ EN` on `Vσ = L²(ℝ, ℂ)`. -/
def sigmaEN (n : EN) : Vσ ≃ₗᵢ[ℂ] Vσ :=
  phaseOp n.1 n.2.1 * shiftOp n.2.2

lemma sigmaEN_coeFn (n : EN) (f : Vσ) :
    ((sigmaEN n f : Vσ) : ℝ → ℂ) =ᵐ[volume]
      fun s => phase n.1 n.2.1 s * (f : ℝ → ℂ) (s + n.2.2) := by
  filter_upwards [phaseOp_coeFn n.1 n.2.1 (shiftOp n.2.2 f), shiftOp_coeFn n.2.2 f] with s h1 h2
  change ((phaseOp n.1 n.2.1 (shiftOp n.2.2 f) : Vσ) : ℝ → ℂ) s = _
  rw [h1, h2]

lemma sigmaEN_one : sigmaEN ((0, 0, 0) : EN) = 1 := by
  ext1 f
  apply Lp.ext
  filter_upwards [sigmaEN_coeFn (0, 0, 0) f] with s hs
  change ((sigmaEN (0, 0, 0) f : Vσ) : ℝ → ℂ) s = (f : ℝ → ℂ) s
  rw [hs, phase_zero, one_mul, add_zero]

lemma sigmaEN_mul (a b : EN) : sigmaEN (mulN a b) = sigmaEN a * sigmaEN b := by
  ext1 f
  apply Lp.ext
  have h1 := sigmaEN_coeFn (mulN a b) f
  have h2 := sigmaEN_coeFn a (sigmaEN b f)
  have h3 := (measurePreserving_add_right volume a.2.2).quasiMeasurePreserving.ae_eq_comp
    (sigmaEN_coeFn b f)
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  simp only [Function.comp_apply] at hs3
  change ((sigmaEN (mulN a b) f : Vσ) : ℝ → ℂ) s = ((sigmaEN a (sigmaEN b f) : Vσ) : ℝ → ℂ) s
  rw [hs1, hs2, hs3, ← mul_assoc, phase_mul_shift]
  simp only [mulN, add_assoc]

lemma sigmaEN_inv_mul (a : EN) : sigmaEN (invN a) * sigmaEN a = 1 := by
  rw [← sigmaEN_mul]
  have h : mulN (invN a) a = (0, 0, 0) := by
    apply Prod.ext
    · simp only [mulN, invN]; ring
    · apply Prod.ext <;> simp only [mulN, invN] <;> ring
  rw [h, sigmaEN_one]

lemma sigmaEN_mul_inv (a : EN) : sigmaEN a * sigmaEN (invN a) = 1 := by
  rw [← sigmaEN_mul]
  have h : mulN a (invN a) = (0, 0, 0) := by
    apply Prod.ext
    · simp only [mulN, invN]
      have h1 : rot1 a.2.2 * rot1 (-a.2.2) = 1 := by rw [mul_comm, rot1_mul_neg]
      linear_combination -a.1 * h1
    · apply Prod.ext
      · simp only [mulN, invN]
        have h2 : rot2 a.2.2 * rot2 (-a.2.2) = 1 := by rw [mul_comm, rot2_mul_neg]
        linear_combination -a.2.1 * h2
      · simp only [mulN, invN]; ring
  rw [h, sigmaEN_one]

lemma continuous_mul_apply_EN (P : ℂ × ℂ → Vσ ≃ₗᵢ[ℂ] Vσ) (S : ℝ → Vσ ≃ₗᵢ[ℂ] Vσ)
    (hP : ∀ f, Continuous (fun p : ℂ × ℂ => P p f))
    (hS : ∀ f, Continuous (fun t : ℝ => S t f))
    (f : Vσ) : Continuous (fun n : EN => (P (n.1, n.2.1) * S n.2.2) f) := by
  rw [continuous_iff_continuousAt]
  intro n₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hcont_p : Continuous (fun n : EN => P (n.1, n.2.1) (S n₀.2.2 f)) :=
    (hP (S n₀.2.2 f)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hcont_s : Continuous (fun n : EN => S n.2.2 f) :=
    (hS f).comp (continuous_snd.comp continuous_snd)
  have ev1 := (Metric.tendsto_nhds.mp (hcont_p.tendsto n₀)) (ε / 2) hε2
  have ev2 := (Metric.tendsto_nhds.mp (hcont_s.tendsto n₀)) (ε / 2) hε2
  filter_upwards [ev1, ev2] with n hd1 hd2
  rw [dist_eq_norm] at hd1 hd2 ⊢
  have hmul : ∀ m : EN, (P (m.1, m.2.1) * S m.2.2) f = P (m.1, m.2.1) (S m.2.2 f) := fun _ => rfl
  rw [hmul n, hmul n₀]
  have hsplit : P (n.1, n.2.1) (S n.2.2 f) - P (n₀.1, n₀.2.1) (S n₀.2.2 f) =
      P (n.1, n.2.1) (S n.2.2 f - S n₀.2.2 f) +
        (P (n.1, n.2.1) (S n₀.2.2 f) - P (n₀.1, n₀.2.1) (S n₀.2.2 f)) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [hsplit]
  calc ‖P (n.1, n.2.1) (S n.2.2 f - S n₀.2.2 f) +
          (P (n.1, n.2.1) (S n₀.2.2 f) - P (n₀.1, n₀.2.1) (S n₀.2.2 f))‖
      ≤ ‖P (n.1, n.2.1) (S n.2.2 f - S n₀.2.2 f)‖ +
          ‖P (n.1, n.2.1) (S n₀.2.2 f) - P (n₀.1, n₀.2.1) (S n₀.2.2 f)‖ := norm_add_le _ _
    _ = ‖S n.2.2 f - S n₀.2.2 f‖ +
          ‖P (n.1, n.2.1) (S n₀.2.2 f) - P (n₀.1, n₀.2.1) (S n₀.2.2 f)‖ := by
          rw [(P (n.1, n.2.1)).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hd2 hd1
    _ = ε := add_halves ε

lemma continuous_sigmaEN (f : Vσ) : Continuous (fun n : EN => sigmaEN n f) :=
  continuous_mul_apply_EN (fun p => phaseOp p.1 p.2) shiftOp continuous_phaseOp continuous_shiftOp f

/-- The irreducible unitary representation `σ` of `MautnerN` on `Vσ = L²(ℝ, ℂ)`. -/
def mautnerSigma : UnitaryRep MautnerN Vσ where
  toHom :=
    { toFun := fun n => sigmaEN (toEN n)
      map_one' := sigmaEN_one
      map_mul' := fun a b => sigmaEN_mul (toEN a) (toEN b) }
  continuous_apply := fun f => continuous_sigmaEN f

lemma nontrivial_Vσ : Nontrivial Vσ := by
  let θ : ℝ → ℝ := trap 0 1 2 3
  have hθ_cont : Continuous θ := continuous_trap _ _ _ _
  have hθ_cs : HasCompactSupport θ := hasCompactSupport_trap (by norm_num) (by norm_num)
  let θLp : Vσ := cc01ToLp θ hθ_cont hθ_cs
  refine ⟨⟨θLp, 0, ?_⟩⟩
  intro h0
  have hae : (fun s => (θ s : ℂ)) =ᵐ[volume] 0 := by
    filter_upwards [cc01ToLp_coeFn θ hθ_cont hθ_cs, Lp.coeFn_zero ℂ 2 volume] with s h1 h2
    change (θ s : ℂ) = 0
    rw [← h1]
    change (θLp : ℝ → ℂ) s = 0
    rw [h0]; exact h2
  have hpos : (0 : ℝ) < θ 1 := by
    have h1 : θ 1 = 1 := trap_eq_one (by norm_num) (by norm_num) le_rfl (by norm_num)
    linarith
  have hopen : IsOpen { s : ℝ | (θ s : ℂ) ≠ 0 } :=
    isClosed_singleton.isOpen_compl.preimage (Complex.continuous_ofReal.comp hθ_cont)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen 1 (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hpos_vol : 0 < volume (Metric.ball (1 : ℝ) δ) := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith)
  have hnull : volume { s : ℝ | (θ s : ℂ) ≠ 0 } = 0 := by
    have hset : { s : ℝ | (θ s : ℂ) ≠ 0 } = { s : ℝ | ¬ ((θ s : ℂ) = 0) } := rfl
    rw [hset, ← ae_iff]
    exact hae
  exact (not_le_of_gt hpos_vol) (hnull ▸ measure_mono hδ)

lemma mautnerSigma_irreducible : mautnerSigma.IsIrreducible := by
  refine ⟨nontrivial_Vσ, fun W hW_closed hW_inv => ?_⟩
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let P : Vσ →L[ℂ] Vσ := W.starProjection
  have hP_sa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.inner_starProjection_left_eq_right W x y).symm
  have hP_idem : ∀ f : Vσ, P (P f) = P f := fun f =>
    Submodule.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem f)
  have hP_comm : ∀ n : MautnerN, ∀ f : Vσ, P (mautnerSigma.toHom n f) = mautnerSigma.toHom n (P f) :=
    fun n f => starProjection_comm_unitaryRep mautnerSigma W hW_inv n f
  have hP_phase : ∀ z1 z2 : ℂ, ∀ f : Vσ, P (phaseOp z1 z2 f) = phaseOp z1 z2 (P f) := by
    intro z1 z2 f
    have h := hP_comm (ofEN (z1, z2, 0)) f
    have hact : ∀ g : Vσ, mautnerSigma.toHom (ofEN (z1, z2, 0)) g = phaseOp z1 z2 g := by
      intro g
      have h1 : mautnerSigma.toHom (ofEN (z1, z2, 0)) = phaseOp z1 z2 * shiftOp 0 := rfl
      rw [h1, shiftOp_zero, mul_one]
    rwa [hact, hact] at h
  have hP_shift : ∀ t : ℝ, ∀ f : Vσ, P (shiftOp t f) = shiftOp t (P f) := by
    intro t f
    have h := hP_comm (ofEN (0, 0, t)) f
    have hact : ∀ g : Vσ, mautnerSigma.toHom (ofEN (0, 0, t)) g = shiftOp t g := by
      intro g
      apply Lp.ext
      filter_upwards [sigmaEN_coeFn (0, 0, t) g, shiftOp_coeFn t g] with s h1 h2
      change ((sigmaEN (0, 0, t) g : Vσ) : ℝ → ℂ) s = _
      rw [h1, h2, phase_zero, one_mul]
    rwa [hact, hact] at h
  rcases proj_eq_zero_or_id P hP_sa hP_idem hP_phase hP_shift with h0 | hid
  · left
    rw [eq_bot_iff]
    intro v hv
    have hvP : P v = v := Submodule.starProjection_eq_self_iff.mpr hv
    have hv0 : P v = 0 := congrArg (fun T : Vσ →L[ℂ] Vσ => T v) h0
    rw [← hvP, hv0]
    exact Submodule.zero_mem ⊥
  · right
    rw [eq_top_iff]
    intro v _
    have hvid : P v = v := congrArg (fun T : Vσ →L[ℂ] Vσ => T v) hid
    rw [← hvid]
    exact W.starProjection_apply_mem v

/-! ## Section 3: The induced representation `mautnerRho` on `L²(Circle, Vσ)` -/

/-- The induced Hilbert space `HInd = L²(Circle, Vσ)` with respect to Haar measure on `Circle`. -/
abbrev HInd : Type := Lp Vσ 2 (Measure.haar : Measure Circle)

lemma continuous_sigmaEN_uncurry :
    Continuous (fun p : EN × Vσ => sigmaEN p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have ev1 := (Metric.tendsto_nhds.mp (((continuous_sigmaEN p₀.2).comp continuous_fst).tendsto p₀)) (ε / 2) hε2
  have ev2 := (Metric.tendsto_nhds.mp (continuous_snd.tendsto p₀)) (ε / 2) hε2
  filter_upwards [ev1, ev2] with p hd1 hd2
  rw [dist_eq_norm] at hd1 hd2 ⊢
  have hsplit : sigmaEN p.1 p.2 - sigmaEN p₀.1 p₀.2 =
      sigmaEN p.1 (p.2 - p₀.2) + (sigmaEN p.1 p₀.2 - sigmaEN p₀.1 p₀.2) := by
    rw [map_sub, sub_add_sub_cancel]
  calc ‖sigmaEN p.1 p.2 - sigmaEN p₀.1 p₀.2‖
      = ‖sigmaEN p.1 (p.2 - p₀.2) + (sigmaEN p.1 p₀.2 - sigmaEN p₀.1 p₀.2)‖ := by rw [hsplit]
    _ ≤ ‖sigmaEN p.1 (p.2 - p₀.2)‖ + ‖sigmaEN p.1 p₀.2 - sigmaEN p₀.1 p₀.2‖ := norm_add_le _ _
    _ = ‖p.2 - p₀.2‖ + ‖sigmaEN p.1 p₀.2 - sigmaEN p₀.1 p₀.2‖ := by
          rw [(sigmaEN p.1).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hd2 hd1
    _ = ε := add_halves ε

/-- Right rotation `(rotK v F)(u) = F(u * v)` on `L²(Circle, Vσ)`. -/
def rotK (v : Circle) : HInd ≃ₗᵢ[ℂ] HInd where
  toFun := Lp.compMeasurePreserving (fun u : Circle => u * v) (measurePreserving_mul_right Measure.haar v)
  invFun := Lp.compMeasurePreserving (fun u : Circle => u * v⁻¹) (measurePreserving_mul_right Measure.haar v⁻¹)
  map_add' F G := map_add _ F G
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • F) (measurePreserving_mul_right Measure.haar v),
      Lp.coeFn_smul c (Lp.compMeasurePreserving (fun u : Circle => u * v) (measurePreserving_mul_right Measure.haar v) F),
      Lp.coeFn_compMeasurePreserving F (measurePreserving_mul_right Measure.haar v),
      (measurePreserving_mul_right Measure.haar v).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c F)]
      with u h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]
  left_inv F := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun u : Circle => u * v) (measurePreserving_mul_right Measure.haar v) F)
      (measurePreserving_mul_right Measure.haar v⁻¹)
    have h2 := (measurePreserving_mul_right Measure.haar v⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving F (measurePreserving_mul_right Measure.haar v))
    filter_upwards [h1, h2] with u hu1 hu2
    simp only [Function.comp_apply] at hu1 hu2
    rw [hu1, hu2, inv_mul_cancel_right]
  right_inv F := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (fun u : Circle => u * v⁻¹) (measurePreserving_mul_right Measure.haar v⁻¹) F)
      (measurePreserving_mul_right Measure.haar v)
    have h2 := (measurePreserving_mul_right Measure.haar v).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving F (measurePreserving_mul_right Measure.haar v⁻¹))
    filter_upwards [h1, h2] with u hu1 hu2
    simp only [Function.comp_apply] at hu1 hu2
    rw [hu1, hu2, mul_inv_cancel_right]
  norm_map' F := Lp.norm_compMeasurePreserving F (measurePreserving_mul_right Measure.haar v)

lemma rotK_coeFn (v : Circle) (F : HInd) :
    ((rotK v F : HInd) : Circle → Vσ) =ᵐ[Measure.haar] fun u => (F : Circle → Vσ) (u * v) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_mul_right Measure.haar v)

lemma continuous_rotK (F : HInd) : Continuous (fun v : Circle => rotK v F) := by
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  have hε3 : 0 < ε / 3 := by linarith
  have hε3_ne : ENNReal.ofReal (ε / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr hε3).ne'
  obtain ⟨G, _, hG_dist, hG_cont, hG_memLp⟩ :=
    (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε3_ne
  let GLp : HInd := hG_memLp.toLp G
  have hFG : ‖F - GLp‖ ≤ ε / 3 := by
    have hcoe : ((F - GLp : HInd) : Circle → Vσ) =ᵐ[Measure.haar] (F : Circle → Vσ) - G := by
      filter_upwards [Lp.coeFn_sub F GLp, hG_memLp.coeFn_toLp] with u h1 h2
      simp only [Pi.sub_apply] at h1 ⊢
      rw [h1, h2]
    rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_dist
    rwa [ENNReal.toReal_ofReal hε3.le] at hle
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hG_cont.continuousOn
  have hG_tend : Filter.Tendsto (fun v : Circle => ‖rotK v GLp - rotK v₀ GLp‖) (nhds v₀) (nhds 0) := by
    have hsq : Filter.Tendsto (fun v : Circle => ‖rotK v GLp - rotK v₀ GLp‖ ^ 2) (nhds v₀) (nhds 0) := by
      have heq : (fun v : Circle => ‖rotK v GLp - rotK v₀ GLp‖ ^ 2) =
          fun v : Circle => ∫ u : Circle, ‖G (u * v) - G (u * v₀)‖ ^ 2 ∂Measure.haar := by
        ext v
        rw [L2_norm_sq_eq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (rotK v GLp) (rotK v₀ GLp),
          rotK_coeFn v GLp, rotK_coeFn v₀ GLp,
          (measurePreserving_mul_right Measure.haar v).quasiMeasurePreserving.ae_eq_comp hG_memLp.coeFn_toLp,
          (measurePreserving_mul_right Measure.haar v₀).quasiMeasurePreserving.ae_eq_comp hG_memLp.coeFn_toLp]
          with u h1 h2 h3 h4 h5
        simp only [Pi.sub_apply, Function.comp_apply] at h1 h2 h3 h4 h5
        rw [h1, h2, h3, h4, h5]
      rw [heq]
      have h0 : (0 : ℝ) = ∫ _ : Circle, (0 : ℝ) ∂Measure.haar := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ : Circle => (2 * max C 0) ^ 2) ?_ ?_ ?_ ?_
      · refine Filter.Eventually.of_forall fun v => ?_
        exact (((hG_cont.comp (continuous_id.mul continuous_const)).sub
          (hG_cont.comp (continuous_id.mul continuous_const))).norm.pow 2).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun v => Filter.Eventually.of_forall fun u => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb : ‖G (u * v) - G (u * v₀)‖ ≤ 2 * max C 0 := by
          have h1 : ‖G (u * v)‖ ≤ max C 0 := le_trans (hC (u * v) trivial) (le_max_left C 0)
          have h2 : ‖G (u * v₀)‖ ≤ max C 0 := le_trans (hC (u * v₀) trivial) (le_max_left C 0)
          linarith [norm_sub_le (G (u * v)) (G (u * v₀))]
        exact sq_le_sq' (by linarith [norm_nonneg (G (u * v) - G (u * v₀))]) hb
      · exact integrable_const _
      · refine Filter.Eventually.of_forall fun u => ?_
        have hcont : Continuous (fun v : Circle => ‖G (u * v) - G (u * v₀)‖ ^ 2) :=
          (((hG_cont.comp (continuous_const.mul continuous_id)).sub continuous_const).norm.pow 2)
        simpa using hcont.tendsto v₀
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hG_tend (ε / 3) hε3
  refine ⟨δ, hδ_pos, fun v hv => ?_⟩
  have hG_rot : ‖rotK v GLp - rotK v₀ GLp‖ < ε / 3 := by
    have h := hδ hv
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  rw [dist_eq_norm]
  calc ‖rotK v F - rotK v₀ F‖
      = ‖(rotK v (F - GLp) + (rotK v GLp - rotK v₀ GLp)) - rotK v₀ (F - GLp)‖ := by
          congr 1; simp only [map_sub]; abel
    _ ≤ ‖rotK v (F - GLp) + (rotK v GLp - rotK v₀ GLp)‖ + ‖rotK v₀ (F - GLp)‖ := norm_sub_le _ _
    _ ≤ ‖rotK v (F - GLp)‖ + ‖rotK v GLp - rotK v₀ GLp‖ + ‖rotK v₀ (F - GLp)‖ := by
          linarith [norm_add_le (rotK v (F - GLp)) (rotK v GLp - rotK v₀ GLp)]
    _ = ‖F - GLp‖ + ‖rotK v GLp - rotK v₀ GLp‖ + ‖F - GLp‖ := by
          rw [(rotK v).norm_map, (rotK v₀).norm_map]
    _ < ε := by linarith

/-- Helper: `u ↦ ((u : ℂ) * n.1, n.2.1, n.2.2) ∈ EN`. -/
def twistElem (n : EN) (u : Circle) : EN :=
  ((u : ℂ) * n.1, n.2.1, n.2.2)

lemma continuous_twistElem (n : EN) : Continuous (twistElem n) := by
  unfold twistElem
  fun_prop

lemma memLp_comp_unitary (sig : EN → Vσ ≃ₗᵢ[ℂ] Vσ)
    (hsig : Continuous (fun p : EN × Vσ => sig p.1 p.2))
    (tw : Circle → EN) (htw : Continuous tw) (F : HInd) :
    MemLp (fun u : Circle => sig (tw u) ((F : Circle → Vσ) u)) 2 Measure.haar := by
  have hpair : AEStronglyMeasurable (fun u : Circle => (tw u, (F : Circle → Vσ) u)) Measure.haar :=
    htw.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable F)
  have hmeas : AEStronglyMeasurable (fun u : Circle => sig (tw u) ((F : Circle → Vσ) u)) Measure.haar :=
    hsig.comp_aestronglyMeasurable hpair
  refine (Lp.memLp F).norm.mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
  rw [(sig (tw u)).norm_map]

lemma memLp_twist (n : EN) (F : HInd) :
    MemLp (fun u : Circle => sigmaEN (twistElem n u) ((F : Circle → Vσ) u)) 2 Measure.haar :=
  memLp_comp_unitary sigmaEN continuous_sigmaEN_uncurry (twistElem n) (continuous_twistElem n) F

lemma twistElem_inv (n : EN) (u : Circle) :
    twistElem (invN n) u = invN (twistElem n u) := by
  apply Prod.ext
  · simp only [twistElem, invN]; ring
  · apply Prod.ext <;> simp only [twistElem, invN]

/-- Pointwise unitary twist `(twistOp n F)(u) = σ(u * n.1, n.2.1, n.2.2)(F u)` on `L²(Circle, Vσ)`. -/
def twistOp (n : EN) : HInd ≃ₗᵢ[ℂ] HInd where
  toFun F := (memLp_twist n F).toLp (fun u => sigmaEN (twistElem n u) ((F : Circle → Vσ) u))
  invFun F := (memLp_twist (invN n) F).toLp (fun u => sigmaEN (twistElem (invN n) u) ((F : Circle → Vσ) u))
  map_add' F G := by
    apply Lp.ext
    filter_upwards [(memLp_twist n (F + G)).coeFn_toLp,
      Lp.coeFn_add ((memLp_twist n F).toLp _) ((memLp_twist n G).toLp _),
      (memLp_twist n F).coeFn_toLp, (memLp_twist n G).coeFn_toLp,
      Lp.coeFn_add F G] with u h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, map_add]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [(memLp_twist n (c • F)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_twist n F).toLp _),
      (memLp_twist n F).coeFn_toLp, Lp.coeFn_smul c F] with u h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4, map_smul]
  left_inv F := by
    apply Lp.ext
    filter_upwards [(memLp_twist (invN n) _).coeFn_toLp, (memLp_twist n F).coeFn_toLp] with u h1 h2
    rw [h1, h2, twistElem_inv]
    exact congrArg (fun T : Vσ ≃ₗᵢ[ℂ] Vσ => T ((F : Circle → Vσ) u)) (sigmaEN_inv_mul (twistElem n u))
  right_inv F := by
    apply Lp.ext
    filter_upwards [(memLp_twist n _).coeFn_toLp, (memLp_twist (invN n) F).coeFn_toLp] with u h1 h2
    rw [h1, h2, twistElem_inv]
    exact congrArg (fun T : Vσ ≃ₗᵢ[ℂ] Vσ => T ((F : Circle → Vσ) u)) (sigmaEN_mul_inv (twistElem n u))
  norm_map' F := by
    change ‖(memLp_twist n F).toLp _‖ = ‖F‖
    have hsq : ‖(memLp_twist n F).toLp _‖ ^ 2 = ‖F‖ ^ 2 := by
      rw [L2_norm_sq_eq, L2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_twist n F).coeFn_toLp] with u hu
      rw [hu, (sigmaEN (twistElem n u)).norm_map]
    nlinarith [norm_nonneg ((memLp_twist n F).toLp _), norm_nonneg F]

lemma twistOp_coeFn (n : EN) (F : HInd) :
    ((twistOp n F : HInd) : Circle → Vσ) =ᵐ[Measure.haar]
      fun u => sigmaEN (twistElem n u) ((F : Circle → Vσ) u) :=
  (memLp_twist n F).coeFn_toLp

lemma continuous_twistOp (F : HInd) : Continuous (fun n : EN => twistOp n F) := by
  rw [continuous_iff_continuousAt]
  intro n₀
  have hsq : Filter.Tendsto (fun n : EN => ‖twistOp n F - twistOp n₀ F‖ ^ 2)
      (nhds n₀) (nhds 0) := by
    have heq : (fun n : EN => ‖twistOp n F - twistOp n₀ F‖ ^ 2) =
        fun n : EN =>
          ∫ u : Circle, ‖sigmaEN (twistElem n u) ((F : Circle → Vσ) u) -
            sigmaEN (twistElem n₀ u) ((F : Circle → Vσ) u)‖ ^ 2 ∂Measure.haar := by
      ext n
      rw [L2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (twistOp n F) (twistOp n₀ F),
        twistOp_coeFn n F, twistOp_coeFn n₀ F] with u h1 h2 h3
      simp only [Pi.sub_apply] at h1
      rw [h1, h2, h3]
    rw [heq]
    have h0 : (0 : ℝ) = ∫ _ : Circle, (0 : ℝ) ∂Measure.haar := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : Circle => 4 * ‖(F : Circle → Vσ) u‖ ^ 2) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun n => ?_
      have hsub := L2_integrable_norm_sq (twistOp n F - twistOp n₀ F)
      have hae : (fun u => ‖((twistOp n F - twistOp n₀ F : HInd) : Circle → Vσ) u‖ ^ 2) =ᵐ[Measure.haar]
          fun u => ‖sigmaEN (twistElem n u) ((F : Circle → Vσ) u) -
            sigmaEN (twistElem n₀ u) ((F : Circle → Vσ) u)‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (twistOp n F) (twistOp n₀ F),
          twistOp_coeFn n F, twistOp_coeFn n₀ F] with u h1 h2 h3
        simp only [Pi.sub_apply] at h1
        rw [h1, h2, h3]
      exact (hsub.congr hae).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun u => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hb : ‖sigmaEN (twistElem n u) ((F : Circle → Vσ) u) -
          sigmaEN (twistElem n₀ u) ((F : Circle → Vσ) u)‖ ≤ 2 * ‖(F : Circle → Vσ) u‖ := by
        calc ‖sigmaEN (twistElem n u) ((F : Circle → Vσ) u) -
              sigmaEN (twistElem n₀ u) ((F : Circle → Vσ) u)‖
            ≤ ‖sigmaEN (twistElem n u) ((F : Circle → Vσ) u)‖ +
              ‖sigmaEN (twistElem n₀ u) ((F : Circle → Vσ) u)‖ := norm_sub_le _ _
          _ = 2 * ‖(F : Circle → Vσ) u‖ := by
              rw [(sigmaEN _).norm_map, (sigmaEN _).norm_map]; ring
      nlinarith [norm_nonneg (sigmaEN (twistElem n u) ((F : Circle → Vσ) u) -
        sigmaEN (twistElem n₀ u) ((F : Circle → Vσ) u))]
    · exact (L2_integrable_norm_sq F).const_mul 4
    · refine Filter.Eventually.of_forall fun u => ?_
      have hcont_tw : Continuous (fun n : EN => twistElem n u) := by
        unfold twistElem; fun_prop
      have hcont : Continuous (fun n : EN =>
          ‖sigmaEN (twistElem n u) ((F : Circle → Vσ) u) -
            sigmaEN (twistElem n₀ u) ((F : Circle → Vσ) u)‖ ^ 2) :=
        (((continuous_sigmaEN ((F : Circle → Vσ) u)).comp hcont_tw).sub
          continuous_const).norm.pow 2
      simpa using hcont.tendsto n₀
  have hnorm : Filter.Tendsto (fun n : EN => ‖twistOp n F - twistOp n₀ F‖)
      (nhds n₀) (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- The induced unitary representation `ρ = Ind_N^G(σ)` of `MautnerG` on `HInd = L²(Circle, Vσ)`. -/
def mautnerRho : UnitaryRep MautnerG HInd where
  toHom :=
    { toFun := fun g => twistOp (projG1 g) * rotK (projG2 g)
      map_one' := by
        ext1 F
        apply Lp.ext
        filter_upwards [twistOp_coeFn (0, 0, 0) (rotK 1 F), rotK_coeFn 1 F] with u h1 h2
        change ((twistOp (0, 0, 0) (rotK 1 F) : HInd) : Circle → Vσ) u = (F : Circle → Vσ) u
        rw [h1, h2, mul_one]
        have htw1 : twistElem (0, 0, 0) u = (0, 0, 0) := by
          simp [twistElem]
        rw [htw1, sigmaEN_one]; rfl
      map_mul' := fun a b => by
        ext1 F
        apply Lp.ext
        have h1 := twistOp_coeFn (mulG (projG1 a, projG2 a) (projG1 b, projG2 b)).1
          (rotK (mulG (projG1 a, projG2 a) (projG1 b, projG2 b)).2 F)
        have h2 := rotK_coeFn (mulG (projG1 a, projG2 a) (projG1 b, projG2 b)).2 F
        have h3 := twistOp_coeFn (projG1 a) (rotK (projG2 a) (twistOp (projG1 b) (rotK (projG2 b) F)))
        have h4 := rotK_coeFn (projG2 a) (twistOp (projG1 b) (rotK (projG2 b) F))
        have h5 := (measurePreserving_mul_right Measure.haar (projG2 a)).quasiMeasurePreserving.ae_eq_comp
          (twistOp_coeFn (projG1 b) (rotK (projG2 b) F))
        have h6 := (measurePreserving_mul_right Measure.haar (projG2 a)).quasiMeasurePreserving.ae_eq_comp
          (rotK_coeFn (projG2 b) F)
        filter_upwards [h1, h2, h3, h4, h5, h6] with u hu1 hu2 hu3 hu4 hu5 hu6
        simp only [Function.comp_apply] at hu5 hu6
        change ((twistOp (mulG (projG1 a, projG2 a) (projG1 b, projG2 b)).1
            (rotK (mulG (projG1 a, projG2 a) (projG1 b, projG2 b)).2 F) : HInd) : Circle → Vσ) u =
          ((twistOp (projG1 a) (rotK (projG2 a) (twistOp (projG1 b) (rotK (projG2 b) F))) : HInd) : Circle → Vσ) u
        rw [hu1, hu2, hu3, hu4, hu5, hu6]
        have htw_mul : twistElem (mulG (projG1 a, projG2 a) (projG1 b, projG2 b)).1 u =
            mulN (twistElem (projG1 a) u) (twistElem (projG1 b) (u * projG2 a)) := by
          apply Prod.ext
          · simp only [mulG, mulN, twistElem, Circle.coe_mul]; ring
          · apply Prod.ext <;> simp only [mulG, mulN, twistElem]
        rw [htw_mul, sigmaEN_mul]
        change sigmaEN (twistElem (projG1 a) u)
            (sigmaEN (twistElem (projG1 b) (u * projG2 a)) ((F : Circle → Vσ) (u * (projG2 a * projG2 b)))) = _
        rw [mul_assoc] }
  continuous_apply := fun F => by
    change Continuous (fun g : EN × Circle => twistOp g.1 (rotK g.2 F))
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hcont_t : Continuous (fun g : EN × Circle => twistOp g.1 (rotK g₀.2 F)) :=
      (continuous_twistOp (rotK g₀.2 F)).comp continuous_fst
    have hcont_r : Continuous (fun g : EN × Circle => rotK g.2 F) :=
      (continuous_rotK F).comp continuous_snd
    have ev1 := (Metric.tendsto_nhds.mp (hcont_t.tendsto g₀)) (ε / 2) hε2
    have ev2 := (Metric.tendsto_nhds.mp (hcont_r.tendsto g₀)) (ε / 2) hε2
    filter_upwards [ev1, ev2] with g hd1 hd2
    rw [dist_eq_norm] at hd1 hd2 ⊢
    have hsplit : twistOp g.1 (rotK g.2 F) - twistOp g₀.1 (rotK g₀.2 F) =
        twistOp g.1 (rotK g.2 F - rotK g₀.2 F) +
          (twistOp g.1 (rotK g₀.2 F) - twistOp g₀.1 (rotK g₀.2 F)) := by
      rw [map_sub, sub_add_sub_cancel]
    calc ‖twistOp g.1 (rotK g.2 F) - twistOp g₀.1 (rotK g₀.2 F)‖
        = ‖twistOp g.1 (rotK g.2 F - rotK g₀.2 F) +
            (twistOp g.1 (rotK g₀.2 F) - twistOp g₀.1 (rotK g₀.2 F))‖ := by rw [hsplit]
      _ ≤ ‖twistOp g.1 (rotK g.2 F - rotK g₀.2 F)‖ +
            ‖twistOp g.1 (rotK g₀.2 F) - twistOp g₀.1 (rotK g₀.2 F)‖ := norm_add_le _ _
      _ = ‖rotK g.2 F - rotK g₀.2 F‖ +
            ‖twistOp g.1 (rotK g₀.2 F) - twistOp g₀.1 (rotK g₀.2 F)‖ := by
            rw [(twistOp g.1).norm_map]
      _ < ε / 2 + ε / 2 := add_lt_add hd2 hd1
      _ = ε := add_halves ε

lemma mautnerRho_coeFn (g : MautnerG) (F : HInd) :
    ((mautnerRho.toHom g F : HInd) : Circle → Vσ) =ᵐ[Measure.haar]
      fun u => sigmaEN (twistElem (projG1 g) u) ((F : Circle → Vσ) (u * projG2 g)) := by
  filter_upwards [twistOp_coeFn (projG1 g) (rotK (projG2 g) F), rotK_coeFn (projG2 g) F] with u h1 h2
  change ((twistOp (projG1 g) (rotK (projG2 g) F) : HInd) : Circle → Vσ) u = _
  rw [h1, h2]

lemma mautnerRho_isInduced : IsInducedRep mautnerIota mautnerEta mautnerSigma mautnerRho := by
  intro g f hf
  filter_upwards [mautnerRho_coeFn g (hf.2.2.toLp (fun k => f (mautnerEta k))),
    (measurePreserving_mul_right Measure.haar (projG2 g)).quasiMeasurePreserving.ae_eq_comp hf.2.2.coeFn_toLp]
    with u h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2]
  have hfac : mautnerEta u * g = mautnerIota (ofEN (twistElem (projG1 g) u)) * mautnerEta (u * projG2 g) := by
    change mulG ((0, 0, 0), u) (projG1 g, projG2 g) =
      mulG (twistElem (projG1 g) u, 1) ((0, 0, 0), u * projG2 g)
    apply Prod.ext
    · apply Prod.ext
      · simp only [mulG, twistElem, rot1_zero]; ring
      · apply Prod.ext
        · simp only [mulG, twistElem, rot2_zero]; ring
        · simp only [mulG, twistElem]; ring
    · simp only [mulG, one_mul]
  rw [hfac, hf.2.1]
  rfl

lemma nontrivial_HInd : Nontrivial HInd := by
  have : Nontrivial Vσ := nontrivial_Vσ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Vσ)
  let cMem : MemLp (fun _ : Circle => v₀) 2 Measure.haar := memLp_const v₀
  let cLp : HInd := cMem.toLp (fun _ : Circle => v₀)
  refine ⟨⟨cLp, 0, ?_⟩⟩
  intro h0
  have hsq : ‖cLp‖ ^ 2 = (Measure.haar (Set.univ : Set Circle)).toReal * ‖v₀‖ ^ 2 := by
    rw [L2_norm_sq_eq]
    have h1 : ∫ u : Circle, ‖(cLp : Circle → Vσ) u‖ ^ 2 ∂Measure.haar =
        ∫ _ : Circle, ‖v₀‖ ^ 2 ∂Measure.haar := by
      refine integral_congr_ae ?_
      filter_upwards [cMem.coeFn_toLp] with u hu
      rw [hu]
    rw [h1, integral_const]
    simp [Measure.real]
  have h0sq : ‖cLp‖ ^ 2 = 0 := by rw [h0]; simp
  rw [h0sq] at hsq
  have hvol_pos : 0 < (Measure.haar (Set.univ : Set Circle)).toReal :=
    ENNReal.toReal_pos (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty)
      (measure_ne_top _ _)
  have hv_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  nlinarith

/-! ## Section 4: The commuting unitary `commU` has no nonzero eigenvectors -/

/-- The shift `a = 1 / √2` on `ℝ`. -/
def aShift : ℝ := 1 / Real.sqrt 2

/-- The compensating circle rotation `c = e^{-2πi / √2} ∈ Circle`. -/
def cRot : Circle := Circle.exp (-2 * Real.pi / Real.sqrt 2)

lemma aShift_pos : 0 < aShift := by
  unfold aShift; positivity

lemma cRot_mul_rot1_shift (s : ℝ) : (cRot : ℂ) * rot1 (s + aShift) = rot1 s := by
  unfold cRot rot1 aShift
  rw [Circle.coe_exp, ← Complex.exp_add]
  congr 1
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp [hne]
  ring

lemma rot2_shift (s : ℝ) : rot2 (s + aShift) = rot2 s := by
  unfold rot2 aShift
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have harg : (2 * Real.pi * Real.sqrt 2 * ((s + 1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Real.sqrt 2 * (s : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hne]
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma phase_shift_cRot (w1 w2 : ℂ) (u : Circle) (s : ℝ) :
    phase (((u * cRot : Circle) : ℂ) * w1) w2 (s + aShift) = phase ((u : ℂ) * w1) w2 s := by
  unfold phase
  congr 2
  rw [Circle.coe_mul, rot2_shift]
  have h1 : (u : ℂ) * (cRot : ℂ) * w1 * rot1 (s + aShift) = (u : ℂ) * w1 * rot1 s := by
    calc (u : ℂ) * (cRot : ℂ) * w1 * rot1 (s + aShift)
        = (u : ℂ) * w1 * ((cRot : ℂ) * rot1 (s + aShift)) := by ring
      _ = (u : ℂ) * w1 * rot1 s := by rw [cRot_mul_rot1_shift]
  rw [h1]

/-- Key commutation identity on `Vσ`: shifting by `aShift` intertwines `σ((u * cRot) * w1, w2, t)`
with `σ(u * w1, w2, t)`. -/
lemma shiftOp_aShift_comm_sigma (n : EN) (u : Circle) (x : Vσ) :
    shiftOp aShift (sigmaEN (twistElem n (u * cRot)) x) =
      sigmaEN (twistElem n u) (shiftOp aShift x) := by
  apply Lp.ext
  have h1 := shiftOp_coeFn aShift (sigmaEN (twistElem n (u * cRot)) x)
  have h2 := (measurePreserving_add_right volume aShift).quasiMeasurePreserving.ae_eq_comp
    (sigmaEN_coeFn (twistElem n (u * cRot)) x)
  have h3 := sigmaEN_coeFn (twistElem n u) (shiftOp aShift x)
  have h4 := (measurePreserving_add_right volume n.2.2).quasiMeasurePreserving.ae_eq_comp
    (shiftOp_coeFn aShift x)
  filter_upwards [h1, h2, h3, h4] with s hs1 hs2 hs3 hs4
  simp only [Function.comp_apply] at hs2 hs4
  rw [hs1, hs2, hs3]
  change phase (((u * cRot : Circle) : ℂ) * n.1) n.2.1 (s + aShift) * (x : ℝ → ℂ) (s + aShift + n.2.2) =
    phase ((u : ℂ) * n.1) n.2.1 s * ((shiftOp aShift x : Vσ) : ℝ → ℂ) (s + n.2.2)
  rw [hs4, phase_shift_cRot, add_right_comm]

/-- Post-composition with `shiftOp a` on `HInd = L²(Circle, Vσ)` is a unitary operator. -/
def postShiftOp (a : ℝ) : HInd ≃ₗᵢ[ℂ] HInd where
  toFun F := (shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap.compLp F
  invFun F := (shiftOp (-a)).toContinuousLinearEquiv.toContinuousLinearMap.compLp F
  map_add' F G := by
    apply Lp.ext
    let L : Vσ →L[ℂ] Vσ := (shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap
    filter_upwards [ContinuousLinearMap.coeFn_compLp L (F + G),
      Lp.coeFn_add (L.compLp F) (L.compLp G),
      ContinuousLinearMap.coeFn_compLp L F, ContinuousLinearMap.coeFn_compLp L G,
      Lp.coeFn_add F G] with u h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5 ⊢
    rw [h1, h2, h3, h4, h5, map_add]
  map_smul' c F := by
    apply Lp.ext
    let L : Vσ →L[ℂ] Vσ := (shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap
    filter_upwards [ContinuousLinearMap.coeFn_compLp L (c • F),
      Lp.coeFn_smul c (L.compLp F),
      ContinuousLinearMap.coeFn_compLp L F, Lp.coeFn_smul c F] with u h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4, map_smul]
  left_inv F := by
    apply Lp.ext
    let La : Vσ →L[ℂ] Vσ := (shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap
    let Lna : Vσ →L[ℂ] Vσ := (shiftOp (-a)).toContinuousLinearEquiv.toContinuousLinearMap
    filter_upwards [ContinuousLinearMap.coeFn_compLp Lna (La.compLp F),
      ContinuousLinearMap.coeFn_compLp La F] with u h1 h2
    rw [h1, h2]
    change shiftOp (-a) (shiftOp a ((F : Circle → Vσ) u)) = (F : Circle → Vσ) u
    have hcomp : shiftOp (-a) * shiftOp a = 1 := by
      rw [← shiftOp_add, neg_add_cancel, shiftOp_zero]
    exact congrArg (fun T : Vσ ≃ₗᵢ[ℂ] Vσ => T ((F : Circle → Vσ) u)) hcomp
  right_inv F := by
    apply Lp.ext
    let La : Vσ →L[ℂ] Vσ := (shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap
    let Lna : Vσ →L[ℂ] Vσ := (shiftOp (-a)).toContinuousLinearEquiv.toContinuousLinearMap
    filter_upwards [ContinuousLinearMap.coeFn_compLp La (Lna.compLp F),
      ContinuousLinearMap.coeFn_compLp Lna F] with u h1 h2
    rw [h1, h2]
    change shiftOp a (shiftOp (-a) ((F : Circle → Vσ) u)) = (F : Circle → Vσ) u
    have hcomp : shiftOp a * shiftOp (-a) = 1 := by
      rw [← shiftOp_add, add_neg_cancel, shiftOp_zero]
    exact congrArg (fun T : Vσ ≃ₗᵢ[ℂ] Vσ => T ((F : Circle → Vσ) u)) hcomp
  norm_map' F := by
    change ‖(shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap.compLp F‖ = ‖F‖
    have hsq : ‖(shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap.compLp F‖ ^ 2 = ‖F‖ ^ 2 := by
      rw [L2_norm_sq_eq, L2_norm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLp
        (shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap F] with u hu
      rw [hu]
      change ‖shiftOp a ((F : Circle → Vσ) u)‖ ^ 2 = ‖(F : Circle → Vσ) u‖ ^ 2
      rw [(shiftOp a).norm_map]
    nlinarith [norm_nonneg ((shiftOp a).toContinuousLinearEquiv.toContinuousLinearMap.compLp F),
      norm_nonneg F]

/-- The unitary operator `(commU F)(u)(s) = F(u * cRot)(s + 1/√2)` on `HInd`. -/
def commU : HInd ≃ₗᵢ[ℂ] HInd :=
  postShiftOp aShift * rotK cRot

lemma commU_coeFn (F : HInd) :
    ((commU F : HInd) : Circle → Vσ) =ᵐ[Measure.haar]
      fun u => shiftOp aShift ((F : Circle → Vσ) (u * cRot)) := by
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      (shiftOp aShift).toContinuousLinearEquiv.toContinuousLinearMap (rotK cRot F),
    rotK_coeFn cRot F] with u h1 h2
  change (((shiftOp aShift).toContinuousLinearEquiv.toContinuousLinearMap.compLp (rotK cRot F) : HInd) : Circle → Vσ) u = _
  rw [h1, h2]; rfl

/-- `commU` commutes with the induced representation `mautnerRho`. -/
lemma commU_comm (g : MautnerG) (F : HInd) :
    commU (mautnerRho.toHom g F) = mautnerRho.toHom g (commU F) := by
  apply Lp.ext
  have h1 := commU_coeFn (mautnerRho.toHom g F)
  have h2 := (measurePreserving_mul_right Measure.haar cRot).quasiMeasurePreserving.ae_eq_comp
    (mautnerRho_coeFn g F)
  have h3 := mautnerRho_coeFn g (commU F)
  have h4 := (measurePreserving_mul_right Measure.haar (projG2 g)).quasiMeasurePreserving.ae_eq_comp
    (commU_coeFn F)
  filter_upwards [h1, h2, h3, h4] with u hu1 hu2 hu3 hu4
  simp only [Function.comp_apply] at hu2 hu4
  rw [hu1, hu2, hu3, hu4, shiftOp_aShift_comm_sigma, mul_right_comm u cRot (projG2 g)]

/-- Indicator projection onto the half-open interval `E n = [n * aShift, (n + 1) * aShift)`. -/
def sliceSet (n : ℤ) : Set ℝ := Set.Ico ((n : ℝ) * aShift) (((n : ℝ) + 1) * aShift)

def sliceProj (n : ℤ) : Vσ →L[ℂ] Vσ :=
  mulOp ((sliceSet n).indicator (fun _ => (1 : ℂ)))
    ((measurable_const.indicator measurableSet_Ico).aestronglyMeasurable)
    1 zero_le_one
    (fun s => by
      by_cases hs : s ∈ sliceSet n
      · simp [Set.indicator_of_mem hs]
      · simp [Set.indicator_of_notMem hs])

lemma sliceProj_coeFn (n : ℤ) (x : Vσ) :
    ((sliceProj n x : Vσ) : ℝ → ℂ) =ᵐ[volume]
      fun s => (sliceSet n).indicator (fun _ => (1 : ℂ)) s * (x : ℝ → ℂ) s :=
  mulOp_coeFn _ _ _ _ x

lemma norm_sliceProj_le (n : ℤ) (x : Vσ) : ‖sliceProj n x‖ ≤ ‖x‖ := by
  have hsq : ‖sliceProj n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [L2_norm_sq_eq, L2_norm_sq_eq]
    have h1 : ∫ s, ‖((sliceProj n x : Vσ) : ℝ → ℂ) s‖ ^ 2 ∂volume =
        ∫ s, (sliceSet n).indicator (fun t => ‖(x : ℝ → ℂ) t‖ ^ 2) s ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [sliceProj_coeFn n x] with s hs
      rw [hs]
      by_cases hmem : s ∈ sliceSet n
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    rw [h1]
    refine integral_mono ((L2_integrable_norm_sq x).indicator measurableSet_Ico)
      (L2_integrable_norm_sq x) fun s => ?_
    by_cases hmem : s ∈ sliceSet n
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]; exact sq_nonneg _
  nlinarith [norm_nonneg (sliceProj n x), norm_nonneg x]

lemma sliceProj_shift_norm (n : ℤ) (x : Vσ) :
    ‖sliceProj n (shiftOp aShift x)‖ = ‖sliceProj (n + 1) x‖ := by
  have hsq : ‖sliceProj n (shiftOp aShift x)‖ ^ 2 = ‖sliceProj (n + 1) x‖ ^ 2 := by
    rw [L2_norm_sq_eq, L2_norm_sq_eq]
    have h1 : ∫ s, ‖((sliceProj n (shiftOp aShift x) : Vσ) : ℝ → ℂ) s‖ ^ 2 ∂volume =
        ∫ s, ‖(sliceSet (n + 1)).indicator (fun _ => (1 : ℂ)) (s + aShift) *
          (x : ℝ → ℂ) (s + aShift)‖ ^ 2 ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [sliceProj_coeFn n (shiftOp aShift x), shiftOp_coeFn aShift x] with s hs1 hs2
      rw [hs1, hs2]
      have hiff : s ∈ sliceSet n ↔ s + aShift ∈ sliceSet (n + 1) := by
        simp only [sliceSet, Set.mem_Ico, Int.cast_add, Int.cast_one]
        constructor <;> (intro ⟨h1, h2⟩; constructor <;> linarith)
      by_cases hs : s ∈ sliceSet n
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hiff.mp hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs (hiff.mpr h))]
    rw [h1]
    have h2 : ∫ s, ‖(sliceSet (n + 1)).indicator (fun _ => (1 : ℂ)) (s + aShift) *
        (x : ℝ → ℂ) (s + aShift)‖ ^ 2 ∂volume =
        ∫ s, ‖(sliceSet (n + 1)).indicator (fun _ => (1 : ℂ)) s * (x : ℝ → ℂ) s‖ ^ 2 ∂volume :=
      integral_add_right_eq_self
        (fun s => ‖(sliceSet (n + 1)).indicator (fun _ => (1 : ℂ)) s * (x : ℝ → ℂ) s‖ ^ 2) aShift
    rw [h2]
    refine integral_congr_ae ?_
    filter_upwards [sliceProj_coeFn (n + 1) x] with s hs
    rw [hs]
  nlinarith [norm_nonneg (sliceProj n (shiftOp aShift x)), norm_nonneg (sliceProj (n + 1) x)]

lemma sum_sliceProj_norm_sq_le (N : ℕ) (x : Vσ) :
    ∑ n ∈ Finset.range N, ‖sliceProj (n : ℤ) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hterm : ∀ n : ℕ, ‖sliceProj (n : ℤ) x‖ ^ 2 =
      ∫ s, (sliceSet (n : ℤ)).indicator (fun t => ‖(x : ℝ → ℂ) t‖ ^ 2) s ∂volume := by
    intro n
    rw [L2_norm_sq_eq]
    refine integral_congr_ae ?_
    filter_upwards [sliceProj_coeFn (n : ℤ) x] with s hs
    rw [hs]
    by_cases hmem : s ∈ sliceSet (n : ℤ)
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hint : ∀ n : ℕ, Integrable ((sliceSet (n : ℤ)).indicator (fun t => ‖(x : ℝ → ℂ) t‖ ^ 2)) volume :=
    fun n => (L2_integrable_norm_sq x).indicator measurableSet_Ico
  calc ∑ n ∈ Finset.range N, ‖sliceProj (n : ℤ) x‖ ^ 2
      = ∑ n ∈ Finset.range N, ∫ s, (sliceSet (n : ℤ)).indicator (fun t => ‖(x : ℝ → ℂ) t‖ ^ 2) s ∂volume :=
          Finset.sum_congr rfl fun n _ => hterm n
    _ = ∫ s, (∑ n ∈ Finset.range N, (sliceSet (n : ℤ)).indicator (fun t => ‖(x : ℝ → ℂ) t‖ ^ 2) s) ∂volume :=
          (integral_finsetSum _ fun n _ => hint n).symm
    _ ≤ ∫ s, ‖(x : ℝ → ℂ) s‖ ^ 2 ∂volume := by
          refine integral_mono (integrable_finsetSum _ fun n _ => hint n) (L2_integrable_norm_sq x) fun s => ?_
          by_cases hex : ∃ n ∈ Finset.range N, s ∈ sliceSet (n : ℤ)
          · obtain ⟨m, hm, hsm⟩ := hex
            rw [Finset.sum_eq_single m]
            · rw [Set.indicator_of_mem hsm]
            · intro n _ hnm
              have hnot : s ∉ sliceSet (n : ℤ) := by
                intro hsn
                simp only [sliceSet, Set.mem_Ico, Int.cast_natCast] at hsm hsn
                have ha := aShift_pos
                rcases lt_or_gt_of_ne hnm with hlt | hgt
                · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
                  nlinarith
                · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
                  nlinarith
              rw [Set.indicator_of_notMem hnot]
            · intro hnot; exact absurd hm hnot
          · push Not at hex
            have h0 : ∑ n ∈ Finset.range N, (sliceSet (n : ℤ)).indicator (fun t => ‖(x : ℝ → ℂ) t‖ ^ 2) s = 0 :=
              Finset.sum_eq_zero fun n hn => Set.indicator_of_notMem (hex n hn) _
            rw [h0]; exact sq_nonneg _
    _ = ‖x‖ ^ 2 := (L2_norm_sq_eq x).symm

/-- `commU` has NO nonzero eigenvectors in `HInd = L²(Circle, Vσ)`. -/
lemma commU_no_eigenvector (lam : ℂ) (F : HInd) (hF : commU F = lam • F) : F = 0 := by
  by_contra hF_ne
  have hlam_norm : ‖lam‖ = 1 := by
    have hnorm : ‖commU F‖ = ‖lam • F‖ := congrArg norm hF
    rw [commU.norm_map, norm_smul] at hnorm
    have hFpos : ‖F‖ ≠ 0 := norm_ne_zero_iff.mpr hF_ne
    have : 1 * ‖F‖ = ‖lam‖ * ‖F‖ := by linarith
    exact (mul_right_cancel₀ hFpos this).symm
  let a : ℤ → ℝ := fun n => ∫ u : Circle, ‖sliceProj n ((F : Circle → Vσ) u)‖ ^ 2 ∂Measure.haar
  have ha_int : ∀ n : ℤ, Integrable (fun u : Circle => ‖sliceProj n ((F : Circle → Vσ) u)‖ ^ 2) Measure.haar := by
    intro n
    have hmeas : AEStronglyMeasurable (fun u : Circle => ‖sliceProj n ((F : Circle → Vσ) u)‖ ^ 2) Measure.haar :=
      (((sliceProj n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable F)).norm.pow 2)
    refine (L2_integrable_norm_sq F).mono' hmeas (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖sliceProj n ((F : Circle → Vσ) u)‖ ≤ ‖(F : Circle → Vσ) u‖ :=
      norm_sliceProj_le n ((F : Circle → Vσ) u)
    exact sq_le_sq' (by linarith [norm_nonneg (sliceProj n ((F : Circle → Vσ) u))]) hle
  have ha_step : ∀ n : ℤ, a n = a (n + 1) := by
    intro n
    have hae : ∀ᵐ u ∂Measure.haar,
        ‖sliceProj n ((F : Circle → Vσ) u)‖ ^ 2 = ‖sliceProj (n + 1) ((F : Circle → Vσ) (u * cRot))‖ ^ 2 := by
      have hU_ae : ((commU F : HInd) : Circle → Vσ) =ᵐ[Measure.haar] fun u => lam • (F : Circle → Vσ) u := by
        rw [hF]; exact Lp.coeFn_smul lam F
      filter_upwards [commU_coeFn F, hU_ae] with u h1 h2
      have heq : shiftOp aShift ((F : Circle → Vσ) (u * cRot)) = lam • (F : Circle → Vσ) u :=
        h1.symm.trans h2
      have hproj : ‖sliceProj n (lam • (F : Circle → Vσ) u)‖ = ‖sliceProj n ((F : Circle → Vσ) u)‖ := by
        rw [map_smul, norm_smul, hlam_norm, one_mul]
      rw [← hproj, ← heq, sliceProj_shift_norm]
    calc a n = ∫ u : Circle, ‖sliceProj (n + 1) ((F : Circle → Vσ) (u * cRot))‖ ^ 2 ∂Measure.haar :=
            integral_congr_ae hae
      _ = ∫ u : Circle, ‖sliceProj (n + 1) ((F : Circle → Vσ) u)‖ ^ 2 ∂Measure.haar :=
            integral_mul_right_eq_self (fun u => ‖sliceProj (n + 1) ((F : Circle → Vσ) u)‖ ^ 2) cRot
      _ = a (n + 1) := rfl
  have ha_const : ∀ n : ℤ, a n = a 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [← ha_step k, ih]
    | pred k ih => rw [ha_step (-(k : ℤ) - 1), sub_add_cancel, ih]
  have ha0_nonneg : 0 ≤ a 0 := integral_nonneg fun _ => sq_nonneg _
  have ha0_zero : a 0 = 0 := by
    by_contra hne
    have hpos : 0 < a 0 := lt_of_le_of_ne ha0_nonneg (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (‖F‖ ^ 2 / a 0)
    have hbound : (N : ℝ) * a 0 ≤ ‖F‖ ^ 2 := by
      calc (N : ℝ) * a 0 = ∑ n ∈ Finset.range N, a (n : ℤ) := by
              simp only [ha_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ∫ u : Circle, (∑ n ∈ Finset.range N, ‖sliceProj (n : ℤ) ((F : Circle → Vσ) u)‖ ^ 2) ∂Measure.haar :=
              (integral_finsetSum (f := fun (n : ℕ) (u : Circle) => ‖sliceProj (n : ℤ) ((F : Circle → Vσ) u)‖ ^ 2)
                (Finset.range N) (fun n _ => ha_int (n : ℤ))).symm
        _ ≤ ∫ u : Circle, ‖(F : Circle → Vσ) u‖ ^ 2 ∂Measure.haar :=
              integral_mono
                (integrable_finsetSum (f := fun (n : ℕ) (u : Circle) => ‖sliceProj (n : ℤ) ((F : Circle → Vσ) u)‖ ^ 2)
                  (Finset.range N) (fun n _ => ha_int (n : ℤ)))
                (L2_integrable_norm_sq F) (fun u => sum_sliceProj_norm_sq_le N _)
        _ = ‖F‖ ^ 2 := (L2_norm_sq_eq F).symm
    have hlt : ‖F‖ ^ 2 < (N : ℝ) * a 0 := (div_lt_iff₀ hpos).mp hN
    linarith
  have hall_ae : ∀ᵐ u ∂Measure.haar, ∀ n : ℤ, sliceProj n ((F : Circle → Vσ) u) = 0 := by
    rw [ae_all_iff]
    intro n
    have h0 : ∫ u : Circle, ‖sliceProj n ((F : Circle → Vσ) u)‖ ^ 2 ∂Measure.haar = 0 := by
      change a n = 0; rw [ha_const, ha0_zero]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (ha_int n)).mp h0
    filter_upwards [hae0] with u hu
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
  have hF0 : F = 0 := by
    apply Lp.ext
    filter_upwards [hall_ae, Lp.coeFn_zero Vσ 2 Measure.haar] with u hu h0u
    rw [h0u]
    simp only [Pi.zero_apply]
    apply Lp.ext
    have hslice_ae : ∀ n : ℤ, ∀ᵐ s ∂volume, s ∈ sliceSet n → ((F : Circle → Vσ) u : ℝ → ℂ) s = 0 := by
      intro n
      have hpn0 : sliceProj n ((F : Circle → Vσ) u) = 0 := hu n
      filter_upwards [sliceProj_coeFn n ((F : Circle → Vσ) u), Lp.coeFn_zero ℂ 2 volume] with s h1 h2 hs
      have h1' : (sliceSet n).indicator (fun _ => (1 : ℂ)) s * ((F : Circle → Vσ) u : ℝ → ℂ) s = 0 := by
        rw [← h1, hpn0]; exact h2
      rwa [Set.indicator_of_mem hs, one_mul] at h1'
    have hall_s : ∀ᵐ s ∂volume, ∀ n : ℤ, s ∈ sliceSet n → ((F : Circle → Vσ) u : ℝ → ℂ) s = 0 :=
      ae_all_iff.mpr hslice_ae
    filter_upwards [hall_s, Lp.coeFn_zero ℂ 2 volume] with s hs h0s
    rw [h0s]
    simp only [Pi.zero_apply]
    let n : ℤ := Int.floor (s / aShift)
    have hn1 : (n : ℝ) ≤ s / aShift := Int.floor_le (s / aShift)
    have hn2 : s / aShift < (n : ℝ) + 1 := Int.lt_floor_add_one (s / aShift)
    have hmem : s ∈ sliceSet n := by
      simp only [sliceSet, Set.mem_Ico]
      exact ⟨(le_div_iff₀ aShift_pos).mp hn1, (div_lt_iff₀ aShift_pos).mp hn2⟩
    exact hs n hmem
  exact hF_ne hF0

end

end MO408164Disproof

/-- **Disproof of MathOverflow #408164**: The induced representation Ind_N^G(σ) of the
irreducible unitary representation σ of the Mautner Lie group N = ℂ² ⋊_{√2} ℝ to
G = N ⋊ Circle does not decompose as an orthogonal direct sum of irreducibles with finite
multiplicity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408164.main) := by
  intro hmain
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  let : TopologicalSpace MO408164Disproof.MautnerN := MO408164Disproof.instTopMautnerN
  let : T2Space MO408164Disproof.MautnerN := MO408164Disproof.instT2MautnerN
  let : SecondCountableTopology MO408164Disproof.MautnerN := MO408164Disproof.instSecondCountableMautnerN
  let : MeasurableSpace MO408164Disproof.MautnerN := MO408164Disproof.instMeasurableMautnerN
  let : BorelSpace MO408164Disproof.MautnerN := MO408164Disproof.instBorelMautnerN
  let : ChartedSpace MO408164Disproof.EN MO408164Disproof.MautnerN := MO408164Disproof.instChartedMautnerN
  let : Group MO408164Disproof.MautnerN := MO408164Disproof.instGroupMautnerN
  let : LieGroup 𝓘(ℝ, MO408164Disproof.EN) ∞ MO408164Disproof.MautnerN := MO408164Disproof.instLieGroupMautnerN
  let : TopologicalSpace MO408164Disproof.MautnerG := MO408164Disproof.instTopMautnerG
  let : T2Space MO408164Disproof.MautnerG := MO408164Disproof.instT2MautnerG
  let : SecondCountableTopology MO408164Disproof.MautnerG := MO408164Disproof.instSecondCountableMautnerG
  let : MeasurableSpace MO408164Disproof.MautnerG := MO408164Disproof.instMeasurableMautnerG
  let : BorelSpace MO408164Disproof.MautnerG := MO408164Disproof.instBorelMautnerG
  let : ChartedSpace MO408164Disproof.EG MO408164Disproof.MautnerG := MO408164Disproof.instChartedMautnerG
  let : Group MO408164Disproof.MautnerG := MO408164Disproof.instGroupMautnerG
  let : LieGroup 𝓘(ℝ, MO408164Disproof.EG) ∞ MO408164Disproof.MautnerG := MO408164Disproof.instLieGroupMautnerG
  have hdecomp := hmain
    MO408164Disproof.EN MO408164Disproof.EG MO408164Disproof.EK
    MO408164Disproof.MautnerN MO408164Disproof.MautnerG Circle
    MO408164Disproof.mautnerIota MO408164Disproof.mautnerPi MO408164Disproof.mautnerEta
    MO408164Disproof.mautner_splitExact
    MO408164Disproof.Vσ MO408164Disproof.mautnerSigma MO408164Disproof.mautnerSigma_irreducible
    MO408164Disproof.mautnerRho MO408164Disproof.mautnerRho_isInduced
  have : Nontrivial MO408164Disproof.HInd := MO408164Disproof.nontrivial_HInd
  exact MO408164Disproof.not_finiteMultDirectSum_of_no_eigenvector
    MO408164Disproof.commU MO408164Disproof.commU_comm MO408164Disproof.commU_no_eigenvector
    hdecomp
