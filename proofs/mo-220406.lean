-- Credit: @zhibuzhibu
import OMAStatements.S_mo_220406
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff
noncomputable section
namespace OMA.Work
open OMA.S_mo_220406

abbrev euclid (n : ℕ) : Man :=
  { dim := n, carrier := EuclideanSpace ℝ (Fin n) }

lemma factor (M X Y : Man) (p : SmoothFamily X M) (q : SmoothFamily Y M)
    (f₀ f₁ : X ⟶ Y) (h₀ : pullback M f₀ q = p) (h₁ : pullback M f₁ q = p)
    (h : IsIndObject (smoothPresheaf M)) :
    ∃ (Z : Man) (g : Y ⟶ Z) (r : SmoothFamily Z M),
      f₀ ≫ g = f₁ ≫ g ∧ pullback M g r = q := by
  letI := h.isFiltered
  let A : CostructuredArrow yoneda (smoothPresheaf M) :=
    CostructuredArrow.mk (yonedaEquiv.symm p)
  let B : CostructuredArrow yoneda (smoothPresheaf M) :=
    CostructuredArrow.mk (yonedaEquiv.symm q)
  let u : A ⟶ B := CostructuredArrow.homMk f₀ (by
    apply yonedaEquiv.injective
    change pullback M f₀ q = p
    exact h₀)
  let v : A ⟶ B := CostructuredArrow.homMk f₁ (by
    apply yonedaEquiv.injective
    change pullback M f₁ q = p
    exact h₁)
  let C := IsFiltered.coeq u v
  let c : B ⟶ C := IsFiltered.coeqHom u v
  refine ⟨C.left, c.left, yonedaEquiv C.hom, ?_, ?_⟩
  · exact congrArg (fun k : A ⟶ C => k.left) (IsFiltered.coeq_condition u v)
  · have hc := c.w
    change yoneda.map c.left ≫ C.hom = B.hom ≫ 𝟙 _ at hc
    rw [Category.comp_id] at hc
    have hd := congrArg (fun k => yonedaEquiv k) hc
    rw [← yonedaEquiv_naturality] at hd
    exact hd

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def e (i : Fin 2) : E 2 := EuclideanSpace.single i 1
def point (a b : ℝ) : E 2 := a • e 0 + b • e 1
lemma point_zero (a b : ℝ) : point a b 0 = a := by simp [point, e]
lemma point_one (a b : ℝ) : point a b 1 = b := by simp [point, e]
lemma point_smooth (a : ℝ) : ContDiff ℝ ∞ (point a) := by
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

def f₀ : euclid 1 ⟶ euclid 2 :=
  ⟨fun a => point (a 0) 0, by
    apply ContDiff.contMDiff
    have hx : ContDiff ℝ ∞ (fun a : E 1 => a 0) := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := ∞)
    have hh : ContDiff ℝ ∞ (fun a : E 1 => a 0 • e 0) := hx.smul contDiff_const
    simpa only [point, zero_smul, add_zero] using hh⟩

def f₁ : euclid 1 ⟶ euclid 2 := ⟨fun _ => 0, contMDiff_const⟩

def q : SmoothFamily (euclid 2) (euclid 1) :=
  ⟨fun ut => ut.1 1 * Real.exp (ut.1 0 * ut.2 0), by
    have hx : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun ut : E 2 × E 1 => ut.1 0) :=
      by simpa [Function.comp_def] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ∞)).contMDiff.comp contMDiff_fst
    have hy : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun ut : E 2 × E 1 => ut.1 1) :=
      by simpa [Function.comp_def] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ∞)).contMDiff.comp contMDiff_fst
    have ht : ContMDiff ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
        (fun ut : E 2 × E 1 => ut.2 0) :=
      by simpa [Function.comp_def] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := ∞)).contMDiff.comp contMDiff_snd
    exact hy.mul (Real.contDiff_exp.contMDiff.comp (hx.mul ht))⟩

def zeroFamily : SmoothFamily (euclid 1) (euclid 1) :=
  ⟨fun _ => 0, contMDiff_const⟩

lemma pull₀ : pullback (euclid 1) f₀ q = zeroFamily := by
  apply ContMDiffMap.ext
  intro a
  simp [OMA.S_mo_220406.pullback, f₀, q, zeroFamily, point, e]

lemma pull₁ : pullback (euclid 1) f₁ q = zeroFamily := by
  apply ContMDiffMap.ext
  intro a
  simp [OMA.S_mo_220406.pullback, f₁, q, zeroFamily]

def expChar (a : ℝ) : Multiplicative (E 1) →* ℝ where
  toFun t := Real.exp (a * (Multiplicative.toAdd t) 0)
  map_one' := by simp
  map_mul' t s := by simp [mul_add, Real.exp_add]

lemma expChar_injective : Function.Injective expChar := by
  intro a b h
  have ht := congrArg
    (fun f : Multiplicative (E 1) →* ℝ =>
      f (Multiplicative.ofAdd (EuclideanSpace.single 0 1))) h
  apply Real.exp_injective
  simpa [expChar] using ht

lemma exp_independent : LinearIndependent ℝ (fun a : ℝ => (expChar a : Multiplicative (E 1) → ℝ)) := by
  exact (linearIndependent_monoidHom (Multiplicative (E 1)) ℝ).comp expChar expChar_injective

lemma obstruction (Z : Man) (g : euclid 2 ⟶ Z)
    (r : SmoothFamily Z (euclid 1))
    (hg : f₀ ≫ g = f₁ ≫ g) (hr : pullback (euclid 1) g r = q) : False := by
  change ContMDiffMap (𝓡 2) (𝓡 Z.dim) (E 2) Z.carrier ∞ at g
  let p := g.val (point 0 0)
  have hp (a : ℝ) : g.val (point a 0) = p := by
    have ht := congrArg
      (fun k : euclid 1 ⟶ Z => k.val (EuclideanSpace.single 0 a)) hg
    change g.val (point ((EuclideanSpace.single 0 a : E 1) 0) 0) = g.val 0 at ht
    simpa [p, point, e] using ht
  have hq (a b : ℝ) (t : E 1) :
      r.val (g.val (point a b), t) = b * Real.exp (a * t 0) := by
    have ht := congrArg (fun k : SmoothFamily (euclid 2) (euclid 1) =>
      k.val (point a b, t)) hr
    change r.val (g.val (point a b), t) = q.val (point a b, t) at ht
    simpa [q, point, e] using ht
  let R (t : E 1) : Z.carrier → ℝ := fun z => r.val (z, t)
  have hR (t : E 1) : ContMDiff (𝓡 Z.dim) 𝓘(ℝ, ℝ) ∞ (R t) :=
    r.property.comp (contMDiff_id.prodMk contMDiff_const)
  let γ (a : ℝ) : ℝ → Z.carrier := fun b => g.val (point a b)
  have hγ (a : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 Z.dim) ∞ (γ a) :=
    g.property.comp (point_smooth a).contMDiff
  let V (a : ℝ) : E Z.dim :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 Z.dim) (γ a) 0 1
  let L : E Z.dim →ₗ[ℝ] (Multiplicative (E 1) → ℝ) :=
    { toFun := fun v t => mfderiv (𝓡 Z.dim) 𝓘(ℝ, ℝ) (R (Multiplicative.toAdd t)) p v
      map_add' := by intros; funext t; exact map_add _ _ _
      map_smul' := by intros; funext t; exact map_smul _ _ _ }
  have hLV (a : ℝ) : L (V a) = expChar a := by
    funext t
    have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 Z.dim)
      (I'' := 𝓘(ℝ, ℝ)) (f := γ a) (g := R (Multiplicative.toAdd t)) 0
      ((hR (Multiplicative.toAdd t)).mdifferentiable (by simp)).mdifferentiableAt
      ((hγ a).mdifferentiable (by simp)).mdifferentiableAt
    have hid : R (Multiplicative.toAdd t) ∘ γ a =
        fun b : ℝ => b * Real.exp (a * (Multiplicative.toAdd t) 0) := by
      funext b
      exact hq a b _
    rw [hid, mfderiv_eq_fderiv] at hd
    have hd' := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hd
    have he := ((hasDerivAt_id (0 : ℝ)).mul_const
      (Real.exp (a * (Multiplicative.toAdd t) 0))).hasFDerivAt
    simp only [id_eq] at he
    rw [he.fderiv] at hd'
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_mul, one_smul] at hd'
    change Real.exp (a * (Multiplicative.toAdd t) 0) =
      mfderiv (𝓡 Z.dim) 𝓘(ℝ, ℝ) (R (Multiplicative.toAdd t)) (γ a 0) (V a) at hd'
    have hp' : γ a 0 = p := hp a
    rw [hp'] at hd'
    change mfderiv (𝓡 Z.dim) 𝓘(ℝ, ℝ) (R (Multiplicative.toAdd t)) p (V a) =
      Real.exp (a * (Multiplicative.toAdd t) 0)
    exact hd'.symm
  have hi : LinearIndependent ℝ V := by
    apply LinearIndependent.of_comp L
    simpa only [Function.comp_def, hLV] using exp_independent
  haveI : Finite ℝ := hi.finite
  exact not_finite ℝ
end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220406.main) := by
  intro h
  obtain ⟨Z, g, r, hg, hr⟩ := OMA.Work.factor _ _ _ _ _
    OMA.Work.f₀ OMA.Work.f₁ OMA.Work.pull₀ OMA.Work.pull₁ (h (OMA.Work.euclid 1))
  exact OMA.Work.obstruction Z g r hg hr
