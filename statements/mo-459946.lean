import Mathlib

/-!
MathOverflow 459946
Source: https://mathoverflow.net/questions/459946/explicit-framed-null-bordism-realizing-eta-nu-0-in-stable-homotopy-group-of
Credit: @asieke

The question: construct a framed null-bordism of `U(1) × SU(2)`, where `U(1)` and `SU(2)` carry
their Lie group framings.

The answer formalised here: the null-bordism is `D² × S³`, with `U(1) × SU(2)` identified with its
boundary by the *twisted* diffeomorphism `(u, x) ↦ (u, √u x √u⁻¹)` (this does not depend on the
choice of the root), and with the explicit polynomial framing `frameFormula` below.
-/

open scoped Manifold ContDiff Quaternion
open Metric Set

noncomputable section

namespace OMA.S_mo_459946

/-! ### General notions -/

section General

variable {ι : Type*}
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  {E' H' W : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace W] [ChartedSpace H' W]

/-- A tangent vector `v` at a boundary point `w` points strictly out of `W` if, in the preferred
chart at `w`, moving along `-v` immediately enters the interior of the model domain.
(In Mathlib, `TangentSpace I w` is the model vector space, read in the preferred chart at `w`.) -/
def PointsOutward (I : ModelWithCorners ℝ E' H') (w : W) (v : TangentSpace I w) : Prop :=
  ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
    extChartAt I w w - t • (show E' from v) ∈ interior (range I)

/-- `W`, with the boundary identification `f : M → W` and the vector fields `X`, is a framed
null-bordism of the closed manifold `M` framed by the vector fields `e`.

* `W` is a compact Hausdorff smooth manifold with boundary;
* `f` is a smooth injective immersion of `M` onto the boundary of `W`;
* `X` is a smooth framing of the tangent bundle of `W`, indexed by `Option ι`;
* along the boundary, `X none` is an outward pointing normal field and the other
  fields are the images under `df` of the given framing of `M`.

This is the strongest (unstable) form: adding a trivial bundle to both sides gives a stable
tangential framed null-bordism, hence a null-bordism in the sense of stable framings. -/
structure IsFramedNullBordism (J : ModelWithCorners ℝ E H) (I : ModelWithCorners ℝ E' H')
    [IsManifold I ∞ W]
    (e : ι → ∀ m : M, TangentSpace J m) (f : M → W)
    (X : Option ι → ∀ w : W, TangentSpace I w) : Prop where
  compact : CompactSpace W
  hausdorff : T2Space W
  smooth_f : ContMDiff J I ∞ f
  injective_f : Function.Injective f
  immersion_f : ∀ m, Function.Injective (mfderiv J I f m)
  range_f : range f = I.boundary W
  smooth_X : ∀ i, ContMDiff I I.tangent ∞ (fun w => (⟨w, X i w⟩ : TangentBundle I W))
  linearIndependent_X : ∀ w, LinearIndependent ℝ (fun i => X i w)
  span_X : ∀ w, Submodule.span ℝ (range fun i => X i w) = ⊤
  outward : ∀ m, PointsOutward I (f m) (X none (f m))
  restrict : ∀ i m, X (some i) (f m) = mfderiv J I f m (e i m)

/-- The left-invariant framing of a Lie group attached to vectors `b i` of its Lie algebra:
at `g`, the image of `b i` under the derivative at `1` of left translation by `g`. -/
def leftFrame (J : ModelWithCorners ℝ E H) [Group M] (b : ι → TangentSpace J (1 : M))
    (i : ι) (g : M) : TangentSpace J g :=
  mfderiv J J (fun x : M => g * x) 1 (b i)

/-- The right-invariant framing of a Lie group attached to vectors `b i` of its Lie algebra:
at `g`, the image of `b i` under the derivative at `1` of right translation by `g`. -/
def rightFrame (J : ModelWithCorners ℝ E H) [Group M] (b : ι → TangentSpace J (1 : M))
    (i : ι) (g : M) : TangentSpace J g :=
  mfderiv J J (fun x : M => x * g) 1 (b i)

end General

/-! ### The closed unit disc as a smooth manifold with boundary -/

/-- The closed unit disc in the complex plane. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

/-- The Cayley chart of the closed disc, sending the disc minus the boundary point `p` onto the
closed half plane by `z ↦ (p + z) / (p - z)`. -/
def discChart (p : ℂ) (hp : ‖p‖ = 1) : OpenPartialHomeomorph Disc (EuclideanHalfSpace 2) where
  toFun z := ⟨!₂[((p + z) / (p - z)).re, ((p + z) / (p - z)).im], by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h1 : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp]; norm_num
    have h2 : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z : ℂ)]
    simp only [Complex.normSq_apply] at h1 h2
    simp only [Fin.isValue, Matrix.cons_val_zero, Complex.div_re, ← add_div]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
    nlinarith⟩
  invFun x := ⟨p * ((⟨x.1 0, x.1 1⟩ : ℂ) - 1) / ((⟨x.1 0, x.1 1⟩ : ℂ) + 1), by
    have hx : 0 ≤ x.1 0 := x.2
    rw [mem_closedBall_zero_iff, norm_div, norm_mul, hp, one_mul]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith⟩
  source := {z | (z : ℂ) ≠ p}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := by
    have hx : 0 ≤ x.1 0 := x.2
    have h : (⟨x.1 0, x.1 1⟩ : ℂ) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    intro h'
    change p * _ / _ = p at h'
    rw [div_eq_iff h] at h'
    have := congrArg Complex.re (mul_left_cancel₀ hp0 h')
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re] at this
    linarith
  left_inv' z hz := by
    have hz : (z : ℂ) ≠ p := hz
    have h1 : p - z ≠ 0 := sub_ne_zero.2 hz.symm
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    apply Subtype.ext
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.eta]
    have h2 : (p + z) / (p - z) + 1 ≠ 0 := by
      rw [div_add_one h1]
      refine div_ne_zero ?_ h1
      simpa using hp0
    rw [div_eq_iff h2]
    field_simp
    ring
  right_inv' x _ := by
    have hx : 0 ≤ x.1 0 := x.2
    have h : (⟨x.1 0, x.1 1⟩ : ℂ) + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
      linarith
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have key : ∀ w : ℂ, w + 1 ≠ 0 →
        (p + p * (w - 1) / (w + 1)) / (p - p * (w - 1) / (w + 1)) = w := by
      intro w hw
      have h3 : p - p * (w - 1) / (w + 1) = 2 * p / (w + 1) := by field_simp; ring
      rw [h3]; field_simp; ring
    apply EuclideanHalfSpace.ext
    ext i
    simp only [key _ h]
    fin_cases i <;> simp
  open_source := isOpen_ne_fun continuous_subtype_val continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    have h : ContinuousOn (fun z : Disc => (p + (z : ℂ)) / (p - z)) {z | (z : ℂ) ≠ p} :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => sub_ne_zero.2 (Ne.symm hz)
    refine continuousOn_iff_continuous_domRestrict.2 (Continuous.subtype_mk ?_ _)
    have h' := continuousOn_iff_continuous_domRestrict.1 h
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp h'
    · exact Complex.continuous_im.comp h'
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    have hc : Continuous fun x : EuclideanHalfSpace 2 => (⟨x.1 0, x.1 1⟩ : ℂ) := by
      have : (fun x : EuclideanHalfSpace 2 => (⟨x.1 0, x.1 1⟩ : ℂ)) =
          fun x => ((x.1 0 : ℝ) : ℂ) + ((x.1 1 : ℝ) : ℂ) * Complex.I := by
        funext x; apply Complex.ext <;> simp
      rw [this]
      have h0 : Continuous fun x : EuclideanHalfSpace 2 => x.1 := continuous_subtype_val
      fun_prop
    refine Continuous.div (by fun_prop) (by fun_prop) fun x h => ?_
    have hx : 0 ≤ x.1 0 := x.2
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith

/-- The two Cayley charts, based at `1` and `-1`, cover the closed disc. -/
instance : ChartedSpace (EuclideanHalfSpace 2) Disc where
  atlas := {discChart 1 (by simp), discChart (-1) (by simp)}
  chartAt z := if (z : ℂ) = 1 then discChart (-1) (by simp) else discChart 1 (by simp)
  mem_chart_source z := by
    split_ifs with h
    · change (z : ℂ) ≠ -1
      rw [h]; norm_num
    · exact h
  chart_mem_atlas z := by split_ifs <;> simp

/-- The closed disc is a smooth manifold with boundary. -/
instance : IsManifold (𝓡∂ 2) ∞ Disc := by
  have key : ∀ (p q : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1),
      ContDiffOn ℝ ∞ ((𝓡∂ 2) ∘ (discChart p hp).symm ≫ₕ discChart q hq ∘ (𝓡∂ 2).symm)
        ((𝓡∂ 2).symm ⁻¹' ((discChart p hp).symm ≫ₕ discChart q hq).source ∩ range (𝓡∂ 2)) := by
    intro p q hp hq
    let c : EuclideanSpace ℝ (Fin 2) → ℂ := fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
    let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x => p * (c x - 1) / (c x + 1)
    have hc : ContDiff ℝ ∞ c := by
      have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => ((x 0 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (by fun_prop)
      have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => ((x 1 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (by fun_prop)
      exact h0.add (h1.mul contDiff_const)
    have hsymm : ∀ x ∈ range (𝓡∂ 2), (((discChart p hp).symm ((𝓡∂ 2).symm x) : Disc) : ℂ) = g x ∧
        c x + 1 ≠ 0 := by
      rintro _ ⟨x, rfl⟩
      have hx : 0 ≤ x.1 0 := x.2
      rw [ModelWithCorners.left_inv]
      have e : (⟨x.1 0, x.1 1⟩ : ℂ) = c x.1 := by apply Complex.ext <;> simp [c]
      refine ⟨?_, fun h => ?_⟩
      · change p * ((⟨x.1 0, x.1 1⟩ : ℂ) - 1) / ((⟨x.1 0, x.1 1⟩ : ℂ) + 1) = _
        rw [e]; rfl
      · change c x.1 + 1 = 0 at h
        rw [← e] at h
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
        linarith
    have hsm : ContDiffOn ℝ ∞ (fun x => (q + g x) / (q - g x))
        ((𝓡∂ 2).symm ⁻¹' ((discChart p hp).symm ≫ₕ discChart q hq).source ∩ range (𝓡∂ 2)) := by
      have hg : ContDiffOn ℝ ∞ g
          ((𝓡∂ 2).symm ⁻¹' ((discChart p hp).symm ≫ₕ discChart q hq).source ∩ range (𝓡∂ 2)) :=
        (contDiff_const.mul (hc.sub contDiff_const)).contDiffOn.mul
          ((hc.add contDiff_const).contDiffOn.inv fun x hx => (hsymm x hx.2).2)
      refine (contDiffOn_const.add hg).mul ((contDiffOn_const.sub hg).inv fun x hx => ?_)
      have h1 := hx.1
      rw [mem_preimage, OpenPartialHomeomorph.trans_source] at h1
      have h2 : (((discChart p hp).symm ((𝓡∂ 2).symm x) : Disc) : ℂ) ≠ q := h1.2
      rw [(hsymm x hx.2).1] at h2
      exact sub_ne_zero.2 h2.symm
    have hto : ContDiff ℝ ∞ fun w : ℂ => (!₂[w.re, w.im] : EuclideanSpace ℝ (Fin 2)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact Complex.reCLM.contDiff
      · exact Complex.imCLM.contDiff
    refine (hto.comp_contDiffOn hsm).congr fun x hx => ?_
    change (!₂[((q + (((discChart p hp).symm ((𝓡∂ 2).symm x) : Disc) : ℂ)) /
        (q - (((discChart p hp).symm ((𝓡∂ 2).symm x) : Disc) : ℂ))).re,
      ((q + (((discChart p hp).symm ((𝓡∂ 2).symm x) : Disc) : ℂ)) /
        (q - (((discChart p hp).symm ((𝓡∂ 2).symm x) : Disc) : ℂ))).im] :
      EuclideanSpace ℝ (Fin 2)) = !₂[((q + g x) / (q - g x)).re, ((q + g x) / (q - g x)).im]
    rw [(hsymm x hx.2).1]
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro e e' (rfl | rfl) (rfl | rfl) <;> exact key _ _ _ _

/-! ### The group `U(1) × SU(2)` -/

instance : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

/-- The unit quaternions, with Mathlib's group structure and smooth structure. The first clause of
the main statement identifies this group with the matrix group `SU(2)`. -/
abbrev S3 : Type := sphere (0 : ℍ[ℝ]) 1

/-- The matrix in `SU(2)` attached to the quaternion `a + b j`, where `a, b` are complex. -/
def suMatrix (q : ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]

/-- `U(1) × SU(2)`. -/
abbrev G : Type := Circle × S3

/-- The model of `U(1) × SU(2)` (dimension `1 + 3`). -/
abbrev JG := (𝓡 1).prod (𝓡 3)

/-- The null-bordism `D² × S³`. -/
abbrev W : Type := Disc × S3

/-- The model of `D² × S³` (dimension `2 + 3`, with boundary). -/
abbrev IW := (𝓡∂ 2).prod (𝓡 3)

/-- The inclusion of `U(1) × SU(2)` in `ℂ × ℍ`. -/
def ambG (g : G) : ℂ × ℍ[ℝ] := ((g.1 : ℂ), (g.2 : ℍ[ℝ]))

/-- The inclusion of `D² × S³` in `ℂ × ℍ`. -/
def ambW (w : W) : ℂ × ℍ[ℝ] := ((w.1 : ℂ), (w.2 : ℍ[ℝ]))

/-- The standard basis `(i, 0), (0, i), (0, j), (0, k)` of the Lie algebra of `U(1) × SU(2)`. -/
def lieBasis : Fin 4 → ℂ × ℍ[ℝ] :=
  ![(Complex.I, 0), (0, ⟨0, 1, 0, 0⟩), (0, ⟨0, 0, 1, 0⟩), (0, ⟨0, 0, 0, 1⟩)]

/-! ### The explicit null-bordism -/

/-- For `x = a + b j` with `a, b` complex, `twist u x = a + u b j`. For `u` in the unit circle this
is conjugation of `x` by either square root of `u`. -/
def twist (u : ℂ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨x.re, x.imI, u.re * x.imJ - u.im * x.imK, u.re * x.imK + u.im * x.imJ⟩

/-- The identification of `U(1) × SU(2)` with the boundary of `D² × S³`. -/
def glue (g : G) : W :=
  (⟨(g.1 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe g.1).le⟩,
   ⟨twist g.1 g.2, by
    have h1 : Quaternion.normSq (g.2 : ℍ[ℝ]) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self]; simp
    have h2 : Complex.normSq (g.1 : ℂ) = 1 := by simp
    have h3 : Quaternion.normSq (twist g.1 g.2) = 1 := by
      rw [Quaternion.normSq_def'] at h1 ⊢
      rw [Complex.normSq_apply] at h2
      simp only [twist]
      linear_combination h1 + ((g.2 : ℍ[ℝ]).imJ ^ 2 + (g.2 : ℍ[ℝ]).imK ^ 2) * h2
    rw [Quaternion.normSq_eq_norm_mul_self] at h3
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (twist g.1 g.2)]⟩)

/-- The five vector fields framing `D² × S³`, written in `ℂ × ℍ` at the point `(z, y)`.
Here `s = 1 - |z|²`, and `r = i · (j, k)-part of y` is the velocity of the twist. -/
def frameFormula (z : ℂ) (y : ℍ[ℝ]) : Option (Fin 4) → ℂ × ℍ[ℝ] :=
  let s : ℝ := 1 - Complex.normSq z
  let r : ℍ[ℝ] := ⟨0, 0, -y.imK, y.imJ⟩
  fun
  | none => (z, y * ⟨0, 0, s, 0⟩)
  | some 0 => (Complex.I * z, Complex.normSq z • r - y * ⟨0, 0, 0, s⟩)
  | some 1 => (0, y * ⟨0, 1, 0, 0⟩)
  | some 2 => (-(s : ℂ), y * ⟨0, 0, z.re, z.im⟩ + (s * z.im) • r)
  | some 3 => ((s : ℂ) * Complex.I, y * ⟨0, 0, -z.im, z.re⟩ + (s * z.re) • r)

/-- **Explicit framed null-bordism of `U(1) × SU(2)`.**

1. The unit quaternions are `SU(2)`, by an explicit isomorphism of topological groups.
2. The inclusion of `D² × S³` in `ℂ × ℍ` is a smooth immersion, so tangent vectors to `D² × S³`
   are determined by their images in `ℂ × ℍ`.
3. For the standard basis `i; i, j, k` of the Lie algebra, `D² × S³` with the boundary
   identification `glue` and the fields `X` given by `frameFormula` is a framed null-bordism of
   `U(1) × SU(2)` with its left-invariant framing.
4. For any other basis of the Lie algebra (so for every orientation and ordering convention), and
   for left- as well as right-invariant framings, the same manifold is still a framed null-bordism;
   for right-invariant framings the boundary identification is precomposed with inversion. -/
theorem main :
    (∃ φ : S3 ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ, Continuous φ ∧ Continuous φ.symm ∧
      ∀ q, (φ q : Matrix (Fin 2) (Fin 2) ℂ) = suMatrix q) ∧
    (ContMDiff IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ∞ ambW ∧
      ∀ w : W, Function.Injective (mfderiv IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ambW w)) ∧
    (∃ (b : Module.Basis (Fin 4) ℝ (TangentSpace JG (1 : G)))
      (X : Option (Fin 4) → ∀ w : W, TangentSpace IW w),
      (∀ i, mfderiv JG 𝓘(ℝ, ℂ × ℍ[ℝ]) ambG 1 (b i) = lieBasis i) ∧
      (∀ i w, mfderiv IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ambW w (X i w) = frameFormula w.1 w.2 i) ∧
      IsFramedNullBordism JG IW (leftFrame JG b) glue X) ∧
    (∀ b : Module.Basis (Fin 4) ℝ (TangentSpace JG (1 : G)),
      (∃ X, IsFramedNullBordism JG IW (leftFrame JG b) glue X) ∧
      (∃ X, IsFramedNullBordism JG IW (rightFrame JG b) (fun g => glue g⁻¹) X)) := by
  sorry

end OMA.S_mo_459946
