import OMAStatements.S_mo_450310
open OMA.S_mo_450310

namespace MO
open Real MeasureTheory Set

/-! profile data: v v1 h h1 are functions of σ ∈ [-1,1]; p = cos ψ; x = sin χ -/
noncomputable def cJ (ε : ℝ) (v : ℝ → ℝ) (p x : ℝ) : ℝ :=
  v (p*x)^2 - (1-p^2)*(2*ε*(p*x)*v (p*x) + ε^2*p^2*(1-x^2))
noncomputable def cZ (ε : ℝ) (v : ℝ → ℝ) (p x : ℝ) : ℝ := x * v (p*x) + ε*p*(1-x^2)
noncomputable def cX (ε : ℝ) (v h : ℝ → ℝ) (p x : ℝ) : ℝ :=
  x * v (p*x) + (1-p^2)*ε*p*(1-x^2) + p*h (p*x)
noncomputable def cH (ε : ℝ) (h : ℝ → ℝ) (p x : ℝ) : ℝ := h (p*x) - ε*p^2*(1-x^2)
noncomputable def cW (ε : ℝ) (v v1 h h1 : ℝ → ℝ) (p x : ℝ) : ℝ :=
  (1-x^2)*cJ ε v p x*(v (p*x) + p*x*v1 (p*x) - 2*(1-p^2)*ε*(p*x) + p^2*h1 (p*x))
  + x*cX ε v h p x*cJ ε v p x
  - (1-x^2)*p*cX ε v h p x*(v (p*x)*v1 (p*x) - (1-p^2)*ε*(v (p*x) + p*x*v1 (p*x) - ε*(p*x)))
noncomputable def cN (ε : ℝ) (v h : ℝ → ℝ) (p x : ℝ) : ℝ :=
  √(cX ε v h p x^2 + (1-x^2)*cJ ε v p x)
noncomputable def cS (ε : ℝ) (v v1 h h1 : ℝ → ℝ) (p x : ℝ) : ℝ :=
  cW ε v v1 h h1 p x / (√(cJ ε v p x) * cN ε v h p x^3)

structure Good (ε : ℝ) (v v1 h h1 : ℝ → ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ 1/100
  dv : ∀ s ∈ Icc (-1:ℝ) 1, HasDerivAt v (v1 s) s
  dh : ∀ s ∈ Icc (-1:ℝ) 1, HasDerivAt h (h1 s) s
  cv1 : ContinuousOn v1 (Icc (-1:ℝ) 1)
  ch1 : ContinuousOn h1 (Icc (-1:ℝ) 1)
  bv : ∀ s ∈ Icc (-1:ℝ) 1, |v s - 1| ≤ 1/100
  bv1 : ∀ s ∈ Icc (-1:ℝ) 1, |v1 s| ≤ 1/100
  bh : ∀ s ∈ Icc (-1:ℝ) 1, |h s| ≤ 1/100
  bh1 : ∀ s ∈ Icc (-1:ℝ) 1, |h1 s| ≤ 1/100
  ode : ∀ s ∈ Icc (-1:ℝ) 1, v1 s*(v s + s*h s) = 2*ε*s^2*v s - h s*(v s - 2*ε*s)
  e2 : ∀ p ∈ Icc (0:ℝ) 1, ∫ χ in (-(π/2))..(π/2), cH ε h p (sin χ) * cS ε v v1 h h1 p (sin χ) = 0
  e1 : ∀ p ∈ Icc (0:ℝ) 1, ∫ χ in (-(π/2))..(π/2),
      cH ε h p (sin χ) * cZ ε v p (sin χ) * cS ε v v1 h h1 p (sin χ) = 0
  nb : ε/2 ≤ h 1 - h 0

/-- Abstract weighted ℓ¹ algebras. A0,A1: power series in σ. B0,B1: power series in p, σ, x (with σ = p x under evaluation). -/
structure Sp (A0 A1 B0 B1 : Type) [NormedCommRing A0] [NormedAlgebra ℝ A0]
    [NormedCommRing A1] [NormedAlgebra ℝ A1] [NormedCommRing B0] [NormedAlgebra ℝ B0]
    [NormedCommRing B1] [NormedAlgebra ℝ B1] where
  iA : A1 →L[ℝ] A0
  iB : B1 →L[ℝ] B0
  S1 : A1 →L[ℝ] B1
  S0 : A0 →L[ℝ] B0
  iA_mul : ∀ f g, iA (f*g) = iA f * iA g
  iB_mul : ∀ f g, iB (f*g) = iB f * iB g
  S1_mul : ∀ f g, S1 (f*g) = S1 f * S1 g
  S0_mul : ∀ f g, S0 (f*g) = S0 f * S0 g
  iA_one : iA 1 = 1
  iB_one : iB 1 = 1
  S1_one : S1 1 = 1
  S0_one : S0 1 = 1
  comm : ∀ f, iB (S1 f) = S0 (iA f)
  dA : A1 →L[ℝ] A0
  I : A0 →L[ℝ] A1
  dA_I : ∀ f, dA (I f) = f
  dA_one : dA 1 = 0
  sg : A1
  P : B1
  X : B1
  Le : B1 →L[ℝ] A1
  Lo : B1 →L[ℝ] A1
  Le' : B0 →L[ℝ] A1
  Lo' : B0 →L[ℝ] A1
  evA : ℝ → A0 →L[ℝ] ℝ
  evB : ℝ → ℝ → B0 →L[ℝ] ℝ
  evA_mul : ∀ s, |s| ≤ 1 → ∀ f g, evA s (f*g) = evA s f * evA s g
  evB_mul : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → ∀ f g, evB p x (f*g) = evB p x f * evB p x g
  evA_one : ∀ s, |s| ≤ 1 → evA s 1 = 1
  evB_one : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → evB p x 1 = 1
  evA_le : ∀ s, |s| ≤ 1 → ∀ f, |evA s f| ≤ ‖f‖
  evB_le : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → ∀ f, |evB p x f| ≤ ‖f‖
  evB_S : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → ∀ f, evB p x (S0 f) = evA (p*x) f
  evB_P : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → evB p x (iB P) = p
  evB_X : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → evB p x (iB X) = x
  evA_sg : ∀ s, |s| ≤ 1 → evA s (iA sg) = s
  evA_deriv : ∀ s, |s| ≤ 1 → ∀ f, HasDerivAt (fun u => evA u (iA f)) (evA s (dA f)) s
  evA_cont : ∀ f, ContinuousOn (fun u => evA u f) (Icc (-1) 1)
  split : ∀ f, Le (S1 f) + Lo (S1 f * X) = f
  Le_Le : ∀ b, Le (S1 (Le b)) = Le b
  Le_Le' : ∀ b, Le (S1 (Le' b)) = Le' b
  Le_Lo : ∀ b, Le (S1 (Lo b)) = 0
  Le_Lo' : ∀ b, Le (S1 (Lo' b)) = 0
  int_e : ∀ p, |p| ≤ 1 → ∀ b, (∫ χ in (-(π/2))..(π/2), evB p (sin χ) (iB b))
      + (∫ χ in (-(π/2))..(π/2), evB (-p) (sin χ) (iB b))
      = 2 * ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) (iA (Le b))
  int_e' : ∀ p, |p| ≤ 1 → ∀ b, (∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * evB p (sin χ) b)
      + (∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * evB (-p) (sin χ) b)
      = 2 * ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) (iA (Le' b))
  int_o : ∀ p, |p| ≤ 1 → ∀ b, (∫ χ in (-(π/2))..(π/2), evB p (sin χ) (iB b))
      - (∫ χ in (-(π/2))..(π/2), evB (-p) (sin χ) (iB b))
      = 2 * ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) (iA (Lo b)) * sin χ
  int_o' : ∀ p, |p| ≤ 1 → ∀ b, (∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * evB p (sin χ) b)
      - (∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * evB (-p) (sin χ) b)
      = 2 * ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) (iA (Lo' b)) * sin χ
  evB_cont : ∀ p, |p| ≤ 1 → ∀ b, Continuous (fun χ => evB p (sin χ) b)
  Le_P2 : Le (P^2) = (2:ℝ) • sg^2
  Le_P2X2 : Le (P^2*X^2) = sg^2
  Lo_P2 : Lo (P^2*(1-X^2)*X) = 0

/-- Section of an axisymmetric body in plane coordinates (y, ζ). -/
def Sec (K : Set Space) (ψ t : ℝ) : Set (ℝ × ℝ) :=
  {q | (!₂[t*cos ψ + q.2*sin ψ, q.1, -(t*sin ψ) + q.2*cos ψ] : Space) ∈ K}
noncomputable def sup1 (S : Set (ℝ × ℝ)) (φ : ℝ) : ℝ :=
  sSup ((fun q : ℝ × ℝ => q.1*cos φ + q.2*sin φ) '' S)
noncomputable def per (K : Set Space) (ψ t : ℝ) : ℝ :=
  2 * ∫ φ in (-(π/2))..(π/2), sup1 (Sec K ψ t) φ
def Axi (K : Set Space) : Prop :=
  ∀ a b : Space, a 0^2 + a 1^2 = b 0^2 + b 1^2 → a 2 = b 2 → a ∈ K → b ∈ K

/-- the body -/
noncomputable def zz (ε : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ := -(ε*s^2) + s*v s
noncomputable def FF (v : ℝ → ℝ) (s : ℝ) : ℝ := (1-s^2)*v s^2
noncomputable def gg (v h : ℝ → ℝ) (s : ℝ) : ℝ := h s + s*v s
def body (ε : ℝ) (v h : ℝ → ℝ) : Set Space :=
  {a | ∀ s ∈ Icc (-1:ℝ) 1, a 0^2 + a 1^2 ≤
    FF v s - 2*gg v h s*(a 2 - zz ε v s) - (1/2)*(a 2 - zz ε v s)^2}



/-! weighted ℓ¹ algebras -/
structure Alg (M : Type) [AddCommMonoid M] (w : M → ℝ) (A : Type) [NormedCommRing A]
    [NormedAlgebra ℝ A] where
  mono : M → A
  mono_zero : mono 0 = 1
  mono_add : ∀ m n, mono (m+n) = mono m * mono n
  norm_mono : ∀ m, ‖mono m‖ = w m
  ex : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : M → E) (C : ℝ),
    (∀ m, ‖g m‖ ≤ C * w m) → ∃ L : A →L[ℝ] E, (∀ m, L (mono m) = g m) ∧ ∀ f, ‖L f‖ ≤ C * ‖f‖
  ext : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L1 L2 : A →L[ℝ] E),
    (∀ m, L1 (mono m) = L2 (mono m)) → L1 = L2

section constr
variable {M : Type} [AddCommMonoid M] (w : M → ℝ)

noncomputable def nm (f : AddMonoidAlgebra ℝ M) : ℝ := f.coeff.sum fun m r => |r| * w m

lemma nm_zero : nm w 0 = 0 := by simp [nm]

lemma nm_single (m : M) (r : ℝ) : nm w (AddMonoidAlgebra.single m r) = |r| * w m := by
  unfold nm
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma nm_neg (f : AddMonoidAlgebra ℝ M) : nm w (-f) = nm w f := by
  unfold nm
  have : (-f).coeff = - f.coeff := rfl
  rw [this, Finsupp.sum_neg_index (by simp)]
  simp

lemma nm_nonneg (h0 : ∀ m, 0 ≤ w m) (f : AddMonoidAlgebra ℝ M) : 0 ≤ nm w f :=
  Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (h0 m)

lemma nm_add (h0 : ∀ m, 0 ≤ w m) (f g : AddMonoidAlgebra ℝ M) : nm w (f+g) ≤ nm w f + nm w g := by
  classical
  unfold nm
  rw [Finsupp.sum_of_support_subset (s := f.coeff.support ∪ g.coeff.support) (f+g).coeff
      Finsupp.support_add _ (by simp),
    Finsupp.sum_of_support_subset (s := f.coeff.support ∪ g.coeff.support) f.coeff
      Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset (s := f.coeff.support ∪ g.coeff.support) g.coeff
      Finset.subset_union_right _ (by simp), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (h0 m)

lemma nm_sum (h0 : ∀ m, 0 ≤ w m) {ι : Type} (s : Finset ι) (F : ι → AddMonoidAlgebra ℝ M) :
    nm w (∑ i ∈ s, F i) ≤ ∑ i ∈ s, nm w (F i) :=
  Finset.le_sum_of_subadditive (nm w) (nm_zero w).le (nm_add w h0) s F

lemma nm_mul (h0 : ∀ m, 0 ≤ w m) (hm : ∀ m n, w (m+n) ≤ w m * w n) (f g : AddMonoidAlgebra ℝ M) :
    nm w (f*g) ≤ nm w f * nm w g := by
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  refine (nm_sum w h0 _ _).trans ?_
  have : nm w f * nm w g = ∑ m ∈ f.coeff.support, ∑ n ∈ g.coeff.support,
      (|f.coeff m| * w m) * (|g.coeff n| * w n) := by
    unfold nm Finsupp.sum
    rw [Finset.sum_mul_sum]
  rw [this]
  refine Finset.sum_le_sum fun m _ => (nm_sum w h0 _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [nm_single, abs_mul]
  calc |f.coeff m| * |g.coeff n| * w (m+n) ≤ |f.coeff m| * |g.coeff n| * (w m * w n) :=
        mul_le_mul_of_nonneg_left (hm m n) (by positivity)
    _ = _ := by ring

noncomputable abbrev agsn (h0 : ∀ m, 0 ≤ w m) : AddGroupSeminorm (AddMonoidAlgebra ℝ M) where
  toFun := nm w
  map_zero' := nm_zero w
  add_le' := nm_add w h0
  neg' := nm_neg w

noncomputable abbrev snr (h0 : ∀ m, 0 ≤ w m) (hm : ∀ m n, w (m+n) ≤ w m * w n) :
    SeminormedCommRing (AddMonoidAlgebra ℝ M) where
  __ := (inferInstance : CommRing (AddMonoidAlgebra ℝ M))
  __ := (agsn w h0).toSeminormedAddCommGroup
  norm_mul_le := nm_mul w h0 hm

theorem alg_exists (h0 : ∀ m, 0 ≤ w m) (hm : ∀ m n, w (m+n) ≤ w m * w n) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormedAlgebra ℝ A) (_ : CompleteSpace A),
      Nonempty (Alg M w A) := by
  let i1 : SeminormedCommRing (AddMonoidAlgebra ℝ M) := snr w h0 hm
  have hn : ∀ f : AddMonoidAlgebra ℝ M, ‖f‖ = nm w f := fun f => rfl
  let i2 : NormedAlgebra ℝ (AddMonoidAlgebra ℝ M) :=
    { (inferInstance : Algebra ℝ (AddMonoidAlgebra ℝ M)) with
      norm_smul_le := by
        intro r f
        rw [hn, hn]
        unfold nm
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.sum_smul_index' (by simp), Finsupp.sum,
          Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [smul_eq_mul, abs_mul, Real.norm_eq_abs, mul_assoc] }
  let e : AddMonoidAlgebra ℝ M →ₗ[ℝ] UniformSpace.Completion (AddMonoidAlgebra ℝ M) :=
    (UniformSpace.Completion.toComplL (𝕜 := ℝ)).toLinearMap
  have he : ∀ f, e f = (f : UniformSpace.Completion (AddMonoidAlgebra ℝ M)) := fun f => rfl
  have hd : DenseRange e := UniformSpace.Completion.denseRange_coe
  have hen : ∀ f, ‖e f‖ = nm w f := fun f => by rw [he, UniformSpace.Completion.norm_coe, hn]
  refine ⟨UniformSpace.Completion (AddMonoidAlgebra ℝ M), inferInstance, inferInstance,
    inferInstance, ⟨{
      mono := fun m => e (AddMonoidAlgebra.single m 1)
      mono_zero := ?_
      mono_add := ?_
      norm_mono := ?_
      ex := ?_
      ext := ?_ }⟩⟩
  · rw [he, ← AddMonoidAlgebra.one_def, UniformSpace.Completion.coe_one]
  · intro m n
    rw [he, he, he, ← UniformSpace.Completion.coe_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  · intro m
    rw [hen, nm_single]; simp
  · intro E _ _ _ g C hg
    let f0 : AddMonoidAlgebra ℝ M →ₗ[ℝ] E :=
      (Finsupp.linearCombination ℝ g) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
    have hf0 : ∀ f, f0 f = f.coeff.sum fun m r => r • g m := fun f => rfl
    have hb : ∀ f, ‖f0 f‖ ≤ C * ‖e f‖ := by
      intro f
      rw [hf0, hen]
      unfold nm Finsupp.sum
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc |f.coeff m| * ‖g m‖ ≤ |f.coeff m| * (C * w m) :=
            mul_le_mul_of_nonneg_left (hg m) (abs_nonneg _)
        _ = _ := by ring
    refine ⟨f0.extendOfNorm e, fun m => ?_, fun f =>
      LinearMap.norm_extendOfNorm_apply_le hd C hb f⟩
    rw [LinearMap.extendOfNorm_eq hd ⟨C, hb⟩, hf0, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), one_smul]
  · intro E _ _ L1 L2 h
    have h1 : ∀ f, L1 (e f) = L2 (e f) := by
      intro f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
      | single m r =>
        have : AddMonoidAlgebra.single m r = r • (AddMonoidAlgebra.single m 1 : AddMonoidAlgebra ℝ M) := by
          simp
        rw [this, map_smul, map_smul, map_smul, h]
    ext x
    exact congr_fun (hd.equalizer L1.continuous L2.continuous (funext h1)) x
end constr

lemma Alg.mul {M : Type} [AddCommMonoid M] {w : M → ℝ} {A B : Type} [NormedCommRing A]
    [NormedAlgebra ℝ A] [NormedCommRing B] [NormedAlgebra ℝ B] (T : Alg M w A) (L : A →L[ℝ] B)
    (h : ∀ m n, L (T.mono (m+n)) = L (T.mono m) * L (T.mono n)) (f g : A) :
    L (f*g) = L f * L g := by
  have h1 : ∀ m g, L (T.mono m * g) = L (T.mono m) * L g := by
    intro m g
    have := T.ext (L.comp (ContinuousLinearMap.mul ℝ A (T.mono m)))
      ((ContinuousLinearMap.mul ℝ B (L (T.mono m))).comp L) (by
        intro n
        simp [← T.mono_add, h])
    simpa using DFunLike.congr_fun this g
  have := T.ext (L.comp ((ContinuousLinearMap.mul ℝ A).flip g))
      (((ContinuousLinearMap.mul ℝ B).flip (L g)).comp L) (by
        intro n
        exact h1 n g)
  exact DFunLike.congr_fun this f

lemma intL {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (F : ℝ → A →L[ℝ] ℝ) (C : ℝ)
    (hb : ∀ r f, |F r f| ≤ C * ‖f‖) (hc : ∀ f, Continuous fun r => F r f) (a b : ℝ) :
    ∃ L : A →L[ℝ] ℝ, ∀ f, L f = ∫ r in a..b, F r f := by
  let l : A →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ r in a..b, F r f
      map_add' := by
        intro f g
        simp only [map_add]
        exact intervalIntegral.integral_add ((hc f).intervalIntegrable _ _)
          ((hc g).intervalIntegrable _ _)
      map_smul' := by
        intro r f
        simp }
  refine ⟨l.mkContinuous (C * |b-a|) fun f => ?_, fun f => rfl⟩
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun r => F r f)
    (C := C * ‖f‖) (fun r _ => hb r f)
  calc ‖l f‖ ≤ C * ‖f‖ * |b-a| := this
    _ = _ := by ring

/-! moments of the sine -/
noncomputable def cc (n : ℕ) : ℝ := ∫ χ in (-(π/2))..(π/2), sin χ ^ n

lemma cc_rec (n : ℕ) : cc (n+2) = ((n:ℝ)+1)/(n+2) * cc n := by
  unfold cc
  rw [integral_sin_pow]
  simp

lemma cc_zero : cc 0 = π := by
  simp [cc]

lemma cc_one : cc 1 = 0 := by
  simp [cc]

lemma cc_odd (k : ℕ) : cc (2*k+1) = 0 := by
  induction k with
  | zero => exact cc_one
  | succ k ih => rw [show 2*(k+1)+1 = 2*k+1+2 by ring, cc_rec, ih, mul_zero]

lemma cc_pos (k : ℕ) : 0 < cc (2*k) := by
  induction k with
  | zero => rw [mul_zero, cc_zero]; exact pi_pos
  | succ k ih => rw [show 2*(k+1) = 2*k+2 by ring, cc_rec]; positivity

lemma cc_nonneg (n : ℕ) : 0 ≤ cc n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact (cc_pos k).le
  · exact (cc_odd k).ge

lemma cc_anti (n t : ℕ) : cc (n+2*t) ≤ cc n := by
  induction t with
  | zero => simp
  | succ t ih =>
    refine le_trans ?_ ih
    rw [show n+2*(t+1) = n+2*t+2 by ring, cc_rec]
    refine mul_le_of_le_one_left (cc_nonneg _) ?_
    rw [div_le_one (by positivity)]; linarith

lemma cc_grow (n a : ℕ) : cc n ≤ (1+(a:ℝ)) * cc (n+2*a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    refine ih.trans ?_
    rw [show n+2*(a+1) = n+2*a+2 by ring, cc_rec, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (cc_nonneg _)
    push_cast
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

lemma ratio (n N a : ℕ) (h : N ≤ n+2*a+1) : cc n / cc N ≤ 1 + a := by
  rcases Nat.even_or_odd' N with ⟨j, rfl | rfl⟩
  · rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
    · rw [div_le_iff₀ (cc_pos j)]
      obtain ⟨t, ht⟩ : ∃ t, 2*i+2*a = 2*j+2*t := ⟨i+a-j, by omega⟩
      refine (cc_grow (2*i) a).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [ht]; exact cc_anti _ _
    · rw [cc_odd, zero_div]; positivity
  · rw [cc_odd, div_zero]; positivity

lemma ratio' (n N a : ℕ) (h : N ≤ n+2*a+1) : (cc n - cc (n+2)) / cc N ≤ (1 + a) / (n+2) := by
  have : cc n - cc (n+2) = cc n / (n+2) := by
    rw [cc_rec]; field_simp; ring
  rw [this, div_right_comm]
  exact div_le_div_of_nonneg_right (ratio n N a h) (by positivity)

abbrev M3 := ℕ × ℕ × ℕ
noncomputable def wA0 (k : ℕ) : ℝ := 2^k
noncomputable def wA1 (k : ℕ) : ℝ := (1+k)*2^k
noncomputable def wB0 (m : M3) : ℝ := 8^m.1*2^m.2.1
noncomputable def wB1 (m : M3) : ℝ := (1+m.2.1)*(8^m.1*2^m.2.1)

lemma one_add_mul_le (m n : ℕ) : (1+((m+n : ℕ):ℝ)) ≤ (1+m)*(1+n) := by
  push_cast
  nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma pow8 (a : ℕ) : (1+(a:ℝ))*(1+a)*2^a ≤ 8^a := by
  have h : 1+(a:ℝ) ≤ 2^a := by
    have := one_add_mul_le_pow (a := (1:ℝ)) (by norm_num) a
    norm_num at this
    linarith
  calc (1+(a:ℝ))*(1+a)*2^a ≤ 2^a*2^a*2^a := by gcongr
    _ = 8^a := by rw [← mul_pow, ← mul_pow]; norm_num

lemma bnd1 (n a k : ℕ) (N : ℕ) (h : N ≤ n+2*a+1) :
    |cc n / cc N| * wA1 (a+k) ≤ 1 * wB1 (a,k,0) := by
  rw [abs_of_nonneg (div_nonneg (cc_nonneg _) (cc_nonneg _))]
  unfold wA1 wB1
  have h1 := ratio n N a h
  have h2 := one_add_mul_le a k
  calc cc n / cc N * ((1+((a+k:ℕ):ℝ))*2^(a+k)) ≤ (1+a)*(((1+a)*(1+k))*2^(a+k)) := by gcongr
    _ = ((1+(a:ℝ))*(1+a)*2^a)*((1+k)*2^k) := by ring
    _ ≤ 8^a*((1+k)*2^k) := by gcongr; exact pow8 a
    _ = _ := by ring

lemma bnd2 (n a k : ℕ) (N : ℕ) (h : N ≤ n+2*a+1) (hk : k ≤ n) :
    |(cc n - cc (n+2)) / cc N| * wA1 (a+k) ≤ 1 * wB0 (a,k,0) := by
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 (cc_anti n 1)) (cc_nonneg _))]
  unfold wA1 wB0
  have h1 := ratio' n N a h
  have h2 := one_add_mul_le a k
  have h3 : ((1:ℝ)+k)/(n+2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (k:ℝ) ≤ n := by exact_mod_cast hk
    linarith
  calc (cc n - cc (n+2)) / cc N * ((1+((a+k:ℕ):ℝ))*2^(a+k))
      ≤ (1+a)/(n+2)*(((1+a)*(1+k))*2^(a+k)) := by gcongr
    _ = ((1+(a:ℝ))*(1+a)*2^a)*2^k*((1+k)/(n+2)) := by ring
    _ ≤ ((1+(a:ℝ))*(1+a)*2^a)*2^k*1 := by gcongr
    _ ≤ 8^a*2^k*1 := by gcongr; exact pow8 a
    _ = _ := by ring

lemma par_e (p d : ℝ) (n : ℕ) : p^n*d + (-p)^n*d = 2*(d/cc n*(p^n*cc n)) := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have := (cc_pos j).ne'
    rw [Even.neg_pow ⟨j, by ring⟩]
    field_simp; ring
  · rw [cc_odd, Odd.neg_pow ⟨j, rfl⟩]; ring

lemma par_o (p d : ℝ) (n : ℕ) : p^n*d - (-p)^n*d = 2*(d/cc (n+1)*(p^n*cc (n+1))) := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [cc_odd, Even.neg_pow ⟨j, by ring⟩]; ring
  · have := (cc_pos (j+1)).ne'
    rw [Odd.neg_pow ⟨j, rfl⟩, show 2*j+1+1 = 2*(j+1) by ring]
    field_simp; ring

lemma quot_e (d : ℝ) (n : ℕ) : d / cc n * (cc n / cc n) = d / cc n := by
  rcases eq_or_ne (cc n) 0 with h | h
  · simp [h]
  · rw [div_self h, mul_one]

lemma quot_o (d : ℝ) (n : ℕ) : d / cc (n+1) * (cc n / cc n) = 0 := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [cc_odd]; simp
  · rw [cc_odd]; simp

lemma quot_s (n : ℕ) : cc n / cc n + cc (n+1) / cc (n+1) = 1 := by
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · rw [cc_odd, div_self (cc_pos j).ne']; simp
  · rw [cc_odd, show 2*j+1+1 = 2*(j+1) by ring, div_self (cc_pos (j+1)).ne']; simp

lemma sin_abs (χ : ℝ) : |sin χ| ≤ 1 := abs_sin_le_one χ

lemma exA {A0 : Type} [NormedCommRing A0] [NormedAlgebra ℝ A0] (a0 : Alg ℕ wA0 A0) :
    ∃ evA : ℝ → A0 →L[ℝ] ℝ, (∀ s, |s| ≤ 2 → ∀ k, evA s (a0.mono k) = s^k) ∧
      (∀ s f, |evA s f| ≤ ‖f‖) ∧ ∀ f, Continuous fun s => evA s f := by
  obtain ⟨L, h1, h2⟩ := a0.ex (E := C(Icc (-2:ℝ) 2, ℝ)) (fun k => ⟨fun s => (s:ℝ)^k, by fun_prop⟩) 1
    (by
      intro k
      rw [one_mul, ContinuousMap.norm_le _ (by unfold wA0; positivity)]
      intro s
      simp only [ContinuousMap.coe_mk, norm_pow, Real.norm_eq_abs, wA0]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 s.2) k)
  refine ⟨fun s => (ContinuousMap.evalCLM ℝ (projIcc (-2:ℝ) 2 (by norm_num) s)).comp L, ?_, ?_, ?_⟩
  · intro s hs k
    change L (a0.mono k) (projIcc (-2:ℝ) 2 (by norm_num) s) = s^k
    rw [h1, projIcc_of_mem _ (abs_le.1 hs)]
    rfl
  · intro s f
    change |L f (projIcc (-2:ℝ) 2 (by norm_num) s)| ≤ _
    exact ((L f).norm_coe_le_norm _).trans (by simpa using h2 f)
  · intro f
    exact (L f).continuous.comp continuous_projIcc

lemma exB {B0 : Type} [NormedCommRing B0] [NormedAlgebra ℝ B0] (b0 : Alg M3 wB0 B0) :
    ∃ evB : ℝ → ℝ → B0 →L[ℝ] ℝ, (∀ p x, |p| ≤ 1 → |x| ≤ 1 → ∀ a k j,
        evB p x (b0.mono (a,k,j)) = p^a*(p*x)^k*x^j) ∧
      (∀ p x f, |evB p x f| ≤ ‖f‖) ∧ ∀ p f, Continuous fun x => evB p x f := by
  obtain ⟨L, h1, h2⟩ := b0.ex (E := C(Icc (-1:ℝ) 1 × Icc (-1:ℝ) 1, ℝ))
    (fun m => ⟨fun q => (q.1:ℝ)^m.1*((q.1:ℝ)*q.2)^m.2.1*(q.2:ℝ)^m.2.2, by fun_prop⟩) 1
    (by
      rintro ⟨a, k, j⟩
      rw [one_mul, ContinuousMap.norm_le _ (by unfold wB0; positivity)]
      rintro ⟨p, x⟩
      have hp := abs_le.2 p.2
      have hx := abs_le.2 x.2
      simp only [ContinuousMap.coe_mk, norm_mul, norm_pow, Real.norm_eq_abs, wB0]
      have e1 : |(p:ℝ)|^a ≤ 1 := pow_le_one₀ (abs_nonneg _) hp
      have e2 : (|(p:ℝ)| * |(x:ℝ)|)^k ≤ 1 :=
        pow_le_one₀ (by positivity) (mul_le_one₀ hp (abs_nonneg _) hx)
      have e3 : |(x:ℝ)|^j ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
      have e4 : (1:ℝ) ≤ 8^a := one_le_pow₀ (by norm_num)
      have e5 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
      calc |(p:ℝ)|^a * (|(p:ℝ)| * |(x:ℝ)|)^k * |(x:ℝ)|^j ≤ 1*1*1 := by gcongr
        _ ≤ 8^a*2^k := by rw [mul_one]; gcongr)
  have hh : (-1:ℝ) ≤ 1 := by norm_num
  refine ⟨fun p x => (ContinuousMap.evalCLM ℝ (projIcc (-1:ℝ) 1 hh p, projIcc (-1:ℝ) 1 hh x)).comp L,
    ?_, ?_, ?_⟩
  · intro p x hp hx a k j
    change L (b0.mono (a,k,j)) (projIcc (-1:ℝ) 1 hh p, projIcc (-1:ℝ) 1 hh x) = _
    rw [h1, projIcc_of_mem _ (abs_le.1 hp), projIcc_of_mem _ (abs_le.1 hx)]
    rfl
  · intro p x f
    change |L f (projIcc (-1:ℝ) 1 hh p, projIcc (-1:ℝ) 1 hh x)| ≤ _
    exact ((L f).norm_coe_le_norm _).trans (by simpa using h2 f)
  · intro p f
    exact (L f).continuous.comp (continuous_const.prodMk continuous_projIcc)

theorem mkSp {A0 A1 B0 B1 : Type} [NormedCommRing A0] [NormedAlgebra ℝ A0]
    [NormedCommRing A1] [NormedAlgebra ℝ A1] [NormedCommRing B0] [NormedAlgebra ℝ B0]
    [NormedCommRing B1] [NormedAlgebra ℝ B1] [CompleteSpace A0] [CompleteSpace A1]
    [CompleteSpace B0] [CompleteSpace B1] (a0 : Alg ℕ wA0 A0) (a1 : Alg ℕ wA1 A1)
    (b0 : Alg M3 wB0 B0) (b1 : Alg M3 wB1 B1) : Nonempty (Sp A0 A1 B0 B1) := by
  obtain ⟨iA, hiA, -⟩ := a1.ex (fun k => a0.mono k) 1 (by
    intro k
    rw [a0.norm_mono]; unfold wA0 wA1
    nlinarith [show (0:ℝ) ≤ k * 2^k by positivity])
  obtain ⟨iB, hiB, -⟩ := b1.ex (fun k => b0.mono k) 1 (by
    intro k
    rw [b0.norm_mono]; unfold wB0 wB1
    nlinarith [show (0:ℝ) ≤ k.2.1 * (8^k.1*2^k.2.1) by positivity])
  obtain ⟨S0, hS0, -⟩ := a0.ex (fun k => b0.mono (0,k,0)) 1 (by
    intro k
    rw [b0.norm_mono]; unfold wB0 wA0
    simp)
  obtain ⟨S1, hS1, -⟩ := a1.ex (fun k => b1.mono (0,k,0)) 1 (by
    intro k
    rw [b1.norm_mono]; unfold wB1 wA1
    simp)
  obtain ⟨dA, hdA, -⟩ := a1.ex (fun k => (k:ℝ) • a0.mono (k-1)) 1 (by
    intro k
    rw [norm_smul, a0.norm_mono, Real.norm_natCast]; unfold wA0 wA1
    have : (2:ℝ)^(k-1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (k:ℝ)*2^(k-1) ≤ (1+k)*2^k := by gcongr; linarith
      _ = _ := by ring)
  obtain ⟨I, hI, -⟩ := a0.ex (fun k => (1/((k:ℝ)+1)) • a1.mono (k+1)) 4 (by
    intro k
    rw [norm_smul, a1.norm_mono, Real.norm_of_nonneg (by positivity)]; unfold wA0 wA1
    push_cast
    rw [pow_succ, one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith [show (0:ℝ) ≤ k * 2^k by positivity, show (0:ℝ) < 2^k by positivity])
  obtain ⟨Le, hLe, -⟩ := b1.ex (fun m => (cc (m.2.1+m.2.2)/cc (m.1+m.2.1)) • a1.mono (m.1+m.2.1)) 1 (by
    rintro ⟨a, k, j⟩
    rw [norm_smul, a1.norm_mono, Real.norm_eq_abs]
    exact bnd1 (k+j) a k (a+k) (by omega))
  obtain ⟨Lo, hLo, -⟩ := b1.ex (fun m => (cc (m.2.1+m.2.2)/cc (m.1+m.2.1+1)) • a1.mono (m.1+m.2.1)) 1 (by
    rintro ⟨a, k, j⟩
    rw [norm_smul, a1.norm_mono, Real.norm_eq_abs]
    exact bnd1 (k+j) a k (a+k+1) (by omega))
  obtain ⟨Le', hLe', -⟩ := b0.ex (fun m =>
      ((cc (m.2.1+m.2.2) - cc (m.2.1+m.2.2+2))/cc (m.1+m.2.1)) • a1.mono (m.1+m.2.1)) 1 (by
    rintro ⟨a, k, j⟩
    rw [norm_smul, a1.norm_mono, Real.norm_eq_abs]
    exact bnd2 (k+j) a k (a+k) (by omega) (by omega))
  obtain ⟨Lo', hLo', -⟩ := b0.ex (fun m =>
      ((cc (m.2.1+m.2.2) - cc (m.2.1+m.2.2+2))/cc (m.1+m.2.1+1)) • a1.mono (m.1+m.2.1)) 1 (by
    rintro ⟨a, k, j⟩
    rw [norm_smul, a1.norm_mono, Real.norm_eq_abs]
    exact bnd2 (k+j) a k (a+k+1) (by omega) (by omega))
  obtain ⟨evA, hA, hAb, hAc⟩ := exA a0
  obtain ⟨evB, hB, hBb, hBc⟩ := exB b0
  -- integrals of monomials
  have hps : ∀ p χ : ℝ, |p| ≤ 1 → |p * sin χ| ≤ 1 := fun p χ hp => by
    rw [abs_mul]; exact mul_le_one₀ hp (abs_nonneg _) (abs_sin_le_one χ)
  have mB : ∀ p, |p| ≤ 1 → ∀ a k j, ∫ χ in (-(π/2))..(π/2), evB p (sin χ) (b0.mono (a,k,j))
      = p^(a+k) * cc (k+j) := by
    intro p hp a k j
    rw [cc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun χ _ => ?_
    change evB p (sin χ) (b0.mono (a,k,j)) = _
    rw [hB p _ hp (abs_sin_le_one χ)]; ring
  have icont : ∀ n : ℕ, IntervalIntegrable (fun χ => sin χ ^ n) volume (-(π/2)) (π/2) := fun n =>
    (by fun_prop : Continuous fun χ => sin χ ^ n).intervalIntegrable _ _
  have mB' : ∀ p, |p| ≤ 1 → ∀ a k j,
      ∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * evB p (sin χ) (b0.mono (a,k,j))
      = p^(a+k) * (cc (k+j) - cc (k+j+2)) := by
    intro p hp a k j
    rw [cc, cc, ← intervalIntegral.integral_sub (icont _) (icont _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun χ _ => ?_
    change (1 - sin χ^2) * evB p (sin χ) (b0.mono (a,k,j)) = _
    rw [hB p _ hp (abs_sin_le_one χ)]; ring
  have mA : ∀ p, |p| ≤ 1 → ∀ n, ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) (a0.mono n)
      = p^n * cc n := by
    intro p hp n
    rw [cc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun χ _ => ?_
    change evA (p * sin χ) (a0.mono n) = _
    rw [hA _ ((hps p χ hp).trans (by norm_num))]; ring
  have mA' : ∀ p, |p| ≤ 1 → ∀ n, ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) (a0.mono n) * sin χ
      = p^n * cc (n+1) := by
    intro p hp n
    rw [cc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun χ _ => ?_
    change evA (p * sin χ) (a0.mono n) * sin χ = _
    rw [hA _ ((hps p χ hp).trans (by norm_num))]; ring
  -- the integrals as continuous linear maps
  have cB : ∀ p, ∃ L : B0 →L[ℝ] ℝ, ∀ f, L f = ∫ χ in (-(π/2))..(π/2), evB p (sin χ) f := fun p =>
    intL (fun χ => evB p (sin χ)) 1 (fun r f => by rw [one_mul]; exact hBb _ _ _)
      (fun f => (hBc p f).comp continuous_sin) _ _
  have cB' : ∀ p, ∃ L : B0 →L[ℝ] ℝ, ∀ f, L f =
      ∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * evB p (sin χ) f := fun p =>
    intL (fun χ => (1 - sin χ^2) • evB p (sin χ)) 1 (fun r f => by
        have h1 : |1 - sin r^2| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [sin_sq_le_one r, sq_nonneg (sin r)]
        change |(1 - sin r^2) * evB p (sin r) f| ≤ _
        rw [abs_mul]
        exact mul_le_mul h1 (hBb _ _ _) (abs_nonneg _) zero_le_one)
      (fun f => (by fun_prop : Continuous fun χ => 1 - sin χ^2).mul
        ((hBc p f).comp continuous_sin)) _ _
  have cA : ∀ p, ∃ L : A0 →L[ℝ] ℝ, ∀ f, L f = ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) f := fun p =>
    intL (fun χ => evA (p * sin χ)) 1 (fun r f => by rw [one_mul]; exact hAb _ _)
      (fun f => (hAc f).comp (by fun_prop : Continuous fun χ => p * sin χ)) _ _
  have cA' : ∀ p, ∃ L : A0 →L[ℝ] ℝ, ∀ f, L f =
      ∫ χ in (-(π/2))..(π/2), evA (p * sin χ) f * sin χ := fun p => by
    obtain ⟨L, hL⟩ := intL (fun χ => sin χ • evA (p * sin χ)) 1 (fun r f => by
        change |sin r * evA (p * sin r) f| ≤ _
        rw [abs_mul]
        exact mul_le_mul (abs_sin_le_one r) (hAb _ _) (abs_nonneg _) zero_le_one)
      (fun f => continuous_sin.mul
        ((hAc f).comp (by fun_prop : Continuous fun χ => p * sin χ))) (-(π/2)) (π/2)
    refine ⟨L, fun f => (hL f).trans ?_⟩
    refine intervalIntegral.integral_congr fun χ _ => ?_
    exact mul_comm _ _
  -- calculus
  have ftc : ∀ u, |u| ≤ 2 → ∀ f, evA u (iA f) = evA 0 (iA f) + ∫ r in (0:ℝ)..u, evA r (dA f) := by
    intro u hu
    obtain ⟨L, hL⟩ := intL (fun r => (evA r).comp dA) ‖dA‖
      (fun r f => (hAb _ _).trans (dA.le_opNorm f)) (fun f => hAc (dA f)) 0 u
    have := a1.ext ((evA u).comp iA) ((evA 0).comp iA + L) (by
      intro k
      change evA u (iA (a1.mono k)) = evA 0 (iA (a1.mono k)) + L (a1.mono k)
      rw [hL, hiA, hA u hu, hA 0 (by norm_num)]
      have : ∫ r in (0:ℝ)..u, ((evA r).comp dA) (a1.mono k) = ∫ r in (0:ℝ)..u, (k:ℝ) * r^(k-1) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        have hr2 : |r| ≤ 2 := by
          rw [abs_le] at hu ⊢
          rcases mem_uIcc.1 hr with h | h <;> constructor <;> linarith [h.1, h.2, hu.1, hu.2]
        change evA r (dA (a1.mono k)) = _
        rw [hdA, map_smul, hA r hr2, smul_eq_mul]
      rw [this, intervalIntegral.integral_const_mul]
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, integral_pow]
        push_cast
        field_simp
        ring)
    intro f
    have := DFunLike.congr_fun this f
    change evA u (iA f) = evA 0 (iA f) + L f at this
    rw [this, hL]; rfl
  have hX2 : (b1.mono (0,0,1))^2 = b1.mono (0,0,2) := by rw [pow_two, ← b1.mono_add]; rfl
  have hP2 : (b1.mono (1,0,0))^2 = b1.mono (2,0,0) := by rw [pow_two, ← b1.mono_add]; rfl
  have hs2 : (a1.mono 1)^2 = a1.mono 2 := by rw [pow_two, ← a1.mono_add]
  have c2 : cc 2 = cc 0 / 2 := by rw [show 2 = 0+2 by rfl, cc_rec]; push_cast; ring
  have c0 : cc 0 ≠ 0 := (cc_pos 0).ne'
  exact ⟨{
    iA := iA, iB := iB, S1 := S1, S0 := S0
    iA_mul := a1.mul iA (fun m n => by simp only [hiA, a0.mono_add])
    iB_mul := b1.mul iB (fun m n => by simp only [hiB, b0.mono_add])
    S1_mul := a1.mul S1 (fun m n => by simp only [hS1, ← b1.mono_add]; rfl)
    S0_mul := a0.mul S0 (fun m n => by simp only [hS0, ← b0.mono_add]; rfl)
    iA_one := by rw [← a1.mono_zero, hiA, a0.mono_zero]
    iB_one := by rw [← b1.mono_zero, hiB, b0.mono_zero]
    S1_one := by rw [← a1.mono_zero, hS1, ← b1.mono_zero]; rfl
    S0_one := by rw [← a0.mono_zero, hS0, ← b0.mono_zero]; rfl
    comm := fun f => DFunLike.congr_fun (a1.ext (iB.comp S1) (S0.comp iA) (by
      intro k
      change iB (S1 (a1.mono k)) = S0 (iA (a1.mono k))
      rw [hS1, hiB, hiA, hS0])) f
    dA := dA, I := I
    dA_I := fun f => DFunLike.congr_fun (a0.ext (dA.comp I) (ContinuousLinearMap.id ℝ A0) (by
      intro k
      change dA (I (a0.mono k)) = a0.mono k
      rw [hI, map_smul, hdA, smul_smul, Nat.add_sub_cancel]
      push_cast
      rw [one_div, inv_mul_cancel₀ (by positivity), one_smul])) f
    dA_one := by rw [← a1.mono_zero, hdA]; simp
    sg := a1.mono 1, P := b1.mono (1,0,0), X := b1.mono (0,0,1)
    Le := Le, Lo := Lo, Le' := Le', Lo' := Lo'
    evA := evA, evB := evB
    evA_mul := fun s hs => a0.mul (evA s) (fun m n => by
      have hs := hs.trans one_le_two
      rw [hA s hs, hA s hs, hA s hs, pow_add])
    evB_mul := fun p x hp hx => b0.mul (evB p x) (by
      rintro ⟨a, k, j⟩ ⟨a', k', j'⟩
      change evB p x (b0.mono (a+a',k+k',j+j')) = _
      rw [hB p x hp hx, hB p x hp hx, hB p x hp hx]; ring)
    evA_one := fun s hs => by rw [← a0.mono_zero, hA s (hs.trans one_le_two), pow_zero]
    evB_one := fun p x hp hx => by
      rw [← b0.mono_zero]
      change evB p x (b0.mono (0,0,0)) = 1
      rw [hB p x hp hx]; simp
    evA_le := fun s _ f => hAb s f
    evB_le := fun p x _ _ f => hBb p x f
    evB_S := fun p x hp hx f => DFunLike.congr_fun (a0.ext ((evB p x).comp S0) (evA (p*x)) (by
      intro k
      change evB p x (S0 (a0.mono k)) = _
      have : |p*x| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hp (abs_nonneg _) hx
      rw [hS0, hB p x hp hx, hA _ (this.trans one_le_two)]; ring)) f
    evB_P := fun p x hp hx => by rw [hiB, hB p x hp hx]; ring
    evB_X := fun p x hp hx => by rw [hiB, hB p x hp hx]; ring
    evA_sg := fun s hs => by rw [hiA, hA s (hs.trans one_le_two), pow_one]
    evA_deriv := fun s hs f => by
      have hc := hAc (dA f)
      have h1 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (evA 0 (iA f))
      refine h1.congr_of_eventuallyEq ?_
      rw [abs_le] at hs
      filter_upwards [Ioo_mem_nhds (show (-2:ℝ) < s by linarith) (show s < 2 by linarith)] with u hu
      exact ftc u (abs_le.2 ⟨hu.1.le, hu.2.le⟩) f
    evA_cont := fun f => (hAc f).continuousOn
    split := fun f => by
      have := a1.ext (Le.comp S1 + Lo.comp (((ContinuousLinearMap.mul ℝ B1).flip
        (b1.mono (0,0,1))).comp S1)) (ContinuousLinearMap.id ℝ A1) (by
          intro k
          change Le (S1 (a1.mono k)) + Lo (S1 (a1.mono k) * b1.mono (0,0,1)) = a1.mono k
          rw [hS1, ← b1.mono_add]
          change Le (b1.mono (0,k,0)) + Lo (b1.mono (0+0,k+0,0+1)) = a1.mono k
          rw [hLe, hLo]
          simp only [zero_add, add_zero]
          rw [← add_smul, quot_s, one_smul])
      exact DFunLike.congr_fun this f
    Le_Le := fun b => DFunLike.congr_fun (b1.ext (Le.comp (S1.comp Le)) Le (by
      rintro ⟨a, k, j⟩
      change Le (S1 (Le (b1.mono (a,k,j)))) = Le (b1.mono (a,k,j))
      rw [hLe, map_smul, map_smul, hS1, hLe, smul_smul]
      simp only [zero_add, add_zero]
      rw [quot_e])) b
    Le_Le' := fun b => DFunLike.congr_fun (b0.ext (Le.comp (S1.comp Le')) Le' (by
      rintro ⟨a, k, j⟩
      change Le (S1 (Le' (b0.mono (a,k,j)))) = Le' (b0.mono (a,k,j))
      rw [hLe', map_smul, map_smul, hS1, hLe, smul_smul]
      simp only [zero_add, add_zero]
      rw [quot_e])) b
    Le_Lo := fun b => DFunLike.congr_fun (b1.ext (Le.comp (S1.comp Lo)) 0 (by
      rintro ⟨a, k, j⟩
      change Le (S1 (Lo (b1.mono (a,k,j)))) = 0
      rw [hLo, map_smul, map_smul, hS1, hLe, smul_smul]
      simp only [zero_add, add_zero]
      rw [quot_o, zero_smul])) b
    Le_Lo' := fun b => DFunLike.congr_fun (b0.ext (Le.comp (S1.comp Lo')) 0 (by
      rintro ⟨a, k, j⟩
      change Le (S1 (Lo' (b0.mono (a,k,j)))) = 0
      rw [hLo', map_smul, map_smul, hS1, hLe, smul_smul]
      simp only [zero_add, add_zero]
      rw [quot_o, zero_smul])) b
    int_e := fun p hp b => by
      have hp' : |-p| ≤ 1 := by rwa [abs_neg]
      obtain ⟨L1, h1⟩ := cB p
      obtain ⟨L2, h2⟩ := cB (-p)
      obtain ⟨L3, h3⟩ := cA p
      rw [← h1, ← h2, ← h3]
      exact DFunLike.congr_fun (b1.ext (L1.comp iB + L2.comp iB) ((2:ℝ) • L3.comp (iA.comp Le)) (by
        rintro ⟨a, k, j⟩
        change L1 (iB (b1.mono (a,k,j))) + L2 (iB (b1.mono (a,k,j)))
          = 2 * L3 (iA (Le (b1.mono (a,k,j))))
        rw [hiB, hLe, map_smul, map_smul, hiA, h1, h2, h3, mB p hp, mB (-p) hp', mA p hp, smul_eq_mul]
        exact par_e _ _ _)) b
    int_e' := fun p hp b => by
      have hp' : |-p| ≤ 1 := by rwa [abs_neg]
      obtain ⟨L1, h1⟩ := cB' p
      obtain ⟨L2, h2⟩ := cB' (-p)
      obtain ⟨L3, h3⟩ := cA p
      rw [← h1, ← h2, ← h3]
      exact DFunLike.congr_fun (b0.ext (L1 + L2) ((2:ℝ) • L3.comp (iA.comp Le')) (by
        rintro ⟨a, k, j⟩
        change L1 (b0.mono (a,k,j)) + L2 (b0.mono (a,k,j))
          = 2 * L3 (iA (Le' (b0.mono (a,k,j))))
        rw [hLe', map_smul, map_smul, hiA, h1, h2, h3, mB' p hp, mB' (-p) hp', mA p hp, smul_eq_mul]
        exact par_e _ _ _)) b
    int_o := fun p hp b => by
      have hp' : |-p| ≤ 1 := by rwa [abs_neg]
      obtain ⟨L1, h1⟩ := cB p
      obtain ⟨L2, h2⟩ := cB (-p)
      obtain ⟨L3, h3⟩ := cA' p
      rw [← h1, ← h2, ← h3]
      exact DFunLike.congr_fun (b1.ext (L1.comp iB - L2.comp iB) ((2:ℝ) • L3.comp (iA.comp Lo)) (by
        rintro ⟨a, k, j⟩
        change L1 (iB (b1.mono (a,k,j))) - L2 (iB (b1.mono (a,k,j)))
          = 2 * L3 (iA (Lo (b1.mono (a,k,j))))
        rw [hiB, hLo, map_smul, map_smul, hiA, h1, h2, h3, mB p hp, mB (-p) hp', mA' p hp, smul_eq_mul]
        exact par_o _ _ _)) b
    int_o' := fun p hp b => by
      have hp' : |-p| ≤ 1 := by rwa [abs_neg]
      obtain ⟨L1, h1⟩ := cB' p
      obtain ⟨L2, h2⟩ := cB' (-p)
      obtain ⟨L3, h3⟩ := cA' p
      rw [← h1, ← h2, ← h3]
      exact DFunLike.congr_fun (b0.ext (L1 - L2) ((2:ℝ) • L3.comp (iA.comp Lo')) (by
        rintro ⟨a, k, j⟩
        change L1 (b0.mono (a,k,j)) - L2 (b0.mono (a,k,j))
          = 2 * L3 (iA (Lo' (b0.mono (a,k,j))))
        rw [hLo', map_smul, map_smul, hiA, h1, h2, h3, mB' p hp, mB' (-p) hp', mA' p hp, smul_eq_mul]
        exact par_o _ _ _)) b
    evB_cont := fun p _ b => (hBc p b).comp continuous_sin
    Le_P2 := by
      rw [hP2, hs2, hLe]
      change (cc 0 / cc 2) • a1.mono 2 = _
      rw [c2]; congr 1; field_simp
    Le_P2X2 := by
      rw [hP2, hX2, hs2, ← b1.mono_add, hLe]
      change (cc 2 / cc 2) • a1.mono 2 = _
      rw [div_self (cc_pos 1).ne', one_smul]
    Lo_P2 := by
      have : (b1.mono (1,0,0))^2*(1-(b1.mono (0,0,1))^2)*b1.mono (0,0,1)
          = b1.mono (2,0,1) - b1.mono (2,0,3) := by
        have e1 : b1.mono (2,0,1) = b1.mono (2,0,0) * b1.mono (0,0,1) := by rw [← b1.mono_add]; rfl
        have e2 : b1.mono (2,0,3) = b1.mono (2,0,0) * (b1.mono (0,0,2) * b1.mono (0,0,1)) := by
          rw [← b1.mono_add, ← b1.mono_add]; rfl
        rw [hP2, hX2, e1, e2]; ring
      rw [this, map_sub, hLo, hLo]
      change (cc (2*0+1) / _) • _ - (cc (2*1+1) / _) • _ = _
      rw [cc_odd, cc_odd]; simp }⟩

theorem spaces : ∃ (A0 A1 B0 B1 : Type) (_ : NormedCommRing A0) (_ : NormedAlgebra ℝ A0)
    (_ : NormedCommRing A1) (_ : NormedAlgebra ℝ A1) (_ : NormedCommRing B0) (_ : NormedAlgebra ℝ B0)
    (_ : NormedCommRing B1) (_ : NormedAlgebra ℝ B1) (_ : CompleteSpace A0) (_ : CompleteSpace A1)
    (_ : CompleteSpace B0) (_ : CompleteSpace B1), Nonempty (Sp A0 A1 B0 B1) := by
  obtain ⟨A0, i1, i2, i3, ⟨a0⟩⟩ := alg_exists wA0 (fun m => by unfold wA0; positivity)
    (fun m n => by unfold wA0; rw [pow_add])
  obtain ⟨A1, j1, j2, j3, ⟨a1⟩⟩ := alg_exists wA1 (fun m => by unfold wA1; positivity)
    (fun m n => by
      unfold wA1
      calc (1+((m+n:ℕ):ℝ))*2^(m+n) ≤ ((1+m)*(1+n))*2^(m+n) := by
            gcongr; exact one_add_mul_le m n
        _ = _ := by ring)
  obtain ⟨B0, k1, k2, k3, ⟨b0⟩⟩ := alg_exists wB0 (fun m => by unfold wB0; positivity)
    (fun m n => by
      unfold wB0
      rw [Prod.fst_add, Prod.snd_add, Prod.fst_add]
      apply le_of_eq; ring)
  obtain ⟨B1, l1, l2, l3, ⟨b1⟩⟩ := alg_exists wB1 (fun m => by unfold wB1; positivity)
    (fun m n => by
      unfold wB1
      rw [Prod.fst_add, Prod.snd_add, Prod.fst_add]
      calc (1+((m.2.1+n.2.1:ℕ):ℝ))*(8^(m.1+n.1)*2^(m.2.1+n.2.1))
          ≤ ((1+m.2.1)*(1+n.2.1))*(8^(m.1+n.1)*2^(m.2.1+n.2.1)) := by
            gcongr; exact one_add_mul_le _ _
        _ = _ := by ring)
  exact ⟨A0, A1, B0, B1, i1, i2, j1, j2, k1, k2, l1, l2, i3, j3, k3, l3, mkSp a0 a1 b0 b1⟩

/-! planar perimeter -/
lemma sup1_sym {T : Set (ℝ × ℝ)} (hs : ∀ q ∈ T, (-q.1, q.2) ∈ T) {φ φ' : ℝ}
    (h1 : cos φ' = -cos φ) (h2 : sin φ' = sin φ) : sup1 T φ' = sup1 T φ := by
  unfold sup1
  congr 1
  ext r
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hs q hq, by simp only [h1, h2]; ring⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hs q hq, by simp only [h1, h2]; ring⟩

lemma diam_im {T : Set (ℝ × ℝ)} (hc : IsCompact T) (hs : ∀ q ∈ T, (-q.1, q.2) ∈ T) (φ : ℝ) :
    Metric.diam ((fun q : ℝ × ℝ => q.1*cos φ + q.2*sin φ) '' T) = sup1 T φ + sup1 T (-φ) := by
  have hb : Bornology.IsBounded ((fun q : ℝ × ℝ => q.1*cos φ + q.2*sin φ) '' T) :=
    (hc.image (by fun_prop)).isBounded
  rw [Real.diam_eq hb, Real.sInf_def, sub_neg_eq_add]
  unfold sup1
  congr 2
  ext r
  rw [Set.mem_neg]
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨_, hs q hq, ?_⟩
    simp only [cos_neg, sin_neg] at h ⊢
    linarith
  · rintro ⟨q, hq, h⟩
    refine ⟨_, hs q hq, ?_⟩
    simp only [cos_neg, sin_neg] at h ⊢
    linarith

lemma sup1_cont {T : Set (ℝ × ℝ)} (hc : IsCompact T) : Continuous (sup1 T) :=
  hc.continuous_sSup (f := fun (φ : ℝ) (q : ℝ × ℝ) => q.1*cos φ + q.2*sin φ) (by
    change Continuous fun z : ℝ × (ℝ × ℝ) => z.2.1*cos z.1 + z.2.2*sin z.1
    fun_prop)

lemma perim {T : Set (ℝ × ℝ)} (hc : IsCompact T) (hs : ∀ q ∈ T, (-q.1, q.2) ∈ T)
    (S : Set Plane) (η y0 z0 : ℝ)
    (h : ∀ x : Plane, x ∈ S ↔ (x 0*sin η - x 1*cos η + y0, x 0*cos η + x 1*sin η + z0) ∈ T) :
    ∫ θ in 0..π, width S θ = 2 * ∫ φ in (-(π/2))..(π/2), sup1 T φ := by
  have hw : ∀ θ, width S θ = sup1 T (θ + (π/2-η)) + sup1 T (-(θ + (π/2-η))) := by
    intro θ
    rw [← diam_im hc hs]
    have hcos : cos (θ + (π/2-η)) = sin η * cos θ - cos η * sin θ := by
      rw [show θ + (π/2-η) = π/2 - (η - θ) by ring, cos_pi_div_two_sub, sin_sub]
    have hsin : sin (θ + (π/2-η)) = cos η * cos θ + sin η * sin θ := by
      rw [show θ + (π/2-η) = π/2 - (η - θ) by ring, sin_pi_div_two_sub, cos_sub]
    set φ := θ + (π/2-η)
    have hi : Isometry fun r : ℝ => r - (y0*cos φ + z0*sin φ) :=
      Isometry.of_dist_eq fun a b => by simp
    rw [← hi.diam_image, width]
    have hη := sin_sq_add_cos_sq η
    congr 1
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, ⟨_, (h x).1 hx, rfl⟩, ?_⟩
      simp only [hcos, hsin]
      linear_combination (x 0 * cos θ + x 1 * sin θ) * hη
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨!₂[(q.1-y0)*sin η + (q.2-z0)*cos η, -((q.1-y0)*cos η) + (q.2-z0)*sin η], (h _).2 ?_, ?_⟩
      · have e1 : ((q.1-y0)*sin η + (q.2-z0)*cos η)*sin η
            - (-((q.1-y0)*cos η) + (q.2-z0)*sin η)*cos η + y0 = q.1 := by
          linear_combination (q.1-y0) * hη
        have e2 : ((q.1-y0)*sin η + (q.2-z0)*cos η)*cos η
            + (-((q.1-y0)*cos η) + (q.2-z0)*sin η)*sin η + z0 = q.2 := by
          linear_combination (q.2-z0) * hη
        simpa [e1, e2] using hq
      · simp [hcos, hsin]; ring
  have hper : Function.Periodic (fun φ => sup1 T φ + sup1 T (-φ)) π := by
    intro φ
    change sup1 T (φ+π) + sup1 T (-(φ+π)) = sup1 T φ + sup1 T (-φ)
    rw [sup1_sym hs (φ := -φ) (φ' := φ+π) (by simp [cos_add]) (by simp [sin_add]),
      sup1_sym hs (φ := φ) (φ' := -(φ+π)) (by rw [cos_neg, cos_add]; simp)
        (by rw [sin_neg, sin_add]; simp), add_comm]
  have hct := sup1_cont hc
  have hcn : Continuous fun φ => sup1 T (-φ) := hct.comp continuous_neg
  calc ∫ θ in 0..π, width S θ
      = ∫ θ in 0..π, (fun φ => sup1 T φ + sup1 T (-φ)) (θ + (π/2-η)) := by
        exact intervalIntegral.integral_congr fun θ _ => hw θ
    _ = ∫ φ in (0+(π/2-η))..(π+(π/2-η)), (sup1 T φ + sup1 T (-φ)) := by
        rw [intervalIntegral.integral_comp_add_right (fun φ => sup1 T φ + sup1 T (-φ))]
    _ = ∫ φ in (-(π/2))..(-(π/2)+π), (sup1 T φ + sup1 T (-φ)) := by
        rw [← hper.intervalIntegral_add_eq (0+(π/2-η)) (-(π/2))]
        congr 1; ring
    _ = ∫ φ in (-(π/2))..(π/2), (sup1 T φ + sup1 T (-φ)) := by
        congr 1; ring
    _ = 2 * ∫ φ in (-(π/2))..(π/2), sup1 T φ := by
        rw [intervalIntegral.integral_add (hct.intervalIntegrable _ _) (hcn.intervalIntegrable _ _),
          intervalIntegral.integral_comp_neg (fun φ => sup1 T φ), neg_neg]
        ring

lemma sec_compact {K : Set Space} (hK : IsCompact K) (ψ t : ℝ) : IsCompact (Sec K ψ t) := by
  have hcont : Continuous fun q : ℝ × ℝ =>
      (!₂[t*cos ψ + q.2*sin ψ, q.1, -(t*sin ψ) + q.2*cos ψ] : Space) := by
    fun_prop
  refine (hK.image (f := fun a : Space => (a 1, a 0*sin ψ + a 2*cos ψ)) (by fun_prop)).of_isClosed_subset
    (hK.isClosed.preimage hcont) ?_
  rintro ⟨y, z⟩ hq
  refine ⟨_, hq, ?_⟩
  have := sin_sq_add_cos_sq ψ
  ext
  · simp
  · simp
    linear_combination z * this

lemma sec_sym {K : Set Space} (hA : Axi K) (ψ t : ℝ) : ∀ q ∈ Sec K ψ t, (-q.1, q.2) ∈ Sec K ψ t := by
  intro q hq
  exact hA _ _ (by simp) (by simp) hq

/-- the frame, in coordinates -/
lemma frame_num (u0 u1 u2 v0 v1 v2 : ℝ) (hu : u0^2+u1^2+u2^2 = 1) (hv : v0^2+v1^2+v2^2 = 1)
    (huv : u0*v0+u1*v1+u2*v2 = 0) :
    ∃ η ψ b0 b1 c0 c1 : ℝ, ψ ∈ Icc (0:ℝ) (π/2) ∧ b0^2+b1^2 = 1 ∧
      ((c0 = b1 ∧ c1 = -b0) ∨ (c0 = -b1 ∧ c1 = b0)) ∧
      sin η*u0 - cos η*v0 = b0 ∧ sin η*u1 - cos η*v1 = b1 ∧ sin η*u2 - cos η*v2 = 0 ∧
      cos η*u0 + sin η*v0 = sin ψ*c0 ∧ cos η*u1 + sin η*v1 = sin ψ*c1 ∧
      cos η*u2 + sin η*v2 = cos ψ := by
  obtain ⟨η, r, hr, h1, h2⟩ : ∃ η r : ℝ, 0 ≤ r ∧ u2 = r*cos η ∧ v2 = r*sin η :=
    ⟨Complex.arg ⟨u2, v2⟩, ‖(⟨u2, v2⟩ : ℂ)‖, norm_nonneg _,
      (Complex.norm_mul_cos_arg ⟨u2, v2⟩).symm, (Complex.norm_mul_sin_arg ⟨u2, v2⟩).symm⟩
  have hη := sin_sq_add_cos_sq η
  set s := sin η
  set c := cos η
  have w2 : c*u2 + s*v2 = r := by rw [h1, h2]; linear_combination r * hη
  have w1 : s*u2 - c*v2 = 0 := by rw [h1, h2]; ring
  have n2 : (c*u0+s*v0)^2 + (c*u1+s*v1)^2 + r^2 = 1 := by
    rw [← w2]; linear_combination c^2*hu + s^2*hv + 2*c*s*huv + hη
  have n1 : (s*u0-c*v0)^2 + (s*u1-c*v1)^2 = 1 := by
    linear_combination s^2*hu + c^2*hv - 2*c*s*huv + hη - (s*u2-c*v2)*w1
  have n12 : (s*u0-c*v0)*(c*u0+s*v0) + (s*u1-c*v1)*(c*u1+s*v1) = 0 := by
    linear_combination s*c*hu - s*c*hv + (s^2-c^2)*huv - (c*u2+s*v2)*w1
  have hr1 : r ≤ 1 := by nlinarith [sq_nonneg (c*u0+s*v0), sq_nonneg (c*u1+s*v1)]
  set b0 := s*u0-c*v0
  set b1 := s*u1-c*v1
  set d0 := c*u0+s*v0
  set d1 := c*u1+s*v1
  have hcψ : cos (arccos r) = r := cos_arccos (by linarith) hr1
  have hsψ : (d0*b1-d1*b0)^2 = sin (arccos r)^2 := by
    rw [sin_sq, hcψ]
    linear_combination n2 + (d0^2+d1^2)*n1 - (b0*d0+b1*d1)*n12
  have e0 : d0 = (d0*b1-d1*b0)*b1 := by linear_combination (-d0)*n1 + b0*n12
  have e1 : d1 = -((d0*b1-d1*b0)*b0) := by linear_combination (-d1)*n1 + b1*n12
  have hψ : arccos r ∈ Icc (0:ℝ) (π/2) := ⟨arccos_nonneg r, arccos_le_pi_div_two.2 hr⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsψ with h | h
  · refine ⟨η, arccos r, b0, b1, b1, -b0, hψ, n1, Or.inl ⟨rfl, rfl⟩, rfl, rfl, w1, ?_, ?_, ?_⟩
    · rw [← h]; exact e0
    · rw [← h]; linear_combination e1
    · rw [hcψ]; exact w2
  · refine ⟨η, arccos r, b0, b1, -b1, b0, hψ, n1, Or.inr ⟨rfl, rfl⟩, rfl, rfl, w1, ?_, ?_, ?_⟩
    · have h' : sin (arccos r) = -(d0*b1-d1*b0) := by rw [h, neg_neg]
      rw [h']; linear_combination e0
    · have h' : sin (arccos r) = -(d0*b1-d1*b0) := by rw [h, neg_neg]
      rw [h']; linear_combination e1
    · rw [hcψ]; exact w2

theorem frame {K : Set Space} (hK : IsCompact K) (hA : Axi K) (e : Plane →ₗᵢ[ℝ] Space) :
    ∃ ψ ∈ Icc (0:ℝ) (π/2), (∀ p, ∃ t, sectionPerimeter K e p = per K ψ t) ∧
      (∀ t, ∃ p, sectionPerimeter K e p = per K ψ t) := by
  let u : Space := e !₂[1,0]
  let v : Space := e !₂[0,1]
  have hin : ∀ x y : Plane, (e x) 0 * (e y) 0 + (e x) 1 * (e y) 1 + (e x) 2 * (e y) 2
      = x 0 * y 0 + x 1 * y 1 := by
    intro x y
    have := e.inner_map_map x y
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial] at this
    linarith
  have hu : u 0^2 + u 1^2 + u 2^2 = 1 := by
    have := hin !₂[1,0] !₂[1,0]
    simp at this; simp only [u]; linarith
  have hv : v 0^2 + v 1^2 + v 2^2 = 1 := by
    have := hin !₂[0,1] !₂[0,1]
    simp at this; simp only [v]; linarith
  have huv : u 0*v 0 + u 1*v 1 + u 2*v 2 = 0 := by
    have := hin !₂[1,0] !₂[0,1]
    simpa using this
  have hex : ∀ (x : Plane) i, (e x) i = x 0 * u i + x 1 * v i := by
    intro x i
    have : x = x 0 • (!₂[1,0] : Plane) + x 1 • (!₂[0,1] : Plane) := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    rfl
  obtain ⟨η, ψ, b0, b1, c0, c1, hψ, hb, hc, h1, h2, h3, h4, h5, h6⟩ :=
    frame_num (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) hu hv huv
  have hη := sin_sq_add_cos_sq η
  have hψ2 := sin_sq_add_cos_sq ψ
  have hrot : ∀ x y : ℝ, (x*c0+y*c1)^2 + (x*b0+y*b1)^2 = x^2+y^2 := by
    intro x y
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination (x^2+y^2)*hb
  have hbc : b0*c0+b1*c1 = 0 := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have hcc : c0^2+c1^2 = 1 := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination hb
  have key : ∀ p : Space, sectionPerimeter K e p
      = per K ψ ((p 0*c0+p 1*c1)*cos ψ - p 2*sin ψ) := by
    intro p
    refine perim (sec_compact hK _ _) (sec_sym hA _ _) _ η (p 0*b0+p 1*b1)
      ((p 0*c0+p 1*c1)*sin ψ + p 2*cos ψ) fun x => ?_
    set y := x 0*sin η - x 1*cos η with hy
    set z := x 0*cos η + x 1*sin η with hz
    have hx0 : x 0 = y*sin η + z*cos η := by rw [hy, hz]; linear_combination (-x 0)*hη
    have hx1 : x 1 = -(y*cos η) + z*sin η := by rw [hy, hz]; linear_combination (-x 1)*hη
    have a0 : (p + e x) 0 = p 0 + y*b0 + z*(sin ψ*c0) := by
      rw [PiLp.add_apply, hex, hx0, hx1, ← h1, ← h4]; ring
    have a1 : (p + e x) 1 = p 1 + y*b1 + z*(sin ψ*c1) := by
      rw [PiLp.add_apply, hex, hx0, hx1, ← h2, ← h5]; ring
    have a2 : (p + e x) 2 = p 2 + z*cos ψ := by
      rw [PiLp.add_apply, hex, hx0, hx1, ← h6]; linear_combination y*h3
    set Q : Space := !₂[((p 0*c0+p 1*c1)*cos ψ - p 2*sin ψ)*cos ψ
      + (z + ((p 0*c0+p 1*c1)*sin ψ + p 2*cos ψ))*sin ψ, y + (p 0*b0+p 1*b1),
      -(((p 0*c0+p 1*c1)*cos ψ - p 2*sin ψ)*sin ψ)
      + (z + ((p 0*c0+p 1*c1)*sin ψ + p 2*cos ψ))*cos ψ] with hQ
    have q0 : Q 0 = (p + e x) 0 * c0 + (p + e x) 1 * c1 := by
      rw [a0, a1]
      simp only [hQ, PiLp.toLp_apply, Matrix.cons_val_zero]
      linear_combination (p 0*c0+p 1*c1)*hψ2 - y*hbc - z*sin ψ*hcc
    have q1 : Q 1 = (p + e x) 0 * b0 + (p + e x) 1 * b1 := by
      rw [a0, a1]
      simp only [hQ, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      linear_combination -y*hb - z*sin ψ*hbc
    have q2 : Q 2 = (p + e x) 2 := by
      rw [a2]
      simp only [hQ, PiLp.toLp_apply, Matrix.cons_val]
      linear_combination (p 2)*hψ2
    have hQ2 : Q 0^2 + Q 1^2 = (p + e x) 0^2 + (p + e x) 1^2 := by
      rw [q0, q1]; exact hrot _ _
    exact ⟨fun h => hA _ Q hQ2.symm q2.symm h, fun h => hA Q _ hQ2 q2 h⟩
  refine ⟨ψ, hψ, fun p => ⟨_, key p⟩, fun t => ⟨!₂[t*cos ψ*c0, t*cos ψ*c1, -(t*sin ψ)], ?_⟩⟩
  rw [key]
  congr 1
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination t*cos ψ^2*hcc + t*hψ2



/-! J2 -/
theorem cJ_neg (ε : ℝ) (v : ℝ → ℝ) (p x : ℝ) : cJ ε v (-p) (-x) = cJ ε v p x := by
  simp only [cJ, neg_mul_neg]; ring
theorem cX_neg (ε : ℝ) (v h : ℝ → ℝ) (p x : ℝ) : cX ε v h (-p) (-x) = -cX ε v h p x := by
  simp only [cX, neg_mul_neg]; ring
theorem cH_neg (ε : ℝ) (h : ℝ → ℝ) (p x : ℝ) : cH ε h (-p) (-x) = cH ε h p x := by
  simp only [cH, neg_mul_neg]; ring
theorem cZ_neg (ε : ℝ) (v : ℝ → ℝ) (p x : ℝ) : cZ ε v (-p) (-x) = -cZ ε v p x := by
  simp only [cZ, neg_mul_neg]; ring
theorem cN_neg (ε : ℝ) (v h : ℝ → ℝ) (p x : ℝ) : cN ε v h (-p) (-x) = cN ε v h p x := by
  simp only [cN, cJ_neg, cX_neg, neg_sq]
theorem cW_neg (ε : ℝ) (v v1 h h1 : ℝ → ℝ) (p x : ℝ) :
    cW ε v v1 h h1 (-p) (-x) = cW ε v v1 h h1 p x := by
  simp only [cW, cJ_neg, cX_neg, neg_mul_neg]; ring
theorem cS_neg (ε : ℝ) (v v1 h h1 : ℝ → ℝ) (p x : ℝ) :
    cS ε v v1 h h1 (-p) (-x) = cS ε v v1 h h1 p x := by
  simp only [cS, cJ_neg, cN_neg, cW_neg]

open Filter Topology in
theorem fixpt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : ℝ × E → E) (y0 c : E)
    (hG : HasStrictFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ E).smulRight c) (0, y0))
    (h0 : G (0, y0) = y0) :
    ∃ y : ℝ → E, y 0 = y0 ∧ HasDerivAt y c 0 ∧ ∀ᶠ ε in 𝓝 (0:ℝ), y ε = G (ε, y ε) := by
  let L : ℝ × E →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ E).smulRight c
  let e : (ℝ × E) ≃L[ℝ] (ℝ × E) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E - L))
    ((ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E + L))
    (by intro z; ext <;> simp [L]) (by intro z; ext <;> simp [L])
  have hΦ : HasStrictFDerivAt (fun z : ℝ × E => (z.1, z.2 - G z)) (e : (ℝ × E) →L[ℝ] (ℝ × E)) (0, y0) :=
    hasStrictFDerivAt_fst.prodMk (hasStrictFDerivAt_snd.sub hG)
  have hv : ((0:ℝ), y0 - G (0, y0)) = (0, 0) := by simp [h0]
  have a1 := hΦ.localInverse_apply_image
  have a2 := hΦ.to_localInverse.hasFDerivAt
  have a3 := hΦ.eventually_right_inverse
  simp only [hv] at a1 a2 a3
  set g := hΦ.localInverse with hg
  have hc : HasDerivAt (fun ε : ℝ => (ε, (0:E))) (1, 0) 0 := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const _ _)
  refine ⟨fun ε => (g (ε, 0)).2, by simp [a1], ?_, ?_⟩
  · have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E)).comp_hasDerivAt (0:ℝ)
      (HasFDerivAt.comp_hasDerivAt (0:ℝ) a2 hc)
    have hh : (ContinuousLinearMap.snd ℝ ℝ E) ((e.symm : (ℝ × E) →L[ℝ] (ℝ × E)) (1, 0)) = c := by
      change (0:E) + (1:ℝ) • c = c
      simp
    rw [hh] at this
    exact this
  · have := hc.continuousAt.eventually a3
    filter_upwards [this] with ε hε
    have h1 : (g (ε, 0)).1 = ε := congrArg Prod.fst hε
    have h2 : (g (ε, 0)).2 - G (g (ε, 0)) = 0 := congrArg Prod.snd hε
    have h3 : g (ε, 0) = (ε, (g (ε, 0)).2) := Prod.ext h1 rfl
    rw [← h3]; exact sub_eq_zero.1 h2

open Filter Topology in
theorem sqr {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] :
    ∃ ρ : B → B, ContDiffAt ℝ 1 ρ 1 ∧ ρ 1 = 1 ∧ ∀ᶠ y in 𝓝 (1:B), ρ y ^ 2 = y := by
  let e : B ≃L[ℝ] B := ContinuousLinearEquiv.smulLeft (Units.mk0 (2:ℝ) two_ne_zero)
  have hf : HasFDerivAt (fun y : B => y ^ 2) (e : B →L[ℝ] B) 1 := by
    have := (hasFDerivAt_id (𝕜 := ℝ) (1:B)).pow 2
    refine this.congr_fderiv ?_
    ext z
    simp [e, two_smul, Units.smul_def]; ring
  have hc : ContDiffAt ℝ 1 (fun y : B => y ^ 2) 1 := by fun_prop
  have a1 := hc.to_localInverse hf one_ne_zero
  have a2 := hc.localInverse_apply_image hf one_ne_zero
  have a3 := (hc.hasStrictFDerivAt' hf one_ne_zero).eventually_right_inverse
  simp only [one_pow] at a1 a2 a3
  exact ⟨_, a1, a2, a3⟩

section J2
variable {A0 A1 B0 B1 : Type} [NormedCommRing A0] [NormedAlgebra ℝ A0]
    [NormedCommRing A1] [NormedAlgebra ℝ A1] [NormedCommRing B0] [NormedAlgebra ℝ B0]
    [NormedCommRing B1] [NormedAlgebra ℝ B1]

noncomputable def uV (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v w : A1) : A1 :=
  ((2*ε) • (T.sg^2*v) - h*(v - (2*ε) • T.sg)) * w
noncomputable def uH (T : Sp A0 A1 B0 B1) (ε : ℝ) (h : A1) : B1 := T.S1 h - ε • (T.P^2*(1-T.X^2))
noncomputable def uZ (T : Sp A0 A1 B0 B1) (ε : ℝ) (v : A1) : B1 := T.X*T.S1 v + ε • (T.P*(1-T.X^2))
noncomputable def uX (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v : A1) : B1 :=
  T.X*T.S1 v + ε • ((1-T.P^2)*T.P*(1-T.X^2)) + T.P*T.S1 h
noncomputable def uJ (T : Sp A0 A1 B0 B1) (ε : ℝ) (v : A1) : B1 :=
  T.S1 v^2 - (1-T.P^2)*((2*ε) • (T.S1 T.sg*T.S1 v) + ε^2 • (T.P^2*(1-T.X^2)))
noncomputable def uM (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v : A1) : B1 := uX T ε h v^2 + (1-T.X^2)*uJ T ε v
noncomputable def us0 (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v V : A1) (K : B1) : B1 :=
  ((1-T.X^2)*uJ T ε v*(T.S1 v + T.S1 T.sg*T.S1 V - (2*ε) • ((1-T.P^2)*T.S1 T.sg))
    + T.X*uX T ε h v*uJ T ε v
    - (1-T.X^2)*T.P*uX T ε h v*(T.S1 v*T.S1 V
      - ε • ((1-T.P^2)*(T.S1 v + T.S1 T.sg*T.S1 V - ε • T.S1 T.sg)))) * K
noncomputable def us1 (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v : A1) (K : B1) : B0 :=
  T.iB (T.P^2*uJ T ε v*K) * T.S0 (T.dA h)
noncomputable def uG (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v V : A1) (K : B1) : A1 :=
  T.Le (T.S1 h - uH T ε h*us0 T ε h v V K) + T.Lo (T.S1 h*T.X - uH T ε h*uZ T ε v*us0 T ε h v V K)
    - T.Le' (T.iB (uH T ε h)*us1 T ε h v K) - T.Lo' (T.iB (uH T ε h*uZ T ε v)*us1 T ε h v K)

structure Br (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v w : A1) (r N K : B1) : Prop where
  h1 : h = uG T ε h v (uV T ε h v w) K
  h2 : v = 1 + T.I (T.iA (uV T ε h v w))
  h3 : w*(v + T.sg*h) = 1
  h4 : r^2 = uJ T ε v
  h5 : N^2 = uM T ε h v
  h6 : K*(r*N^3) = 1

open Filter Topology in
theorem branch [CompleteSpace A0] [CompleteSpace A1] [CompleteSpace B0] [CompleteSpace B1]
    (T : Sp A0 A1 B0 B1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε h v w r N K, 0 < ε ∧ ε ≤ δ ∧ Br T ε h v w r N K ∧ ‖h‖ ≤ δ ∧ ‖v-1‖ ≤ δ ∧
      ‖uV T ε h v w‖ ≤ δ ∧ ‖r-1‖ ≤ δ ∧ ‖N-1‖ ≤ δ ∧ ‖h - ε • T.sg^2‖ ≤ ε*δ := by
  obtain ⟨ρ, hρ, hρ1, hρe⟩ := sqr (B := B1)
  let z0 : ℝ × A1 × A1 := (0, 0, 1)
  let w' : ℝ × A1 × A1 → A1 := fun z => Ring.inverse (z.2.2 + T.sg*z.2.1)
  let V' : ℝ × A1 × A1 → A1 := fun z => uV T z.1 z.2.1 z.2.2 (w' z)
  let r' : ℝ × A1 × A1 → B1 := fun z => ρ (uJ T z.1 z.2.2)
  let N' : ℝ × A1 × A1 → B1 := fun z => ρ (uM T z.1 z.2.1 z.2.2)
  let K' : ℝ × A1 × A1 → B1 := fun z => Ring.inverse (r' z*N' z^3)
  let G1 : ℝ × A1 × A1 → A1 := fun z => uG T z.1 z.2.1 z.2.2 (V' z) (K' z)
  let G : ℝ × A1 × A1 → A1 × A1 := fun z => (G1 z, 1 + T.I (T.iA (V' (z.1, G1 z, z.2.2))))
  -- values at the base point
  have vJ : uJ T 0 1 = 1 := by simp [uJ, T.S1_one]
  have vX : uX T 0 0 1 = T.X := by simp [uX, T.S1_one]
  have vM : uM T 0 0 1 = 1 := by simp [uM, vJ, vX]
  have vw : w' z0 = 1 := by simp [w', z0]
  have vV : V' z0 = 0 := by simp [V', z0, uV]
  have vr : r' z0 = 1 := by simp only [r', z0, vJ, hρ1]
  have vN : N' z0 = 1 := by simp only [N', z0, vM, hρ1]
  have vK : K' z0 = 1 := by simp [K', vr, vN]
  have vH : uH T 0 0 = 0 := by simp [uH]
  have vZ : uZ T 0 1 = T.X := by simp [uZ, T.S1_one]
  have vs0 : us0 T 0 0 1 0 1 = 1 := by simp [us0, vJ, vX, T.S1_one]; ring
  have vs1 : us1 T 0 0 1 1 = 0 := by simp [us1]
  have vG1 : G1 z0 = 0 := by simp only [G1, vV, vK]; simp [z0, uG, vH]
  have vG : G z0 = (0, 1) := by
    have : V' (z0.1, G1 z0, z0.2.2) = 0 := by rw [vG1]; exact vV
    change (G1 z0, 1 + T.I (T.iA (V' (z0.1, G1 z0, z0.2.2)))) = (0, 1)
    rw [this, vG1]; simp
  -- smoothness
  have sJ : ContDiffAt ℝ 1 (fun z : ℝ × A1 × A1 => uJ T z.1 z.2.2) z0 := by unfold uJ; fun_prop
  have sX : ContDiffAt ℝ 1 (fun z : ℝ × A1 × A1 => uX T z.1 z.2.1 z.2.2) z0 := by unfold uX; fun_prop
  have sM : ContDiffAt ℝ 1 (fun z : ℝ × A1 × A1 => uM T z.1 z.2.1 z.2.2) z0 := by
    unfold uM uX uJ; fun_prop
  have sZ : ContDiffAt ℝ 1 (fun z : ℝ × A1 × A1 => uZ T z.1 z.2.2) z0 := by unfold uZ; fun_prop
  have invA : ∀ f : ℝ × A1 × A1 → A1, ContDiffAt ℝ 1 f z0 → f z0 = 1 →
      ContDiffAt ℝ 1 (fun z => Ring.inverse (f z)) z0 := by
    intro f hf h1
    have : ContDiffAt ℝ 1 (Ring.inverse : A1 → A1) (f z0) := by
      rw [h1]; exact contDiffAt_ringInverse ℝ (1 : A1ˣ)
    exact this.comp z0 hf
  have invB : ∀ f : ℝ × A1 × A1 → B1, ContDiffAt ℝ 1 f z0 → f z0 = 1 →
      ContDiffAt ℝ 1 (fun z => Ring.inverse (f z)) z0 := by
    intro f hf h1
    have : ContDiffAt ℝ 1 (Ring.inverse : B1 → B1) (f z0) := by
      rw [h1]; exact contDiffAt_ringInverse ℝ (1 : B1ˣ)
    exact this.comp z0 hf
  have rhoB : ∀ f : ℝ × A1 × A1 → B1, ContDiffAt ℝ 1 f z0 → f z0 = 1 →
      ContDiffAt ℝ 1 (fun z => ρ (f z)) z0 := by
    intro f hf h1
    have : ContDiffAt ℝ 1 ρ (f z0) := by rw [h1]; exact hρ
    exact this.comp z0 hf
  have sw : ContDiffAt ℝ 1 w' z0 := invA _ (by fun_prop) (by simp [z0])
  have sV : ContDiffAt ℝ 1 V' z0 := by
    simp only [V']; unfold uV; fun_prop
  have sr : ContDiffAt ℝ 1 r' z0 := rhoB _ sJ vJ
  have sN : ContDiffAt ℝ 1 N' z0 := rhoB _ sM vM
  have sK : ContDiffAt ℝ 1 K' z0 := invB _ (by fun_prop) (by simp [vr, vN])
  have ss0 : ContDiffAt ℝ 1 (fun z : ℝ × A1 × A1 => us0 T z.1 z.2.1 z.2.2 (V' z) (K' z)) z0 := by
    unfold us0; fun_prop
  have ss1 : ContDiffAt ℝ 1 (fun z : ℝ × A1 × A1 => us1 T z.1 z.2.1 z.2.2 (K' z)) z0 := by
    unfold us1; fun_prop
  -- strict derivatives
  let L1 : ℝ × A1 × A1 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (A1 × A1)
  let L2 : ℝ × A1 × A1 →L[ℝ] A1 :=
    (ContinuousLinearMap.fst ℝ A1 A1).comp (ContinuousLinearMap.snd ℝ ℝ (A1 × A1))
  let L3 : ℝ × A1 × A1 →L[ℝ] A1 :=
    (ContinuousLinearMap.snd ℝ A1 A1).comp (ContinuousLinearMap.snd ℝ ℝ (A1 × A1))
  have d1 : HasStrictFDerivAt (fun z : ℝ × A1 × A1 => z.1) L1 z0 := L1.hasStrictFDerivAt
  have d2 : HasStrictFDerivAt (fun z : ℝ × A1 × A1 => z.2.1) L2 z0 := L2.hasStrictFDerivAt
  have d3 : HasStrictFDerivAt (fun z : ℝ × A1 × A1 => z.2.2) L3 z0 := L3.hasStrictFDerivAt
  let LH : ℝ × A1 × A1 →L[ℝ] B1 := T.S1.comp L2 - L1.smulRight (T.P^2*(1-T.X^2))
  have dH : HasStrictFDerivAt (fun z : ℝ × A1 × A1 => uH T z.1 z.2.1) LH z0 := LH.hasStrictFDerivAt
  have dS : HasStrictFDerivAt (fun z : ℝ × A1 × A1 => T.S1 z.2.1) (T.S1.comp L2) z0 :=
    (T.S1.comp L2).hasStrictFDerivAt
  have ds0 := ss0.hasStrictFDerivAt one_ne_zero
  have ds1 := ss1.hasStrictFDerivAt one_ne_zero
  have dZ := sZ.hasStrictFDerivAt one_ne_zero
  have eH : uH T z0.1 z0.2.1 = 0 := vH
  have eZ : uZ T z0.1 z0.2.2 = T.X := vZ
  have es0 : us0 T z0.1 z0.2.1 z0.2.2 (V' z0) (K' z0) = 1 := by rw [vV, vK]; exact vs0
  have es1 : us1 T z0.1 z0.2.1 z0.2.2 (K' z0) = 0 := by rw [vK]; exact vs1
  have hLe : T.Le (T.P^2*(1-T.X^2)) = T.sg^2 := by
    rw [mul_sub, mul_one, map_sub, T.Le_P2, T.Le_P2X2, two_smul]; simp
  have dG1 : HasStrictFDerivAt G1 (L1.smulRight (T.sg^2)) z0 := by
    have t1 := T.Le.hasStrictFDerivAt.comp z0 (dS.fun_sub (dH.fun_mul ds0))
    have t2 := T.Lo.hasStrictFDerivAt.comp z0 ((dS.mul_const T.X).fun_sub ((dH.fun_mul dZ).fun_mul ds0))
    have t3 := T.Le'.hasStrictFDerivAt.comp z0 ((T.iB.hasStrictFDerivAt.comp z0 dH).fun_mul ds1)
    have t4 := T.Lo'.hasStrictFDerivAt.comp z0
      ((T.iB.hasStrictFDerivAt.comp z0 (dH.fun_mul dZ)).fun_mul ds1)
    have t : HasStrictFDerivAt G1 _ z0 := ((t1.fun_add t2).fun_sub t3).fun_sub t4
    refine t.congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
    simp [eH, eZ, es0, es1, LH]
    have hLo : T.Lo (T.X*(T.P^2*(1-T.X^2))) = 0 := by
      rw [← T.Lo_P2]; congr 1; ring
    generalize T.P^2*(1-T.X^2) = Q at hLe hLo ⊢
    rw [mul_sub, map_sub, mul_smul_comm, map_smul, hLe, hLo]
    simp
  have dV : HasStrictFDerivAt V' (L1.smulRight ((2:ℝ) • T.sg^2) - L2) z0 := by
    have t : HasStrictFDerivAt V' _ z0 :=
      (((d1.const_mul 2).fun_smul (d3.const_mul (T.sg^2))).fun_sub
        (d2.fun_mul (d3.fun_sub ((d1.const_mul 2).smul_const T.sg)))).fun_mul
        (sw.hasStrictFDerivAt one_ne_zero)
    refine t.congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
    simp [vw, z0]
    module
  have dG : HasStrictFDerivAt G (L1.smulRight (T.sg^2, T.I (T.iA (T.sg^2)))) z0 := by
    have q : (z0.1, G1 z0, z0.2.2) = z0 := by rw [vG1]
    have dV2 : HasStrictFDerivAt V' (L1.smulRight ((2:ℝ) • T.sg^2) - L2) (z0.1, G1 z0, z0.2.2) := by
      rw [q]; exact dV
    have t2 := (T.I.comp T.iA).hasStrictFDerivAt.comp z0
      (dV2.comp (f := fun z : ℝ × A1 × A1 => (z.1, G1 z, z.2.2)) z0 (d1.prodMk (dG1.prodMk d3)))
    have t : HasStrictFDerivAt G _ z0 := dG1.prodMk (t2.const_add 1)
    refine t.congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
    simp [L1, L2, two_smul]
  obtain ⟨y, y0, dy, hy⟩ := fixpt G (0, 1) _ dG vG
  have cy : ContinuousAt (fun ε : ℝ => (ε, y ε)) 0 := continuousAt_id.prodMk dy.continuousAt
  have ev : ∀ {F : Type} [NormedAddCommGroup F] (f : ℝ × A1 × A1 → F) (a : F) (Q : F → Prop),
      ContinuousAt f z0 → f z0 = a → (∀ᶠ b in 𝓝 a, Q b) → ∀ᶠ ε in 𝓝 (0:ℝ), Q (f (ε, y ε)) := by
    intro F _ f a Q hf ha hQ
    have h1 : ContinuousAt (fun ε : ℝ => f (ε, y ε)) 0 := by
      refine ContinuousAt.comp (f := fun ε : ℝ => (ε, y ε)) (g := f) ?_ cy
      simp only [y0]; exact hf
    have h2 : f (0, y 0) = a := by rw [y0]; exact ha
    rw [← h2] at hQ
    exact h1.eventually hQ
  have nr : ∀ {F : Type} [NormedAddCommGroup F] (a : F), ∀ᶠ b in 𝓝 a, ‖b - a‖ ≤ δ := by
    intro F _ a
    filter_upwards [Metric.closedBall_mem_nhds a hδ] with b hb
    rwa [Metric.mem_closedBall, dist_eq_norm] at hb
  have dh : HasDerivAt (fun ε => (y ε).1) (T.sg^2) 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := A1) (F := A1)).comp_hasDerivAt (0:ℝ) dy
  have f0 := (hasDerivAt_iff_isLittleO.1 dh).def hδ
  have f1 := ev (fun z => z.2.1) 0 _ (by fun_prop) rfl (nr 0)
  have f2 := ev (fun z => z.2.2) 1 _ (by fun_prop) rfl (nr 1)
  have f3 := ev V' 0 _ sV.continuousAt vV (nr 0)
  have f4 := ev r' 1 _ sr.continuousAt vr (nr 1)
  have f5 := ev N' 1 _ sN.continuousAt vN (nr 1)
  have f6 := ev _ 1 _ sJ.continuousAt vJ hρe
  have f7 := ev _ 1 _ sM.continuousAt vM hρe
  have f8 := ev (fun z => r' z*N' z^3) 1 IsUnit
    (sr.continuousAt.mul (sN.continuousAt.pow 3)) (by simp [vr, vN])
    (Units.isOpen.mem_nhds isUnit_one)
  have f9 := ev (fun z => z.2.2 + T.sg*z.2.1) 1 IsUnit (by fun_prop) (by simp [z0])
    (Units.isOpen.mem_nhds isUnit_one)
  have f10 : ∀ᶠ ε in 𝓝 (0:ℝ), ε < δ := gt_mem_nhds hδ
  have all := (hy.and (f0.and (f1.and (f2.and (f3.and (f4.and (f5.and (f6.and (f7.and
    (f8.and (f9.and f10)))))))))))
  obtain ⟨ε, ⟨hy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, he⟩ :=
    ((all.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  have he' : 0 < ε := he
  have g1 : (y ε).1 = G1 (ε, y ε) := congrArg Prod.fst hy
  have g2 : (y ε).2 = 1 + T.I (T.iA (V' (ε, G1 (ε, y ε), (y ε).2))) := congrArg Prod.snd hy
  rw [← g1] at g2
  refine ⟨ε, (y ε).1, (y ε).2, w' (ε, y ε), r' (ε, y ε), N' (ε, y ε), K' (ε, y ε), he', f10.le,
    ⟨g1, g2, Ring.inverse_mul_cancel _ f9, f6, f7, Ring.inverse_mul_cancel _ f8⟩, ?_, f2, ?_, f4, f5, ?_⟩
  · simpa using f1
  · simpa using f3
  · simpa [y0, abs_of_pos he', mul_comm] using f0

theorem homB (T : Sp A0 A1 B0 B1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    ∃ φ : B1 →ₐ[ℝ] ℝ, ∀ b, φ b = T.evB p x (T.iB b) :=
  ⟨AlgHom.ofLinearMap ((T.evB p x).comp T.iB : B1 →L[ℝ] ℝ).toLinearMap
    (by simp [T.iB_one, T.evB_one p x hp hx])
    (by intro a b; simp [T.iB_mul, T.evB_mul p x hp hx]), fun b => rfl⟩

theorem homA (T : Sp A0 A1 B0 B1) {s : ℝ} (hs : |s| ≤ 1) :
    ∃ φ : A1 →ₐ[ℝ] ℝ, ∀ b, φ b = T.evA s (T.iA b) :=
  ⟨AlgHom.ofLinearMap ((T.evA s).comp T.iA : A1 →L[ℝ] ℝ).toLinearMap
    (by simp [T.iA_one, T.evA_one s hs])
    (by intro a b; simp [T.iA_mul, T.evA_mul s hs]), fun b => rfl⟩

theorem ev_HZ (T : Sp A0 A1 B0 B1) (ε : ℝ) (h v : A1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    T.evB p x (T.iB (uH T ε h)) = cH ε (fun s => T.evA s (T.iA h)) p x ∧
    T.evB p x (T.iB (uZ T ε v)) = cZ ε (fun s => T.evA s (T.iA v)) p x := by
  obtain ⟨φ, hφ⟩ := homB T hp hx
  have hS : ∀ f, φ (T.S1 f) = T.evA (p*x) (T.iA f) := fun f => by
    rw [hφ, T.comm, T.evB_S p x hp hx]
  have hP : φ T.P = p := by rw [hφ, T.evB_P p x hp hx]
  have hX : φ T.X = x := by rw [hφ, T.evB_X p x hp hx]
  rw [← hφ, ← hφ]
  constructor
  · simp [uH, cH, hS, hP, hX]; ring
  · simp [uZ, cZ, hS, hP, hX]; ring

theorem ev_S (T : Sp A0 A1 B0 B1) {ε : ℝ} {h v w : A1} {r N K : B1} (b : Br T ε h v w r N K)
    {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1)
    (hr : 0 < T.evB p x (T.iB r)) (hN : 0 < T.evB p x (T.iB N)) :
    T.evB p x (T.iB (us0 T ε h v (uV T ε h v w) K)) + (1-x^2)*T.evB p x (us1 T ε h v K)
      = cS ε (fun s => T.evA s (T.iA v)) (fun s => T.evA s (T.iA (uV T ε h v w)))
        (fun s => T.evA s (T.iA h)) (fun s => T.evA s (T.dA h)) p x := by
  obtain ⟨φ, hφ⟩ := homB T hp hx
  have hs : |p*x| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hp (abs_nonneg _) hx
  have hS : ∀ f, φ (T.S1 f) = T.evA (p*x) (T.iA f) := fun f => by
    rw [hφ, T.comm, T.evB_S p x hp hx]
  have hP : φ T.P = p := by rw [hφ, T.evB_P p x hp hx]
  have hX : φ T.X = x := by rw [hφ, T.evB_X p x hp hx]
  have hsg : T.evA (p*x) (T.iA T.sg) = p*x := T.evA_sg _ hs
  set fv := fun s => T.evA s (T.iA v) with hfv
  set fv1 := fun s => T.evA s (T.iA (uV T ε h v w)) with hfv1
  set fh := fun s => T.evA s (T.iA h) with hfh
  set fh1 := fun s => T.evA s (T.dA h) with hfh1
  have hJ : φ (uJ T ε v) = cJ ε fv p x := by
    simp only [uJ, cJ, map_mul, map_add, map_sub, map_smul, map_one, map_pow, hS, hP, hX, hsg, hfv, smul_eq_mul]; ring
  have hXc : φ (uX T ε h v) = cX ε fv fh p x := by
    simp [uX, cX, hS, hP, hX, hfv, hfh]; ring
  have hM : φ (uM T ε h v) = cX ε fv fh p x^2 + (1-x^2)*cJ ε fv p x := by
    simp [uM, hJ, hXc, hX]
  rw [← hφ] at hr hN
  have hrs : φ r = √(cJ ε fv p x) := by
    rw [← hJ, ← b.h4, map_pow, Real.sqrt_sq hr.le]
  have hNs : φ N = cN ε fv fh p x := by
    rw [cN, ← hM, ← b.h5, map_pow, Real.sqrt_sq hN.le]
  have hK : φ K * (φ r * φ N^3) = 1 := by
    have := congrArg φ b.h6
    simpa using this
  have hs1 : T.evB p x (us1 T ε h v K) = p^2*cJ ε fv p x*φ K*fh1 (p*x) := by
    rw [us1, T.evB_mul p x hp hx, T.evB_S p x hp hx, ← hφ]
    simp [hP, hJ, hfh1]
  rw [hs1, cS, eq_div_iff (by rw [← hrs, ← hNs]; positivity), ← hrs, ← hNs, ← hφ, us0]
  simp only [map_mul, map_add, map_sub, map_smul, map_one, map_pow, hS, hP, hX, hsg, hJ, hXc, smul_eq_mul]
  linear_combination (norm := skip) (cW ε fv fv1 fh fh1 p x) * hK
  simp only [cW, hfv, hfv1, hfh, hfh1]
  ring

theorem int_par_e (T : Sp A0 A1 B0 B1) (b0 : B1) (b1 : B0) (f : ℝ → ℝ → ℝ)
    (hf : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → f p x = T.evB p x (T.iB b0) + (1-x^2)*T.evB p x b1)
    (heq : T.Le b0 + T.Le' b1 = 0) (hs : ∀ p x, f (-p) (-x) = f p x) (p : ℝ) (hp : |p| ≤ 1) :
    ∫ χ in (-(π/2))..(π/2), f p (sin χ) = 0 := by
  have key : ∀ q, |q| ≤ 1 → ∫ χ in (-(π/2))..(π/2), f q (sin χ) =
      (∫ χ in (-(π/2))..(π/2), T.evB q (sin χ) (T.iB b0)) +
      ∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * T.evB q (sin χ) b1 := by
    intro q hq
    rw [← intervalIntegral.integral_add]
    · congr 1; ext χ; exact hf q (sin χ) hq (abs_sin_le_one χ)
    · exact (T.evB_cont q hq _).intervalIntegrable _ _
    · exact ((continuous_const.sub (continuous_sin.pow 2)).mul (T.evB_cont q hq _)).intervalIntegrable _ _
  have h1 := T.int_e p hp b0
  have h2 := T.int_e' p hp b1
  rw [eq_neg_of_add_eq_zero_left heq] at h1
  simp only [map_neg, intervalIntegral.integral_neg] at h1
  have h4 : ∫ χ in (-(π/2))..(π/2), f (-p) (sin χ) = ∫ χ in (-(π/2))..(π/2), f p (sin χ) := by
    have := intervalIntegral.integral_comp_neg (fun χ => f (-p) (sin χ)) (a := -(π/2)) (b := π/2)
    simp only [neg_neg, sin_neg, hs] at this
    exact this.symm
  have h5 := key p hp
  have h6 := key (-p) (by rwa [abs_neg])
  linarith

theorem int_par_o (T : Sp A0 A1 B0 B1) (b0 : B1) (b1 : B0) (f : ℝ → ℝ → ℝ)
    (hf : ∀ p x, |p| ≤ 1 → |x| ≤ 1 → f p x = T.evB p x (T.iB b0) + (1-x^2)*T.evB p x b1)
    (heq : T.Lo b0 + T.Lo' b1 = 0) (hs : ∀ p x, f (-p) (-x) = -f p x) (p : ℝ) (hp : |p| ≤ 1) :
    ∫ χ in (-(π/2))..(π/2), f p (sin χ) = 0 := by
  have key : ∀ q, |q| ≤ 1 → ∫ χ in (-(π/2))..(π/2), f q (sin χ) =
      (∫ χ in (-(π/2))..(π/2), T.evB q (sin χ) (T.iB b0)) +
      ∫ χ in (-(π/2))..(π/2), (1 - sin χ^2) * T.evB q (sin χ) b1 := by
    intro q hq
    rw [← intervalIntegral.integral_add]
    · congr 1; ext χ; exact hf q (sin χ) hq (abs_sin_le_one χ)
    · exact (T.evB_cont q hq _).intervalIntegrable _ _
    · exact ((continuous_const.sub (continuous_sin.pow 2)).mul (T.evB_cont q hq _)).intervalIntegrable _ _
  have h1 := T.int_o p hp b0
  have h2 := T.int_o' p hp b1
  rw [eq_neg_of_add_eq_zero_left heq] at h1
  simp only [map_neg, neg_mul, intervalIntegral.integral_neg] at h1
  have h4 : ∫ χ in (-(π/2))..(π/2), f (-p) (sin χ) = -∫ χ in (-(π/2))..(π/2), f p (sin χ) := by
    have := intervalIntegral.integral_comp_neg (fun χ => f (-p) (sin χ)) (a := -(π/2)) (b := π/2)
    simp only [neg_neg, sin_neg, hs, intervalIntegral.integral_neg] at this
    exact this.symm
  have h5 := key p hp
  have h6 := key (-p) (by rwa [abs_neg])
  linarith

theorem Br_e (T : Sp A0 A1 B0 B1) {ε : ℝ} {h v w : A1} {r N K : B1} (b : Br T ε h v w r N K) :
    T.Le (uH T ε h*us0 T ε h v (uV T ε h v w) K) + T.Le' (T.iB (uH T ε h)*us1 T ε h v K) = 0 ∧
    T.Lo (uH T ε h*uZ T ε v*us0 T ε h v (uV T ε h v w) K)
      + T.Lo' (T.iB (uH T ε h*uZ T ε v)*us1 T ε h v K) = 0 := by
  have h1 := b.h1
  rw [uG] at h1
  have h2 := congrArg (fun a => T.Le (T.S1 a)) h1
  simp only [map_sub, map_add, T.Le_Le, T.Le_Le', T.Le_Lo, T.Le_Lo'] at h2
  have h3 : T.Le (uH T ε h*us0 T ε h v (uV T ε h v w) K) + T.Le' (T.iB (uH T ε h)*us1 T ε h v K) = 0 := by
    linear_combination h2
  refine ⟨h3, ?_⟩
  have h4 := T.split h
  simp only [map_sub] at h1
  linear_combination h4 + h1 - h3

theorem exist_of_spaces [CompleteSpace A0] [CompleteSpace A1]
    [CompleteSpace B0] [CompleteSpace B1] (T : Sp A0 A1 B0 B1) :
    ∃ ε v v1 h h1, Good ε v v1 h h1 := by
  set C : ℝ := 1 + ‖T.iA‖ + ‖T.iB‖ + ‖T.dA‖ with hC
  have c1 := norm_nonneg T.iA
  have c2 := norm_nonneg T.iB
  have c3 := norm_nonneg T.dA
  have hC0 : 0 < C := by positivity
  set δ : ℝ := 1/(100*C) with hδ
  have hδ0 : 0 < δ := by positivity
  have hCδ : C*δ = 1/100 := by rw [hδ]; field_simp
  have k0 : δ ≤ 1/100 := by nlinarith
  have kA : ∀ a : A1, ‖a‖ ≤ δ → ‖T.iA a‖ ≤ 1/100 := fun a ha =>
    (T.iA.le_opNorm a).trans (by nlinarith [mul_le_mul_of_nonneg_left ha c1])
  have kB : ∀ a : B1, ‖a‖ ≤ δ → ‖T.iB a‖ ≤ 1/100 := fun a ha =>
    (T.iB.le_opNorm a).trans (by nlinarith [mul_le_mul_of_nonneg_left ha c2])
  have kD : ∀ a : A1, ‖a‖ ≤ δ → ‖T.dA a‖ ≤ 1/100 := fun a ha =>
    (T.dA.le_opNorm a).trans (by nlinarith [mul_le_mul_of_nonneg_left ha c3])
  obtain ⟨ε, h, v, w, r, N, K, he, heδ, b, b1, b2, b3, b4, b5, b6⟩ := branch T δ hδ0
  have hI : ∀ s ∈ Icc (-1:ℝ) 1, |s| ≤ 1 := fun s hs => abs_le.2 hs
  have hp1 : ∀ a : B1, ‖a - 1‖ ≤ δ → ∀ p x : ℝ, |p| ≤ 1 → |x| ≤ 1 → 0 < T.evB p x (T.iB a) := by
    intro a ha p x hp hx
    have := (T.evB_le p x hp hx (T.iB (a-1))).trans (kB _ ha)
    rw [map_sub, map_sub, T.iB_one, T.evB_one p x hp hx, abs_le] at this
    linarith [this.1]
  obtain ⟨e1, e2⟩ := Br_e T b
  have habs : ∀ p ∈ Icc (0:ℝ) 1, |p| ≤ 1 := fun p hp => abs_le.2 ⟨by linarith [hp.1], hp.2⟩
  have hdv : T.dA v = T.iA (uV T ε h v w) := by
    conv_lhs => rw [b.h2]
    rw [map_add, T.dA_one, T.dA_I, zero_add]
  refine ⟨ε, fun s => T.evA s (T.iA v), fun s => T.evA s (T.iA (uV T ε h v w)),
    fun s => T.evA s (T.iA h), fun s => T.evA s (T.dA h), ?_⟩
  refine ⟨he, heδ.trans k0, ?_, ?_, T.evA_cont _, T.evA_cont _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have := T.evA_deriv s (hI s hs) v
    rwa [hdv] at this
  · intro s hs
    exact T.evA_deriv s (hI s hs) h
  · intro s hs
    have := (T.evA_le s (hI s hs) (T.iA (v-1))).trans (kA _ b2)
    rwa [map_sub, map_sub, T.iA_one, T.evA_one s (hI s hs)] at this
  · intro s hs
    exact (T.evA_le s (hI s hs) _).trans (kA _ b3)
  · intro s hs
    exact (T.evA_le s (hI s hs) _).trans (kA _ b1)
  · intro s hs
    exact (T.evA_le s (hI s hs) _).trans (kD _ b1)
  · intro s hs
    obtain ⟨φ, hφ⟩ := homA T (hI s hs)
    have hsg : φ T.sg = s := by rw [hφ, T.evA_sg s (hI s hs)]
    have h3 := congrArg φ b.h3
    simp only [← hφ, uV]
    simp only [map_mul, map_add, map_sub, map_smul, map_one, map_pow, hsg, smul_eq_mul] at h3 ⊢
    linear_combination (2*ε*s^2*φ v - φ h*(φ v - 2*ε*s)) * h3
  · intro p hp
    refine int_par_e T (uH T ε h*us0 T ε h v (uV T ε h v w) K) (T.iB (uH T ε h)*us1 T ε h v K)
      (fun p x => cH ε (fun s => T.evA s (T.iA h)) p x * cS ε (fun s => T.evA s (T.iA v))
        (fun s => T.evA s (T.iA (uV T ε h v w))) (fun s => T.evA s (T.iA h))
        (fun s => T.evA s (T.dA h)) p x) ?_ e1 ?_ p (habs p hp)
    · intro p x hp hx
      rw [← ev_S T b hp hx (hp1 r b4 p x hp hx) (hp1 N b5 p x hp hx), ← (ev_HZ T ε h v hp hx).1,
        T.iB_mul, T.evB_mul p x hp hx, T.evB_mul p x hp hx]
      ring
    · intro p x
      simp only [cH_neg, cS_neg]
  · intro p hp
    refine int_par_o T (uH T ε h*uZ T ε v*us0 T ε h v (uV T ε h v w) K)
      (T.iB (uH T ε h*uZ T ε v)*us1 T ε h v K)
      (fun p x => cH ε (fun s => T.evA s (T.iA h)) p x * cZ ε (fun s => T.evA s (T.iA v)) p x
        * cS ε (fun s => T.evA s (T.iA v))
        (fun s => T.evA s (T.iA (uV T ε h v w))) (fun s => T.evA s (T.iA h))
        (fun s => T.evA s (T.dA h)) p x) ?_ e2 ?_ p (habs p hp)
    · intro p x hp hx
      rw [← ev_S T b hp hx (hp1 r b4 p x hp hx) (hp1 N b5 p x hp hx), ← (ev_HZ T ε h v hp hx).1,
        ← (ev_HZ T ε h v hp hx).2,
        T.iB_mul, T.evB_mul p x hp hx, T.evB_mul p x hp hx, T.iB_mul, T.evB_mul p x hp hx]
      ring
    · intro p x
      simp only [cH_neg, cS_neg, cZ_neg]
      ring
  · have g : ∀ s, |s| ≤ 1 → |T.evA s (T.iA h) - ε*s^2| ≤ ε*(1/100) := by
      intro s hs
      obtain ⟨φ, hφ⟩ := homA T hs
      have hsg : φ T.sg = s := by rw [hφ, T.evA_sg s hs]
      have h1 := T.evA_le s hs (T.iA (h - ε • T.sg^2))
      rw [← hφ] at h1 ⊢
      simp only [map_sub, map_smul, map_pow, hsg, smul_eq_mul] at h1
      rw [← map_smul, ← map_sub] at h1
      refine h1.trans ((T.iA.le_opNorm _).trans ?_)
      calc ‖T.iA‖ * ‖h - ε • T.sg^2‖ ≤ ‖T.iA‖ * (ε*δ) := mul_le_mul_of_nonneg_left b6 c1
        _ = ε * (‖T.iA‖*δ) := by ring
        _ ≤ ε * (1/100) := mul_le_mul_of_nonneg_left (by nlinarith) he.le
    have g1 := abs_le.1 (g 1 (by norm_num))
    have g0 := abs_le.1 (g 0 (by norm_num))
    nlinarith [g1.1, g0.2]

end J2


/-! ### Abstract part -/
section plane
theorem j3_sup1_le {S : Set (ℝ × ℝ)} {φ B : ℝ} (hne : S.Nonempty)
    (h : ∀ q ∈ S, q.1*cos φ + q.2*sin φ ≤ B) : sup1 S φ ≤ B :=
  csSup_le (hne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)

theorem j3_trig_le {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) (φ : ℝ) :
    a*cos φ + b*sin φ ≤ 2*R := by
  have h1 : a*cos φ ≤ R := (le_abs_self _).trans (by
    rw [abs_mul]; nlinarith [abs_cos_le_one φ, abs_nonneg (cos φ), abs_nonneg a])
  have h2 : b*sin φ ≤ R := (le_abs_self _).trans (by
    rw [abs_mul]; nlinarith [abs_sin_le_one φ, abs_nonneg (sin φ), abs_nonneg b])
  linarith

theorem j3_le_sup1 {S : Set (ℝ × ℝ)} {R : ℝ} (hS : ∀ q ∈ S, |q.1| ≤ R ∧ |q.2| ≤ R) (φ : ℝ)
    {q : ℝ × ℝ} (hq : q ∈ S) : q.1*cos φ + q.2*sin φ ≤ sup1 S φ :=
  le_csSup ⟨2*R, by rintro _ ⟨q, hq, rfl⟩; exact j3_trig_le (hS q hq).1 (hS q hq).2 φ⟩ ⟨q, hq, rfl⟩

theorem j3_sup1_empty (φ : ℝ) : sup1 ∅ φ = 0 := by simp [sup1]

theorem j3_sup1_cont {S : Set (ℝ × ℝ)} {R : ℝ} (hS : ∀ q ∈ S, |q.1| ≤ R ∧ |q.2| ≤ R) :
    Continuous (sup1 S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have : sup1 ∅ = fun _ => 0 := funext j3_sup1_empty
    rw [this]; exact continuous_const
  refine (LipschitzWith.of_le_add_mul' (2*R) fun a b => j3_sup1_le hne fun q hq => ?_).continuous
  have h0 := j3_le_sup1 hS b hq
  have h1 : q.1*(cos a - cos b) ≤ R*|a-b| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (hS q hq).1 (abs_cos_sub_cos_le a b) (abs_nonneg _)
      ((abs_nonneg _).trans (hS q hq).1))
  have h2 : q.2*(sin a - sin b) ≤ R*|a-b| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (hS q hq).2 (abs_sin_sub_sin_le a b) (abs_nonneg _)
      ((abs_nonneg _).trans (hS q hq).1))
  rw [Real.dist_eq]
  nlinarith

theorem j3_sec_bd {K : Set Space} {R : ℝ} (hK : ∀ a ∈ K, ∀ i, |a i| ≤ R) (ψ t : ℝ) :
    ∀ q ∈ Sec K ψ t, |q.1| ≤ 2*R ∧ |q.2| ≤ 2*R := by
  intro q hq
  have h0 := hK _ hq 0
  have h1 := hK _ hq 1
  have h2 := hK _ hq 2
  simp at h0 h1 h2
  have hR : 0 ≤ R := (abs_nonneg _).trans h1
  refine ⟨by linarith, ?_⟩
  have e : q.2 = (-(t*sin ψ) + q.2*cos ψ)*cos ψ + (t*cos ψ + q.2*sin ψ)*sin ψ := by
    linear_combination (-q.2)*(sin_sq_add_cos_sq ψ)
  have h3 := j3_trig_le h2 h0 ψ
  have h4 := j3_trig_le (a := -(-(t*sin ψ) + q.2*cos ψ)) (b := -(t*cos ψ + q.2*sin ψ)) (R := R)
    (by rwa [abs_neg]) (by rwa [abs_neg]) ψ
  rw [abs_le]
  constructor <;> linarith

/-- The data of the maximal section in the plane direction ψ, parametrised by χ. -/
structure Pk (K : Set Space) (ψ t : ℝ) (φ φd lam Y ζ : ℝ → ℝ) : Prop where
  cφ : Continuous φ
  cd : Continuous φd
  cl : Continuous lam
  cY : Continuous Y
  cζ : Continuous ζ
  φ0 : φ (-(π/2)) = -(π/2)
  φ1 : φ (π/2) = π/2
  dφ : ∀ χ ∈ Ioo (-(π/2)) (π/2), HasDerivAt φ (φd χ) χ
  pos : ∀ χ, 0 ≤ φd χ
  i2 : ∫ χ in (-(π/2))..(π/2), lam χ * φd χ = 0
  i1 : ∫ χ in (-(π/2))..(π/2), lam χ * ζ χ * φd χ = 0
  bl : ∀ χ, |lam χ| ≤ 1
  bζ : ∀ χ, |ζ χ| ≤ 2
  mem : ∀ χ ∈ Icc (-(π/2)) (π/2), (Y χ, ζ χ) ∈ Sec K ψ t
  zero : ((0:ℝ), (0:ℝ)) ∈ Sec K ψ t
  sup : ∀ χ ∈ Icc (-(π/2)) (π/2), ∀ b ∈ K,
    cos (φ χ)*(b 1 - Y χ) + (sin (φ χ)*sin ψ + lam χ*cos ψ)*(b 0 - (t*cos ψ + ζ χ*sin ψ))
      + (sin (φ χ)*cos ψ - lam χ*sin ψ)*(b 2 - (-(t*sin ψ) + ζ χ*cos ψ))
    ≤ -(1/8)*((b 1 - Y χ)^2 + (b 0 - (t*cos ψ + ζ χ*sin ψ))^2 + (b 2 - (-(t*sin ψ) + ζ χ*cos ψ))^2)

variable {K : Set Space} {ψ t : ℝ} {φ φd lam Y ζ : ℝ → ℝ}

theorem j3_hpi : -(π/2) ≤ π/2 := by linarith [pi_pos]

theorem Pk.cov (P : Pk K ψ t φ φd lam Y ζ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ u in (-(π/2))..(π/2), g u = ∫ χ in (-(π/2))..(π/2), g (φ χ) * φd χ := by
  have := intervalIntegral.integral_comp_mul_deriv'' (a := -(π/2)) (b := π/2) (g := g)
    P.cφ.continuousOn (fun x hx => by
      rw [min_eq_left j3_hpi, max_eq_right j3_hpi] at hx
      exact (P.dφ x hx).hasDerivWithinAt) P.cd.continuousOn hg.continuousOn
  rw [P.φ0, P.φ1] at this
  exact this.symm

theorem j3_alg_pt (co si l p q p' q' t t' Y ζ y z : ℝ) (h1 : p^2+q^2 = 1) (h2 : p'^2+q'^2 = 1)
    (H : co*(y - Y) + (si*q + l*p)*((t'*p'+z*q') - (t*p + ζ*q))
      + (si*p - l*q)*((-(t'*q')+z*p') - (-(t*q) + ζ*p))
      ≤ -(1/8)*((y - Y)^2 + ((t'*p'+z*q') - (t*p + ζ*q))^2 + ((-(t'*q')+z*p') - (-(t*q) + ζ*p))^2)) :
    y*co + z*si ≤ Y*co + ζ*si + l*((p*p'+q*q')*t - t') + si*((q'*p-p'*q)*t)
      + l*ζ*(-(q'*p-p'*q)) + si*((p*p'+q*q'-1)*ζ) + 2*((si^2+l^2)*(2-2*(p*p'+q*q'))) := by
  obtain ⟨D0, hD0⟩ : ∃ D0, D0 = (t'*p'+z*q') - (t*p + ζ*q) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = (-(t'*q')+z*p') - (-(t*q) + ζ*p) := ⟨_, rfl⟩
  rw [← hD0, ← hD2] at H
  have e1 : (si*(q'-q)+l*(p'-p))^2 + (si*(p'-p)-l*(q'-q))^2
      = (si^2+l^2)*(2-2*(p*p'+q*q')) := by
    linear_combination (si^2+l^2)*h1 + (si^2+l^2)*h2
  have e2 : y*co + z*si - (Y*co + ζ*si + l*((p*p'+q*q')*t - t') + si*((q'*p-p'*q)*t)
      + l*ζ*(-(q'*p-p'*q)) + si*((p*p'+q*q'-1)*ζ))
      = co*(y - Y) + (si*q + l*p)*D0 + (si*p - l*q)*D2
        + (si*(q'-q)+l*(p'-p))*D0 + (si*(p'-p)-l*(q'-q))*D2 := by
    rw [hD0, hD2]
    linear_combination (-(si*z) - l*t')*h2
  nlinarith [sq_nonneg (D0 - 4*(si*(q'-q)+l*(p'-p))), sq_nonneg (D2 - 4*(si*(p'-p)-l*(q'-q))),
    sq_nonneg (y-Y)]

theorem Pk.pt (P : Pk K ψ t φ φd lam Y ζ) {χ : ℝ} (hχ : χ ∈ Icc (-(π/2)) (π/2)) {ψ' t' : ℝ}
    {b : ℝ × ℝ} (hb : b ∈ Sec K ψ' t') :
    b.1*cos (φ χ) + b.2*sin (φ χ) ≤ Y χ*cos (φ χ) + ζ χ*sin (φ χ)
      + lam χ*(cos (ψ'-ψ)*t - t') + sin (φ χ)*(sin (ψ'-ψ)*t) + lam χ*ζ χ*(-sin (ψ'-ψ))
      + 5*(ψ'-ψ)^2 := by
  have H := P.sup χ hχ _ hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at H
  have := j3_alg_pt _ _ _ _ _ _ _ _ _ _ _ _ _ (cos_sq_add_sin_sq ψ) (cos_sq_add_sin_sq ψ') H
  have c1 : cos (ψ'-ψ) = cos ψ*cos ψ' + sin ψ*sin ψ' := by rw [cos_sub]; ring
  have s1 : sin (ψ'-ψ) = sin ψ'*cos ψ - cos ψ'*sin ψ := by rw [sin_sub]
  rw [← c1, ← s1] at this
  have h1 := one_sub_sq_div_two_le_cos (x := ψ'-ψ)
  have h2 := cos_le_one (ψ'-ψ)
  have h3 : sin (φ χ)*((cos (ψ'-ψ)-1)*ζ χ) ≤ (ψ'-ψ)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := abs_sin_le_one (φ χ)
    have a2 := P.bζ χ
    have a3 : |cos (ψ'-ψ)-1| ≤ (ψ'-ψ)^2/2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg (ψ'-ψ)]
    calc _ ≤ 1*(((ψ'-ψ)^2/2)*2) := by gcongr
      _ = _ := by ring
  have h4 : (sin (φ χ)^2+lam χ^2)*(2-2*cos (ψ'-ψ)) ≤ 2*(ψ'-ψ)^2 := by
    have a1 : sin (φ χ)^2 ≤ 1 := sin_sq_le_one _
    have a2 : lam χ^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (P.bl χ)
    have a3 : 2-2*cos (ψ'-ψ) ≤ (ψ'-ψ)^2 := by linarith
    exact mul_le_mul (by linarith) a3 (by linarith) (by norm_num)
  linarith

theorem Pk.sup_eq (P : Pk K ψ t φ φd lam Y ζ) {R : ℝ} (hK : ∀ a ∈ K, ∀ i, |a i| ≤ R)
    {χ : ℝ} (hχ : χ ∈ Icc (-(π/2)) (π/2)) :
    sup1 (Sec K ψ t) (φ χ) = Y χ*cos (φ χ) + ζ χ*sin (φ χ) := by
  apply le_antisymm
  · refine j3_sup1_le ⟨_, P.zero⟩ fun q hq => ?_
    have := P.pt hχ hq
    simpa using this
  · exact j3_le_sup1 (j3_sec_bd hK ψ t) _ (P.mem χ hχ)

theorem Pk.per_le (P : Pk K ψ t φ φd lam Y ζ) {R : ℝ} (hK : ∀ a ∈ K, ∀ i, |a i| ≤ R)
    (ψ' t' : ℝ) : per K ψ' t' ≤ per K ψ t + 10*π*(ψ'-ψ)^2 := by
  have cS := j3_sup1_cont (j3_sec_bd hK ψ t)
  have cS' := j3_sup1_cont (j3_sec_bd hK ψ' t')
  have hcφ := P.cφ
  have hcd := P.cd
  have hcl := P.cl
  have hcz := P.cζ
  have key : ∫ u in (-(π/2))..(π/2), sup1 (Sec K ψ' t') u ≤
      (∫ u in (-(π/2))..(π/2), sup1 (Sec K ψ t) u) + 5*π*(ψ'-ψ)^2 := by
    rcases (Sec K ψ' t').eq_empty_or_nonempty with he | hne
    · rw [he]
      simp only [j3_sup1_empty, intervalIntegral.integral_zero]
      have : 0 ≤ ∫ u in (-(π/2))..(π/2), sup1 (Sec K ψ t) u :=
        intervalIntegral.integral_nonneg j3_hpi fun u _ => by
          simpa using j3_le_sup1 (j3_sec_bd hK ψ t) u P.zero
      have := pi_pos
      positivity
    · rw [P.cov cS, P.cov cS']
      have i0 : ∫ χ in (-(π/2))..(π/2), sin (φ χ)*φd χ = 0 := by
        rw [← P.cov continuous_sin]; simp
      have i3 : ∫ χ in (-(π/2))..(π/2), 1*φd χ = π := by
        rw [← P.cov (g := fun _ => 1) continuous_const]; simp
      have i4 : ∫ χ in (-(π/2))..(π/2), (sup1 (Sec K ψ t) (φ χ)*φd χ
          + ((cos (ψ'-ψ)*t - t')*(lam χ*φd χ) + ((sin (ψ'-ψ)*t)*(sin (φ χ)*φd χ)
          + ((-sin (ψ'-ψ))*(lam χ*ζ χ*φd χ) + (5*(ψ'-ψ)^2)*(1*φd χ)))))
          = (∫ χ in (-(π/2))..(π/2), sup1 (Sec K ψ t) (φ χ)*φd χ) + 5*π*(ψ'-ψ)^2 := by
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          i0, i3, P.i1, P.i2]
        ring
      rw [← i4]
      refine intervalIntegral.integral_mono_on j3_hpi (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun χ hχ => ?_
      have h1 := j3_sup1_le hne fun q hq => P.pt hχ hq
      rw [← P.sup_eq hK hχ] at h1
      have := mul_le_mul_of_nonneg_right h1 (P.pos χ)
      linarith
  unfold per
  linarith

theorem j3_const_of_sq {f : ℝ → ℝ} {A C : ℝ}
    (hf : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 A, f y ≤ f x + C*(y-x)^2) :
    ∀ y ∈ Icc 0 A, f y = f 0 := by
  intro y hy
  have h0A : 0 ≤ A := hy.1.trans hy.2
  have step : ∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ n → |f (k*(y/n)) - f 0| ≤ k*(C*(y/n)^2) := by
    intro n hn k
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have m : ∀ j : ℕ, j ≤ n → (j:ℝ)*(y/n) ∈ Icc 0 A := by
      intro j hj
      have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
      refine ⟨mul_nonneg (by positivity) (div_nonneg hy.1 hn'.le), ?_⟩
      calc (j:ℝ)*(y/n) ≤ n*(y/n) := by gcongr; exact div_nonneg hy.1 hn'.le
        _ = y := by field_simp
        _ ≤ A := hy.2
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hf _ (m k (by omega)) _ (m (k+1) hk)
      have h3 := hf _ (m (k+1) hk) _ (m k (by omega))
      rw [abs_le] at h1 ⊢
      push_cast at h2 h3 ⊢
      constructor <;> nlinarith
  have lim : ∀ n : ℕ, 0 < n → |f y - f 0| ≤ C*y^2/n := by
    intro n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have := step n hn n le_rfl
    have e : (n:ℝ)*(y/n) = y := by field_simp
    rw [e] at this
    refine this.trans (le_of_eq ?_)
    field_simp
  have : |f y - f 0| ≤ 0 := by
    refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (C*y^2)) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn using lim n hn
  linarith [abs_nonpos_iff.1 this]

end plane

/-! ### Numeric bounds -/
theorem j3_mb {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

section bounds
variable {ε : ℝ} {v v1 h h1 : ℝ → ℝ}

theorem j3_ps {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) : p*x ∈ Icc (-1:ℝ) 1 := by
  have := j3_mb hp hx
  rw [one_mul, abs_le] at this
  exact this

theorem j3_sq_bd {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ 1-x^2 ∧ 1-x^2 ≤ 1 ∧ |1-x^2| ≤ 1 := by
  have h1 : x^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hx
  have h2 := sq_nonneg x
  exact ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith⟩

theorem Good.eb (G : Good ε v v1 h h1) : |ε| ≤ 1/100 := by
  rw [abs_of_pos G.pos]; exact G.le

theorem Good.vb (G : Good ε v v1 h h1) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) : |v s| ≤ 101/100 := by
  have := abs_le.1 (G.bv s hs)
  rw [abs_le]; constructor <;> linarith

theorem j3_J_bd (G : Good ε v v1 h h1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    19/20 ≤ cJ ε v p x ∧ cJ ε v p x ≤ 21/20 := by
  have hs := j3_ps hp hx
  have hs' := abs_le.2 hs
  obtain ⟨-, -, m1⟩ := j3_sq_bd hp
  obtain ⟨-, -, m2⟩ := j3_sq_bd hx
  have hv := abs_le.1 (G.bv _ hs)
  have a1 : |(1-p^2)*(ε*(p*x)*v (p*x))| ≤ 1*(1/100*1*(101/100)) :=
    j3_mb m1 (j3_mb (j3_mb G.eb hs') (G.vb hs))
  have a2 : |(1-p^2)*((ε*ε)*(p*p)*(1-x^2))| ≤ 1*((1/100*(1/100))*(1*1)*1) :=
    j3_mb m1 (j3_mb (j3_mb (j3_mb G.eb G.eb) (j3_mb hp hp)) m2)
  rw [abs_le] at a1 a2
  have e : cJ ε v p x = v (p*x)^2 - 2*((1-p^2)*(ε*(p*x)*v (p*x))) - (1-p^2)*((ε*ε)*(p*p)*(1-x^2)) := by
    unfold cJ; ring
  rw [e]
  constructor <;> nlinarith

theorem j3_X_bd (G : Good ε v v1 h h1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    |cX ε v h p x - x*v (p*x)| ≤ 1/50 := by
  have hs := j3_ps hp hx
  obtain ⟨-, -, m1⟩ := j3_sq_bd hp
  obtain ⟨-, -, m2⟩ := j3_sq_bd hx
  have a1 : |(1-p^2)*ε*p*(1-x^2)| ≤ 1*(1/100)*1*1 := j3_mb (j3_mb (j3_mb m1 G.eb) hp) m2
  have a2 : |p*h (p*x)| ≤ 1*(1/100) := j3_mb hp (G.bh _ hs)
  have e : cX ε v h p x - x*v (p*x) = (1-p^2)*ε*p*(1-x^2) + p*h (p*x) := by unfold cX; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

theorem j3_N_bd (G : Good ε v v1 h h1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    1/2 ≤ cX ε v h p x^2 + (1-x^2)*cJ ε v p x ∧ cX ε v h p x^2 + (1-x^2)*cJ ε v p x ≤ 4 := by
  have hs := j3_ps hp hx
  obtain ⟨m0, m1, -⟩ := j3_sq_bd hx
  have hv := abs_le.1 (G.bv _ hs)
  have hJ := j3_J_bd G hp hx
  have hX := abs_le.1 (j3_X_bd G hp hx)
  have hxv := abs_le.1 (j3_mb hx (G.vb hs))
  obtain ⟨r, hr⟩ : ∃ r, r = cX ε v h p x - x*v (p*x) := ⟨_, rfl⟩
  have hr' : |r| ≤ 1/50 := hr ▸ j3_X_bd G hp hx
  have eX : cX ε v h p x = x*v (p*x) + r := by rw [hr]; ring
  have b1 := abs_le.1 (j3_mb (j3_mb hx (G.vb hs)) hr')
  have b2 : (98/100)*x^2 ≤ x^2*v (p*x)^2 := by
    have : (98/100:ℝ) ≤ v (p*x)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]
  have b3 : (1-x^2)*(19/20) ≤ (1-x^2)*cJ ε v p x := mul_le_mul_of_nonneg_left hJ.1 m0
  have b4 : (1-x^2)*cJ ε v p x ≤ 1*(21/20) := mul_le_mul m1 hJ.2 (by linarith [hJ.1]) (by norm_num)
  constructor
  · rw [eX]; nlinarith [sq_nonneg r]
  · have : cX ε v h p x^2 ≤ (103/100)^2 := by apply sq_le_sq'  <;> linarith
    linarith

theorem W_nonneg (G : Good ε v v1 h h1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    0 ≤ cW ε v v1 h h1 p x := by
  have hs := j3_ps hp hx
  have hs' := abs_le.2 hs
  obtain ⟨-, -, mp⟩ := j3_sq_bd hp
  obtain ⟨m0, m1, -⟩ := j3_sq_bd hx
  have hv := abs_le.1 (G.bv _ hs)
  have hJ := j3_J_bd G hp hx
  have hX := abs_le.1 (j3_X_bd G hp hx)
  have hxv := abs_le.1 (j3_mb hx (G.vb hs))
  have hXa : |cX ε v h p x| ≤ 103/100 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨r, hr⟩ : ∃ r, r = cX ε v h p x - x*v (p*x) := ⟨_, rfl⟩
  have hr' : |r| ≤ 1/50 := hr ▸ j3_X_bd G hp hx
  have a1 := abs_le.1 (j3_mb hs' (G.bv1 _ hs))
  have a2 := abs_le.1 (j3_mb (j3_mb mp G.eb) hs')
  have a3 := abs_le.1 (j3_mb (j3_mb hp hp) (G.bh1 _ hs))
  have hA : 95/100 ≤ v (p*x) + p*x*v1 (p*x) - 2*(1-p^2)*ε*(p*x) + p^2*h1 (p*x) := by nlinarith
  have b1 := j3_mb (G.vb hs) (G.bv1 _ hs)
  have b2 := j3_mb (j3_mb mp G.eb) (G.vb hs)
  have b3 := j3_mb (j3_mb mp G.eb) (j3_mb hs' (G.bv1 _ hs))
  have b4 := j3_mb (j3_mb mp G.eb) (j3_mb G.eb hs')
  have hB : |v (p*x)*v1 (p*x) - (1-p^2)*ε*(v (p*x) + p*x*v1 (p*x) - ε*(p*x))| ≤ 3/100 := by
    rw [abs_le] at b1 b2 b3 b4 ⊢
    constructor <;> nlinarith
  have c1 := abs_le.1 (j3_mb (j3_mb hp hXa) hB)
  have c2 := abs_le.1 (j3_mb hx hr')
  obtain ⟨A, hA'⟩ : ∃ A, A = v (p*x) + p*x*v1 (p*x) - 2*(1-p^2)*ε*(p*x) + p^2*h1 (p*x) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = p*cX ε v h p x*
    (v (p*x)*v1 (p*x) - (1-p^2)*ε*(v (p*x) + p*x*v1 (p*x) - ε*(p*x))) := ⟨_, rfl⟩
  rw [← hA'] at hA
  rw [← hT] at c1
  have e : cW ε v v1 h h1 p x = (1-x^2)*(cJ ε v p x*A - T) + x*cX ε v h p x*cJ ε v p x := by
    rw [hA', hT]; unfold cW; ring
  have d1 : 9/10-4/100 ≤ cJ ε v p x*A - T := by
    have := mul_le_mul hJ.1 hA (by norm_num) (by linarith [hJ.1])
    linarith
  have d2 : (1-x^2)*(9/10-4/100) ≤ (1-x^2)*(cJ ε v p x*A - T) := mul_le_mul_of_nonneg_left d1 m0
  have d3 : (99/100)*x^2 - 1/50 ≤ x*cX ε v h p x := by
    have : x*cX ε v h p x = x^2*v (p*x) + x*r := by rw [hr]; ring
    have h99 : (99/100:ℝ) ≤ v (p*x) := by linarith
    have := mul_le_mul_of_nonneg_left h99 (sq_nonneg x)
    linarith
  have d4 : ((99/100)*x^2 - 1/50)*cJ ε v p x ≤ x*cX ε v h p x*cJ ε v p x :=
    mul_le_mul_of_nonneg_right d3 (by linarith [hJ.1])
  have d5 := mul_le_mul_of_nonneg_left hJ.1 (sq_nonneg x)
  rw [e]
  linarith

theorem j3_H_bd (G : Good ε v v1 h h1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    |cH ε h p x| ≤ 1/50 := by
  obtain ⟨-, -, m2⟩ := j3_sq_bd hx
  have a1 := abs_le.1 (j3_mb (j3_mb G.eb (j3_mb hp hp)) m2)
  have a2 := abs_le.1 (G.bh _ (j3_ps hp hx))
  unfold cH
  rw [abs_le]; constructor <;> nlinarith

/-! ### Geometry -/
theorem body_sup {a b : Space} {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1)
    (h1 : a 0^2 + a 1^2 = FF v s) (h2 : a 2 = zz ε v s) (hb : b ∈ body ε v h) :
    a 1*(b 1 - a 1) + a 0*(b 0 - a 0) + gg v h s*(b 2 - a 2)
      ≤ -(1/4)*((b 1 - a 1)^2 + (b 0 - a 0)^2 + (b 2 - a 2)^2) := by
  have := hb s hs
  rw [← h1, ← h2] at this
  nlinarith

theorem j3_small_mem (G : Good ε v v1 h h1) {a : Space} (h01 : a 0^2 + a 1^2 ≤ 1/100)
    (h2 : |a 2| ≤ 1/100) : a ∈ body ε v h := by
  intro s hs
  have hs' := abs_le.2 hs
  have hv := abs_le.1 (G.bv s hs)
  have hh := abs_le.1 (G.bh s hs)
  have m := j3_sq_bd hs'
  have hg : |gg v h s| ≤ 103/100 := by
    have := abs_le.1 (j3_mb hs' (G.vb hs))
    unfold gg; rw [abs_le]; constructor <;> linarith
  have k1 := abs_le.1 (j3_mb hg h2)
  have hz : |zz ε v s| ≤ 103/100 := by
    have := abs_le.1 (j3_mb hs' (G.vb hs))
    have := abs_le.1 (j3_mb G.eb (j3_mb hs' hs'))
    unfold zz; rw [abs_le]; constructor <;> nlinarith
  have k2 := abs_le.1 (j3_mb hz h2)
  have k3 := abs_le.1 (j3_mb h2 h2)
  have k4 := abs_le.1 (j3_mb hs' (G.vb hs))
  have k5 := abs_le.1 (j3_mb (j3_mb hs' (G.vb hs)) (G.bh s hs))
  have k6 := abs_le.1 (j3_mb (j3_mb G.eb (j3_mb hs' hs')) hg)
  have k7 := abs_le.1 (j3_mb (j3_mb G.eb (j3_mb hs' hs')) hz)
  -- F + 2 g z - z^2/2
  have e : FF v s + 2*gg v h s*zz ε v s - (1/2)*zz ε v s^2
     = v s^2 + (1/2)*(s*v s)^2 + 2*(s*v s*h s) - 2*(ε*(s*s)*gg v h s)
       + (1/2)*(ε*(s*s)*(zz ε v s)) + (1/2)*(ε*(s*s)*(s*v s)) := by
    unfold FF gg zz; ring
  have k8 := abs_le.1 (j3_mb (j3_mb G.eb (j3_mb hs' hs')) (j3_mb hs' (G.vb hs)))
  have : (98/100:ℝ) ≤ v s^2 := by nlinarith
  nlinarith [sq_nonneg (s*v s)]
end bounds

section dyn
variable {ε : ℝ} {v v1 h h1 : ℝ → ℝ}

theorem deriv_J (G : Good ε v v1 h h1) {p : ℝ} (hp : |p| ≤ 1) (χ : ℝ) :
    HasDerivAt (fun χ => cJ ε v p (sin χ)) (2*(cos χ*(p*(v (p*sin χ)*v1 (p*sin χ)
      - (1-p^2)*ε*(v (p*sin χ) + p*sin χ*v1 (p*sin χ) - ε*(p*sin χ)))))) χ := by
  have ds := hasDerivAt_sin χ
  have dv : HasDerivAt (fun χ => v (p*sin χ)) (v1 (p*sin χ)*(p*cos χ)) χ :=
    HasDerivAt.comp χ (h₂ := v) (h := fun χ => p*sin χ) (G.dv _ (j3_ps hp (abs_sin_le_one χ))) (ds.const_mul p)
  have := (dv.pow 2).sub (((((ds.const_mul p).const_mul (2*ε)).mul dv).add
    (((ds.pow 2).const_sub 1).const_mul (ε^2*p^2))).const_mul (1-p^2))
  refine this.congr_deriv ?_
  push_cast; ring

theorem deriv_X (G : Good ε v v1 h h1) {p : ℝ} (hp : |p| ≤ 1) (χ : ℝ) :
    HasDerivAt (fun χ => cX ε v h p (sin χ)) (cos χ*(v (p*sin χ) + p*sin χ*v1 (p*sin χ)
      - 2*(1-p^2)*ε*(p*sin χ) + p^2*h1 (p*sin χ))) χ := by
  have ds := hasDerivAt_sin χ
  have dv : HasDerivAt (fun χ => v (p*sin χ)) (v1 (p*sin χ)*(p*cos χ)) χ :=
    HasDerivAt.comp χ (h₂ := v) (h := fun χ => p*sin χ) (G.dv _ (j3_ps hp (abs_sin_le_one χ))) (ds.const_mul p)
  have dh : HasDerivAt (fun χ => h (p*sin χ)) (h1 (p*sin χ)*(p*cos χ)) χ :=
    HasDerivAt.comp χ (h₂ := h) (h := fun χ => p*sin χ) (G.dh _ (j3_ps hp (abs_sin_le_one χ))) (ds.const_mul p)
  have := ((ds.mul dv).add (((ds.pow 2).const_sub 1).const_mul ((1-p^2)*ε*p))).add (dh.const_mul p)
  refine this.congr_deriv ?_
  push_cast; ring

theorem j3_N_facts (G : Good ε v v1 h h1) {p x : ℝ} (hp : |p| ≤ 1) (hx : |x| ≤ 1) :
    cN ε v h p x^2 = cX ε v h p x^2 + (1-x^2)*cJ ε v p x ∧ 1/2 ≤ cN ε v h p x ∧
      cN ε v h p x ≤ 2 := by
  obtain ⟨n1, n2⟩ := j3_N_bd G hp hx
  have e : cN ε v h p x^2 = cX ε v h p x^2 + (1-x^2)*cJ ε v p x := Real.sq_sqrt (by linarith)
  refine ⟨e, Real.le_sqrt_of_sq_le (by linarith), ?_⟩
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩

theorem deriv_phi (G : Good ε v v1 h h1) {p : ℝ} (hp : |p| ≤ 1) {χ : ℝ}
    (hχ : χ ∈ Ioo (-(π/2)) (π/2)) :
    HasDerivAt (fun χ => arcsin (cX ε v h p (sin χ)/cN ε v h p (sin χ)))
      (cW ε v v1 h h1 p (sin χ)/(√(cJ ε v p (sin χ))*cN ε v h p (sin χ)^2)) χ := by
  have Jp : ∀ χ, 0 < cJ ε v p (sin χ) := fun χ => by
    linarith [(j3_J_bd G hp (abs_sin_le_one χ)).1]
  have hY : 0 < cos χ*√(cJ ε v p (sin χ)) := mul_pos (cos_pos_of_mem_Ioo hχ) (sqrt_pos.2 (Jp χ))
  have dY := (hasDerivAt_cos χ).mul ((deriv_J G hp χ).sqrt (Jp χ).ne')
  have d := ((deriv_X G hp χ).div dY hY.ne').arctan
  have ev : (fun χ => arcsin (cX ε v h p (sin χ)/cN ε v h p (sin χ))) =ᶠ[nhds χ]
      (fun χ => arctan (cX ε v h p (sin χ)/(cos χ*√(cJ ε v p (sin χ))))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hχ] with y hy
    have hY : 0 < cos y*√(cJ ε v p (sin y)) := mul_pos (cos_pos_of_mem_Ioo hy) (sqrt_pos.2 (Jp y))
    obtain ⟨n1, n2, n3⟩ := j3_N_facts G hp (abs_sin_le_one y)
    have hN : 0 < cN ε v h p (sin y) := by linarith
    have hYY : (cos y*√(cJ ε v p (sin y)))^2 = (1-sin y^2)*cJ ε v p (sin y) := by
      rw [mul_pow, sq_sqrt (Jp y).le, cos_sq']
    rw [arctan_eq_arcsin]
    generalize cos y*√(cJ ε v p (sin y)) = Y at *
    generalize cX ε v h p (sin y) = X at *
    generalize cN ε v h p (sin y) = N at *
    have e : 1+(X/Y)^2 = (N/Y)^2 := by
      field_simp; linarith
    rw [e, sqrt_sq (by positivity)]
    congr 1
    field_simp
  refine (d.congr_of_eventuallyEq ev).congr_deriv ?_
  obtain ⟨n1, n2, n3⟩ := j3_N_facts G hp (abs_sin_le_one χ)
  have hN : 0 < cN ε v h p (sin χ) := by linarith
  have hS := sqrt_pos.2 (Jp χ)
  have hSS := sq_sqrt (Jp χ).le
  have hcc := cos_sq_add_sin_sq χ
  simp only [Pi.mul_apply, Pi.div_apply]
  have eW : cW ε v v1 h h1 p (sin χ) = (1-sin χ^2)*cJ ε v p (sin χ)*(v (p*sin χ) + p*sin χ*v1 (p*sin χ) - 2*(1-p^2)*ε*(p*sin χ) + p^2*h1 (p*sin χ))
    + sin χ*cX ε v h p (sin χ)*cJ ε v p (sin χ)
    - (1-sin χ^2)*cX ε v h p (sin χ)*(p*(v (p*sin χ)*v1 (p*sin χ) - (1-p^2)*ε*(v (p*sin χ) + p*sin χ*v1 (p*sin χ) - ε*(p*sin χ)))) := by
    unfold cW; ring
  rw [eW]
  generalize (v (p*sin χ) + p*sin χ*v1 (p*sin χ) - 2*(1-p^2)*ε*(p*sin χ) + p^2*h1 (p*sin χ)) = A at *
  generalize (p*(v (p*sin χ)*v1 (p*sin χ) - (1-p^2)*ε*(v (p*sin χ) + p*sin χ*v1 (p*sin χ) - ε*(p*sin χ)))) = B at *
  generalize √(cJ ε v p (sin χ)) = S at *
  generalize cJ ε v p (sin χ) = J at *
  generalize cX ε v h p (sin χ) = X at *
  generalize cN ε v h p (sin χ) = N at *
  generalize sin χ = s at *
  generalize cos χ = c at *
  have hc : c ≠ 0 := by rintro rfl; simp at hY
  have e1 : 1+(X/(c*S))^2 = N^2/(c*S)^2 := by
    field_simp
    rw [n1, ← hSS]; linear_combination S^2*hcc
  rw [e1]
  have e2 : (c*A*(c*S) - X*(-s*S + c*(2*(c*B)/(2*S))))*S
      = (1-s^2)*J*A + s*X*J - (1-s^2)*X*B := by
    have e3 : 2*(c*B)/(2*S)*S = c*B := by field_simp
    linear_combination (c^2*A + X*s)*hSS - X*c*e3 + (J*A - X*B)*hcc
  rw [← e2]
  field_simp

theorem j3_pk (G : Good ε v v1 h h1)
    (hb : ∀ s ∈ Icc (-1:ℝ) 1, ∀ a : Space, a 0^2 + a 1^2 = FF v s → a 2 = zz ε v s → a ∈ body ε v h)
    {ψ : ℝ} (hψ : ψ ∈ Icc (0:ℝ) (π/2)) :
    Pk (body ε v h) ψ (sin ψ*ε*cos ψ^2)
      (fun χ => arcsin (cX ε v h (cos ψ) (sin χ)/cN ε v h (cos ψ) (sin χ)))
      (fun χ => cW ε v v1 h h1 (cos ψ) (sin χ)/(√(cJ ε v (cos ψ) (sin χ))*cN ε v h (cos ψ) (sin χ)^2))
      (fun χ => -(sin ψ*cH ε h (cos ψ) (sin χ))/cN ε v h (cos ψ) (sin χ))
      (fun χ => cos χ*√(cJ ε v (cos ψ) (sin χ)))
      (fun χ => cZ ε v (cos ψ) (sin χ) - ε*cos ψ^3) := by
  have hp0 : 0 ≤ cos ψ := cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, pi_pos], hψ.2⟩
  have hp := abs_cos_le_one ψ
  have hq := abs_sin_le_one ψ
  have hpq := cos_sq_add_sin_sq ψ
  have hpI : cos ψ ∈ Icc (0:ℝ) 1 := ⟨hp0, cos_le_one ψ⟩
  have i2 := G.e2 _ hpI
  have i1 := G.e1 _ hpI
  generalize hP : cos ψ = p at *
  generalize hQ : sin ψ = q at *
  have hx := abs_sin_le_one
  have cs : Continuous fun χ => p*sin χ := by fun_prop
  obtain ⟨V, eV, hvc⟩ : ∃ V : ℝ → ℝ, (∀ χ, v (p*sin χ) = V χ) ∧ Continuous V :=
    ⟨_, fun _ => rfl, ContinuousOn.comp_continuous (fun s hs => (G.dv s hs).continuousAt.continuousWithinAt) cs
      fun χ => j3_ps hp (hx χ)⟩
  obtain ⟨Hh, eHh, hhc⟩ : ∃ V : ℝ → ℝ, (∀ χ, h (p*sin χ) = V χ) ∧ Continuous V :=
    ⟨_, fun _ => rfl, ContinuousOn.comp_continuous (fun s hs => (G.dh s hs).continuousAt.continuousWithinAt) cs
      fun χ => j3_ps hp (hx χ)⟩
  obtain ⟨V1, eV1, hv1c⟩ : ∃ V : ℝ → ℝ, (∀ χ, v1 (p*sin χ) = V χ) ∧ Continuous V :=
    ⟨_, fun _ => rfl, G.cv1.comp_continuous cs fun χ => j3_ps hp (hx χ)⟩
  obtain ⟨H1, eH1, hh1c⟩ : ∃ V : ℝ → ℝ, (∀ χ, h1 (p*sin χ) = V χ) ∧ Continuous V :=
    ⟨_, fun _ => rfl, G.ch1.comp_continuous cs fun χ => j3_ps hp (hx χ)⟩
  have cJc : Continuous fun χ => cJ ε v p (sin χ) := by
    simp only [cJ, eV]; fun_prop
  have cXc : Continuous fun χ => cX ε v h p (sin χ) := by
    simp only [cX, eV, eHh]; fun_prop
  have cZc : Continuous fun χ => cZ ε v p (sin χ) := by
    simp only [cZ, eV]; fun_prop
  have cHc : Continuous fun χ => cH ε h p (sin χ) := by
    simp only [cH, eHh]; fun_prop
  have cWc : Continuous fun χ => cW ε v v1 h h1 p (sin χ) := by
    simp only [cW, eV, eV1, eH1]; fun_prop
  have cNc : Continuous fun χ => cN ε v h p (sin χ) := by unfold cN; fun_prop
  have Np : ∀ χ, 0 < cN ε v h p (sin χ) := fun χ => by
    linarith [(j3_N_facts G hp (hx χ)).2.1]
  have Jp : ∀ χ, 0 < cJ ε v p (sin χ) := fun χ => by linarith [(j3_J_bd G hp (hx χ)).1]
  have Sp : ∀ χ, 0 < √(cJ ε v p (sin χ)) := fun χ => sqrt_pos.2 (Jp χ)
  have pt0 : ∀ χ, q*ε*p^2*p + (cZ ε v p (sin χ) - ε*p^3)*q = q*cZ ε v p (sin χ) := fun χ => by ring
  have pt2 : ∀ χ, -(q*ε*p^2*q) + (cZ ε v p (sin χ) - ε*p^3)*p = zz ε v (p*sin χ) := fun χ => by
    unfold cZ zz; linear_combination (-(ε*p^2))*hpq
  have Ysq : ∀ χ, (cos χ*√(cJ ε v p (sin χ)))^2 = (1-sin χ^2)*cJ ε v p (sin χ) := fun χ => by
    rw [mul_pow, sq_sqrt (Jp χ).le, cos_sq']
  have ptF : ∀ χ, (q*cZ ε v p (sin χ))^2 + (cos χ*√(cJ ε v p (sin χ)))^2 = FF v (p*sin χ) := fun χ => by
    rw [Ysq]; unfold cZ cJ FF
    linear_combination (sin χ*v (p*sin χ) + ε*p*(1-sin χ^2))^2*hpq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_arcsin.comp (cXc.div cNc fun χ => (Np χ).ne')
  · exact cWc.div (by fun_prop) fun χ => (mul_pos (Sp χ) (pow_pos (Np χ) 2)).ne'
  · exact (by fun_prop : Continuous fun χ => -(q*cH ε h p (sin χ))).div cNc fun χ => (Np χ).ne'
  · fun_prop
  · fun_prop
  · have hX := abs_le.1 (j3_X_bd G hp (x := -1) (by norm_num))
    have hv := abs_le.1 (G.bv _ (j3_ps hp (x := -1) (by norm_num)))
    have : cN ε v h p (-1) = -cX ε v h p (-1) := by
      unfold cN
      rw [show cX ε v h p (-1)^2 + (1-(-1)^2)*cJ ε v p (-1) = (-cX ε v h p (-1))^2 by ring]
      exact sqrt_sq (by linarith)
    simp only [sin_neg, sin_pi_div_two]
    rw [this, div_neg, div_self (by intro h0; linarith), arcsin_neg_one]
  · have hX := abs_le.1 (j3_X_bd G hp (x := 1) (by norm_num))
    have hv := abs_le.1 (G.bv _ (j3_ps hp (x := 1) (by norm_num)))
    have : cN ε v h p 1 = cX ε v h p 1 := by
      unfold cN
      rw [show cX ε v h p 1^2 + (1-1^2)*cJ ε v p 1 = (cX ε v h p 1)^2 by ring]
      exact sqrt_sq (by linarith)
    simp only [sin_pi_div_two]
    rw [this, div_self (by intro h0; linarith), arcsin_one]
  · exact fun χ hχ => deriv_phi G hp hχ
  · exact fun χ => div_nonneg (W_nonneg G hp (hx χ)) (mul_pos (Sp χ) (pow_pos (Np χ) 2)).le
  · have : ∀ χ, -(q*cH ε h p (sin χ))/cN ε v h p (sin χ)
        *(cW ε v v1 h h1 p (sin χ)/(√(cJ ε v p (sin χ))*cN ε v h p (sin χ)^2))
        = -q*(cH ε h p (sin χ)*cS ε v v1 h h1 p (sin χ)) := fun χ => by
      have := (Np χ).ne'
      have := (Sp χ).ne'
      unfold cS; field_simp
    simp only [this, intervalIntegral.integral_const_mul, i2, mul_zero]
  · have : ∀ χ, -(q*cH ε h p (sin χ))/cN ε v h p (sin χ)*(cZ ε v p (sin χ) - ε*p^3)
        *(cW ε v v1 h h1 p (sin χ)/(√(cJ ε v p (sin χ))*cN ε v h p (sin χ)^2))
        = -q*(cH ε h p (sin χ)*cZ ε v p (sin χ)*cS ε v v1 h h1 p (sin χ))
          + (q*ε*p^3)*(cH ε h p (sin χ)*cS ε v v1 h h1 p (sin χ)) := fun χ => by
      have := (Np χ).ne'
      have := (Sp χ).ne'
      unfold cS; field_simp; ring
    have cSc : Continuous fun χ => cS ε v v1 h h1 p (sin χ) :=
      cWc.div (by fun_prop) fun χ => (mul_pos (Sp χ) (pow_pos (Np χ) 3)).ne'
    simp only [this]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, i1, i2]
    ring
  · intro χ
    have := j3_mb hq (j3_H_bd G hp (hx χ))
    simp only [abs_div, abs_neg, abs_of_pos (Np χ)]
    rw [div_le_one (Np χ)]
    linarith [(j3_N_facts G hp (hx χ)).2.1]
  · intro χ
    have a1 := abs_le.1 (j3_mb (hx χ) (G.vb (j3_ps hp (hx χ))))
    have a2 := abs_le.1 (j3_mb (j3_mb G.eb hp) (j3_sq_bd (hx χ)).2.2)
    have a3 := abs_le.1 (j3_mb G.eb (j3_mb (j3_mb hp hp) hp))
    simp only [cZ]
    rw [abs_le]; constructor <;> nlinarith
  · intro χ hχ
    refine hb (p*sin χ) (j3_ps hp (hx χ)) _ ?_ ?_
    · simpa [pt0, hP, hQ] using ptF χ
    · simpa [hP, hQ] using pt2 χ
  · have k1 := abs_le.1 (j3_mb (j3_mb (j3_mb hq G.eb) (j3_mb hp hp)) hp)
    have k2 := abs_le.1 (j3_mb (j3_mb (j3_mb hq G.eb) (j3_mb hp hp)) hq)
    change (!₂[_, _, _] : Space) ∈ body ε v h
    rw [hP, hQ]
    refine j3_small_mem G ?_ ?_
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    · simp only [Matrix.cons_val]
      rw [abs_le]; constructor <;> nlinarith
  · intro χ hχ b hbK
    obtain ⟨n1, n2, n3⟩ := j3_N_facts G hp (hx χ)
    have hY0 : 0 ≤ cos χ*√(cJ ε v p (sin χ)) := mul_nonneg (cos_nonneg_of_mem_Icc hχ) (Sp χ).le
    have H := body_sup (ε := ε) (v := v) (h := h) (s := p*sin χ) (b := b)
      (a := !₂[q*cZ ε v p (sin χ), cos χ*√(cJ ε v p (sin χ)), zz ε v (p*sin χ)])
      (j3_ps hp (hx χ)) (by simpa using ptF χ) (by simp) hbK
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at H
    simp only [hP, hQ, pt0, pt2]
    have hN := Np χ
    have eX : q*cZ ε v p (sin χ) = cX ε v h p (sin χ)*q - q*cH ε h p (sin χ)*p := by
      unfold cZ cX cH; ring
    have eg : gg v h (p*sin χ) = cX ε v h p (sin χ)*p + q*cH ε h p (sin χ)*q := by
      unfold gg cX cH
      linear_combination (-(h (p*sin χ) - ε*p^2*(1-sin χ^2)))*hpq
    have hXN : (cX ε v h p (sin χ)/cN ε v h p (sin χ))^2
        + (cos χ*√(cJ ε v p (sin χ))/cN ε v h p (sin χ))^2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Ysq, ← n1]; exact div_self (pow_pos hN 2).ne'
    have hs1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1
      (by nlinarith [sq_nonneg (cos χ*√(cJ ε v p (sin χ))/cN ε v h p (sin χ))] :
        (cX ε v h p (sin χ)/cN ε v h p (sin χ))^2 ≤ 1))
    rw [sin_arcsin hs1.1 hs1.2, cos_arcsin, ← eq_sub_iff_add_eq'.2 hXN,
      sqrt_sq (div_nonneg hY0 hN.le)]
    rw [eg] at H
    have H2 := div_le_div_of_nonneg_right H hN.le
    generalize cos χ*√(cJ ε v p (sin χ)) = Y at *
    generalize q*cZ ε v p (sin χ) = a0 at *
    generalize zz ε v (p*sin χ) = a2 at *
    generalize cX ε v h p (sin χ) = X at *
    generalize q*cH ε h p (sin χ) = qH at *
    generalize cN ε v h p (sin χ) = N at *
    have e1 : Y/N*(b 1 - Y) + (X/N*q + -qH/N*p)*(b 0 - a0) + (X/N*p - -qH/N*q)*(b 2 - a2)
        = (Y*(b 1 - Y) + a0*(b 0 - a0) + (X*p + qH*q)*(b 2 - a2))/N := by
      rw [show Y*(b 1 - Y) + a0*(b 0 - a0) = Y*(b 1 - Y) + (X*q - qH*p)*(b 0 - a0) by rw [← eX]]
      field_simp; ring
    rw [e1]
    refine H2.trans ?_
    rw [div_le_iff₀ hN]
    have : 0 ≤ (b 1 - Y)^2 + (b 0 - a0)^2 + (b 2 - a2)^2 := by positivity
    nlinarith

theorem body_dyn (G : Good ε v v1 h h1)
    (hc : IsCompact (body ε v h))
    (hb : ∀ s ∈ Icc (-1:ℝ) 1, ∀ a : Space, a 0^2 + a 1^2 = FF v s → a 2 = zz ε v s → a ∈ body ε v h) :
    ∃ P : ℝ, ∀ ψ ∈ Icc (0:ℝ) (π/2), (∃ t, per (body ε v h) ψ t = P) ∧ ∀ t, per (body ε v h) ψ t ≤ P := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  have hK : ∀ a ∈ body ε v h, ∀ i, |a i| ≤ R := fun a ha i =>
    (by simpa using PiLp.norm_apply_le a i : |a i| ≤ ‖a‖).trans (hR a ha)
  have hM := j3_const_of_sq (f := fun ψ => per (body ε v h) ψ (sin ψ*ε*cos ψ^2)) (A := π/2) (C := 10*π)
    fun x hx y hy => (j3_pk G hb hx).per_le hK y _
  refine ⟨_, fun ψ hψ => ⟨⟨_, hM ψ hψ⟩, fun t => ?_⟩⟩
  have := (j3_pk G hb hψ).per_le hK ψ t
  rw [← hM ψ hψ]
  simpa using this
end dyn

section static
variable {ε : ℝ} {v v1 h h1 : ℝ → ℝ}

theorem deriv_zz (G : Good ε v v1 h h1) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (zz ε v) (v s + s*v1 s - 2*ε*s) s := by
  have := ((((hasDerivAt_id' s).pow 2).const_mul ε).neg).add ((hasDerivAt_id' s).mul (G.dv s hs))
  refine this.congr_deriv ?_
  push_cast; ring

theorem deriv_FF (G : Good ε v v1 h h1) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (FF v) (-2*gg v h s*(v s + s*v1 s - 2*ε*s)) s := by
  have := (((hasDerivAt_id' s).pow 2).const_sub 1).mul ((G.dv s hs).pow 2)
  refine this.congr_deriv ?_
  unfold gg
  push_cast; simp only [Pi.pow_apply]
  linear_combination 2*(G.ode s hs)

theorem deriv_gg (G : Good ε v v1 h h1) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    HasDerivAt (gg v h) (h1 s + v s + s*v1 s) s := by
  have := (G.dh s hs).add ((hasDerivAt_id' s).mul (G.dv s hs))
  refine this.congr_deriv ?_
  ring

theorem zz_pos (G : Good ε v v1 h h1) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    0 ≤ v s + s*v1 s - 2*ε*s ∧
      v s + s*v1 s - 2*ε*s ≤ 2*(h1 s + v s + s*v1 s) := by
  have hs' := abs_le.2 hs
  have a1 := abs_le.1 (j3_mb hs' (G.bv1 s hs))
  have a2 := abs_le.1 (j3_mb G.eb hs')
  have a3 := abs_le.1 (G.bv s hs)
  have a4 := abs_le.1 (G.bh1 s hs)
  constructor <;> linarith

theorem j3_k_mono (G : Good ε v v1 h h1) :
    MonotoneOn (fun s => 2*gg v h s - zz ε v s) (Icc (-1:ℝ) 1) := by
  have d : ∀ s ∈ Icc (-1:ℝ) 1, HasDerivAt (fun s => 2*gg v h s - zz ε v s)
      (2*(h1 s + v s + s*v1 s) - (v s + s*v1 s - 2*ε*s)) s := fun s hs =>
    ((deriv_gg G hs).const_mul 2).sub (deriv_zz G hs)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(d s (interior_subset hs)).deriv]
  linarith [(zz_pos G (interior_subset hs)).2]

theorem j3_Phi_le (G : Good ε v v1 h h1) {s u : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (hu : u ∈ Icc (-1:ℝ) 1) :
    FF v u + 2*gg v h s*(zz ε v u - zz ε v s) + (1/2)*(zz ε v u - zz ε v s)^2 ≤ FF v s := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun u => FF v u + 2*gg v h s*(zz ε v u - zz ε v s)
    + (1/2)*(zz ε v u - zz ε v s)^2 := ⟨_, rfl⟩
  have d : ∀ u ∈ Icc (-1:ℝ) 1, HasDerivAt Φ ((v u + u*v1 u - 2*ε*u)
      *((2*gg v h s - zz ε v s) - (2*gg v h u - zz ε v u))) u := fun u hu => by
    have dz := (deriv_zz G hu).sub_const (zz ε v s)
    have := ((deriv_FF G hu).add (dz.const_mul (2*gg v h s))).add ((dz.pow 2).const_mul (1/2))
    rw [hΦ]
    refine this.congr_deriv ?_
    push_cast; ring
  have e : Φ s = FF v s := by rw [hΦ]; simp
  have g : Φ u ≤ Φ s := by
    rcases le_total s u with hsu | hus
    · have sub : Icc s 1 ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc hs.1 le_rfl
      refine antitoneOn_of_deriv_nonpos (convex_Icc s 1)
        (fun x hx => (d x (sub hx)).continuousAt.continuousWithinAt)
        (fun x hx => (d x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨le_rfl, hs.2⟩ ⟨hsu, hu.2⟩ hsu
      have hx' := interior_subset hx
      rw [(d x (sub hx')).deriv]
      have := j3_k_mono G hs (sub hx') hx'.1
      exact mul_nonpos_of_nonneg_of_nonpos (zz_pos G (sub hx')).1 (by simpa using this)
    · have sub : Icc (-1) s ⊆ Icc (-1:ℝ) 1 := Icc_subset_Icc le_rfl hs.2
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) s)
        (fun x hx => (d x (sub hx)).continuousAt.continuousWithinAt)
        (fun x hx => (d x (sub (interior_subset hx))).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨hu.1, hus⟩ ⟨hs.1, le_rfl⟩ hus
      have hx' := interior_subset hx
      rw [(d x (sub hx')).deriv]
      have := j3_k_mono G (sub hx') hs hx'.2
      exact mul_nonneg (zz_pos G (sub hx')).1 (by simpa using this)
  rw [e, hΦ] at g
  exact g

theorem body_bdry (G : Good ε v v1 h h1) : ∀ s ∈ Icc (-1:ℝ) 1, ∀ a : Space,
    a 0^2 + a 1^2 = FF v s → a 2 = zz ε v s → a ∈ body ε v h := by
  intro u hu a h1 h2 s hs
  rw [h1, h2]
  linarith [j3_Phi_le G hs hu]

theorem body_convex : Convex ℝ (body ε v h) := by
  intro x hx y hy a b ha hb hab s hs
  have h1 := hx s hs
  have h2 := hy s hs
  obtain rfl : b = 1-a := by linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have k := mul_nonneg ha hb
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  have k0 := mul_nonneg k (sq_nonneg (x 0 - y 0))
  have k1 := mul_nonneg k (sq_nonneg (x 1 - y 1))
  have k2 := mul_nonneg k (sq_nonneg (x 2 - y 2))
  linear_combination h3 + h4 + k0 + k1 + (1/2)*k2

theorem body_closed : IsClosed (body ε v h) := by
  have : body ε v h = ⋂ s ∈ Icc (-1:ℝ) 1, {a : Space | a 0^2 + a 1^2 ≤
      FF v s - 2*gg v h s*(a 2 - zz ε v s) - (1/2)*(a 2 - zz ε v s)^2} := by
    ext a; simp only [mem_iInter]; rfl
  rw [this]
  exact isClosed_biInter fun s _ => isClosed_le (by fun_prop) (by fun_prop)

theorem j3_mem_cb {c b : Space} {r : ℝ} (hr : 0 ≤ r) : b ∈ Metric.closedBall c r ↔
    (b 0 - c 0)^2 + (b 1 - c 1)^2 + (b 2 - c 2)^2 ≤ r^2 := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_left hr]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

theorem body_bounded (G : Good ε v v1 h h1) : Bornology.IsBounded (body ε v h) := by
  refine (Metric.isBounded_closedBall (x := (0:Space)) (r := 3)).subset fun a ha => ?_
  rw [j3_mem_cb (by norm_num)]
  have h0 := ha 0 (by norm_num)
  have hv := abs_le.1 (G.bv 0 (by norm_num))
  have hh := abs_le.1 (G.bh 0 (by norm_num))
  simp only [FF, gg, zz] at h0
  simp only [PiLp.zero_apply]
  have k1 : v 0^2 ≤ 103/100 := by nlinarith
  have k2 : -(2*h 0*a 2) ≤ 1/100*(1 + a 2^2) := by
    nlinarith [sq_nonneg (a 2 - 1), sq_nonneg (a 2 + 1)]
  nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]

theorem j3_ball_eq {c : Space} {r : ℝ} (hr : 0 < r) (e : body ε v h = Metric.closedBall c r)
    {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) {a : Space} (h1 : a 0^2 + a 1^2 = FF v s) (h2 : a 2 = zz ε v s)
    (ha : a ∈ body ε v h) (hF : 0 < FF v s) :
    √(FF v s + gg v h s^2)*(a 0 - c 0) = r*a 0 ∧
      √(FF v s + gg v h s^2)*(a 2 - c 2) = r*gg v h s := by
  have hm : 0 < √(FF v s + gg v h s^2) := sqrt_pos.2 (by positivity)
  have hmm : √(FF v s + gg v h s^2)^2 = a 0^2 + a 1^2 + gg v h s^2 := by
    rw [sq_sqrt (by positivity), h1]
  have hac := ha
  rw [e, j3_mem_cb hr.le] at hac
  generalize √(FF v s + gg v h s^2) = m at *
  have hb : (!₂[c 0 + r/m*a 0, c 1 + r/m*a 1, c 2 + r/m*gg v h s] : Space) ∈ body ε v h := by
    rw [e, j3_mem_cb hr.le]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    apply le_of_eq
    have : r^2 = (r/m)^2*m^2 := by field_simp
    rw [this, hmm]; ring
  have H := body_sup hs h1 h2 hb
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at H
  have H2 : r*m ≤ a 0*(a 0 - c 0) + a 1*(a 1 - c 1) + gg v h s*(a 2 - c 2) := by
    have : r*m = r/m*(a 0^2 + a 1^2 + gg v h s^2) := by rw [← hmm]; field_simp
    rw [this]
    have p1 := sq_nonneg (c 1 + r/m*a 1 - a 1)
    have p2 := sq_nonneg (c 0 + r/m*a 0 - a 0)
    have p3 := sq_nonneg (c 2 + r/m*gg v h s - a 2)
    linarith
  have H3 : (m*(a 0 - c 0) - r*a 0)^2 + (m*(a 1 - c 1) - r*a 1)^2 + (m*(a 2 - c 2) - r*gg v h s)^2 ≤ 0 := by
    have q1 := mul_le_mul_of_nonneg_left hac (sq_nonneg m)
    have q2 := mul_le_mul_of_nonneg_left H2 (mul_pos hr hm).le
    have q3 : r^2*m^2 = r^2*(a 0^2 + a 1^2 + gg v h s^2) := by rw [hmm]
    linarith
  have s0 := sq_nonneg (m*(a 0 - c 0) - r*a 0)
  have s1 := sq_nonneg (m*(a 1 - c 1) - r*a 1)
  have s2 := sq_nonneg (m*(a 2 - c 2) - r*gg v h s)
  constructor
  · have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) s0)
    linarith
  · have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm (by linarith) s2)
    linarith

theorem not_ball (G : Good ε v v1 h h1) :
    ¬ ∃ (c : Space) (r : ℝ), 0 < r ∧ body ε v h = Metric.closedBall c r := by
  rintro ⟨c, r, hr, e⟩
  have key : ∀ s ∈ Ioo (-1:ℝ) 1, h s = -c 2 - ε*s^2 := by
    intro s hs
    have hsI := Ioo_subset_Icc_self hs
    have hF : 0 < FF v s := by
      have hv := abs_le.1 (G.bv s hsI)
      have h1 : 0 < 1-s^2 := by nlinarith [hs.1, hs.2]
      have h2 : 0 < v s := by linarith
      unfold FF; positivity
    have hρ := sqrt_pos.2 hF
    have hρ2 := sq_sqrt hF.le
    have a1 : (!₂[√(FF v s), 0, zz ε v s] : Space) ∈ body ε v h :=
      body_bdry G s hsI _ (by simp [hρ2]) (by simp)
    have a2 : (!₂[-√(FF v s), 0, zz ε v s] : Space) ∈ body ε v h :=
      body_bdry G s hsI _ (by simp [hρ2]) (by simp)
    have b1 := j3_ball_eq hr e hsI (by simp [hρ2]) (by simp) a1 hF
    have b2 := j3_ball_eq hr e hsI (by simp [hρ2]) (by simp) a2 hF
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at b1 b2
    have hm : √(FF v s + gg v h s^2) = r := by
      have := b1.1
      have := b2.1
      have : (√(FF v s + gg v h s^2) - r)*√(FF v s) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hρ.ne'
    have := b1.2
    rw [hm] at this
    have := mul_left_cancel₀ hr.ne' this
    unfold zz gg at this
    linarith
  have h0 := key 0 (by norm_num)
  have t1 : Filter.Tendsto h (nhdsWithin 1 (Iio 1)) (nhds (h 1)) :=
    (G.dh 1 (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Filter.Tendsto (fun s : ℝ => -c 2 - ε*s^2) (nhdsWithin 1 (Iio 1)) (nhds (-c 2 - ε*1^2)) :=
    ((by fun_prop : Continuous fun s : ℝ => -c 2 - ε*s^2).tendsto 1).mono_left nhdsWithin_le_nhds
  have t3 := tendsto_nhds_unique (t1.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (show (-1:ℝ) < 1 by norm_num)] with s hs using key s hs)) t2
  have := G.nb
  have := G.pos
  linarith

theorem body_static (G : Good ε v v1 h h1) :
    IsCompact (body ε v h) ∧ Convex ℝ (body ε v h) ∧ (interior (body ε v h)).Nonempty ∧
    Axi (body ε v h) ∧
    (∀ s ∈ Icc (-1:ℝ) 1, ∀ a : Space, a 0^2 + a 1^2 = FF v s → a 2 = zz ε v s → a ∈ body ε v h) ∧
    ¬ ∃ (c : Space) (r : ℝ), 0 < r ∧ body ε v h = Metric.closedBall c r := by
  refine ⟨Metric.isCompact_of_isClosed_isBounded body_closed (body_bounded G), body_convex,
    ⟨0, mem_interior.2 ⟨Metric.ball 0 (1/100), fun a ha => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩, ?_, body_bdry G, not_ball G⟩
  · have ha' := Metric.ball_subset_closedBall ha
    rw [j3_mem_cb (by norm_num)] at ha'
    simp only [PiLp.zero_apply, sub_zero] at ha'
    refine j3_small_mem G (by nlinarith [sq_nonneg (a 2)]) ?_
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]) (by norm_num)
  · intro a b h1 h2 ha s hs
    have := ha s hs
    rwa [h1, h2] at this
end static

end MO

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450310.main) := by
  intro H
  obtain ⟨A0, A1, B0, B1, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, ⟨T⟩⟩ := MO.spaces
  obtain ⟨ε, v, v1, h, h1, G⟩ := MO.exist_of_spaces T
  obtain ⟨hc, hconv, hint, hA, hb, hn⟩ := MO.body_static G
  obtain ⟨P, hP⟩ := MO.body_dyn G hc hb
  refine hn (H _ hc hconv hint ⟨P, fun e => ?_⟩)
  obtain ⟨ψ, hψ, h1, h2⟩ := MO.frame hc hA e
  obtain ⟨⟨t, ht⟩, hle⟩ := hP ψ hψ
  constructor
  · obtain ⟨p, hp⟩ := h2 t
    exact ⟨p, hp.trans ht⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨t, ht⟩ := h1 p
    rw [ht]; exact hle t
