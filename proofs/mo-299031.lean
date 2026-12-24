import OMAStatements.S_mo_299031
import Mathlib

/-!
# mo-299031: the statement is false for the intrinsic energy with circle target

This refutes the version with the tangential (intrinsic) bienergy for maps into the circle, `n = 1`.
The extrinsic energy and targets with `n ≥ 2` are not addressed.

For `u = exp (i θ)` the intrinsic bienergy is `∫ |Δθ|²`. With `z = x₀ + i x₁`, `N j = 2 ^ (j + 1)` and
`F₀ z = ∑ z ^ N j / (j + 1)` put `θ = c x₀ + δ (|x|² - 1) Re F₀(z)`, `c ∈ {0, 1}`. Then `Δθ = δ h` with
`h = Re (8 F₀ + 4 z F₀')` harmonic and square integrable.
* `BH.isMin`: `u` minimizes the intrinsic bienergy in its own trace class. For a competitor `v`, the
  difference of the tangential Laplacians is orthogonal to `Re z ^ N` (integration by parts against
  the harmonic conjugate; the Jacobian of a circle-valued map vanishes), hence to `h`.
* `BH.key_int`: if `Δ²u` is integrable, so is `|∇θ|⁴ - (Δθ)² - 2 |∇²θ|² - 4 ∇θ · ∇Δθ`.
* `BH.contra`: hence `∇θ · ∇h` is integrable for `c = 0, 1`, and so is the difference `∂₀h`;
  `BH.nonL1` shows that `∂₀h` is not integrable, by pairing with a bounded lacunary multiplier.
-/

section PartA

open OMA.S_mo_299031 MeasureTheory
open scoped ContDiff ENNReal

noncomputable section
namespace BH

section Calc
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev D (i : Fin 4) (f : Domain → V) : Domain → V := coordDeriv i f

def Sm (f : Domain → V) : Prop := ContDiffOn ℝ ∞ f ball

def Tst (f : Domain → V) : Prop := IsTest f

lemma ballOpen : IsOpen ball := Metric.isOpen_ball

lemma Sm.at {f : Domain → V} (h : Sm f) {x : Domain} (hx : x ∈ ball) : ContDiffAt ℝ ∞ f x :=
  h.contDiffAt (ballOpen.mem_nhds hx)

lemma Sm.da {f : Domain → V} (h : Sm f) {x : Domain} (hx : x ∈ ball) : DifferentiableAt ℝ f x :=
  (h.at hx).differentiableAt (by simp)

lemma Sm.D {f : Domain → V} (h : Sm f) (i : Fin 4) : Sm (D i f) := by
  have : ContDiffOn ℝ ∞ (fderiv ℝ f) ball := h.fderiv_of_isOpen ballOpen (by simp)
  exact this.clm_apply contDiffOn_const

lemma Sm.congr {f g : Domain → V} (h : Sm f) (e : ∀ x ∈ ball, g x = f x) : Sm g :=
  ContDiffOn.congr h e

lemma D_congr {f g : Domain → V} (e : ∀ x ∈ ball, f x = g x) (i : Fin 4) {x : Domain}
    (hx : x ∈ ball) : D i f x = D i g x := by
  have : f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem (ballOpen.mem_nhds hx) e
  simp only [D, coordDeriv, this.fderiv_eq]

lemma Sm.add {f g : Domain → V} (h : Sm f) (k : Sm g) : Sm (fun x => f x + g x) :=
  ContDiffOn.add h k
lemma Sm.sub {f g : Domain → V} (h : Sm f) (k : Sm g) : Sm (fun x => f x - g x) :=
  ContDiffOn.sub h k
lemma Sm.smul {f : Domain → ℝ} {g : Domain → V} (h : Sm f) (k : Sm g) : Sm (fun x => f x • g x) :=
  ContDiffOn.smul h k
lemma Sm.mul {f : Domain → ℝ} {g : Domain → ℝ} (h : Sm f) (k : Sm g) : Sm (fun x => f x * g x) :=
  ContDiffOn.mul h k
lemma Sm.neg {f : Domain → V} (h : Sm f) : Sm (fun x => - f x) := ContDiffOn.neg h
lemma Sm.const (c : V) : Sm (fun _ => c) := contDiffOn_const
lemma Sm.sum {ι : Type*} {s : Finset ι} {f : ι → Domain → V} (h : ∀ i ∈ s, Sm (f i)) :
    Sm (fun x => ∑ i ∈ s, f i x) := ContDiffOn.sum h

lemma D_add {f g : Domain → V} (h : Sm f) (k : Sm g) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (fun x => f x + g x) x = D i f x + D i g x := by
  simp only [D, coordDeriv, fderiv_fun_add (h.da hx) (k.da hx)]; rfl
lemma D_sub {f g : Domain → V} (h : Sm f) (k : Sm g) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (fun x => f x - g x) x = D i f x - D i g x := by
  simp only [D, coordDeriv, fderiv_fun_sub (h.da hx) (k.da hx)]; rfl
lemma D_neg {f : Domain → V} (i : Fin 4) {x : Domain} :
    D i (fun x => - f x) x = - D i f x := by
  simp only [D, coordDeriv, fderiv_fun_neg]; rfl
lemma D_smul {f : Domain → ℝ} {g : Domain → V} (h : Sm f) (k : Sm g) (i : Fin 4) {x : Domain}
    (hx : x ∈ ball) :
    D i (fun x => f x • g x) x = D i f x • g x + f x • D i g x := by
  simp only [D, coordDeriv, fderiv_fun_smul (h.da hx) (k.da hx)]
  simp [add_comm]
lemma D_mul {f g : Domain → ℝ} (h : Sm f) (k : Sm g) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (fun x => f x * g x) x = D i f x * g x + f x * D i g x := by
  simpa using D_smul h k i hx
lemma D_const (c : V) (i : Fin 4) {x : Domain} : D i (fun _ => c) x = 0 := by
  simp [D, coordDeriv]
lemma D_cmul {f : Domain → ℝ} (c : ℝ) (h : Sm f) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (fun x => c * f x) x = c * D i f x := by
  rw [D_mul (Sm.const c) h i hx, D_const]; ring
lemma D_sum {ι : Type*} {s : Finset ι} {f : ι → Domain → V} (h : ∀ i ∈ s, Sm (f i)) (j : Fin 4)
    {x : Domain} (hx : x ∈ ball) :
    D j (fun x => ∑ i ∈ s, f i x) x = ∑ i ∈ s, D j (f i) x := by
  simp only [D, coordDeriv]
  rw [fderiv_fun_sum (fun i hi => (h i hi).da hx)]; simp

lemma D_comm {f : Domain → V} (h : Sm f) (i j : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (D j f) x = D j (D i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have : ContDiffOn ℝ ∞ (fderiv ℝ f) ball := h.fderiv_of_isOpen ballOpen (by simp)
    exact (this.contDiffAt (ballOpen.mem_nhds hx)).differentiableAt (by simp)
  have hs : IsSymmSndFDerivAt ℝ f x :=
    (h.at hx).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  have key : ∀ a b : Fin 4, D a (D b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    simp only [D, coordDeriv]
    have := fderiv_clm_apply (𝕜 := ℝ) hd
      (differentiableAt_const (c := (EuclideanSpace.single b (1:ℝ) : Domain)))
    change fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x _ = _
    rw [this]; simp
  rw [key, key]; exact hs _ _

lemma Tst.sm {f : Domain → V} (h : Tst f) : Sm f := h.1.contDiffOn

/-- a function which is smooth on the ball and supported in a compact subset of it is a test. -/
lemma isTest_of {f : Domain → V} (h : Sm f) {K : Set Domain} (hK : IsCompact K) (hKb : K ⊆ ball)
    (h0 : ∀ x, x ∉ K → f x = 0) : Tst f := by
  have hs : tsupport f ⊆ K := closure_minimal (fun x hx => by
    by_contra hn; exact hx (h0 x hn)) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, HasCompactSupport.of_support_subset_isCompact hK
    (subset_closure.trans hs), hs.trans hKb⟩
  by_cases hx : x ∈ ball
  · exact h.at hx
  · have : f =ᶠ[nhds x] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hn => hx (hKb (hs hn))
    exact contDiffAt_const.congr_of_eventuallyEq this

lemma Tst.smul {t : Domain → ℝ} {f : Domain → V} (h : Tst t) (k : Sm f) :
    Tst (fun x => t x • f x) :=
  isTest_of (h.sm.smul k) h.2.1 h.2.2 fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]

lemma Tst.mul {t f : Domain → ℝ} (h : Tst t) (k : Sm f) : Tst (fun x => t x * f x) :=
  h.smul k

lemma Tst.zero {f : Domain → V} (h : Tst f) {x : Domain} (hx : x ∉ tsupport f) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport hx

lemma Tst.Dzero {f : Domain → V} (_ : Tst f) (i : Fin 4) {x : Domain} (hx : x ∉ tsupport f) :
    D i f x = 0 := by
  have : f =ᶠ[nhds x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  simp [D, coordDeriv, this.fderiv_eq]

lemma Tst.D {f : Domain → V} (h : Tst f) (i : Fin 4) : Tst (D i f) :=
  isTest_of (h.sm.D i) h.2.1 h.2.2 fun _ hx => Tst.Dzero h i hx

lemma Tst.integrable {f : Domain → V} (h : Tst f) : Integrable f dx :=
  (h.1.continuous.integrable_of_hasCompactSupport h.2.1).restrict

lemma Tst.memLp {f : Domain → V} (h : Tst f) (p : ℝ≥0∞) : MemLp f p dx :=
  (h.1.continuous.memLp_of_hasCompactSupport h.2.1).restrict _

lemma int_dx {f : Domain → V} (h0 : ∀ x, x ∉ ball → f x = 0) : ∫ x, f x ∂dx = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero h0

lemma int_D {f : Domain → V} (h : Tst f) (i : Fin 4) : ∫ x, D i f x ∂dx = 0 := by
  rw [int_dx fun x hx => Tst.Dzero h i fun hn => hx (h.2.2 hn)]
  have hi : Integrable (D i f) :=
    (Tst.D h i).1.continuous.integrable_of_hasCompactSupport (Tst.D h i).2.1
  have hf : Integrable f := h.1.continuous.integrable_of_hasCompactSupport h.2.1
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure Domain))
    (f := fun _ : Domain => (1:ℝ)) (f' := fun _ => 0) (g := f) (g' := D i f)
    (v := EuclideanSpace.single i 1) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (by simp) (by simpa using hi) (by simpa using hf)
    (fun x _ => by simpa using (hasFDerivAt_const (1:ℝ) x).hasLineDerivAt (EuclideanSpace.single i (1:ℝ)))
    (fun x _ => ((h.1.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _)
  simpa using this

lemma ibp {t : Domain → ℝ} {f : Domain → V} (h : Tst t) (k : Sm f) (i : Fin 4) :
    ∫ x, D i t x • f x ∂dx = - ∫ x, t x • D i f x ∂dx := by
  have h1 := int_D (h.smul k) i
  have h2 : ∫ x, D i (fun x => t x • f x) x ∂dx = ∫ x, (D i t x • f x + t x • D i f x) ∂dx :=
    setIntegral_congr_fun ballOpen.measurableSet fun x hx => D_smul h.sm k i hx
  rw [h2, integral_add ((Tst.D h i).smul k).integrable (h.smul (k.D i)).integrable] at h1
  exact eq_neg_of_add_eq_zero_left h1

lemma Sm.aesm [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {f : Domain → V} (h : Sm f) : AEStronglyMeasurable f dx :=
  (ContDiffOn.continuousOn h).aestronglyMeasurable ballOpen.measurableSet

lemma ae_zero [CompleteSpace V] {f : Domain → V} (hf : Integrable f dx)
    (h : ∀ t : Domain → ℝ, Tst t → ∫ x, t x • f x ∂dx = 0) : ∀ᵐ x ∂dx, f x = 0 := by
  have := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure Domain))
    ballOpen (f := f) (IntegrableOn.locallyIntegrableOn hf) (fun g h1 h2 h3 => by
      rw [← int_dx fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun hn => hx (h3 hn)]]
      exact h g ⟨h1, h2, h3⟩)
  exact (ae_restrict_iff' ballOpen.measurableSet).2 this

end Calc
end BH

end

end PartA

section PartB

open OMA.S_mo_299031 MeasureTheory Filter
open scoped ContDiff ENNReal Topology

noncomputable section
namespace BH

/-! ### L² limits -/

lemma cs {f g : Domain → ℝ} (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) :
    ∫ x, |f x| * |g x| ∂dx ≤ √(∫ x, f x ^ 2 ∂dx) * √(∫ x, g x ^ 2 ∂dx) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := dx) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun x => |f x|) (g := fun x => |g x|)
    (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x => abs_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  simpa [Real.sqrt_eq_rpow] using this

lemma mulInt {p f g : Domain → ℝ} (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) {C : ℝ}
    (hp : AEStronglyMeasurable p dx) (hC : ∀ x ∈ ball, |p x| ≤ C) :
    Integrable (fun x => p x * (f x * g x)) dx :=
  (hf.integrable_mul hg).bdd_mul hp (ae_restrict_of_forall_mem ballOpen.measurableSet hC)

lemma lim2 {p a b : Domain → ℝ} {a' b' : ℕ → Domain → ℝ} {C : ℝ}
    (hp : AEStronglyMeasurable p dx) (hC : ∀ x ∈ ball, |p x| ≤ C)
    (ha : MemLp a 2 dx) (hb : MemLp b 2 dx) (ha' : ∀ m, MemLp (a' m) 2 dx)
    (hb' : ∀ m, MemLp (b' m) 2 dx)
    (hA : Tendsto (fun m => ∫ x, (a' m x - a x) ^ 2 ∂dx) atTop (𝓝 0))
    (hB : Tendsto (fun m => ∫ x, (b' m x - b x) ^ 2 ∂dx) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, p x * (a' m x * b' m x) ∂dx) atTop (𝓝 (∫ x, p x * (a x * b x) ∂dx)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp [ball]))
  have sA : Tendsto (fun m => √(∫ x, (a' m x - a x) ^ 2 ∂dx)) atTop (𝓝 0) := by
    simpa using hA.sqrt
  have sB : Tendsto (fun m => √(∫ x, (b' m x - b x) ^ 2 ∂dx)) atTop (𝓝 0) := by
    simpa using hB.sqrt
  set α := √(∫ x, a x ^ 2 ∂dx)
  set β := √(∫ x, b x ^ 2 ∂dx)
  have lim : Tendsto (fun m => C * (√(∫ x, (a' m x - a x) ^ 2 ∂dx) * √(∫ x, (b' m x - b x) ^ 2 ∂dx)
      + α * √(∫ x, (b' m x - b x) ^ 2 ∂dx) + √(∫ x, (a' m x - a x) ^ 2 ∂dx) * β)) atTop (𝓝 0) := by
    have := (((sA.mul sB).add (sB.const_mul α)).add (sA.mul_const β)).const_mul C
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) lim
  have hda : MemLp (fun x => a' m x - a x) 2 dx := (ha' m).sub ha
  have hdb : MemLp (fun x => b' m x - b x) 2 dx := (hb' m).sub hb
  rw [← integral_sub (mulInt (ha' m) (hb' m) hp hC) (mulInt ha hb hp hC)]
  have i1 : Integrable (fun x => |a' m x - a x| * |b' m x - b x|) dx := hda.abs.integrable_mul hdb.abs
  have i2 : Integrable (fun x => |a x| * |b' m x - b x|) dx := ha.abs.integrable_mul hdb.abs
  have i3 : Integrable (fun x => |a' m x - a x| * |b x|) dx := hda.abs.integrable_mul hb.abs
  calc _ ≤ ∫ x, C * (|a' m x - a x| * |b' m x - b x| + |a x| * |b' m x - b x|
        + |a' m x - a x| * |b x|) ∂dx := by
        refine norm_integral_le_of_norm_le (((i1.add i2).add i3).const_mul C)
          (ae_restrict_of_forall_mem ballOpen.measurableSet fun x hx => ?_)
        rw [← mul_sub, norm_mul]
        refine mul_le_mul (hC x hx) ?_ (norm_nonneg _) hC0
        rw [← abs_mul, ← abs_mul, ← abs_mul, Real.norm_eq_abs]
        have : a' m x * b' m x - a x * b x = (a' m x - a x) * (b' m x - b x)
          + a x * (b' m x - b x) + (a' m x - a x) * b x := by ring
        rw [this]; exact abs_add_three _ _ _
    _ = C * ((∫ x, |a' m x - a x| * |b' m x - b x| ∂dx) + (∫ x, |a x| * |b' m x - b x| ∂dx)
        + ∫ x, |a' m x - a x| * |b x| ∂dx) := by
        have i12 : Integrable (fun x => |a' m x - a x| * |b' m x - b x| + |a x| * |b' m x - b x|) dx :=
          i1.add i2
        rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        exact add_le_add (add_le_add (cs hda hdb) (cs ha hdb)) (cs hda hb)

/-! ### components -/

abbrev T1 := Target 1

def pr (c : Fin 2) : T1 →L[ℝ] ℝ := EuclideanSpace.proj c

lemma Sm.comp1 {f : Domain → T1} (h : Sm f) (c : Fin 2) : Sm (fun x => f x c) :=
  (pr c).contDiff.comp_contDiffOn h

lemma D_comp {f : Domain → T1} (h : Sm f) (c : Fin 2) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (fun x => f x c) x = D i f x c := by
  have := ((pr c).hasFDerivAt.comp x
    (h.da hx).hasFDerivAt).fderiv
  change fderiv ℝ ((pr c) ∘ f) x _ = _
  rw [this]; rfl

lemma D_comp2 {f : Domain → T1} (h : Sm f) (c : Fin 2) (i j : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (D j (fun x => f x c)) x = D i (D j f) x c := by
  rw [← D_comp (h.D j) c i hx]
  exact D_congr (fun y hy => D_comp h c j hy) i hx

def om (a b : T1) : ℝ := a 0 * b 1 - a 1 * b 0

/-- divergence identity, for scalar components -/
lemma div_id {a b a0 b0 p q : Domain → ℝ} (ha : Sm a) (hb : Sm b) (ha0 : Sm a0) (hb0 : Sm b0)
    (hp : Sm p) (hq : Sm q) {K : Set Domain} (hK : IsCompact K) (hKb : K ⊆ ball)
    (ea : ∀ x, x ∉ K → a x = a0 x ∧ b x = b0 x)
    (eD : ∀ x, x ∉ K → ∀ i, D i a x = D i a0 x ∧ D i b x = D i b0 x)
    (c1 : ∀ x ∈ ball, D 0 p x = D 1 q x) (c2 : ∀ x ∈ ball, D 1 p x = - D 0 q x)
    (c3 : ∀ x ∈ ball, D 2 p x = 0) (c4 : ∀ x ∈ ball, D 3 p x = 0) :
    ∫ x, (p x * ((a x * (∑ i, D i (D i b) x) - b x * ∑ i, D i (D i a) x)
        - (a0 x * (∑ i, D i (D i b0) x) - b0 x * ∑ i, D i (D i a0) x))
      + 2 * (q x * ((D 0 a x * D 1 b x - D 0 b x * D 1 a x)
        - (D 0 a0 x * D 1 b0 x - D 0 b0 x * D 1 a0 x)))) ∂dx = 0 := by
  set X : Fin 4 → Domain → ℝ := fun k x =>
    (a x * D k b x - b x * D k a x) - (a0 x * D k b0 x - b0 x * D k a0 x) with hX
  have sX : ∀ k, Sm (X k) := fun k =>
    ((ha.mul (hb.D k)).sub (hb.mul (ha.D k))).sub ((ha0.mul (hb0.D k)).sub (hb0.mul (ha0.D k)))
  have zX : ∀ k x, x ∉ K → X k x = 0 := fun k x hx => by
    simp only [hX, (ea x hx).1, (ea x hx).2, (eD x hx k).1, (eD x hx k).2, sub_self]
  have tX : ∀ k, Tst (X k) := fun k => isTest_of (sX k) hK hKb (zX k)
  have dX : ∀ k j, ∀ x ∈ ball, D j (X k) x =
      ((D j a x * D k b x + a x * D j (D k b) x) - (D j b x * D k a x + b x * D j (D k a) x))
      - ((D j a0 x * D k b0 x + a0 x * D j (D k b0) x)
        - (D j b0 x * D k a0 x + b0 x * D j (D k a0) x)) := fun k j x hx => by
    simp only [hX]
    rw [D_sub ((ha.mul (hb.D k)).sub (hb.mul (ha.D k)))
      ((ha0.mul (hb0.D k)).sub (hb0.mul (ha0.D k))) j hx,
      D_sub (ha.mul (hb.D k)) (hb.mul (ha.D k)) j hx,
      D_sub (ha0.mul (hb0.D k)) (hb0.mul (ha0.D k)) j hx,
      D_mul ha (hb.D k) j hx, D_mul hb (ha.D k) j hx, D_mul ha0 (hb0.D k) j hx,
      D_mul hb0 (ha0.D k) j hx]
  have tP : ∀ k, Tst (fun x => X k x * p x) := fun k => (tX k).mul hp
  have tQ : ∀ k, Tst (fun x => X k x * q x) := fun k => (tX k).mul hq
  have e : ∀ x ∈ ball, (p x * ((a x * (∑ i, D i (D i b) x) - b x * ∑ i, D i (D i a) x)
        - (a0 x * (∑ i, D i (D i b0) x) - b0 x * ∑ i, D i (D i a0) x))
      + 2 * (q x * ((D 0 a x * D 1 b x - D 0 b x * D 1 a x)
        - (D 0 a0 x * D 1 b0 x - D 0 b0 x * D 1 a0 x)))) =
      (∑ k, D k (fun x => X k x * p x) x) - D 1 (fun x => X 0 x * q x) x
        + D 0 (fun x => X 1 x * q x) x := fun x hx => by
    rw [D_mul (sX 0) hq 1 hx, D_mul (sX 1) hq 0 hx]
    simp only [Fin.sum_univ_four, D_mul (sX _) hp _ hx, dX _ _ x hx, c1 x hx, c2 x hx, c3 x hx,
      c4 x hx]
    rw [D_comm ha 1 0 hx, D_comm hb 1 0 hx, D_comm ha0 1 0 hx, D_comm hb0 1 0 hx]
    simp only [hX]
    ring
  rw [setIntegral_congr_fun ballOpen.measurableSet e, integral_add, integral_sub, integral_finsetSum]
  · simp [int_D (tP _), int_D (tQ _)]
  · exact fun k _ => ((tP k).D k).integrable
  · exact integrable_finsetSum _ fun k _ => ((tP k).D k).integrable
  · exact ((tQ 0).D 1).integrable
  · exact (integrable_finsetSum _ fun k _ => ((tP k).D k).integrable).sub ((tQ 0).D 1).integrable
  · exact ((tQ 1).D 0).integrable

end BH

end

end PartB

section PartC

open OMA.S_mo_299031 MeasureTheory Filter
open scoped ContDiff ENNReal Topology

noncomputable section
namespace BH

lemma comp_sq_le (y : T1) (c : Fin 2) : (y c) ^ 2 ≤ ‖y‖ ^ 2 := by
  have := EuclideanSpace.norm_sq_eq y
  rw [this, Fin.sum_univ_two]
  fin_cases c <;> simp <;> positivity

lemma _root_.MeasureTheory.MemLp.cp {f : Domain → T1} {p : ℝ≥0∞} (h : MemLp f p dx) (c : Fin 2) :
    MemLp (fun x => f x c) p dx := (pr c).comp_memLp' h

lemma seqlim {F : ℕ → Domain → T1} (hF : ∀ m, MemLp (F m) 2 dx)
    (h : ∀ m : ℕ, ∫ x, ‖F m x‖ ^ 2 ∂dx < 1 / ((m : ℝ) + 1)) (c : Fin 2) :
    Tendsto (fun m => ∫ x, (F m x c) ^ 2 ∂dx) atTop (𝓝 0) := by
  refine squeeze_zero (fun m => integral_nonneg fun x => sq_nonneg _) (fun m => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine (integral_mono ((hF m).cp c).integrable_sq (hF m).norm.integrable_sq ?_).trans (h m).le
  exact fun x => comp_sq_le _ c

/-- smooth map `U` into the circle, seen as a Sobolev map -/
structure SmU (U : Domain → T1) (u : SobolevMap 1) : Prop where
  sm : Sm U
  one : ∀ x ∈ ball, U x 0 ^ 2 + U x 1 ^ 2 = 1
  val : u.value = U
  gr : ∀ i, u.grad i = D i U
  he : ∀ i j, u.hess i j = D i (D j U)

/-- smooth approximation of a competitor -/
structure App (U : Domain → T1) (v : SobolevMap 1) (w : ℕ → Domain → T1) : Prop where
  t : ∀ m, Tst (w m)
  v0 : ∀ c, Tendsto (fun m => ∫ x, ((U x c + w m x c) - v.value x c) ^ 2 ∂dx) atTop (𝓝 0)
  v1 : ∀ i c, Tendsto (fun m => ∫ x, ((D i U x c + D i (w m) x c) - v.grad i x c) ^ 2 ∂dx)
    atTop (𝓝 0)
  v2 : ∀ i j c, Tendsto (fun m => ∫ x, ((D i (D j U) x c + D i (D j (w m)) x c)
    - v.hess i j x c) ^ 2 ∂dx) atTop (𝓝 0)

lemma exists_app {U : Domain → T1} {u v : SobolevMap 1} (hU : SmU U u) (h : SameTrace v u) :
    ∃ w, App U v w := by
  have h' : ∀ m : ℕ, ∃ w : Domain → T1, IsTest w ∧
    (∫ x, ‖v.value x - u.value x - w x‖ ^ 2 ∂dx) +
    (∑ i : Fin 4, ∫ x, ‖v.grad i x - u.grad i x - coordDeriv i w x‖ ^ 2 ∂dx) +
    (∑ i : Fin 4, ∑ j : Fin 4,
      ∫ x, ‖v.hess i j x - u.hess i j x - coordDeriv i (coordDeriv j w) x‖ ^ 2 ∂dx)
      < 1 / ((m : ℝ) + 1) := fun m => h _ (by positivity)
  choose w hw hs using h'
  have ht : ∀ m, Tst (w m) := hw
  have n0 : ∀ m, 0 ≤ ∫ x, ‖v.value x - u.value x - w m x‖ ^ 2 ∂dx := fun m =>
    integral_nonneg fun x => sq_nonneg _
  have n1 : ∀ m i, 0 ≤ ∫ x, ‖v.grad i x - u.grad i x - coordDeriv i (w m) x‖ ^ 2 ∂dx := fun m i =>
    integral_nonneg fun x => sq_nonneg _
  have n2 : ∀ m i j, 0 ≤ ∫ x, ‖v.hess i j x - u.hess i j x
      - coordDeriv i (coordDeriv j (w m)) x‖ ^ 2 ∂dx := fun m i j =>
    integral_nonneg fun x => sq_nonneg _
  have m1 : ∀ m, 0 ≤ ∑ i, ∫ x, ‖v.grad i x - u.grad i x - coordDeriv i (w m) x‖ ^ 2 ∂dx := fun m =>
    Finset.sum_nonneg fun i _ => n1 m i
  have m2 : ∀ m, 0 ≤ ∑ i, ∑ j, ∫ x, ‖v.hess i j x - u.hess i j x
      - coordDeriv i (coordDeriv j (w m)) x‖ ^ 2 ∂dx := fun m =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => n2 m i j
  refine ⟨w, ht, fun c => ?_, fun i c => ?_, fun i j c => ?_⟩
  · have := seqlim (F := fun m x => v.value x - u.value x - w m x)
      (fun m => (v.value_mem.sub u.value_mem).sub ((ht m).memLp 2))
      (fun m => by linarith [hs m, m1 m, m2 m]) c
    refine this.congr fun m => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hU.val, PiLp.sub_apply]; ring
  · have := seqlim (F := fun m x => v.grad i x - u.grad i x - coordDeriv i (w m) x)
      (fun m => ((v.grad_mem i).sub (u.grad_mem i)).sub (((ht m).D i).memLp 2))
      (fun m => by
        have := Finset.single_le_sum (fun i _ => n1 m i) (Finset.mem_univ i)
        linarith [hs m, n0 m, m2 m]) c
    refine this.congr fun m => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hU.gr, PiLp.sub_apply, D]; ring
  · have := seqlim (F := fun m x => v.hess i j x - u.hess i j x
        - coordDeriv i (coordDeriv j (w m)) x)
      (fun m => ((v.hess_mem i j).sub (u.hess_mem i j)).sub ((((ht m).D j).D i).memLp 2))
      (fun m => by
        have h1 := Finset.single_le_sum (fun j _ => n2 m i j) (Finset.mem_univ j)
        have h2 := Finset.single_le_sum (s := Finset.univ) (fun i _ =>
          Finset.sum_nonneg (s := Finset.univ) fun j _ => n2 m i j)
          (Finset.mem_univ i)
        linarith [hs m, n0 m, m1 m]) c
    refine this.congr fun m => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hU.he, PiLp.sub_apply, D]; ring

variable {U : Domain → T1} {u v : SobolevMap 1} {w : ℕ → Domain → T1}

lemma SmU.m0 (h : SmU U u) : MemLp U 2 dx := h.val ▸ u.value_mem
lemma SmU.m1 (h : SmU U u) (i) : MemLp (D i U) 2 dx := h.gr i ▸ u.grad_mem i
lemma SmU.m2 (h : SmU U u) (i j) : MemLp (D i (D j U)) 2 dx := h.he i j ▸ u.hess_mem i j

/-- bounded weights: smooth functions with a bound on the ball -/
structure Wt (p : Domain → ℝ) : Prop where
  sm : Sm p
  bd : ∃ C, ∀ x ∈ ball, |p x| ≤ C

lemma Tst.wt {t : Domain → ℝ} (h : Tst t) : Wt t :=
  ⟨h.sm, by
    obtain ⟨C, hC⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
    exact ⟨C, fun x _ => hC x⟩⟩

lemma App.l00 (hU : SmU U u) (h : App U v w) {p : Domain → ℝ} (hp : Wt p) (c d : Fin 2) :
    Tendsto (fun m => ∫ x, p x * ((U x c + w m x c) * (U x d + w m x d)) ∂dx) atTop
      (𝓝 (∫ x, p x * (v.value x c * v.value x d) ∂dx)) := by
  obtain ⟨C, hC⟩ := hp.bd
  exact lim2 hp.sm.aesm hC (v.value_mem.cp c) (v.value_mem.cp d)
    (fun m => (hU.m0.cp c).add (((h.t m).memLp 2).cp c))
    (fun m => (hU.m0.cp d).add (((h.t m).memLp 2).cp d)) (h.v0 c) (h.v0 d)

lemma App.l01 (hU : SmU U u) (h : App U v w) {p : Domain → ℝ} (hp : Wt p) (c d : Fin 2) (i) :
    Tendsto (fun m => ∫ x, p x * ((U x c + w m x c) * (D i U x d + D i (w m) x d)) ∂dx) atTop
      (𝓝 (∫ x, p x * (v.value x c * v.grad i x d) ∂dx)) := by
  obtain ⟨C, hC⟩ := hp.bd
  exact lim2 hp.sm.aesm hC (v.value_mem.cp c) ((v.grad_mem i).cp d)
    (fun m => (hU.m0.cp c).add (((h.t m).memLp 2).cp c))
    (fun m => ((hU.m1 i).cp d).add ((((h.t m).D i).memLp 2).cp d)) (h.v0 c) (h.v1 i d)

lemma App.l11 (hU : SmU U u) (h : App U v w) {p : Domain → ℝ} (hp : Wt p) (c d : Fin 2) (i j) :
    Tendsto (fun m => ∫ x, p x * ((D i U x c + D i (w m) x c) * (D j U x d + D j (w m) x d)) ∂dx)
      atTop (𝓝 (∫ x, p x * (v.grad i x c * v.grad j x d) ∂dx)) := by
  obtain ⟨C, hC⟩ := hp.bd
  exact lim2 hp.sm.aesm hC ((v.grad_mem i).cp c) ((v.grad_mem j).cp d)
    (fun m => ((hU.m1 i).cp c).add ((((h.t m).D i).memLp 2).cp c))
    (fun m => ((hU.m1 j).cp d).add ((((h.t m).D j).memLp 2).cp d)) (h.v1 i c) (h.v1 j d)

lemma App.l02 (hU : SmU U u) (h : App U v w) {p : Domain → ℝ} (hp : Wt p) (c d : Fin 2) (i) :
    Tendsto (fun m => ∫ x, p x * ((U x c + w m x c) * (D i (D i U) x d + D i (D i (w m)) x d)) ∂dx)
      atTop (𝓝 (∫ x, p x * (v.value x c * v.hess i i x d) ∂dx)) := by
  obtain ⟨C, hC⟩ := hp.bd
  exact lim2 hp.sm.aesm hC (v.value_mem.cp c) ((v.hess_mem i i).cp d)
    (fun m => (hU.m0.cp c).add (((h.t m).memLp 2).cp c))
    (fun m => ((hU.m2 i i).cp d).add (((((h.t m).D i).D i).memLp 2).cp d)) (h.v0 c) (h.v2 i i d)

end BH

end

end PartC

section PartE

open OMA.S_mo_299031 MeasureTheory Filter
open scoped ContDiff ENNReal Topology

noncomputable section
namespace BH

instance finDx : IsFiniteMeasure dx := ⟨by
  simpa [dx, ball] using measure_ball_lt_top (μ := (volume : Measure Domain)) (x := 0) (r := 1)⟩

variable {U : Domain → T1} {u v : SobolevMap 1} {w : ℕ → Domain → T1}

lemma Wt.mul {p q : Domain → ℝ} (hp : Wt p) (hq : Wt q) : Wt (fun x => p x * q x) := by
  obtain ⟨C, hC⟩ := hp.bd
  obtain ⟨E, hE⟩ := hq.bd
  refine ⟨hp.sm.mul hq.sm, C * E, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x hx) (hE x hx) (abs_nonneg _) ((abs_nonneg _).trans (hC x hx))

lemma Wt.int {p f g : Domain → ℝ} (hp : Wt p) (hf : MemLp f 2 dx) (hg : MemLp g 2 dx) :
    Integrable (fun x => p x * (f x * g x)) dx := by
  obtain ⟨C, hC⟩ := hp.bd
  exact mulInt hf hg hp.sm.aesm hC

lemma sph (v : SobolevMap 1) : ∀ᵐ x ∂dx, v.value x 0 ^ 2 + v.value x 1 ^ 2 = 1 := by
  filter_upwards [v.sphere] with x hx
  have := EuclideanSpace.norm_sq_eq (v.value x)
  rw [hx, Fin.sum_univ_two] at this
  simpa using this.symm

/-- the gradient of a circle-valued Sobolev map is tangential -/
lemma tang (hU : SmU U u) (h : App U v w) (i : Fin 4) :
    ∀ᵐ x ∂dx, v.value x 0 * v.grad i x 0 + v.value x 1 * v.grad i x 1 = 0 := by
  refine ae_zero (((v.value_mem.cp 0).integrable_mul ((v.grad_mem i).cp 0)).add
    ((v.value_mem.cp 1).integrable_mul ((v.grad_mem i).cp 1))) fun t ht => ?_
  have hwt := Tst.wt ht
  have hwd := Tst.wt (Tst.D ht i)
  have L := ((h.l01 hU hwt 0 0 i).add (h.l01 hU hwt 1 1 i)).const_mul 2
  have R := (h.l00 hU hwd 0 0).add (h.l00 hU hwd 1 1)
  have key : ∀ m, 2 * (∫ x, t x * ((U x 0 + w m x 0) * (D i U x 0 + D i (w m) x 0)) ∂dx
      + ∫ x, t x * ((U x 1 + w m x 1) * (D i U x 1 + D i (w m) x 1)) ∂dx)
      = - (∫ x, D i t x * ((U x 0 + w m x 0) * (U x 0 + w m x 0)) ∂dx
      + ∫ x, D i t x * ((U x 1 + w m x 1) * (U x 1 + w m x 1)) ∂dx) := fun m => by
    have one : ∀ c : Fin 2, ∫ x, D i t x * ((U x c + w m x c) * (U x c + w m x c)) ∂dx
        = - (2 * ∫ x, t x * ((U x c + w m x c) * (D i U x c + D i (w m) x c)) ∂dx) := fun c => by
      have s1 : Sm (fun x => U x c + w m x c) := (hU.sm.comp1 c).add ((h.t m).sm.comp1 c)
      have := ibp ht (s1.mul s1) i
      simp only [smul_eq_mul] at this
      rw [this, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun ballOpen.measurableSet fun x hx => ?_
      simp only
      rw [D_mul s1 s1 i hx, D_add (hU.sm.comp1 c) ((h.t m).sm.comp1 c) i hx, D_comp hU.sm c i hx,
        D_comp (h.t m).sm c i hx]
      ring
    rw [one 0, one 1]; ring
  have e := tendsto_nhds_unique (L.congr key) R.neg
  have z : ∫ x, D i t x * (v.value x 0 * v.value x 0) ∂dx
      + ∫ x, D i t x * (v.value x 1 * v.value x 1) ∂dx = 0 := by
    rw [← integral_add (hwd.int (v.value_mem.cp 0) (v.value_mem.cp 0))
      (hwd.int (v.value_mem.cp 1) (v.value_mem.cp 1)), ← int_D ht i]
    refine integral_congr_ae ?_
    filter_upwards [sph v] with x hx
    linear_combination (D i t x) * hx
  rw [z, neg_zero] at e
  rw [← integral_add (hwt.int (v.value_mem.cp 0) ((v.grad_mem i).cp 0))
      (hwt.int (v.value_mem.cp 1) ((v.grad_mem i).cp 1))] at e
  simp only [smul_eq_mul, mul_add]
  linarith

/-- tangential Laplacian of a Sobolev map into the circle (signed) -/
def TL (v : SobolevMap 1) (x : Domain) : ℝ :=
  v.value x 0 * (∑ i, v.hess i i x 1) - v.value x 1 * ∑ i, v.hess i i x 0

/-- pairs `p, q` of harmonic conjugates in the first two variables -/
structure Conj (p q : Domain → ℝ) : Prop where
  wp : Wt p
  wq : Wt q
  c1 : ∀ x ∈ ball, D 0 p x = D 1 q x
  c2 : ∀ x ∈ ball, D 1 p x = - D 0 q x
  c3 : ∀ x ∈ ball, D 2 p x = 0
  c4 : ∀ x ∈ ball, D 3 p x = 0

lemma om_zero {a b c d e f : ℝ} (h : a ^ 2 + b ^ 2 = 1) (h1 : a * c + b * d = 0)
    (h2 : a * e + b * f = 0) : c * f - d * e = 0 := by
  linear_combination (-(c * f - d * e)) * h + (a * f - b * e) * h1 + (b * c - a * d) * h2

lemma smooth_tang (hU : SmU U u) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    U x 0 * D i U x 0 + U x 1 * D i U x 1 = 0 := by
  have s := hU.sm.comp1
  have h1 : D i (fun x => U x 0 * U x 0 + U x 1 * U x 1) x = 0 := by
    rw [D_congr (g := fun _ => (1:ℝ)) (fun y hy => by rw [← hU.one y hy]; ring) i hx, D_const]
  rw [D_add ((s 0).mul (s 0)) ((s 1).mul (s 1)) i hx, D_mul (s 0) (s 0) i hx,
    D_mul (s 1) (s 1) i hx, D_comp hU.sm 0 i hx, D_comp hU.sm 1 i hx] at h1
  linarith

lemma sum_sub_int {f g : Fin 4 → Domain → ℝ} (hf : ∀ i, Integrable (f i) dx)
    (hg : ∀ i, Integrable (g i) dx) :
    ∑ i, (∫ x, f i x ∂dx - ∫ x, g i x ∂dx) = ∫ x, ∑ i, (f i x - g i x) ∂dx := by
  have h : ∀ i, Integrable (fun x => f i x - g i x) dx := fun i => (hf i).sub (hg i)
  rw [integral_finsetSum _ fun i _ => h i]
  exact Finset.sum_congr rfl fun i _ => (integral_sub (hf i) (hg i)).symm

lemma ortho (hU : SmU U u) (h : App U v w) {p q : Domain → ℝ} (hpq : Conj p q) :
    ∫ x, p x * TL v x ∂dx = ∫ x, p x * TL u x ∂dx := by
  have hp := hpq.wp
  have hq := hpq.wq
  have Iv : ∀ i, ∀ c d : Fin 2, ∀ v : SobolevMap 1,
      Integrable (fun x => p x * (v.value x c * v.hess i i x d)) dx := fun i c d v =>
    hp.int (v.value_mem.cp c) ((v.hess_mem i i).cp d)
  have split : ∀ v : SobolevMap 1, ∫ x, p x * TL v x ∂dx =
      ∑ i, (∫ x, p x * (v.value x 0 * v.hess i i x 1) ∂dx
        - ∫ x, p x * (v.value x 1 * v.hess i i x 0) ∂dx) := fun v => by
    rw [sum_sub_int (fun i => Iv i 0 1 v) (fun i => Iv i 1 0 v)]
    congr 1; ext x
    simp only [TL, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  have L : Tendsto (fun m => ∑ i,
      (∫ x, p x * ((U x 0 + w m x 0) * (D i (D i U) x 1 + D i (D i (w m)) x 1)) ∂dx
        - ∫ x, p x * ((U x 1 + w m x 1) * (D i (D i U) x 0 + D i (D i (w m)) x 0)) ∂dx)) atTop
      (𝓝 (∫ x, p x * TL v x ∂dx)) := by
    rw [split v]
    exact tendsto_finsetSum _ fun i _ => (h.l02 hU hp 0 1 i).sub (h.l02 hU hp 1 0 i)
  have R : Tendsto (fun m =>
      (∫ x, q x * ((D 0 U x 0 + D 0 (w m) x 0) * (D 1 U x 1 + D 1 (w m) x 1)) ∂dx
        - ∫ x, q x * ((D 0 U x 1 + D 0 (w m) x 1) * (D 1 U x 0 + D 1 (w m) x 0)) ∂dx)) atTop
      (𝓝 0) := by
    have := (h.l11 hU hq 0 1 0 1).sub (h.l11 hU hq 1 0 0 1)
    convert this using 2
    rw [← integral_sub (hq.int ((v.grad_mem 0).cp 0) ((v.grad_mem 1).cp 1))
      (hq.int ((v.grad_mem 0).cp 1) ((v.grad_mem 1).cp 0)), eq_comm]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [sph v, tang hU h 0, tang hU h 1] with x h1 h2 h3
    have := om_zero h1 h2 h3
    simp only [Pi.zero_apply]
    linear_combination (q x) * this
  have key : ∀ m, (∑ i,
      (∫ x, p x * ((U x 0 + w m x 0) * (D i (D i U) x 1 + D i (D i (w m)) x 1)) ∂dx
        - ∫ x, p x * ((U x 1 + w m x 1) * (D i (D i U) x 0 + D i (D i (w m)) x 0)) ∂dx))
      = ∫ x, p x * TL u x ∂dx - 2 * 
      (∫ x, q x * ((D 0 U x 0 + D 0 (w m) x 0) * (D 1 U x 1 + D 1 (w m) x 1)) ∂dx
        - ∫ x, q x * ((D 0 U x 1 + D 0 (w m) x 1) * (D 1 U x 0 + D 1 (w m) x 0)) ∂dx) := fun m => by
    have tw := h.t m
    have g0 : ∀ c, MemLp (fun x => U x c + w m x c) 2 dx := fun c =>
      (hU.m0.cp c).add ((tw.memLp 2).cp c)
    have g1 : ∀ i c, MemLp (fun x => D i U x c + D i (w m) x c) 2 dx := fun i c =>
      ((hU.m1 i).cp c).add (((tw.D i).memLp 2).cp c)
    have g2 : ∀ i c, MemLp (fun x => D i (D i U) x c + D i (D i (w m)) x c) 2 dx := fun i c =>
      ((hU.m2 i i).cp c).add ((((tw.D i).D i).memLp 2).cp c)
    have s : ∀ c, Sm (fun x => U x c) := hU.sm.comp1
    have sw : ∀ c, Sm (fun x => U x c + w m x c) := fun c => (s c).add (tw.sm.comp1 c)
    have e1 : ∀ c i, ∀ x ∈ ball, D i (fun x => U x c + w m x c) x = D i U x c + D i (w m) x c :=
      fun c i x hx => by
        rw [D_add (s c) (tw.sm.comp1 c) i hx, D_comp hU.sm c i hx, D_comp tw.sm c i hx]
    have e2 : ∀ c i, ∀ x ∈ ball, D i (D i (fun x => U x c + w m x c)) x
        = D i (D i U) x c + D i (D i (w m)) x c := fun c i x hx => by
      rw [D_congr (e1 c i) i hx, D_add ((hU.sm.D i).comp1 c) ((tw.sm.D i).comp1 c) i hx,
        D_comp (hU.sm.D i) c i hx, D_comp (tw.sm.D i) c i hx]
    have ez : ∀ x, x ∉ tsupport (w m) → ∀ c, (fun y => U y c + w m y c) =ᶠ[𝓝 x] fun y => U y c :=
      fun x hx c => by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [hy]
    have id := div_id (sw 0) (sw 1) (s 0) (s 1) hp.sm hq.sm tw.2.1 tw.2.2
      (fun x hx => ⟨(ez x hx 0).eq_of_nhds, (ez x hx 1).eq_of_nhds⟩)
      (fun x hx i => ⟨by simp only [D, coordDeriv, (ez x hx 0).fderiv_eq],
        by simp only [D, coordDeriv, (ez x hx 1).fderiv_eq]⟩) hpq.c1 hpq.c2 hpq.c3 hpq.c4
    rw [sum_sub_int (fun i => hp.int (g0 0) (g2 i 1)) (fun i => hp.int (g0 1) (g2 i 0)),
      ← integral_sub (hq.int (g1 0 0) (g1 1 1)) (hq.int (g1 0 1) (g1 1 0))]
    have I1 : Integrable (fun x => ∑ i,
        (p x * ((U x 0 + w m x 0) * (D i (D i U) x 1 + D i (D i (w m)) x 1))
        - p x * ((U x 1 + w m x 1) * (D i (D i U) x 0 + D i (D i (w m)) x 0)))) dx :=
      integrable_finsetSum _ fun i _ => (hp.int (g0 0) (g2 i 1)).sub (hp.int (g0 1) (g2 i 0))
    have I2 : Integrable (fun x => p x * TL u x) dx := by
      have : (fun x => p x * TL u x) = fun x => ∑ i, (p x * (u.value x 0 * u.hess i i x 1)
          - p x * (u.value x 1 * u.hess i i x 0)) := by
        ext x; simp only [TL, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
      rw [this]
      exact integrable_finsetSum _ fun i _ => (Iv i 0 1 u).sub (Iv i 1 0 u)
    have I3 : Integrable (fun x =>
        q x * ((D 0 U x 0 + D 0 (w m) x 0) * (D 1 U x 1 + D 1 (w m) x 1))
        - q x * ((D 0 U x 1 + D 0 (w m) x 1) * (D 1 U x 0 + D 1 (w m) x 0))) dx :=
      (hq.int (g1 0 0) (g1 1 1)).sub (hq.int (g1 0 1) (g1 1 0))
    have I4 : Integrable (fun x => p x * TL u x - 2 * (
        q x * ((D 0 U x 0 + D 0 (w m) x 0) * (D 1 U x 1 + D 1 (w m) x 1))
        - q x * ((D 0 U x 1 + D 0 (w m) x 1) * (D 1 U x 0 + D 1 (w m) x 0)))) dx :=
      I2.sub (I3.const_mul 2)
    rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub I2 (I3.const_mul 2),
      ← integral_sub I1 I4, ← id]
    refine setIntegral_congr_fun ballOpen.measurableSet fun x hx => ?_
    have o := om_zero (hU.one x hx) (smooth_tang hU 0 hx) (smooth_tang hU 1 hx)
    simp only [e1 _ _ x hx, e2 _ _ x hx, D_comp hU.sm _ _ hx, D_comp2 hU.sm _ _ _ hx, o]
    simp only [TL, hU.val, hU.he, Fin.sum_univ_four]
    ring
  have L' := (R.const_mul 2).const_sub (∫ x, p x * TL u x ∂dx)
  simp only [mul_zero, sub_zero] at L'
  exact tendsto_nhds_unique (L.congr key) L'

lemma energy (v : SobolevMap 1) : bienergy true v = ∫ x, TL v x ^ 2 ∂dx := by
  unfold bienergy
  refine integral_congr_ae ?_
  filter_upwards [sph v] with x hx
  simp only [if_true]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hl : ∀ c, weakLap v x c = ∑ i, v.hess i i x c := fun c => by
    simp [weakLap, Finset.sum_apply]
  have hi : inner ℝ (v.value x) (weakLap v x)
      = weakLap v x 0 * v.value x 0 + weakLap v x 1 * v.value x 1 := by
    rw [PiLp.inner_apply]; exact Fin.sum_univ_two _
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, TL, ← hl, hi]
  generalize v.value x 0 = a at *
  generalize v.value x 1 = b at *
  generalize weakLap v x 0 = c
  generalize weakLap v x 1 = d
  have hb : b ^ 2 = 1 - a ^ 2 := by linarith
  have : (c - (c * a + d * b) * a) ^ 2 + (d - (c * a + d * b) * b) ^ 2 - (a * d - b * c) ^ 2
    = (a ^ 2 + b ^ 2 - 1) * ((c * a + d * b) ^ 2 - (c ^ 2 + d ^ 2)) := by ring
  rw [hx] at this; linarith

lemma TL_mem (v : SobolevMap 1) : MemLp (TL v) 2 dx := by
  have hs : ∀ c, MemLp (fun x => ∑ i, v.hess i i x c) 2 dx := fun c =>
    memLp_finsetSum _ fun i _ => (v.hess_mem i i).cp c
  have m : ∀ c d : Fin 2, MemLp (fun x => v.value x c * ∑ i, v.hess i i x d) 2 dx := fun c d => by
    refine (hs d).of_le ((v.value_mem.cp c).1.mul (hs d).1) ?_
    filter_upwards [v.sphere] with x hx
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have := comp_sq_le (v.value x) c
    rw [hx, one_pow] at this
    rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  exact (m 0 1).sub (m 1 0)

/-- minimality criterion -/
lemma minimal (hU : SmU U u) {p q : ℕ → Domain → ℝ} (hpq : ∀ m, Conj (p m) (q m))
    (hl : Tendsto (fun m => ∫ x, (p m x - TL u x) ^ 2 ∂dx) atTop (𝓝 0)) :
    IsMinimizer true u u := by
  refine ⟨fun δ hδ => ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, ?_⟩,
    fun v hv => ?_⟩
  · have : ∀ i : Fin 4, coordDeriv i (fun _ : Domain => (0 : T1)) = fun _ => 0 := fun i => by
      ext1 x; exact D_const 0 i
    simpa [this] using hδ
  obtain ⟨w, hw⟩ := exists_app hU hv
  have o := fun m => ortho hU hw (hpq m)
  have hm : ∀ m, MemLp (p m) 2 dx := fun m => by
    obtain ⟨C, hC⟩ := (hpq m).wp.bd
    exact MemLp.of_bound (hpq m).wp.sm.aesm C (ae_restrict_of_forall_mem ballOpen.measurableSet hC)
  have lim : ∀ v' : SobolevMap 1, Tendsto (fun m => ∫ x, p m x * TL v' x ∂dx) atTop
      (𝓝 (∫ x, TL u x * TL v' x ∂dx)) := fun v' => by
    have := lim2 (p := fun _ => (1:ℝ)) (C := 1) aestronglyMeasurable_const (by simp) (TL_mem u)
      (TL_mem v') hm (fun _ => TL_mem v') hl (by simp)
    simpa using this
  have e : ∫ x, TL u x * TL v x ∂dx = ∫ x, TL u x * TL u x ∂dx :=
    tendsto_nhds_unique ((lim v).congr o) (lim u)
  rw [energy, energy]
  have i1 : Integrable (fun x => TL u x * TL v x) dx := (TL_mem u).integrable_mul (TL_mem v)
  have i2 : Integrable (fun x => TL u x * TL u x) dx := (TL_mem u).integrable_mul (TL_mem u)
  have : 0 ≤ ∫ x, (TL v x ^ 2 - 2 * (TL u x * TL v x) + TL u x * TL u x) ∂dx :=
    integral_nonneg fun x => by
      have := sq_nonneg (TL v x - TL u x)
      simp only [Pi.zero_apply]; nlinarith
  have i3 := (TL_mem v).integrable_sq
  have i4 : Integrable (fun x => TL v x ^ 2 - 2 * (TL u x * TL v x)) dx := i3.sub (i1.const_mul 2)
  rw [integral_add i4 i2, integral_sub i3 (i1.const_mul 2), integral_const_mul, e] at this
  simp only [sq] at *
  linarith

end BH

end

end PartE

section PartF

open OMA.S_mo_299031 MeasureTheory Filter
open scoped ContDiff ENNReal Topology

noncomputable section
namespace BH

lemma ae_zero' {f : Domain → ℝ} (hf : LocallyIntegrableOn f ball)
    (h : ∀ t : Domain → ℝ, IsTest t → ∫ x, t x * f x ∂dx = 0) : ∀ᵐ x ∂dx, f x = 0 := by
  have := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure Domain))
    ballOpen (f := f) hf (fun g h1 h2 h3 => by
      rw [← int_dx fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun hn => hx (h3 hn)]]
      exact h g ⟨h1, h2, h3⟩)
  exact (ae_restrict_iff' ballOpen.measurableSet).2 this

lemma ibpR {t f : Domain → ℝ} (h : Tst t) (k : Sm f) (i : Fin 4) :
    ∫ x, D i t x * f x ∂dx = - ∫ x, t x * D i f x ∂dx := by
  simpa using ibp h k i

/-- the circle-valued map with angle `θ` -/
def cir (θ : Domain → ℝ) : Domain → T1 := fun x => !₂[Real.cos (θ x), Real.sin (θ x)]

lemma Sm.cos {θ : Domain → ℝ} (h : Sm θ) : Sm (fun x => Real.cos (θ x)) :=
  Real.contDiff_cos.comp_contDiffOn h
lemma Sm.sin {θ : Domain → ℝ} (h : Sm θ) : Sm (fun x => Real.sin (θ x)) :=
  Real.contDiff_sin.comp_contDiffOn h

lemma D_cos {θ : Domain → ℝ} (h : Sm θ) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (fun x => Real.cos (θ x)) x = - Real.sin (θ x) * D i θ x := by
  simp only [D, coordDeriv, ((h.da hx).hasFDerivAt.cos).fderiv]; simp
lemma D_sin {θ : Domain → ℝ} (h : Sm θ) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (fun x => Real.sin (θ x)) x = Real.cos (θ x) * D i θ x := by
  simp only [D, coordDeriv, ((h.da hx).hasFDerivAt.sin).fderiv]; simp

lemma Sm.cir {θ : Domain → ℝ} (h : Sm θ) : Sm (cir θ) := by
  refine (contDiffOn_piLp 2).2 fun c => ?_
  fin_cases c
  · exact h.cos
  · exact h.sin

variable {θ : Domain → ℝ}

lemma cir0 (x) : cir θ x 0 = Real.cos (θ x) := rfl
lemma cir1 (x) : cir θ x 1 = Real.sin (θ x) := rfl

lemma Dcir0 (h : Sm θ) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (cir θ) x 0 = - Real.sin (θ x) * D i θ x := by
  rw [← D_comp h.cir 0 i hx]; exact D_cos h i hx
lemma Dcir1 (h : Sm θ) (i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D i (cir θ) x 1 = Real.cos (θ x) * D i θ x := by
  rw [← D_comp h.cir 1 i hx]; exact D_sin h i hx

lemma DD_cos (h : Sm θ) (j i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D j (D i (fun x => Real.cos (θ x))) x
      = - (Real.cos (θ x) * (D j θ x * D i θ x)) - Real.sin (θ x) * D j (D i θ) x := by
  rw [D_congr (fun y hy => D_cos h i hy) j hx, D_mul h.sin.neg (h.D i) j hx, D_neg, D_sin h j hx]
  ring
lemma DD_sin (h : Sm θ) (j i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D j (D i (fun x => Real.sin (θ x))) x
      = - (Real.sin (θ x) * (D j θ x * D i θ x)) + Real.cos (θ x) * D j (D i θ) x := by
  rw [D_congr (fun y hy => D_sin h i hy) j hx, D_mul h.cos (h.D i) j hx, D_cos h j hx]
  ring
lemma DDcir0 (h : Sm θ) (j i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D j (D i (cir θ)) x 0
      = - (Real.cos (θ x) * (D j θ x * D i θ x)) - Real.sin (θ x) * D j (D i θ) x := by
  rw [← D_comp2 h.cir 0 j i hx]; exact DD_cos h j i hx
lemma DDcir1 (h : Sm θ) (j i : Fin 4) {x : Domain} (hx : x ∈ ball) :
    D j (D i (cir θ)) x 1
      = - (Real.sin (θ x) * (D j θ x * D i θ x)) + Real.cos (θ x) * D j (D i θ) x := by
  rw [← D_comp2 h.cir 1 j i hx]; exact DD_sin h j i hx

def Lp (f : Domain → ℝ) (x : Domain) : ℝ := ∑ i, D i (D i f) x
def Nn (θ : Domain → ℝ) (x : Domain) : ℝ := ∑ i, D i θ x * D i θ x

lemma Sm.Lp {f : Domain → ℝ} (h : Sm f) : Sm (Lp f) := Sm.sum fun i _ => (h.D i).D i
lemma Sm.Nn (h : Sm θ) : Sm (Nn θ) := Sm.sum fun i _ => (h.D i).mul (h.D i)

lemma lap_mul {f g : Domain → ℝ} (hf : Sm f) (hg : Sm g) {x : Domain} (hx : x ∈ ball) :
    Lp (fun x => f x * g x) x = Lp f x * g x + 2 * (∑ i, D i f x * D i g x) + f x * Lp g x := by
  have : ∀ i, D i (D i fun x => f x * g x) x =
      D i (D i f) x * g x + 2 * (D i f x * D i g x) + f x * D i (D i g) x := fun i => by
    rw [D_congr (fun y hy => D_mul hf hg i hy) i hx,
      D_add ((hf.D i).mul hg) (hf.mul (hg.D i)) i hx, D_mul (hf.D i) hg i hx,
      D_mul hf (hg.D i) i hx]
    ring
  simp only [Lp, this, Fin.sum_univ_four]; ring

lemma lap_Nn (h : Sm θ) {x : Domain} (hx : x ∈ ball) :
    Lp (Nn θ) x = 2 * (∑ j, ∑ i, D j (D i θ) x ^ 2) + 2 * ∑ i, D i θ x * D i (Lp θ) x := by
  have a : ∀ j, D j (D j (Nn θ)) x =
      ∑ i, (2 * D j (D i θ) x ^ 2 + 2 * (D i θ x * D j (D j (D i θ)) x)) := fun j => by
    have a1 : ∀ y ∈ ball, D j (Nn θ) y = ∑ i, 2 * (D i θ y * D j (D i θ) y) := fun y hy => by
      unfold Nn
      rw [D_sum (fun i _ => (h.D i).mul (h.D i)) j hy]
      exact Finset.sum_congr rfl fun i _ => by rw [D_mul (h.D i) (h.D i) j hy]; ring
    have s : ∀ i, Sm (fun y => D i θ y * D j (D i θ) y) := fun i => (h.D i).mul ((h.D i).D j)
    rw [D_congr a1 j hx, D_sum (fun i _ => (Sm.const 2).mul (s i)) j hx]
    exact Finset.sum_congr rfl fun i _ => by
      rw [D_cmul 2 (s i) j hx, D_mul (h.D i) ((h.D i).D j) j hx]; ring
  have b : ∀ i, D i (Lp θ) x = ∑ j, D j (D j (D i θ)) x := fun i => by
    unfold Lp
    rw [D_sum (fun j _ => (h.D j).D j) i hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D_comm (h.D j) i j hx, D_congr (fun y hy => D_comm h i j hy) j hx]
  rw [Lp]
  simp only [a, b, Fin.sum_univ_four]; ring

lemma Tst.Lp {t : Domain → ℝ} (hs : Tst t) : Tst (Lp t) :=
  isTest_of hs.sm.Lp hs.2.1 hs.2.2 fun x hx => Finset.sum_eq_zero fun i _ => by
    have : x ∉ tsupport (BH.D i t) := fun hn => hx (closure_minimal (fun y hy => by
      by_contra hn; exact hy (Tst.Dzero hs i hn)) (isClosed_tsupport _) hn)
    exact Tst.Dzero (hs.D i) i this

lemma lap_ibp {t f : Domain → ℝ} (ht : Tst t) (hf : Sm f) :
    ∫ x, Lp t x * f x ∂dx = ∫ x, t x * Lp f x ∂dx := by
  simp only [Lp, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => (((ht.D i).D i).mul hf).integrable,
    integral_finsetSum _ fun i _ => (ht.mul ((hf.D i).D i)).integrable]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ibpR (ht.D i) hf i, ibpR ht (hf.D i) i, neg_neg]

lemma div_ibp {t h : Domain → ℝ} (ht : Tst t) (hh : Sm h) (hθ : Sm θ) :
    ∫ x, h x * (∑ i, D i t x * D i θ x) ∂dx
      = - ∫ x, t x * ((∑ i, D i h x * D i θ x) + h x * Lp θ x) ∂dx := by
  have e1 : ∀ x, h x * (∑ i, D i t x * D i θ x) = ∑ i, D i t x * (h x * D i θ x) := fun x => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e1]
  rw [integral_finsetSum _ fun i _ => ((ht.D i).mul (hh.mul (hθ.D i))).integrable]
  simp_rw [fun i => ibpR ht (hh.mul (hθ.D i)) i]
  rw [Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => (ht.mul ((hh.mul (hθ.D i)).D i)).integrable]
  congr 1
  refine setIntegral_congr_fun ballOpen.measurableSet fun x hx => ?_
  simp only [D_mul hh (hθ.D _) _ hx, Lp, Fin.sum_univ_four]; ring

/-- the Sobolev representative is the classical one -/
lemma key_int (h : Sm θ) {u : SobolevMap 1} (hU : SmU (cir θ) u) (hI : IntegrableBiLaplacian u) :
    Integrable (fun x => Nn θ x ^ 2 - Lp θ x ^ 2 - 2 * (∑ j, ∑ i, D j (D i θ) x ^ 2)
      - 4 * ∑ i, D i θ x * D i (Lp θ) x) dx := by
  obtain ⟨g, hg, H⟩ := hI
  set E : Domain → ℝ := fun x => Nn θ x ^ 2 - Lp θ x ^ 2 - 2 * (∑ j, ∑ i, D j (D i θ) x ^ 2)
      - 4 * ∑ i, D i θ x * D i (Lp θ) x with hE
  have sE : Sm E := by
    have s1 : Sm (fun x => Nn θ x ^ 2) := ContDiffOn.pow h.Nn 2
    have s2 : Sm (fun x => Lp θ x ^ 2) := ContDiffOn.pow h.Lp 2
    have s3 : Sm (fun x => ∑ j, ∑ i, D j (D i θ) x ^ 2) :=
      Sm.sum fun j _ => Sm.sum fun i _ => ContDiffOn.pow ((h.D i).D j) 2
    have s4 : Sm (fun x => ∑ i, D i θ x * D i (Lp θ) x) :=
      Sm.sum fun i _ => (h.D i).mul (h.Lp.D i)
    exact ((s1.sub s2).sub ((Sm.const 2).mul s3)).sub ((Sm.const 4).mul s4)
  have gi : Integrable (fun x => Real.cos (θ x) * g x 0 + Real.sin (θ x) * g x 1) dx := by
    have c : ∀ c, Integrable (fun x => g x c) dx := fun c => (pr c).integrable_comp hg
    refine ((c 0).bdd_mul h.cos.aesm (c := 1) ?_).add ((c 1).bdd_mul h.sin.aesm (c := 1) ?_)
    · exact Eventually.of_forall fun x => Real.abs_cos_le_one _
    · exact Eventually.of_forall fun x => Real.abs_sin_le_one _
  have lE : LocallyIntegrableOn E ball :=
    (ContDiffOn.continuousOn sE).locallyIntegrableOn ballOpen.measurableSet
  refine gi.congr ?_
  have := ae_zero' (f := fun x => Real.cos (θ x) * g x 0 + Real.sin (θ x) * g x 1 - E x)
    ((IntegrableOn.locallyIntegrableOn gi).sub lE) fun t ht => ?_
  · filter_upwards [this] with x hx; linarith
  have ht : Tst t := ht
  have tc := ht.mul h.cos
  have ts := ht.mul h.sin
  -- component identities
  have Hc : ∀ (s : Domain → ℝ), Tst s → ∀ c, ∫ x, Lp s x * weakLap u x c ∂dx
      = ∫ x, s x * g x c ∂dx := fun s hs c => by
    have wl : MemLp (fun x => weakLap u x) 2 dx := by
      unfold weakLap; exact memLp_finsetSum _ fun i _ => u.hess_mem i i
    have i1 : Integrable (fun x => lapTest s x • weakLap u x) dx := by
      have tl : Tst (lapTest s) := hs.Lp
      obtain ⟨C, hC⟩ := tl.wt.bd
      exact (wl.integrable (by norm_num)).bdd_smul C tl.sm.aesm
        (ae_restrict_of_forall_mem ballOpen.measurableSet hC)
    have i2 : Integrable (fun x => s x • g x) dx := by
      obtain ⟨C, hC⟩ := hs.wt.bd
      exact hg.bdd_smul C hs.sm.aesm (ae_restrict_of_forall_mem ballOpen.measurableSet hC)
    have := congrArg (pr c) (H s hs)
    rw [← (pr c).integral_comp_comm i1, ← (pr c).integral_comp_comm i2] at this
    simp only [map_smul, smul_eq_mul] at this
    exact this
  have W0 : ∀ x ∈ ball, weakLap u x 0 = - (Real.cos (θ x) * Nn θ x) - Real.sin (θ x) * Lp θ x :=
    fun x hx => by
      have : weakLap u x 0 = ∑ i, u.hess i i x 0 := by simp [weakLap, Finset.sum_apply]
      rw [this]
      simp only [hU.he, DDcir0 h _ _ hx, Nn, Lp, Fin.sum_univ_four]; ring
  have W1 : ∀ x ∈ ball, weakLap u x 1 = - (Real.sin (θ x) * Nn θ x) + Real.cos (θ x) * Lp θ x :=
    fun x hx => by
      have : weakLap u x 1 = ∑ i, u.hess i i x 1 := by simp [weakLap, Finset.sum_apply]
      rw [this]
      simp only [hU.he, DDcir1 h _ _ hx, Nn, Lp, Fin.sum_univ_four]; ring
  have gc : ∀ s : Domain → ℝ, Tst s → ∀ c, Integrable (fun x => s x * g x c) dx := fun s hs c => by
    obtain ⟨C, hC⟩ := hs.wt.bd
    exact ((pr c).integrable_comp hg).bdd_mul hs.sm.aesm
      (ae_restrict_of_forall_mem ballOpen.measurableSet hC)
  have sW0 : Sm (fun x => weakLap u x 0) :=
    ((h.cos.mul h.Nn).neg.sub (h.sin.mul h.Lp)).congr W0
  have sW1 : Sm (fun x => weakLap u x 1) :=
    ((h.sin.mul h.Nn).neg.add (h.cos.mul h.Lp)).congr W1
  have sP : Sm (fun x => ∑ i, D i t x * D i θ x) := Sm.sum fun i _ => (ht.sm.D i).mul (h.D i)
  have tP : Tst (fun x => Lp θ x * ∑ i, D i t x * D i θ x) :=
    isTest_of (h.Lp.mul sP) ht.2.1 ht.2.2 fun x hx => by
      simp [Tst.Dzero ht _ hx]
  have tQ : Tst (fun x => t x * (Nn θ x * Nn θ x + Lp θ x * Lp θ x)) :=
    ht.mul ((h.Nn.mul h.Nn).add (h.Lp.mul h.Lp))
  have S1 : ∫ x, t x * (Real.cos (θ x) * g x 0 + Real.sin (θ x) * g x 1) ∂dx
      = ∫ x, ((2 * (Lp θ x * ∑ i, D i t x * D i θ x) - Lp t x * Nn θ x)
        + t x * (Nn θ x * Nn θ x + Lp θ x * Lp θ x)) ∂dx := by
    have : ∀ x, t x * (Real.cos (θ x) * g x 0 + Real.sin (θ x) * g x 1)
        = (t x * Real.cos (θ x)) * g x 0 + (t x * Real.sin (θ x)) * g x 1 := fun x => by ring
    simp_rw [this]
    rw [integral_add (gc _ tc 0) (gc _ ts 1), ← Hc _ tc 0, ← Hc _ ts 1,
      ← integral_add (tc.Lp.mul sW0).integrable (ts.Lp.mul sW1).integrable]
    refine setIntegral_congr_fun ballOpen.measurableSet fun x hx => ?_
    simp only [W0 x hx, W1 x hx, lap_mul ht.sm h.cos hx, lap_mul ht.sm h.sin hx, D_cos h _ hx,
      D_sin h _ hx]
    have l0 : Lp (fun x => Real.cos (θ x)) x
        = - (Real.cos (θ x) * Nn θ x) - Real.sin (θ x) * Lp θ x := by
      simp only [Lp, DD_cos h _ _ hx, Nn, Fin.sum_univ_four]; ring
    have l1 : Lp (fun x => Real.sin (θ x)) x
        = - (Real.sin (θ x) * Nn θ x) + Real.cos (θ x) * Lp θ x := by
      simp only [Lp, DD_sin h _ _ hx, Nn, Fin.sum_univ_four]; ring
    have p0 : ∑ i, D i t x * (-Real.sin (θ x) * D i θ x)
        = - Real.sin (θ x) * ∑ i, D i t x * D i θ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have p1 : ∑ i, D i t x * (Real.cos (θ x) * D i θ x)
        = Real.cos (θ x) * ∑ i, D i t x * D i θ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [l0, l1, p0, p1]
    have sc := Real.sin_sq_add_cos_sq (θ x)
    generalize Real.sin (θ x) = s at *
    generalize Real.cos (θ x) = c at *
    generalize (∑ i, D i t x * D i θ x) = P
    linear_combination (2 * (Lp θ x * P) - Lp t x * Nn θ x
      + t x * (Nn θ x * Nn θ x + Lp θ x * Lp θ x)) * sc
  have tN := ht.Lp.mul h.Nn
  have i1 : Integrable (fun x => 2 * (Lp θ x * ∑ i, D i t x * D i θ x)) dx :=
    tP.integrable.const_mul 2
  have i12 : Integrable (fun x => 2 * (Lp θ x * ∑ i, D i t x * D i θ x) - Lp t x * Nn θ x) dx :=
    i1.sub tN.integrable
  rw [integral_add i12 tQ.integrable, integral_sub i1 tN.integrable, integral_const_mul,
    div_ibp ht h.Lp h, lap_ibp ht h.Nn] at S1
  have sG : Sm (fun x => (∑ i, D i (Lp θ) x * D i θ x) + Lp θ x * Lp θ x) :=
    (Sm.sum fun i _ => (h.Lp.D i).mul (h.D i)).add (h.Lp.mul h.Lp)
  have S2 : ∫ x, t x * E x ∂dx = 2 * -∫ x, t x * ((∑ i, D i (Lp θ) x * D i θ x) + Lp θ x * Lp θ x) ∂dx
      - ∫ x, t x * Lp (Nn θ) x ∂dx + ∫ x, t x * (Nn θ x * Nn θ x + Lp θ x * Lp θ x) ∂dx := by
    have j1 := (ht.mul sG).integrable
    have j2 := (ht.mul h.Nn.Lp).integrable
    have j3 : Integrable (fun x => -2 * (t x * ((∑ i, D i (Lp θ) x * D i θ x) + Lp θ x * Lp θ x))
      - t x * Lp (Nn θ) x) dx := (j1.const_mul (-2)).sub j2
    rw [mul_neg, ← neg_mul, ← integral_const_mul, ← integral_sub (j1.const_mul (-2)) j2,
      ← integral_add j3 tQ.integrable]
    refine setIntegral_congr_fun ballOpen.measurableSet fun x hx => ?_
    simp only [hE, lap_Nn h hx]
    have : ∑ i, D i (Lp θ) x * D i θ x = ∑ i, D i θ x * D i (Lp θ) x :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]; ring
  have j4 : Integrable (fun x => t x * (Real.cos (θ x) * g x 0 + Real.sin (θ x) * g x 1)) dx := by
    refine ((gc _ tc 0).add (gc _ ts 1)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  simp_rw [mul_sub]
  rw [integral_sub j4 (ht.mul sE).integrable, S1, S2, sub_self]

end BH

end

end PartF

section PartG

open OMA.S_mo_299031 MeasureTheory Filter Complex
open scoped ContDiff ENNReal Topology ComplexConjugate

noncomputable section
namespace BH

def zc (x : Domain) : ℂ := ⟨x 0, x 1⟩
def wc (x : Domain) : ℂ := ⟨x 2, x 3⟩

lemma norm_zw (x : Domain) : ‖x‖ ^ 2 = ‖zc x‖ ^ 2 + ‖wc x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [zc, wc, sq]; ring

def linA : Domain →ₗ[ℝ] WithLp 2 (ℂ × ℂ) where
  toFun x := WithLp.toLp 2 (zc x, wc x)
  map_add' x y := by
    apply (WithLp.equiv 2 (ℂ × ℂ)).injective
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [zc, wc]
  map_smul' c x := by
    apply (WithLp.equiv 2 (ℂ × ℂ)).injective
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [zc, wc]

def isoA : Domain →ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) where
  toLinearMap := linA
  norm_map' x := by
    have : ‖linA x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_zw, WithLp.prod_norm_sq_eq_of_L2]; rfl
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma mpA : MeasurePreserving (fun x : Domain => (zc x, wc x)) := by
  have hd : Module.finrank ℝ Domain = Module.finrank ℝ (WithLp 2 (ℂ × ℂ)) := by
    rw [finrank_euclideanSpace_fin, (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq,
      Module.finrank_prod, Complex.finrank_real_complex]
  have h1 := (isoA.toLinearIsometryEquiv hd).measurePreserving
  exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp h1

/-- density of the first two variables -/
def rho (z : ℂ) : ℝ := max (Real.pi * (1 - ‖z‖ ^ 2)) 0

lemma rho_cont : Continuous rho := by unfold rho; fun_prop

def mu : Measure ℂ := (volume : Measure ℂ).withDensity fun z => ENNReal.ofReal (rho z)

lemma zc_meas : Measurable zc := measurable_fst.comp mpA.measurable

lemma map_zc : Measure.map zc dx = mu := by
  ext s hs
  rw [Measure.map_apply zc_meas hs, mu, withDensity_apply _ hs, dx,
    Measure.restrict_apply (zc_meas hs)]
  have hT : MeasurableSet {p : ℂ × ℂ | p.1 ∈ s ∧ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1} :=
    (measurable_fst hs).inter (measurableSet_lt (f := fun p : ℂ × ℂ => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
      (g := fun _ => 1) (by fun_prop) measurable_const)
  have e : zc ⁻¹' s ∩ ball = (fun x : Domain => (zc x, wc x)) ⁻¹'
      {p : ℂ × ℂ | p.1 ∈ s ∧ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, ball, mem_ball_zero_iff,
      ← norm_zw]
    rw [sq_lt_one_iff₀ (norm_nonneg _)]
  rw [e, mpA.measure_preimage hT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hT,
    ← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz]
    have : Prod.mk z ⁻¹' {p : ℂ × ℂ | p.1 ∈ s ∧ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}
        = Metric.ball 0 (√(1 - ‖z‖ ^ 2)) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hz, true_and, mem_ball_zero_iff]
      rw [Real.lt_sqrt (norm_nonneg _)]
      constructor <;> intro h <;> linarith
    rw [this, Complex.volume_ball, rho]
    by_cases h : 0 ≤ 1 - ‖z‖ ^ 2
    · rw [max_eq_left (by positivity), ENNReal.ofReal_mul Real.pi_pos.le,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h, mul_comm]
      congr 1
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith), max_eq_right
        (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by linarith))]
      simp
  · rw [Set.indicator_of_notMem hz]
    have : Prod.mk z ⁻¹' {p : ℂ × ℂ | p.1 ∈ s ∧ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1} = ∅ := by
      ext w; simp [hz]
    rw [this, measure_empty]

instance : IsFiniteMeasure mu := by
  rw [← map_zc]
  have : IsFiniteMeasure dx := ⟨by
    simpa [dx, ball] using measure_ball_lt_top (μ := (volume : Measure Domain)) (x := 0) (r := 1)⟩
  infer_instance

lemma mu_ae : ∀ᵐ z ∂mu, ‖z‖ < 1 := by
  rw [← map_zc]
  refine (ae_map_iff zc_meas.aemeasurable (measurableSet_lt (by fun_prop) measurable_const)).2 ?_
  refine ae_restrict_of_forall_mem ballOpen.measurableSet fun x hx => ?_
  have h := norm_zw x
  have : ‖x‖ < 1 := by simpa [ball] using hx
  have h2 : ‖zc x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x, sq_nonneg ‖wc x‖]
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h2

lemma int_mu {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    ∫ z, f z ∂mu = ∫ z, rho z • f z := by
  rw [mu, integral_withDensity_eq_integral_toReal_smul₀ (by
    exact (rho_cont.measurable.ennreal_ofReal).aemeasurable) (by simp)]
  congr 1; ext z; rw [ENNReal.toReal_ofReal (show 0 ≤ rho z from le_max_right _ _)]

lemma rot {f : ℂ → ℂ} (c : Circle) : ∫ z, f (c * z) ∂mu = ∫ z, f z ∂mu := by
  have key := (rotation c).measurePreserving.integral_comp'
    (f := (rotation c).toMeasurableEquiv) (fun z => rho z • f z)
  rw [int_mu, int_mu, ← key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have : rho (c * z) = rho z := by simp [rho, Circle.norm_coe]
  simp [this]

lemma ortho_mon {w : ℝ → ℝ} {a b : ℕ} (h : a ≠ b) :
    ∫ z, (w ‖z‖ : ℂ) * (z ^ a * conj z ^ b) ∂mu = 0 := by
  have hne : ((a : ℝ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
  set t : ℝ := Real.pi / (a - b)
  have hr := rot (f := fun z => (w ‖z‖ : ℂ) * (z ^ a * conj z ^ b)) (Circle.exp t)
  have e : ∀ z : ℂ, (w ‖(Circle.exp t : ℂ) * z‖ : ℂ) * (((Circle.exp t : ℂ) * z) ^ a *
      conj ((Circle.exp t : ℂ) * z) ^ b) = - ((w ‖z‖ : ℂ) * (z ^ a * conj z ^ b)) := fun z => by
    have k : (Circle.exp t : ℂ) ^ a * conj (Circle.exp t : ℂ) ^ b = -1 := by
      rw [Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1
      have : ((a : ℂ) - b) * t = Real.pi := by
        have : ((a : ℝ) - b) * t = Real.pi := by simp only [t]; field_simp
        exact_mod_cast this
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination Complex.I * this
    rw [norm_mul, Circle.norm_coe, one_mul, map_mul, mul_pow, mul_pow]
    linear_combination ((w ‖z‖ : ℂ) * (z ^ a * conj z ^ b)) * k
  simp only [e, integral_neg] at hr
  exact self_eq_neg.1 hr.symm

/-- radial moments -/
lemma moment (k m : ℕ) : ∫ z, (1 - ‖z‖ ^ 2) ^ k * ‖z‖ ^ (2 * m) ∂mu
    = 2 * Real.pi ^ 2 * ∫ r in (0:ℝ)..1, r * ((1 - r ^ 2) ^ (k + 1) * r ^ (2 * m)) := by
  rw [int_mu]
  have := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => max (Real.pi * (1 - r ^ 2)) 0 * ((1 - r ^ 2) ^ k * r ^ (2 * m)))
  simp only [rho, smul_eq_mul]
  rw [this, Complex.finrank_real_complex]
  have hv : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hv, intervalIntegral.integral_of_le zero_le_one]
  have : ∫ y in Set.Ioi (0:ℝ), y ^ (2 - 1) • (max (Real.pi * (1 - y ^ 2)) 0 *
      ((1 - y ^ 2) ^ k * y ^ (2 * m)))
      = ∫ y in Set.Ioc (0:ℝ) 1, Real.pi * (y * ((1 - y ^ 2) ^ (k + 1) * y ^ (2 * m))) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc (0:ℝ) 1 ⊆ Set.Ioi 0 from fun y hy => hy.1)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      have : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      simp only [smul_eq_mul]
      rw [max_eq_left (by positivity)]; ring
    · intro y hy
      have : 1 < y := by
        by_contra hn; exact hy.2 ⟨hy.1, not_lt.1 hn⟩
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by nlinarith))]
      simp
  rw [this, integral_const_mul]
  simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring

lemma mom0 (m : ℕ) : ∫ z, (1 - ‖z‖ ^ 2) ^ 0 * ‖z‖ ^ (2 * m) ∂mu
    = Real.pi ^ 2 / ((m + 1) * (m + 2)) := by
  rw [moment]
  have : ∀ r : ℝ, r * ((1 - r ^ 2) ^ (0 + 1) * r ^ (2 * m)) = r ^ (2 * m + 1) - r ^ (2 * m + 3) :=
    fun r => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_sub (by simp) (by simp), integral_pow, integral_pow]
  push_cast; field_simp; simp; ring

lemma mom1 (m : ℕ) : ∫ z, (1 - ‖z‖ ^ 2) ^ 1 * ‖z‖ ^ (2 * m) ∂mu
    = 2 * Real.pi ^ 2 / ((m + 1) * (m + 2) * (m + 3)) := by
  rw [moment]
  have : ∀ r : ℝ, r * ((1 - r ^ 2) ^ (1 + 1) * r ^ (2 * m))
      = r ^ (2 * m + 1) - 2 * r ^ (2 * m + 3) + r ^ (2 * m + 5) := fun r => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
    intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  push_cast; field_simp; simp; ring

lemma mom2 (m : ℕ) : ∫ z, (1 - ‖z‖ ^ 2) ^ 2 * ‖z‖ ^ (2 * m) ∂mu
    = 6 * Real.pi ^ 2 / ((m + 1) * (m + 2) * (m + 3) * (m + 4)) := by
  rw [moment]
  have : ∀ r : ℝ, r * ((1 - r ^ 2) ^ (2 + 1) * r ^ (2 * m))
      = r ^ (2 * m + 1) - 3 * r ^ (2 * m + 3) + (3 * r ^ (2 * m + 5) - r ^ (2 * m + 7)) :=
    fun r => by ring
  simp_rw [this]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow]
  push_cast; field_simp; simp; ring

end BH

end

end PartG

section PartH

open OMA.S_mo_299031 MeasureTheory Filter Complex
open scoped ContDiff ENNReal Topology ComplexConjugate

noncomputable section
namespace BH

lemma mpz : MeasurePreserving zc dx mu := ⟨zc_meas, map_zc⟩

lemma intmu {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] {f : ℂ → E}
    (hf : Continuous f) : Integrable f mu := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [mu_ae] with z hz
  exact hC z (by simpa using hz.le)

def S (c : ℕ → ℝ) (n : ℕ → ℕ) (z : ℂ) : ℂ := ∑' j, (c j : ℂ) * z ^ n j

structure Ad (c : ℕ → ℝ) (n : ℕ → ℕ) : Prop where
  inj : Function.Injective n
  sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun j => |c j| * r ^ n j

variable {c : ℕ → ℝ} {n : ℕ → ℕ}

lemma Ad.summ (h : Ad c n) {z : ℂ} (hz : ‖z‖ < 1) : Summable fun j => (c j : ℂ) * z ^ n j := by
  refine Summable.of_norm ?_
  simpa using h.sum ‖z‖ (norm_nonneg _) hz

lemma Ad.lim (h : Ad c n) : ∀ᵐ z ∂mu,
    Tendsto (fun M => ∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j) atTop (𝓝 (S c n z)) := by
  filter_upwards [mu_ae] with z hz
  exact (h.summ hz).hasSum.tendsto_sum_nat

lemma Ad.aesm (h : Ad c n) : AEStronglyMeasurable (S c n) mu :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun M => (by fun_prop : Continuous fun z : ℂ =>
      ∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j).aestronglyMeasurable) h.lim

def mom (k m : ℕ) : ℝ := ∫ z, (1 - ‖z‖ ^ 2) ^ k * ‖z‖ ^ (2 * m) ∂mu

lemma ofRealInt (f : ℂ → ℝ) : ((∫ z, f z ∂mu : ℝ) : ℂ) = ∫ z, (f z : ℂ) ∂mu :=
  integral_ofReal.symm

lemma sqc (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * conj w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma diag (w : ℝ → ℝ) (a : ℕ) : ∫ z, (w ‖z‖ : ℂ) * (z ^ a * conj z ^ a) ∂mu
    = ((∫ z, w ‖z‖ * ‖z‖ ^ (2 * a) ∂mu : ℝ) : ℂ) := by
  rw [ofRealInt]
  congr 1; ext z
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma partial_sq (hn : Function.Injective n) (k M : ℕ) :
    ∫ z, (1 - ‖z‖ ^ 2) ^ k * ‖∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j‖ ^ 2 ∂mu
      = ∑ j ∈ Finset.range M, c j ^ 2 * mom k (n j) := by
  have e : ∀ z : ℂ, (((1 - ‖z‖ ^ 2) ^ k * ‖∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ((c i : ℂ) * c j) *
        ((((1 - ‖z‖ ^ 2) ^ k : ℝ) : ℂ) * (z ^ n i * conj z ^ n j)) := fun z => by
    rw [ofReal_mul, sqc, map_sum, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Complex.conj_ofReal]; ring
  have : ((∫ z, (1 - ‖z‖ ^ 2) ^ k * ‖∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j‖ ^ 2 ∂mu : ℝ) : ℂ)
      = ((∑ j ∈ Finset.range M, c j ^ 2 * mom k (n j) : ℝ) : ℂ) := by
    rw [ofRealInt]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => intmu (by fun_prop), ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun j _ => intmu (by fun_prop), Finset.sum_eq_single i]
    · rw [integral_const_mul, diag (fun r => (1 - r ^ 2) ^ k), mom]; push_cast; ring
    · intro j _ hj
      rw [integral_const_mul, ortho_mon (w := fun r => (1 - r ^ 2) ^ k) (hn.ne hj.symm), mul_zero]
    · exact fun h => absurd hi h
  exact_mod_cast this

/-- L² bound of a series from its coefficients (Fatou). -/
lemma Ad.l2 (h : Ad c n) (l : ℕ) {b : ℕ → ℝ} (hb : Summable b)
    (hbd : ∀ j, c j ^ 2 * mom (2 * l) (n j) ≤ b j) :
    MemLp (fun z => (((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) * S c n z) 2 mu ∧
      ∫ z, ‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) * S c n z‖ ^ 2 ∂mu ≤ ∑' j, b j := by
  have m0 : ∀ j, 0 ≤ mom (2 * l) (n j) := fun j => integral_nonneg fun z => by
    simp only [Pi.zero_apply]; rw [pow_mul]; positivity
  have b0 : ∀ j, 0 ≤ b j := fun j => (mul_nonneg (sq_nonneg _) (m0 j)).trans (hbd j)
  have hm : AEStronglyMeasurable (fun z => (((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) * S c n z) mu :=
    (by fun_prop : Continuous fun z : ℂ => (((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ)).aestronglyMeasurable.mul
      h.aesm
  have e : ∀ z : ℂ, ∀ a : ℂ, ‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) * a‖ ^ 2
      = (1 - ‖z‖ ^ 2) ^ (2 * l) * ‖a‖ ^ 2 := fun z a => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm l 2]
  have F : ∫⁻ z, ENNReal.ofReal (‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) * S c n z‖ ^ 2) ∂mu
      ≤ ENNReal.ofReal (∑' j, b j) := by
    have key : ∀ M, ∫⁻ z, ENNReal.ofReal (‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) *
        ∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j‖ ^ 2) ∂mu ≤ ENNReal.ofReal (∑' j, b j) := fun M => by
      rw [← ofReal_integral_eq_lintegral_ofReal (intmu (by fun_prop))
        (Eventually.of_forall fun z => sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [e]
      rw [partial_sq h.inj]
      exact (Finset.sum_le_sum fun j _ => hbd j).trans (hb.sum_le_tsum _ fun j _ => b0 j)
    calc _ = ∫⁻ z, liminf (fun M => ENNReal.ofReal (‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) *
        ∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j‖ ^ 2)) atTop ∂mu := by
          refine lintegral_congr_ae ?_
          filter_upwards [h.lim] with z hz
          refine (Tendsto.liminf_eq ?_).symm
          exact ENNReal.tendsto_ofReal (((hz.const_mul _).norm).pow 2)
      _ ≤ liminf (fun M => ∫⁻ z, ENNReal.ofReal (‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) *
        ∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j‖ ^ 2) ∂mu) atTop :=
          lintegral_liminf_le fun M => (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun z : ℂ =>
            (‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) *
              ∑ j ∈ Finset.range M, (c j : ℂ) * z ^ n j‖ ^ 2))).measurable
      _ ≤ _ := liminf_le_of_le ⟨0, by simp⟩ fun a ha => by
          obtain ⟨M, hM⟩ := ha.exists
          exact hM.trans (key M)
  have hi : Integrable (fun z => ‖(((1 - ‖z‖ ^ 2) ^ l : ℝ) : ℂ) * S c n z‖ ^ 2) mu := by
    refine ⟨(hm.norm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
    exact F.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hm).2 hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _) hi.1]
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg b0) F

/-! ### the lacunary series -/

def N (j : ℕ) : ℕ := 2 ^ (j + 1)
def a (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

lemma N2 (j : ℕ) : 2 ≤ N j := by
  unfold N; rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
lemma Ninj : Function.Injective N := fun i j h => by
  have := Nat.pow_right_injective le_rfl h; omega
lemma a_pos (j : ℕ) : 0 < a j := by unfold a; positivity
lemma a_le (j : ℕ) : a j ≤ 1 := by
  unfold a; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
lemma a_sq : Summable fun j => a j ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine this.congr fun j => ?_
  simp [a]

/-- admissibility by polynomial bounds -/
lemma ad_of {c : ℕ → ℝ} {d : ℕ} (hd : d ≤ 2) {C : ℝ} (hc : ∀ j, |c j| ≤ C * (N j : ℝ) ^ 2) :
    Ad c (fun j => N j - d) := by
  refine ⟨fun i j h => Ninj ?_, fun r h0 h1 => ?_⟩
  · have := N2 i; have := N2 j; change N i - d = N j - d at h; omega
  · have s : Summable fun m : ℕ => ((m : ℝ) + d) ^ 2 * r ^ m := by
      have t : ∀ k : ℕ, Summable fun m : ℕ => (m : ℝ) ^ k * r ^ m := fun k =>
        summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg h0])
      refine (((t 2).add ((t 1).mul_left (2 * d : ℝ))).add ((t 0).mul_left (d ^ 2 : ℝ))).congr
        fun m => ?_
      ring
    have inj : Function.Injective fun j => N j - d := fun i j h => Ninj (by
      have := N2 i; have := N2 j; change N i - d = N j - d at h; omega)
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((s.comp_injective inj).mul_left C)
    simp only [Function.comp]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((N j - d : ℕ) : ℝ) + d = N j := by
      have := N2 j
      rw [Nat.cast_sub (by omega)]; ring
    rw [this]; exact hc j

lemma lac (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (M : ℕ) :
    ∑ j ∈ Finset.range M, (N j : ℝ) * r ^ (N j - 1) ≤ 2 * ∑ m ∈ Finset.range (2 ^ M), r ^ m := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_two, Finset.sum_range_add]
    have : ((2 ^ M : ℕ) : ℝ) * r ^ (N M - 1) ≤ ∑ x ∈ Finset.range (2 ^ M), r ^ (2 ^ M + x) := by
      have := Finset.card_nsmul_le_sum (Finset.range (2 ^ M)) (fun x => r ^ (2 ^ M + x))
        (r ^ (N M - 1)) fun x hx => by
          refine pow_le_pow_of_le_one h0 h1 ?_
          have := Finset.mem_range.1 hx
          unfold N; rw [pow_succ]; omega
      simpa using this
    have hN : (N M : ℝ) = 2 * ((2 ^ M : ℕ) : ℝ) := by unfold N; push_cast; ring
    rw [hN]; linarith

lemma lac' (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (M : ℕ) :
    (1 - r) * ∑ j ∈ Finset.range M, (N j : ℝ) * r ^ (N j - 1) ≤ 2 := by
  have g := geom_sum_mul_neg r (2 ^ M)
  have := mul_le_mul_of_nonneg_left (lac r h0 h1.le M) (sub_nonneg.2 h1.le)
  have p : 0 ≤ r ^ (2 ^ M) := by positivity
  nlinarith

end BH

end

end PartH

section PartI

open OMA.S_mo_299031 MeasureTheory Filter Complex
open scoped ContDiff ENNReal Topology ComplexConjugate

noncomputable section
namespace BH

/-- coefficients of ∂₀h -/
def dd (j : ℕ) : ℝ := (4 * (N j : ℝ) ^ 2 + 8 * N j) * a j

lemma dd_pos (j : ℕ) : 0 ≤ dd j := by unfold dd; have := a_pos j; positivity

lemma dd_le (j : ℕ) : |dd j| ≤ 12 * (N j : ℝ) ^ 2 := by
  rw [abs_of_nonneg (dd_pos j), dd]
  have h1 : (2 : ℝ) ≤ N j := by exact_mod_cast N2 j
  have h2 := a_le j
  have h3 := (a_pos j).le
  have : (4 * (N j : ℝ) ^ 2 + 8 * N j) ≤ 12 * (N j : ℝ) ^ 2 := by nlinarith
  calc _ ≤ (4 * (N j : ℝ) ^ 2 + 8 * N j) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by linarith

lemma ad_dd : Ad dd (fun j => N j - 1) := ad_of one_le_two dd_le

/-- radial cut-off weight -/
def cw (ρ : ℝ) (r : ℝ) : ℝ := if r < ρ then 1 - r ^ 2 else 0

lemma cw_meas (ρ : ℝ) : Measurable fun z : ℂ => cw ρ ‖z‖ :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

lemma cw_nonneg {ρ r : ℝ} (hρ : ρ ≤ 1) (h0 : 0 ≤ r) : 0 ≤ cw ρ r := by
  unfold cw; split_ifs with h
  · nlinarith
  · exact le_rfl

lemma cw_le {ρ r : ℝ} (hρ : ρ ≤ 1) (h0 : 0 ≤ r) : cw ρ r ≤ 1 := by
  unfold cw; split_ifs with h
  · nlinarith
  · exact zero_le_one

/-- the truncated multiplier -/
def Mu (M : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range M, (N j : ℂ) * conj z ^ (N j - 1)

lemma Mu_bd {ρ : ℝ} (hρ : ρ ≤ 1) (M : ℕ) (z : ℂ) : ‖(cw ρ ‖z‖ : ℂ) * Mu M z‖ ≤ 4 := by
  by_cases h : ‖z‖ < ρ
  · have h1 : ‖z‖ < 1 := h.trans_le hρ
    have l := lac' ‖z‖ (norm_nonneg _) h1 M
    have m : ‖Mu M z‖ ≤ ∑ j ∈ Finset.range M, (N j : ℝ) * ‖z‖ ^ (N j - 1) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cw_nonneg hρ (norm_nonneg _)), cw,
      if_pos h]
    have z0 := norm_nonneg z
    have p0 : 0 ≤ ∑ j ∈ Finset.range M, (N j : ℝ) * ‖z‖ ^ (N j - 1) :=
      Finset.sum_nonneg fun j _ => by positivity
    calc _ ≤ (1 - ‖z‖ ^ 2) * ∑ j ∈ Finset.range M, (N j : ℝ) * ‖z‖ ^ (N j - 1) :=
          mul_le_mul_of_nonneg_left m (by nlinarith)
      _ = (1 + ‖z‖) * ((1 - ‖z‖) * ∑ j ∈ Finset.range M, (N j : ℝ) * ‖z‖ ^ (N j - 1)) := by ring
      _ ≤ (1 + ‖z‖) * 2 := mul_le_mul_of_nonneg_left l (by linarith)
      _ ≤ 4 := by linarith
  · simp [cw, h]

def mr (ρ : ℝ) (b : ℕ) : ℝ := ∫ z, cw ρ ‖z‖ * ‖z‖ ^ (2 * b) ∂mu

lemma bdInt {f : ℂ → ℂ} {ρ : ℝ} (hρ : ρ ≤ 1) (hf : Continuous f) :
    Integrable (fun z => (cw ρ ‖z‖ : ℂ) * f z) mu :=
  (intmu hf).bdd_mul (c := 1) (Complex.measurable_ofReal.comp (cw_meas ρ)).aestronglyMeasurable
    (Eventually.of_forall fun z => by
      rw [Complex.norm_real, Real.norm_of_nonneg (cw_nonneg hρ (norm_nonneg _))]
      exact cw_le hρ (norm_nonneg _))

lemma pair1 {ρ : ℝ} (hρ : ρ ≤ 1) {a b : ℕ} (hb : 1 ≤ b) :
    ∫ z, (cw ρ ‖z‖ : ℂ) * (((z ^ a).re : ℂ) * conj z ^ b) ∂mu
      = if a = b then ((mr ρ b / 2 : ℝ) : ℂ) else 0 := by
  have e : ∀ z : ℂ, (cw ρ ‖z‖ : ℂ) * (((z ^ a).re : ℂ) * conj z ^ b)
      = (1 / 2 : ℂ) * ((cw ρ ‖z‖ : ℂ) * (z ^ a * conj z ^ b))
        + (1 / 2 : ℂ) * ((cw ρ ‖z‖ : ℂ) * (z ^ 0 * conj z ^ (a + b))) := fun z => by
    rw [Complex.re_eq_add_conj, map_pow, pow_add]; ring
  simp_rw [e]
  rw [integral_add ((bdInt hρ (by fun_prop)).const_mul _) ((bdInt hρ (by fun_prop)).const_mul _),
    integral_const_mul, integral_const_mul, ortho_mon (a := 0) (b := a + b) (by omega)]
  split_ifs with h
  · subst h; rw [diag, mr]; push_cast; ring
  · rw [ortho_mon h]; simp

lemma pairM {ρ : ℝ} (hρ : ρ ≤ 1) (M i : ℕ) :
    ∫ z, (cw ρ ‖z‖ : ℂ) * (((z ^ (N i - 1)).re : ℂ) * Mu M z) ∂mu
      = if i < M then ((N i * mr ρ (N i - 1) / 2 : ℝ) : ℂ) else 0 := by
  have e : ∀ z : ℂ, (cw ρ ‖z‖ : ℂ) * (((z ^ (N i - 1)).re : ℂ) * Mu M z)
      = ∑ j ∈ Finset.range M, (N j : ℂ) *
        ((cw ρ ‖z‖ : ℂ) * (((z ^ (N i - 1)).re : ℂ) * conj z ^ (N j - 1))) := fun z => by
    simp only [Mu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => (bdInt hρ (by fun_prop)).const_mul _]
  have k : ∀ j, ∫ z, (N j : ℂ) * ((cw ρ ‖z‖ : ℂ) * (((z ^ (N i - 1)).re : ℂ) *
      conj z ^ (N j - 1))) ∂mu = if i = j then ((N i * mr ρ (N i - 1) / 2 : ℝ) : ℂ) else 0 :=
    fun j => by
      have := N2 j
      have := N2 i
      rw [integral_const_mul, pair1 hρ (by omega)]
      by_cases h : i = j
      · subst h; simp; ring
      · have : ¬ (N i - 1 = N j - 1) := fun hn => h (Ninj (by omega))
        simp [h, this]
  simp_rw [k]
  simp

lemma trunc {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1) (M : ℕ)
    (hI : Integrable (fun z => (S dd (fun j => N j - 1) z).re) mu) :
    ∑ i ∈ Finset.range M, dd i * (N i * mr ρ (N i - 1) / 2)
      ≤ 4 * ∫ z, |(S dd (fun j => N j - 1) z).re| ∂mu := by
  set F : ℕ → ℂ → ℂ := fun i z => (dd i : ℂ) *
    ((cw ρ ‖z‖ : ℂ) * (((z ^ (N i - 1)).re : ℂ) * Mu M z)) with hF
  have cM : Continuous (Mu M) := by unfold Mu; fun_prop
  have iF : ∀ i, Integrable (F i) mu := fun i => (bdInt hρ.le (by fun_prop)).const_mul _
  have nF : ∀ i z, ‖F i z‖ ≤ |dd i| * ρ ^ (N i - 1) * 4 := fun i z => by
    have hh : F i z = (dd i : ℂ) * (((z ^ (N i - 1)).re : ℂ) * ((cw ρ ‖z‖ : ℂ) * Mu M z)) := by
      simp only [hF]; ring
    by_cases h : ‖z‖ < ρ
    · rw [hh, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul ((Complex.abs_re_le_norm _).trans ?_) (Mu_bd hρ.le M z) (norm_nonneg _)
        (by positivity)
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h.le _
    · have : F i z = 0 := by simp [hF, cw, h]
      rw [this, norm_zero]; positivity
  have sF : Summable fun i => ∫ z, ‖F i z‖ ∂mu := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun z => norm_nonneg _) (fun i => ?_)
      (((ad_dd.sum ρ h0 hρ).mul_right 4).mul_right (mu.real Set.univ))
    refine (integral_mono (iF i).norm (integrable_const _) (nF i)).trans ?_
    simp [mul_comm]
  have hs := hasSum_integral_of_summable_integral_norm iF sF
  have v : ∀ i, ∫ z, F i z ∂mu
      = if i < M then ((dd i * (N i * mr ρ (N i - 1) / 2) : ℝ) : ℂ) else 0 := fun i => by
    simp only [hF]
    rw [integral_const_mul, pairM hρ.le]
    split_ifs <;> simp
  simp_rw [v] at hs
  have hs2 := hs.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range M) fun i hi => by
    rw [if_neg (by simpa using hi)])
  have T : ∀ᵐ z ∂mu, ∑' i, F i z = ((S dd (fun j => N j - 1) z).re : ℂ) *
      ((cw ρ ‖z‖ : ℂ) * Mu M z) := by
    filter_upwards [mu_ae] with z hz
    have h1 := (Complex.hasSum_re (ad_dd.summ hz).hasSum)
    have h2 := (Complex.hasSum_ofReal.2 h1).mul_right ((cw ρ ‖z‖ : ℂ) * Mu M z)
    rw [← S] at h2
    rw [← h2.tsum_eq]
    refine tsum_congr fun i => ?_
    simp only [hF, Complex.re_ofReal_mul]; push_cast; ring
  rw [integral_congr_ae T] at hs2
  have B : ‖∫ z, ((S dd (fun j => N j - 1) z).re : ℂ) * ((cw ρ ‖z‖ : ℂ) * Mu M z) ∂mu‖
      ≤ ∫ z, 4 * |(S dd (fun j => N j - 1) z).re| ∂mu := by
    refine norm_integral_le_of_norm_le (hI.abs.const_mul 4) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (Mu_bd hρ.le M z) (abs_nonneg _)
  rw [hs2, integral_const_mul] at B
  refine le_trans (le_trans (le_abs_self _) (le_of_eq ?_)) B
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  rw [ofReal_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

lemma mr_lim (b : ℕ) : Tendsto (fun k : ℕ => mr (1 - 1 / ((k : ℝ) + 1)) b) atTop (𝓝 (mom 1 b)) := by
  have hρ : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    have : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_) (integrable_const _)
    (fun k => ?_) ?_
  · exact ((cw_meas _).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [mu_ae] with z hz
    rw [norm_mul, Real.norm_of_nonneg (cw_nonneg (hρ k) (norm_nonneg _)), norm_pow, norm_norm]
    exact mul_le_one₀ (cw_le (hρ k) (norm_nonneg _)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hz.le)
  · filter_upwards [mu_ae] with z hz
    refine tendsto_const_nhds.congr' ?_
    have : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1
    rw [sub_zero] at this
    filter_upwards [this.eventually (lt_mem_nhds hz)] with k hk
    simp only [cw, if_pos hk, pow_one]

/-- ∂₀h is not integrable -/
lemma nonL1 (hI : Integrable (fun z => (S dd (fun j => N j - 1) z).re) mu) : False := by
  set A := 4 * ∫ z, |(S dd (fun j => N j - 1) z).re| ∂mu
  have h1 : ∀ M, ∑ i ∈ Finset.range M, dd i * (N i * mom 1 (N i - 1) / 2) ≤ A := fun M => by
    refine le_of_tendsto' (tendsto_finsetSum _ fun i _ =>
      (((mr_lim (N i - 1)).const_mul (N i : ℝ)).div_const 2).const_mul (dd i)) fun k => ?_
    refine trunc (ρ := 1 - 1 / ((k : ℝ) + 1)) ?_ ?_ M hI
    · rw [sub_nonneg, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    · have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have h2 : ∀ i : ℕ, 1 / ((i : ℝ) + 1) ≤ dd i * (N i * mom 1 (N i - 1) / 2) := fun i => by
    have e : ((N i - 1 : ℕ) : ℝ) = N i - 1 := by
      have := N2 i
      rw [Nat.cast_sub (by omega)]; simp
    have hN : (2 : ℝ) ≤ N i := by exact_mod_cast N2 i
    rw [mom, mom1, e, dd, a]
    have hpi : (1:ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have : (4 * (N i : ℝ) ^ 2 + 8 * N i) * (1 / ((i : ℝ) + 1)) * (N i * (2 * Real.pi ^ 2 /
        ((N i - 1 + 1) * (N i - 1 + 2) * (N i - 1 + 3))) / 2)
        = (1 / ((i : ℝ) + 1)) * (Real.pi ^ 2 * (4 * N i / (N i + 1))) := by
      have : (N i : ℝ) - 1 + 1 ≠ 0 := by linarith
      have : (N i : ℝ) - 1 + 2 ≠ 0 := by linarith
      have : (N i : ℝ) - 1 + 3 ≠ 0 := by linarith
      have : (N i : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [this]
    refine le_mul_of_one_le_right (by positivity) ?_
    refine one_le_mul_of_one_le_of_one_le hpi ?_
    rw [one_le_div (by linarith)]; linarith
  obtain ⟨M, hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop A).exists
  exact absurd ((Finset.sum_le_sum fun i _ => h2 i).trans (h1 M)) (not_le.2 hM)

end BH

end

end PartI

section PartJ

open OMA.S_mo_299031 MeasureTheory Filter Complex
open scoped ContDiff ENNReal Topology ComplexConjugate

noncomputable section
namespace BH

/-! ### derivatives of the series -/

lemma S_diff {c : ℕ → ℝ} {n : ℕ → ℕ} (h : Ad c n) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (S c n) (S (fun j => n j * c j) (fun j => n j - 1) z) z := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hz
  have hU : IsOpen (Metric.ball (0:ℂ) ρ) := Metric.isOpen_ball
  have hzU : z ∈ Metric.ball (0:ℂ) ρ := by simpa using h1
  have hd : ∀ j, DifferentiableOn ℂ (fun w : ℂ => (c j : ℂ) * w ^ n j) (Metric.ball 0 ρ) :=
    fun j => by fun_prop
  have hb : ∀ j, ∀ w ∈ Metric.ball (0:ℂ) ρ, ‖(c j : ℂ) * w ^ n j‖ ≤ |c j| * ρ ^ n j :=
    fun j w hw => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      have : ‖w‖ ≤ ρ := by simpa using (mem_ball_zero_iff.1 hw).le
      gcongr
  have hs := h.sum ρ ((norm_nonneg z).trans h1.le) h2
  have a1 := ((differentiableOn_tsum_of_summable_norm hs hd hU hb) z hzU).differentiableAt
    (hU.mem_nhds hzU)
  have a2 := hasSum_deriv_of_summable_norm hs hd hU hb hzU
  have e : S (fun j => n j * c j) (fun j => n j - 1) z = deriv (S c n) z := by
    rw [show deriv (S c n) z = _ from a2.tsum_eq.symm]
    refine tsum_congr fun j => ?_
    simp; ring
  rw [e]; exact a1.hasDerivAt

/-! ### real parts composed with `zc` -/

def ze : Fin 4 → ℂ := ![1, I, 0, 0]

def zcL : Domain →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := zc
    map_add' := fun x y => by apply Complex.ext <;> simp [zc]
    map_smul' := fun c x => by apply Complex.ext <;> simp [zc] }

lemma zcL_apply (x) : zcL x = zc x := rfl

lemma zcL_single (i : Fin 4) : zcL (EuclideanSpace.single i 1) = ze i := by
  rw [zcL_apply]
  fin_cases i <;> apply Complex.ext <;> simp [zc, ze]

lemma zc_lt {x : Domain} (hx : x ∈ ball) : ‖zc x‖ < 1 := by
  have h := norm_zw x
  have : ‖x‖ < 1 := by simpa [ball] using hx
  have h2 : ‖zc x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x, sq_nonneg ‖wc x‖]
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h2

def R (Φ : ℂ → ℂ) (x : Domain) : ℝ := (Φ (zc x)).re

lemma D_R {Φ : ℂ → ℂ} {d : ℂ} {x : Domain} (h : HasDerivAt Φ d (zc x)) (i : Fin 4) :
    D i (R Φ) x = (ze i * d).re := by
  have h1 : HasFDerivAt (fun y => Φ (zcL y)) _ x :=
    (h.hasFDerivAt.restrictScalars ℝ).comp x zcL.hasFDerivAt
  have h2 := (Complex.reCLM.hasFDerivAt.comp x h1).fderiv
  change fderiv ℝ (Complex.reCLM ∘ fun y => Φ (zcL y)) x _ = _
  rw [h2]
  simp [zcL_single]

lemma Sm_R {Φ : ℂ → ℂ} (h : DifferentiableOn ℂ Φ (Metric.ball 0 1)) : Sm (R Φ) := by
  have h1 : ContDiffOn ℝ ∞ Φ (Metric.ball 0 1) :=
    (h.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (fun x => Φ (zcL x)) ball :=
    h1.comp zcL.contDiff.contDiffOn fun x hx => by simpa using! zc_lt hx
  exact Complex.reCLM.contDiff.comp_contDiffOn h2

lemma S_on {c : ℕ → ℝ} {n : ℕ → ℕ} (h : Ad c n) : DifferentiableOn ℂ (S c n) (Metric.ball 0 1) :=
  fun z hz => (S_diff h (by simpa using hz)).differentiableAt.differentiableWithinAt

/-! ### the concrete functions -/

def c1 (j : ℕ) : ℝ := N j * a j
def c2 (j : ℕ) : ℝ := ((N j - 1 : ℕ) : ℝ) * c1 j
def hh (j : ℕ) : ℝ := (8 + 4 * N j) * a j

def F0 : ℂ → ℂ := S a N
def F1 : ℂ → ℂ := S c1 (fun j => N j - 1)
def F2 : ℂ → ℂ := S c2 (fun j => N j - 2)
def H0 : ℂ → ℂ := S hh N
def H1 : ℂ → ℂ := S dd (fun j => N j - 1)

lemma N2r (j : ℕ) : (2:ℝ) ≤ N j := by exact_mod_cast N2 j
lemma Nm (j : ℕ) : ((N j - 1 : ℕ) : ℝ) = N j - 1 := by
  have := N2 j
  rw [Nat.cast_sub (by omega)]; simp
lemma Nm2 (j : ℕ) : ((N j - 2 : ℕ) : ℝ) = N j - 2 := by
  have := N2 j
  rw [Nat.cast_sub (by omega)]; simp

lemma ad_a : Ad a N := ad_of (d := 0) (by norm_num) (C := 1) fun j => by
  rw [abs_of_pos (a_pos j)]; nlinarith [a_le j, N2r j]
lemma ad_c1 : Ad c1 (fun j => N j - 1) := ad_of (C := 1) one_le_two fun j => by
  have := a_pos j; have := a_le j; have := N2r j
  rw [c1, abs_of_nonneg (by positivity)]; nlinarith
lemma ad_c2 : Ad c2 (fun j => N j - 2) := ad_of (C := 1) le_rfl fun j => by
  have := a_pos j; have := a_le j; have := N2r j
  rw [c2, c1, abs_of_nonneg (by positivity), Nm]
  have : (N j : ℝ) * a j ≤ N j := by nlinarith
  nlinarith
lemma ad_hh : Ad hh N := ad_of (d := 0) (C := 8) (by norm_num) fun j => by
  have := a_pos j; have := a_le j; have := N2r j
  rw [hh, abs_of_nonneg (by positivity)]
  have : (8 + 4 * (N j : ℝ)) * a j ≤ 8 + 4 * N j := by nlinarith
  nlinarith

lemma d0 {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt F0 (F1 z) z := S_diff ad_a hz
lemma d1 {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt F1 (F2 z) z := by
  have := S_diff ad_c1 hz
  simp only [Nat.sub_sub] at this
  exact this
lemma dH {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt H0 (H1 z) z := by
  have := S_diff ad_hh hz
  have e : (fun j => (N j : ℝ) * hh j) = dd := by ext j; simp only [hh, dd]; ring
  rw [e] at this; exact this

lemma H_eq {z : ℂ} (hz : ‖z‖ < 1) : H0 z = 8 * F0 z + 4 * (z * F1 z) := by
  have s0 := (ad_a.summ hz).hasSum
  have s1 := (ad_c1.summ hz).hasSum
  have := (s0.mul_left 8).add ((s1.mul_left z).mul_left 4)
  refine (HasSum.tsum_eq (this.congr_fun fun j => ?_))
  have p : z ^ N j = z * z ^ (N j - 1) := by
    rw [← pow_succ']; congr 1; have := N2 j; omega
  simp only [hh, c1]; rw [p]; push_cast; ring

/-! ### size estimates -/

lemma F1_bd {z : ℂ} (hz : ‖z‖ < 1) : (1 - ‖z‖) * ‖F1 z‖ ≤ 2 := by
  have h1 : Tendsto (fun M => (1 - ‖z‖) * ‖∑ j ∈ Finset.range M, (c1 j : ℂ) * z ^ (N j - 1)‖) atTop
      (𝓝 ((1 - ‖z‖) * ‖F1 z‖)) := ((ad_c1.summ hz).hasSum.tendsto_sum_nat.norm).const_mul _
  refine le_of_tendsto' h1 fun M => ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) (lac' ‖z‖ (norm_nonneg _) hz M)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := a_pos j; have := a_le j; have := N2r j
  rw [c1, abs_of_nonneg (by positivity)]; nlinarith

/-- `(1-r) * N * r^N ≤ 1` -/
lemma one_term {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) : (1 - r) * (n * r ^ n) ≤ 1 := by
  have g := geom_sum_mul_neg r n
  have := Finset.card_nsmul_le_sum (Finset.range n) (fun x => r ^ x) (r ^ n) fun x hx =>
    pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hx).le
  simp only [Finset.card_range, nsmul_eq_mul] at this
  have p : 0 ≤ r ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 h1)]

lemma F0_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ < 1 → (1 - ‖z‖) * ‖F0 z‖ ^ 4 ≤ C := by
  set q : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ) with hq
  have q0 : 0 < q := by positivity
  have q1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have q4 : q ^ 4 = 1 / 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have sq := summable_geometric_of_lt_one q0.le q1
  refine ⟨(∑' j : ℕ, q ^ j) ^ 4, by positivity, fun z hz => ?_⟩
  set t : ℝ := (1 - ‖z‖) ^ (1 / 4 : ℝ) with ht
  have hz' : 0 ≤ 1 - ‖z‖ := by linarith
  have t0 : 0 ≤ t := by positivity
  have t4 : t ^ 4 = 1 - ‖z‖ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hz']; norm_num
  have term : ∀ j, t * ‖(a j : ℂ) * z ^ N j‖ ≤ q ^ j := fun j => by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    rw [mul_pow, t4, ← pow_mul, mul_comm j 4, pow_mul, q4, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (a_pos j).le]
    have o := one_term (norm_nonneg z) hz.le (N j)
    set y := ‖z‖ ^ N j with hy
    have y0 : 0 ≤ y := by positivity
    have y1 : y ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
    have b : (a j * y) ^ 4 ≤ y := by
      have e1 : a j * y ≤ y := mul_le_of_le_one_left y0 (a_le j)
      have e2 : (a j * y) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (mul_nonneg (a_pos j).le y0) e1 4
      exact e2.trans (pow_le_of_le_one y0 y1 (by norm_num))
    have nj : (2:ℝ) ^ j ≤ N j := by
      unfold N; push_cast; rw [pow_succ]; nlinarith [show (0:ℝ) < 2 ^ j by positivity]
    have : (1 - ‖z‖) * y * 2 ^ j ≤ 1 := by
      refine le_trans ?_ o
      have := mul_le_mul_of_nonneg_left nj (mul_nonneg hz' y0)
      linarith
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_left b hz'
    nlinarith [show (0:ℝ) < 2 ^ j by positivity]
  have sn : Summable fun j => ‖(a j : ℂ) * z ^ N j‖ := by
    refine (ad_a.sum ‖z‖ (norm_nonneg _) hz).congr fun j => by simp
  have : t * ‖F0 z‖ ≤ ∑' j : ℕ, q ^ j :=
    calc t * ‖F0 z‖ ≤ t * ∑' j, ‖(a j : ℂ) * z ^ N j‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm sn) t0
      _ = ∑' j, t * ‖(a j : ℂ) * z ^ N j‖ := tsum_mul_left.symm
      _ ≤ _ := (sn.mul_left t).tsum_le_tsum term sq
  rw [← t4, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) this 4

/-- the weight `1/(1-|z|)` is integrable -/
lemma wInt : Integrable (fun z : ℂ => (1 - ‖z‖)⁻¹) mu := by
  have hm : Measurable fun z : ℂ => (1 - ‖z‖)⁻¹ := by fun_prop
  rw [mu, integrable_withDensity_iff_integrable_smul₀' (by
    exact (rho_cont.measurable.ennreal_ofReal).aemeasurable) (by simp)]
  have e : ∀ z, (ENNReal.ofReal (rho z)).toReal = rho z := fun z =>
    ENNReal.toReal_ofReal (le_max_right _ _)
  simp_rw [e]
  have ib : Integrable ((Metric.ball (0:ℂ) 1).indicator fun _ => 2 * Real.pi) :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const (by
      simp [Complex.volume_ball]))
  refine ib.mono (rho_cont.measurable.mul hm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  by_cases h : ‖z‖ < 1
  · rw [Set.indicator_of_mem (by simpa using h)]
    have z0 := norm_nonneg z
    have : 0 < 1 - ‖z‖ := by linarith
    have : rho z = (1 - ‖z‖) * (Real.pi * (1 + ‖z‖)) := by
      rw [rho, max_eq_left (mul_nonneg Real.pi_pos.le (by nlinarith))]; ring
    rw [this, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ (by linarith), one_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.pi_pos]
  · have : rho z = 0 := by
      rw [rho, max_eq_right]
      exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by nlinarith)
    simp [this]

lemma F0_L4 : MemLp F0 4 mu := by
  obtain ⟨C, hC, h⟩ := F0_bd
  have hm : AEStronglyMeasurable F0 mu := ad_a.aesm
  rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
  have e : ∀ z, ‖F0 z‖ ^ (4:ℝ≥0∞).toReal = ‖F0 z‖ ^ 4 := fun z => by
    rw [show (4:ℝ≥0∞).toReal = ((4:ℕ):ℝ) by simp, Real.rpow_natCast]
  simp_rw [e]
  refine (wInt.const_mul C).mono (hm.norm.pow 4) ?_
  filter_upwards [mu_ae] with z hz
  have p : 0 < 1 - ‖z‖ := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ p, mul_comm]
  exact h z hz

lemma pi2 : 0 < Real.pi ^ 2 := by positivity

lemma F1_L2 : MemLp F1 2 mu := by
  have := (ad_c1.l2 0 (a_sq.mul_left (Real.pi ^ 2)) fun j => ?_).1
  · simp only [pow_zero, ofReal_one, one_mul] at this; exact this
  · have := N2r j
    rw [mom, mul_zero, mom0, Nm, c1]
    have e : ((N j : ℝ) * a j) ^ 2 * (Real.pi ^ 2 / (((N j : ℝ) - 1 + 1) * (N j - 1 + 2)))
        = Real.pi ^ 2 * a j ^ 2 * (N j / (N j + 1)) := by
      have : (N j : ℝ) - 1 + 1 ≠ 0 := by linarith
      have : (N j : ℝ) - 1 + 2 ≠ 0 := by linarith
      have : (N j : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))

lemma F2_L2 : MemLp (fun z => (((1 - ‖z‖ ^ 2) ^ 1 : ℝ) : ℂ) * F2 z) 2 mu := by
  refine (ad_c2.l2 1 (a_sq.mul_left (6 * Real.pi ^ 2)) fun j => ?_).1
  have h2 := N2r j
  rw [mom, mul_one, mom2, Nm2, c2, c1, Nm]
  have e : (((N j : ℝ) - 1) * (N j * a j)) ^ 2 * (6 * Real.pi ^ 2 /
      (((N j : ℝ) - 2 + 1) * (N j - 2 + 2) * (N j - 2 + 3) * (N j - 2 + 4)))
      = 6 * Real.pi ^ 2 * a j ^ 2 * (((N j - 1) * N j) / ((N j + 1) * (N j + 2))) := by
    have : (N j : ℝ) - 2 + 1 ≠ 0 := by linarith
    have : (N j : ℝ) - 2 + 2 ≠ 0 := by linarith
    have : (N j : ℝ) - 2 + 3 ≠ 0 := by linarith
    have : (N j : ℝ) - 2 + 4 ≠ 0 := by linarith
    have : (N j : ℝ) + 1 ≠ 0 := by linarith
    have : (N j : ℝ) + 2 ≠ 0 := by linarith
    field_simp; ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by nlinarith))

/-- tails of the series of `h` -/
lemma tail_L2 (m : ℕ) : MemLp (S (fun j => hh (j + m)) (fun j => N (j + m))) 2 mu ∧
    ∫ z, ‖S (fun j => hh (j + m)) (fun j => N (j + m)) z‖ ^ 2 ∂mu
      ≤ ∑' j, 64 * Real.pi ^ 2 * a (j + m) ^ 2 := by
  have ad : Ad (fun j => hh (j + m)) (fun j => N (j + m)) :=
    ⟨fun i j h => by have := Ninj h; omega, fun r h0 h1 =>
      (summable_nat_add_iff (f := fun j => |hh j| * r ^ N j) m).2 (ad_hh.sum r h0 h1)⟩
  have sb : Summable fun j => 64 * Real.pi ^ 2 * a (j + m) ^ 2 :=
    ((summable_nat_add_iff m).2 a_sq).mul_left _
  have := ad.l2 0 sb fun j => ?_
  · simp only [pow_zero, ofReal_one, one_mul] at this; exact this
  · generalize j + m = i
    have h2 := N2r i
    rw [mom, mul_zero, mom0, hh]
    have e : ((8 + 4 * (N i : ℝ)) * a i) ^ 2 * (Real.pi ^ 2 / (((N i : ℝ) + 1) * (N i + 2)))
        = 64 * Real.pi ^ 2 * a i ^ 2 * ((N i + 2) / (4 * (N i + 1))) := by
      field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))

end BH

end

end PartJ

section PartK

open OMA.S_mo_299031 MeasureTheory Filter Complex
open scoped ContDiff ENNReal Topology ComplexConjugate

noncomputable section
namespace BH

instance h442 : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← two_mul, show (4:ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

/-! ### coordinates -/

def xc (i : Fin 4) (x : Domain) : ℝ := x i
def dl (i j : Fin 4) : ℝ := if i = j then 1 else 0

lemma xc_sm (i : Fin 4) : Sm (xc i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : Domain →L[ℝ] ℝ).contDiff.contDiffOn

lemma D_xc (i j : Fin 4) (x : Domain) : D j (xc i) x = dl i j := by
  have := (EuclideanSpace.proj (𝕜 := ℝ) i : Domain →L[ℝ] ℝ).hasFDerivAt (x := x) |>.fderiv
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i : Domain →L[ℝ] ℝ) x _ = _
  rw [this]
  simp [dl]

/-- `|x|² - 1` -/
def rr (x : Domain) : ℝ := (∑ i, xc i x * xc i x) - 1

lemma rr_sm : Sm rr := (Sm.sum fun i _ => (xc_sm i).mul (xc_sm i)).sub (Sm.const 1)

lemma D_rr (j : Fin 4) {x : Domain} (hx : x ∈ ball) : D j rr x = 2 * xc j x := by
  unfold rr
  rw [D_sub (Sm.sum fun i _ => (xc_sm i).mul (xc_sm i)) (Sm.const 1) j hx, D_const,
    D_sum (fun i _ => (xc_sm i).mul (xc_sm i)) j hx]
  simp_rw [D_mul (xc_sm _) (xc_sm _) j hx, D_xc]
  fin_cases j <;> simp [Fin.sum_univ_four, dl] <;> ring

lemma rr_eq (x : Domain) : rr x = ‖x‖ ^ 2 - 1 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [rr, xc, sq]

lemma rr_bd {x : Domain} (hx : x ∈ ball) : |rr x| ≤ 1 - ‖zc x‖ ^ 2 := by
  have h := norm_zw x
  have : ‖x‖ < 1 := by simpa [ball] using hx
  have h2 := norm_nonneg x
  rw [rr_eq, abs_of_nonpos (by nlinarith)]
  nlinarith [sq_nonneg ‖wc x‖]

lemma xc_bd (i : Fin 4) {x : Domain} (hx : x ∈ ball) : |xc i x| ≤ 1 := by
  have : ‖x‖ < 1 := by simpa [ball] using hx
  exact (PiLp.norm_apply_le x i).trans this.le

lemma dsum {p : ℂ} (i : Fin 4) : ∑ j, dl i j * (ze j * p).re = (ze i * p).re := by
  simp [dl]

/-! ### the angle functions -/

def G : Domain → ℝ := R F0
def Gi (i : Fin 4) (x : Domain) : ℝ := (ze i * F1 (zc x)).re
def Gij (i j : Fin 4) (x : Domain) : ℝ := (ze j * (ze i * F2 (zc x))).re
def hf : Domain → ℝ := R H0

lemma G_sm : Sm G := Sm_R (S_on ad_a)
lemma hf_sm : Sm hf := Sm_R (S_on ad_hh)
lemma Gi_R (i) : Gi i = R (fun z => ze i * F1 z) := rfl
lemma Gi_sm (i) : Sm (Gi i) := Sm_R ((S_on ad_c1).const_mul (ze i))
lemma D_G (i) {x : Domain} (hx : x ∈ ball) : D i G x = Gi i x := D_R (d0 (zc_lt hx)) i
lemma D_Gi (i j) {x : Domain} (hx : x ∈ ball) : D j (Gi i) x = Gij i j x :=
  D_R ((d1 (zc_lt hx)).const_mul (ze i)) j
lemma D_hf (i) {x : Domain} (hx : x ∈ ball) : D i hf x = (ze i * H1 (zc x)).re :=
  D_R (dH (zc_lt hx)) i

def th (c δ : ℝ) (x : Domain) : ℝ := c * xc 0 x + δ * (rr x * G x)

variable (c δ : ℝ)

lemma th_sm : Sm (th c δ) :=
  ((Sm.const c).mul (xc_sm 0)).add ((Sm.const δ).mul (rr_sm.mul G_sm))

lemma D_th (i) {x : Domain} (hx : x ∈ ball) :
    D i (th c δ) x = c * dl 0 i + δ * (2 * (xc i x * G x) + rr x * Gi i x) := by
  unfold th
  rw [D_add ((Sm.const c).mul (xc_sm 0)) ((Sm.const δ).mul (rr_sm.mul G_sm)) i hx,
    D_cmul c (xc_sm 0) i hx, D_cmul δ (rr_sm.mul G_sm) i hx, D_mul rr_sm G_sm i hx, D_xc,
    D_rr i hx, D_G i hx]
  ring

lemma DD_th (i j) {x : Domain} (hx : x ∈ ball) :
    D j (D i (th c δ)) x = δ * (2 * (dl i j * G x) + 2 * (xc i x * Gi j x) + 2 * (xc j x * Gi i x)
      + rr x * Gij i j x) := by
  have s1 := (xc_sm i).mul G_sm
  have s2 := rr_sm.mul (Gi_sm i)
  have s3 := ((Sm.const 2).mul s1).add s2
  rw [D_congr (fun y hy => D_th c δ i hy) j hx, D_add (Sm.const _) ((Sm.const δ).mul s3) j hx,
    D_const, D_cmul δ s3 j hx, D_add ((Sm.const 2).mul s1) s2 j hx, D_cmul 2 s1 j hx,
    D_mul (xc_sm i) G_sm j hx, D_mul rr_sm (Gi_sm i) j hx, D_xc, D_rr j hx, D_G j hx,
    D_Gi i j hx]
  ring

lemma Lp_th {x : Domain} (hx : x ∈ ball) : Lp (th c δ) x = δ * hf x := by
  simp only [Lp, DD_th c δ _ _ hx, Fin.sum_univ_four]
  have h := congrArg Complex.re (H_eq (zc_lt hx))
  have e : hf x = (H0 (zc x)).re := rfl
  rw [e, h]
  simp [dl, Gi, Gij, ze, G, R, xc, zc]
  ring

/-! ### integrability on the ball -/

lemma ae_ball {P : Domain → Prop} (h : ∀ x ∈ ball, P x) : ∀ᵐ x ∂dx, P x :=
  ae_restrict_of_forall_mem ballOpen.measurableSet h

lemma bl {p : ℝ≥0∞} {f g : Domain → ℝ} {C : ℝ} (hg : Sm g) (hC : ∀ x ∈ ball, |g x| ≤ C)
    (hf : MemLp f p dx) : MemLp (fun x => g x * f x) p dx :=
  hf.of_le_mul (c := C) (hg.aesm.mul hf.1) (ae_ball fun x hx => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

lemma ze_le (i) : ‖ze i‖ ≤ 1 := by fin_cases i <;> simp [ze]

lemma G4 : MemLp G 4 dx := (F0_L4.comp_measurePreserving mpz).re

lemma Gi2 (i) : MemLp (Gi i) 2 dx :=
  ((F1_L2.const_mul (ze i)).comp_measurePreserving mpz).re

lemma Gij_sm (i j) : Sm (Gij i j) := ((Gi_sm i).D j).congr fun _ hx => (D_Gi i j hx).symm

lemma rGij2 (i j) : MemLp (fun x => rr x * Gij i j x) 2 dx := by
  have h := F2_L2.comp_measurePreserving mpz
  refine h.of_le (rr_sm.mul (Gij_sm i j)).aesm (ae_ball fun x hx => ?_)
  have hz := zc_lt hx
  have z0 := norm_nonneg (zc x)
  rw [norm_mul, Function.comp, norm_mul, Complex.norm_real, pow_one,
    Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - ‖zc x‖ ^ 2)]
  refine mul_le_mul (rr_bd hx) ?_ (norm_nonneg _) (by nlinarith)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (ze_le j) (norm_nonneg _) (ze_le i))

lemma rGi_bd (i) {x : Domain} (hx : x ∈ ball) : |rr x * Gi i x| ≤ 4 := by
  have hz := zc_lt hx
  have z0 := norm_nonneg (zc x)
  have h1 : |Gi i x| ≤ ‖F1 (zc x)‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ze_le i)
  rw [abs_mul]
  calc _ ≤ (1 - ‖zc x‖ ^ 2) * ‖F1 (zc x)‖ :=
        mul_le_mul (rr_bd hx) h1 (abs_nonneg _) (by nlinarith)
    _ = (1 + ‖zc x‖) * ((1 - ‖zc x‖) * ‖F1 (zc x)‖) := by ring
    _ ≤ (1 + ‖zc x‖) * 2 := mul_le_mul_of_nonneg_left (F1_bd hz) (by linarith)
    _ ≤ 4 := by linarith

lemma Dth4 (i) : MemLp (D i (th c δ)) 4 dx := by
  have h1 : MemLp (fun _ : Domain => c * dl 0 i) 4 dx := memLp_const _
  have h2 := bl (xc_sm i) (fun x hx => xc_bd i hx) G4
  have h3 : MemLp (fun x => rr x * Gi i x) 4 dx :=
    MemLp.of_bound (rr_sm.mul (Gi_sm i)).aesm 4 (ae_ball fun x hx => rGi_bd i hx)
  refine (h1.add (((h2.const_mul 2).add h3).const_mul δ)).congr_norm ((th_sm c δ).D i).aesm
    (ae_ball fun x hx => ?_)
  rw [D_th c δ i hx]; rfl

lemma DDth2 (i j) : MemLp (D j (D i (th c δ))) 2 dx := by
  have h1 := (G4.mono_exponent (p := 2) (by norm_num)).const_mul (dl i j)
  have h2 := bl (xc_sm i) (fun x hx => xc_bd i hx) (Gi2 j)
  have h3 := bl (xc_sm j) (fun x hx => xc_bd j hx) (Gi2 i)
  refine ((((h1.const_mul 2).add (h2.const_mul 2)).add (h3.const_mul 2)).add
    (rGij2 i j)).const_mul δ |>.congr_norm (((th_sm c δ).D i).D j).aesm (ae_ball fun x hx => ?_)
  rw [DD_th c δ i j hx]; rfl

lemma DthDth (i j) : MemLp (fun x => D i (th c δ) x * D j (th c δ) x) 2 dx :=
  (Dth4 c δ j).mul' (Dth4 c δ i)

/-! ### the Sobolev map -/

def U : Domain → T1 := cir (th c δ)

lemma U_sm : Sm (U c δ) := (th_sm c δ).cir

lemma mem2 {p : ℝ≥0∞} {f : Domain → T1} (h0 : MemLp (fun x => f x 0) p dx)
    (h1 : MemLp (fun x => f x 1) p dx) : MemLp f p dx :=
  MemLp.of_eval_piLp fun i => by fin_cases i; exacts [h0, h1]

def u : SobolevMap 1 where
  value := U c δ
  grad i := D i (U c δ)
  hess i j := D i (D j (U c δ))
  value_mem := mem2
    (MemLp.of_bound ((U_sm c δ).comp1 0).aesm 1 (ae_ball fun _ _ => Real.abs_cos_le_one _))
    (MemLp.of_bound ((U_sm c δ).comp1 1).aesm 1 (ae_ball fun _ _ => Real.abs_sin_le_one _))
  grad_mem i := by
    have h := (Dth4 c δ i).mono_exponent (p := 2) (by norm_num)
    refine mem2 ?_ ?_
    · refine (bl (th_sm c δ).sin.neg (C := 1) (fun x _ => by
        rw [abs_neg]; exact Real.abs_sin_le_one _) h).congr_norm
        (((U_sm c δ).D i).comp1 0).aesm (ae_ball fun x hx => ?_)
      rw [U, Dcir0 (th_sm c δ) i hx]
    · refine (bl (th_sm c δ).cos (C := 1) (fun x _ => Real.abs_cos_le_one _) h).congr_norm
        (((U_sm c δ).D i).comp1 1).aesm (ae_ball fun x hx => ?_)
      rw [U, Dcir1 (th_sm c δ) i hx]
  hess_mem i j := by
    have h := DDth2 c δ j i
    have k := DthDth c δ i j
    have bc : ∀ x ∈ ball, |Real.cos (th c δ x)| ≤ 1 := fun x _ => Real.abs_cos_le_one _
    have bs : ∀ x ∈ ball, |Real.sin (th c δ x)| ≤ 1 := fun x _ => Real.abs_sin_le_one _
    refine mem2 ?_ ?_
    · refine ((bl (th_sm c δ).cos bc k).neg.sub (bl (th_sm c δ).sin bs h)).congr_norm
        ((((U_sm c δ).D j).D i).comp1 0).aesm (ae_ball fun x hx => ?_)
      rw [U, DDcir0 (th_sm c δ) i j hx]; rfl
    · refine ((bl (th_sm c δ).sin bs k).neg.add (bl (th_sm c δ).cos bc h)).congr_norm
        ((((U_sm c δ).D j).D i).comp1 1).aesm (ae_ball fun x hx => ?_)
      rw [U, DDcir1 (th_sm c δ) i j hx]; rfl
  grad_weak i := fun _ ht => ibp ht (U_sm c δ) i
  hess_weak i j := fun _ ht => ibp ht ((U_sm c δ).D j) i
  sphere := ae_ball fun x _ => by
    have h : ‖U c δ x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [U, cir0, cir1, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq _
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

lemma smU : SmU (cir (th c δ)) (u c δ) where
  sm := U_sm c δ
  one := fun x _ => by rw [cir0, cir1]; exact Real.cos_sq_add_sin_sq _
  val := rfl
  gr := fun _ => rfl
  he := fun _ _ => rfl

lemma TL_u {x : Domain} (hx : x ∈ ball) : TL (u c δ) x = δ * hf x := by
  have h := th_sm c δ
  rw [← Lp_th c δ hx]
  simp only [TL, (smU c δ).val, (smU c δ).he, DDcir0 h _ _ hx, DDcir1 h _ _ hx, cir0, cir1, Lp,
    Fin.sum_univ_four]
  linear_combination (D 0 (D 0 (th c δ)) x + D 1 (D 1 (th c δ)) x + D 2 (D 2 (th c δ)) x
    + D 3 (D 3 (th c δ)) x) * Real.sin_sq_add_cos_sq (th c δ x)

/-! ### minimality -/

def Pm (m : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range m, (hh j : ℂ) * z ^ N j

lemma Pm_diff (m : ℕ) : Differentiable ℂ (Pm m) := by unfold Pm; fun_prop

lemma wt_re {Φ : ℂ → ℂ} (h : Differentiable ℂ Φ) : Wt (R Φ) := by
  refine ⟨Sm_R h.differentiableOn, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    h.continuous.continuousOn
  exact ⟨C, fun x hx => (Complex.abs_re_le_norm _).trans (hC _ (by simpa using (zc_lt hx).le))⟩

lemma conjP (m : ℕ) : Conj (R (fun z => (δ : ℂ) * Pm m z)) (R (fun z => -I * ((δ : ℂ) * Pm m z))) := by
  have h1 : Differentiable ℂ (fun z => (δ : ℂ) * Pm m z) := (Pm_diff m).const_mul _
  have h2 : Differentiable ℂ (fun z => -I * ((δ : ℂ) * Pm m z)) := h1.const_mul _
  have e1 : ∀ i x, D i (R (fun z => (δ : ℂ) * Pm m z)) x
      = (ze i * deriv (fun z => (δ : ℂ) * Pm m z) (zc x)).re := fun i x =>
    D_R (h1 _).hasDerivAt i
  have e2 : ∀ i x, D i (R (fun z => -I * ((δ : ℂ) * Pm m z))) x
      = (ze i * (-I * deriv (fun z => (δ : ℂ) * Pm m z) (zc x))).re := fun i x =>
    D_R ((h1 _).hasDerivAt.const_mul (-I)) i
  refine ⟨wt_re h1, wt_re h2, ?_, ?_, ?_, ?_⟩ <;> intro x _
  · rw [e1, e2]; simp [ze]
  · rw [e1, e2]; simp [ze]
  · rw [e1]; simp [ze]
  · rw [e1]; simp [ze]

lemma tail_eq (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Pm m z - H0 z = - S (fun j => hh (j + m)) (fun j => N (j + m)) z := by
  have := (ad_hh.summ hz).sum_add_tsum_nat_add m
  have h : Pm m z + S (fun j => hh (j + m)) (fun j => N (j + m)) z = H0 z := this
  rw [← h]; ring

lemma isMin : IsMinimizer true (u c δ) (u c δ) := by
  refine minimal (smU c δ) (conjP δ) ?_
  have lim : Tendsto (fun m => δ ^ 2 * ∑' j, 64 * Real.pi ^ 2 * a (j + m) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_sum_nat_add fun j => 64 * Real.pi ^ 2 * a j ^ 2).const_mul (δ ^ 2)
    simpa using this
  refine squeeze_zero (fun m => integral_nonneg fun x => sq_nonneg _) (fun m => ?_) lim
  obtain ⟨t1, t2⟩ := tail_L2 m
  have i1 := ((memLp_two_iff_integrable_sq_norm t1.1).1 t1)
  have e : ∫ x, ‖S (fun j => hh (j + m)) (fun j => N (j + m)) (zc x)‖ ^ 2 ∂dx
      = ∫ z, ‖S (fun j => hh (j + m)) (fun j => N (j + m)) z‖ ^ 2 ∂mu := by
    rw [← map_zc]
    exact (integral_map zc_meas.aemeasurable (by rw [map_zc]; exact i1.1)).symm
  have i2 : Integrable (fun x => ‖S (fun j => hh (j + m)) (fun j => N (j + m)) (zc x)‖ ^ 2) dx :=
    mpz.integrable_comp_of_integrable i1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t2 (sq_nonneg δ))
  rw [← e, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (i2.const_mul _)
    (ae_ball fun x hx => ?_)
  simp only
  rw [TL_u c δ hx]
  have : R (fun z => (δ : ℂ) * Pm m z) x - δ * hf x
      = δ * (- S (fun j => hh (j + m)) (fun j => N (j + m)) (zc x)).re := by
    rw [← tail_eq m (zc_lt hx)]; simp [R, hf]; ring
  rw [this, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (by rw [norm_neg])) 2

/-! ### conclusion -/

lemma crossInt (hI : IntegrableBiLaplacian (u c δ)) :
    Integrable (fun x => ∑ i, D i (th c δ) x * D i (Lp (th c δ)) x) dx := by
  have h := key_int (th_sm c δ) (smU c δ) hI
  have n1 : Integrable (fun x => Nn (th c δ) x ^ 2) dx :=
    (memLp_finsetSum _ fun i _ => DthDth c δ i i : MemLp (Nn (th c δ)) 2 dx).integrable_sq
  have n2 : Integrable (fun x => Lp (th c δ) x ^ 2) dx :=
    (memLp_finsetSum _ fun i _ => DDth2 c δ i i : MemLp (Lp (th c δ)) 2 dx).integrable_sq
  have n3 : Integrable (fun x => ∑ j, ∑ i, D j (D i (th c δ)) x ^ 2) dx :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      (DDth2 c δ i j).integrable_sq
  refine ((((n1.sub n2).sub (n3.const_mul 2)).sub h).const_mul (1 / 4)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]; ring

lemma contra (hδ : δ ≠ 0) (h0 : IntegrableBiLaplacian (u 0 δ))
    (h1 : IntegrableBiLaplacian (u 1 δ)) : False := by
  have d := (crossInt 1 δ h1).sub (crossInt 0 δ h0)
  have e : Integrable (fun x => (H1 (zc x)).re) dx := by
    refine (d.const_mul δ⁻¹).congr (ae_ball fun x hx => ?_)
    have l : ∀ c i, D i (Lp (th c δ)) x = δ * (ze i * H1 (zc x)).re := fun c i => by
      rw [D_congr (fun y hy => Lp_th c δ hy) i hx, D_cmul δ hf_sm i hx, D_hf i hx]
    simp only [Pi.sub_apply, l, D_th _ δ _ hx, Fin.sum_univ_four]
    simp [dl, ze]
    field_simp
    ring
  refine nonL1 ?_
  have hm : AEStronglyMeasurable (fun z => (H1 z).re) mu :=
    Complex.continuous_re.comp_aestronglyMeasurable ad_dd.aesm
  exact (mpz.integrable_comp hm).1 e

lemma small {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, δ ≠ 0 ∧ ∀ c, bienergy true (u c δ) ≤ ε := by
  set E := ∫ x, hf x ^ 2 ∂dx
  have hE : 0 ≤ E := integral_nonneg fun x => sq_nonneg _
  refine ⟨√(ε / (E + 1)), (Real.sqrt_pos.2 (by positivity)).ne', fun c => ?_⟩
  set δ := √(ε / (E + 1))
  have : bienergy true (u c δ) = δ ^ 2 * E := by
    rw [energy, ← integral_const_mul]
    exact integral_congr_ae (ae_ball fun x hx => by simp only [TL_u c δ hx]; ring)
  rw [this, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end BH

end

end PartK

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299031.main) := by
  intro h
  obtain ⟨ε, hε, H⟩ := h 1 le_rfl true
  obtain ⟨δ, hδ, hb⟩ := BH.small hε
  exact BH.contra δ hδ (H _ _ (hb 0) (BH.isMin 0 δ)) (H _ _ (hb 1) (BH.isMin 1 δ))
