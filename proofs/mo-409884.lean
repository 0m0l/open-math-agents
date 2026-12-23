import OMAStatements.S_mo_409884

open scoped CStarAlgebra ComplexOrder Matrix
open OMA.S_mo_409884

namespace OMA.Mo409884

universe u v w

variable {D : Type u} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
variable {C : Type v} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem matrix_map_star_mul (f : D →⋆ₐ[ℂ] C) {n : ℕ}
    (m : CStarMatrix (Fin n) (Fin n) D) :
    (star m * m).map f = star (m.map f) * m.map f := by
  ext i j
  simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
    map_sum, map_mul, map_star]

theorem nonneg_induction {R : Type w} [NonUnitalRing R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] {P : R → Prop} (h0 : P 0)
    (hs : ∀ a : R, P (star a * a))
    (ha : ∀ a b, 0 ≤ a → 0 ≤ b → P a → P b → P (a + b))
    {a : R} (h : 0 ≤ a) : P a := by
  have hc := StarOrderedRing.nonneg_iff.mp h
  clear h
  induction hc using AddSubmonoid.closure_induction with
  | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact hs r
  | zero => exact h0
  | add x y hx hy ihx ihy =>
      exact ha x y (StarOrderedRing.nonneg_iff.mpr hx) (StarOrderedRing.nonneg_iff.mpr hy) ihx ihy

theorem matrix_map_nonneg (f : D →⋆ₐ[ℂ] C) {n : ℕ}
    (m : CStarMatrix (Fin n) (Fin n) D) (hm : 0 ≤ m) : 0 ≤ m.map f := by
  apply nonneg_induction (P := fun r => 0 ≤ r.map f) _ _ _ hm
  · have h : (0 : CStarMatrix (Fin n) (Fin n) D).map f = 0 := by ext; simp
    rw [h]
  · intro r
    rw [matrix_map_star_mul]
    exact star_mul_self_nonneg _
  · intro x y _ _ hx hy
    have e : (x + y).map f = x.map f + y.map f := by ext; simp
    rw [e]
    exact add_nonneg hx hy

theorem matrix_diag_nonneg {n : ℕ} {m : CStarMatrix (Fin n) (Fin n) D}
    (hm : 0 ≤ m) (i : Fin n) : 0 ≤ m i i := by
  apply nonneg_induction (P := fun r => 0 ≤ r i i) _ _ _ hm
  · simp
  · intro r
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg _
  · intro x y _ _ hx hy
    exact add_nonneg hx hy

def gram {n : ℕ} (a : Fin n → D) : CStarMatrix (Fin n) (Fin n) D :=
  CStarMatrix.ofMatrix fun i j => star (a i) * a j

theorem gram_apply {n : ℕ} (a : Fin n → D) (i j : Fin n) :
    gram a i j = star (a i) * a j := rfl

theorem gram_nonneg {n : ℕ} (i : Fin n) (a : Fin n → D) : 0 ≤ gram a := by
  let r : CStarMatrix (Fin n) (Fin n) D :=
    CStarMatrix.ofMatrix fun j k => if j = i then a k else 0
  have hr : ∀ j k, r j k = if j = i then a k else 0 := fun _ _ => rfl
  have he : gram a = star r * r := by
    ext j k
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, gram_apply, hr, apply_ite,
      ← ite_mul, ← mul_ite, Finset.sum_ite_eq']
  rw [he]
  exact star_mul_self_nonneg _

theorem cp_nonneg (f : D →CP C) {x : D} (h : 0 ≤ x) : 0 ≤ f x := by
  obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  exact matrix_diag_nonneg
    (f.map_cstarMatrix_nonneg' 1 _ (gram_nonneg (0 : Fin 1) fun _ => a)) 0

theorem cp_mono (f : D →CP C) : Monotone f := by
  intro a b hab
  apply le_of_sub_nonneg
  rw [← map_sub]
  exact cp_nonneg f (sub_nonneg.mpr hab)

theorem cp_star_of_one (f : D →CP C) (a : D) : f (star a) = star (f a) := by
  let v : Fin 2 → D := ![1, a]
  have h := (IsSelfAdjoint.of_nonneg
    (f.map_cstarMatrix_nonneg' 2 (gram v) (gram_nonneg 0 v))).star_eq
  have he := congrArg (fun m : CStarMatrix (Fin 2) (Fin 2) C => m 1 0) h
  change f.toLinearMap (star a) = star (f.toLinearMap a)
  simpa [CStarMatrix.star_apply, CStarMatrix.map_apply, gram_apply, v] using he.symm

theorem cp_mul_right (f : D →CP C) (h1 : f 1 = 1) (a b : D)
    (ha : f (star a * a) = star (f a) * f a) :
    f (b * a) = f b * f a := by
  let v : Fin 3 → D := ![1, a, star b]
  let m := (gram v).map f
  let w : CStarMatrix (Fin 3) (Fin 3) C :=
    CStarMatrix.ofMatrix fun i _ => (![ -f a, 1, 0 ] : Fin 3 → C) i
  have hw : ∀ i j, w i j = (![ -f a, 1, 0 ] : Fin 3 → C) i := fun _ _ => rfl
  have hm : ∀ i j, m i j = f (star (v i) * v j) := fun _ _ => rfl
  have hq : star w * (m * w) = 0 := by
    ext i j
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, hw, hm, Fin.sum_univ_three]
    simp [v, h1, ha, cp_star_of_one f, CStarMatrix.zero_apply]
  have he : m * w = 0 := by
    refine (nonneg_induction (P := fun t => star w * (t * w) = 0 → t * w = 0) ?_ ?_ ?_
      (f.map_cstarMatrix_nonneg' 3 (gram v) (gram_nonneg 0 v))) hq
    · simp
    · intro r h
      have hh : star (r * w) * (r * w) = 0 := by simpa [star_mul, mul_assoc] using h
      have hz : r * w = 0 := by
        have hn := CStarRing.norm_star_mul_self (x := r * w)
        rw [hh, norm_zero] at hn
        exact norm_eq_zero.mp (mul_self_eq_zero.mp hn.symm)
      rw [mul_assoc, hz, mul_zero]
    · intro x y hx hy ihx ihy h
      rw [add_mul, mul_add] at h
      have hp (t : CStarMatrix (Fin 3) (Fin 3) C) (ht : 0 ≤ t) :
          0 ≤ star w * (t * w) := by
        rw [← mul_assoc]
        exact star_left_conjugate_nonneg ht _
      have hx' : star w * (x * w) = 0 :=
        le_antisymm (h ▸ le_add_of_nonneg_right (hp y hy)) (hp x hx)
      have hy' : star w * (y * w) = 0 := by simpa [hx'] using h
      rw [add_mul, ihx hx', ihy hy', add_zero]
  have he' := congrArg (fun x : CStarMatrix (Fin 3) (Fin 3) C => x 2 0) he
  simp [CStarMatrix.mul_apply, hm, hw, Fin.sum_univ_three, v, CStarMatrix.zero_apply] at he'
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using he')

theorem cp_mul_left (f : D →CP C) (h1 : f 1 = 1) (a b : D)
    (ha : f (a * star a) = f a * star (f a)) :
    f (a * b) = f a * f b := by
  have h := cp_mul_right f h1 (star a) (star b) (by simpa [cp_star_of_one f] using ha)
  simpa [star_mul, ← cp_star_of_one f] using congrArg star h

open Filter Topology

instance : TopologicalSpace (ULift.{u} ℕ) := ⊥
instance : DiscreteTopology (ULift.{u} ℕ) := ⟨rfl⟩

abbrev Seq (C : Type v) [CStarAlgebra C] :=
  BoundedContinuousFunction (ULift.{u} ℕ) C

noncomputable instance seqOrder (C : Type v) [CStarAlgebra C] :
    PartialOrder (Seq.{u} C) :=
  CStarAlgebra.spectralOrder _

instance seqStarOrdered (C : Type v) [CStarAlgebra C] :
    StarOrderedRing (Seq.{u} C) :=
  CStarAlgebra.spectralOrderedRing _

noncomputable def seqMk (f : ℕ → C) (r : ℝ) (h : ∀ i, ‖f i‖ ≤ r) : Seq.{u} C :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun i => f i.down) (continuous_of_discreteTopology) r (fun i => h i.down)

noncomputable def seqEval (n : ℕ) : Seq.{u} C →⋆ₐ[ℂ] C where
  toFun x := x ⟨n⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

noncomputable def seqConst : C →⋆ₐ[ℂ] Seq.{u} C where
  toFun x := BoundedContinuousFunction.const (ULift.{u} ℕ) x
  map_zero' := by ext; rfl
  map_one' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  commutes' _ := by ext; rfl
  map_star' _ := by ext; rfl

noncomputable def eventuallyConstant (C : Type v) [CStarAlgebra C] :
    Submodule ℂ (Seq.{u} C) where
  carrier := {x | ∃ c : C, ∀ᶠ n in atTop, x ⟨n⟩ = c}
  zero_mem' := ⟨0, Filter.Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with n hn hm
    exact congrArg₂ (· + ·) hn hm
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    refine ⟨c • a, ?_⟩
    filter_upwards [ha] with n hn
    exact congrArg (c • ·) hn

theorem eventual_value_unique {x : Seq.{u} C} {a b : C}
    (ha : ∀ᶠ n in atTop, x ⟨n⟩ = a) (hb : ∀ᶠ n in atTop, x ⟨n⟩ = b) : a = b := by
  obtain ⟨n, hn, hm⟩ := (ha.and hb).exists
  exact hn.symm.trans hm

noncomputable def eventualValue : eventuallyConstant.{u} C →ₗ[ℂ] C where
  toFun x := Classical.choose x.property
  map_add' x y := by
    apply eventual_value_unique (Classical.choose_spec (x+y).property)
    filter_upwards [Classical.choose_spec x.property, Classical.choose_spec y.property]
      with n hn hm
    exact congrArg₂ (· + ·) hn hm
  map_smul' c x := by
    apply eventual_value_unique (Classical.choose_spec (c • x).property)
    filter_upwards [Classical.choose_spec x.property] with n hn
    exact congrArg (c • ·) hn

theorem eventualValue_spec (x : eventuallyConstant.{u} C) :
    ∀ᶠ n in atTop, x.val ⟨n⟩ = eventualValue x :=
  Classical.choose_spec x.property

theorem exists_sequence_limit (hC : IsInjectiveCStarAlgebra C) :
    ∃ E : Seq.{v} C →CP C,
      ∀ (x : Seq.{v} C) (a : C), (∀ᶠ n in atTop, x ⟨n⟩ = a) → E x = a := by
  have h1 : (1 : Seq.{v} C) ∈ eventuallyConstant C :=
    ⟨1, Filter.Eventually.of_forall fun _ => rfl⟩
  have hs : ∀ x ∈ eventuallyConstant.{v} C, star x ∈ eventuallyConstant.{v} C := by
    rintro x ⟨a, ha⟩
    refine ⟨star a, ?_⟩
    filter_upwards [ha] with n hn
    exact congrArg star hn
  obtain ⟨E, hE⟩ := hC _ _ h1 hs eventualValue (by
    intro k M hM
    have H : ∀ᶠ n in atTop, ∀ i j, (M i j).val ⟨n⟩ = eventualValue (M i j) := by
      exact Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr
        fun j => eventualValue_spec (M i j)
    obtain ⟨n, hn⟩ := H.exists
    have he := matrix_map_nonneg (seqEval n) _ hM
    convert he using 1
    ext i j
    exact (hn i j).symm)
  exact ⟨E, fun x a ha =>
    (hE ⟨x, a, ha⟩).trans (eventual_value_unique (eventualValue_spec ⟨x, a, ha⟩) ha)⟩
theorem nonneg_of_operator_system
    (S : Submodule ℂ D) (f : S →ₗ[ℂ] ℂ)
    (hf : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) S),
      0 ≤ M.map (fun x => (x : D)) → 0 ≤ M.map f)
    (x : S) (hx : 0 ≤ (x : D)) : 0 ≤ f x := by
  let m : CStarMatrix (Fin 1) (Fin 1) S := CStarMatrix.ofMatrix fun _ _ => x
  obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have he : m.map (fun x => (x : D)) = gram (fun _ : Fin 1 => r) := by
    ext i j
    exact hr
  exact matrix_diag_nonneg (hf 1 m (he.symm ▸ gram_nonneg 0 _)) 0

def selfAdjointValue : selfAdjoint D →ₗ[ℝ] D where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def complexifySelfAdjoint (g : D →L[ℝ] ℝ) : D →ₗ[ℂ] ℂ where
  toFun x := (g (realPart x).val : ℂ) + (g (imaginaryPart x).val : ℂ) * Complex.I
  map_add' x y := by
    change (g ((selfAdjointValue.comp realPart) (x + y)) : ℂ) +
      (g ((selfAdjointValue.comp imaginaryPart) (x + y)) : ℂ) * Complex.I =
      ((g ((selfAdjointValue.comp realPart) x) : ℂ) +
        (g ((selfAdjointValue.comp imaginaryPart) x) : ℂ) * Complex.I) +
      ((g ((selfAdjointValue.comp realPart) y) : ℂ) +
        (g ((selfAdjointValue.comp imaginaryPart) y) : ℂ) * Complex.I)
    simp only [map_add, Complex.ofReal_add]
    ring
  map_smul' z x := by
    change (g (realPart (z • x)).val : ℂ) + (g (imaginaryPart (z • x)).val : ℂ) * Complex.I =
      z * ((g (realPart x).val : ℂ) + (g (imaginaryPart x).val : ℂ) * Complex.I)
    rw [realPart_smul, imaginaryPart_smul]
    change (g (z.re • (realPart x).val - z.im • (imaginaryPart x).val) : ℂ) +
      (g (z.re • (imaginaryPart x).val + z.im • (realPart x).val) : ℂ) * Complex.I = _
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, smul_eq_mul]

theorem scalar_extension
    (S : Submodule ℂ D) (h1 : (1 : D) ∈ S)
    (hs : ∀ x ∈ S, star x ∈ S) (f : S →ₗ[ℂ] ℂ)
    (hp : ∀ x : S, 0 ≤ (x : D) → 0 ≤ f x) :
    ∃ F : D →ₗ[ℂ] ℂ, (∀ x : S, F x = f x) ∧ (∀ x, 0 ≤ x → 0 ≤ F x) := by
  let e : S := ⟨1, h1⟩
  let c : ℝ := (f e).re
  have hce := Complex.nonneg_iff.mp (hp e (by exact zero_le_one))
  have he : f e = (c : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using hce.2.symm
  have hbound (x : S) (hx : IsSelfAdjoint (x : D)) :
      0 ≤ f (‖(x : D)‖ • e - x) := by
    apply hp
    change 0 ≤ ‖(x : D)‖ • (1 : D) - (x : D)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact sub_nonneg.mpr hx.le_algebraMap_norm_self
  have him (x : S) (hx : IsSelfAdjoint (x : D)) : (f x).im = 0 := by
    have h := (Complex.nonneg_iff.mp (hbound x hx)).2
    rw [map_sub, LinearMap.map_smul_of_tower, he] at h
    simpa [Complex.sub_im, Complex.real_smul] using h
  have hupper (x : S) (hx : IsSelfAdjoint (x : D)) :
      (f x).re ≤ c * ‖(x : D)‖ := by
    have h := (Complex.nonneg_iff.mp (hbound x hx)).1
    rw [map_sub, LinearMap.map_smul_of_tower, he] at h
    simpa [Complex.sub_re, Complex.real_smul, mul_comm, sub_nonneg] using h
  let p : Submodule ℝ D :=
    { carrier := {x | x ∈ S ∧ IsSelfAdjoint x}
      zero_mem' := ⟨S.zero_mem, IsSelfAdjoint.zero D⟩
      add_mem' := fun hx hy => ⟨S.add_mem hx.1 hy.1, hx.2.add hy.2⟩
      smul_mem' := by
        intro r x hx
        refine ⟨(S.restrictScalars ℝ).smul_mem _ hx.1, ?_⟩
        show star (r • x) = r • x
        rw [star_smul, star_trivial, hx.2.star_eq] }
  let coeS : p →ₗ[ℝ] S :=
    { toFun := fun x => ⟨x.val, x.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g0 := Complex.reCLM.toLinearMap.comp ((f.restrictScalars ℝ).comp coeS)
  have hg0 (x : p) : ‖g0 x‖ ≤ c * ‖x‖ := by
    change |(f (coeS x)).re| ≤ c * ‖x.val‖
    rw [abs_le]
    constructor
    · have h := hupper (-coeS x) (IsSelfAdjoint.neg x.property.2)
      simp only [map_neg, Complex.neg_re, Submodule.coe_neg, norm_neg] at h
      change -(f (coeS x)).re ≤ c * ‖x.val‖ at h
      linarith only [h]
    · exact hupper (coeS x) x.property.2
  let g1 := g0.mkContinuous c hg0
  have hg1 : ‖g1‖ ≤ c := LinearMap.mkContinuous_norm_le _ hce.1 _
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq p g1
  have hgB : ‖g‖ ≤ c := hgn.trans_le hg1
  have hgo : g 1 = c := hg ⟨1, h1, IsSelfAdjoint.one D⟩
  have hgp (a : D) (ha : 0 ≤ a) : 0 ≤ g a := by
    let b : D := ‖a‖ • (1 : D) - a
    have hb' : b = algebraMap ℝ D ‖a‖ - a := by
      change ‖a‖ • (1 : D) - a = _
      rw [Algebra.algebraMap_eq_smul_one]
    have hb : 0 ≤ b := by
      rw [hb']
      exact sub_nonneg.mpr (IsSelfAdjoint.of_nonneg ha).le_algebraMap_norm_self
    have hbn : ‖b‖ ≤ ‖a‖ := (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _) hb).mpr
      (by rw [hb']; exact sub_le_self _ ha)
    have hgb : g b ≤ c * ‖a‖ := calc
      g b ≤ ‖g b‖ := le_abs_self _
      _ ≤ c * ‖b‖ := g.le_of_opNorm_le hgB b
      _ ≤ c * ‖a‖ := mul_le_mul_of_nonneg_left hbn hce.1
    have hgb' : g b = ‖a‖ * c - g a := by
      simp [b, hgo, smul_eq_mul]
    rw [hgb'] at hgb
    linarith
  let F := complexifySelfAdjoint g
  have hcompl (x : D) (hx : IsSelfAdjoint x) :
      realPart x = ⟨x, hx⟩ ∧ imaginaryPart x = 0 := by
    refine ⟨?_, hx.imaginaryPart⟩
    exact Subtype.ext (by simpa [hx.imaginaryPart] using realPart_add_I_smul_imaginaryPart x)
  refine ⟨F, ?_, ?_⟩
  · intro x
    have hrx : (realPart (x : D)).val ∈ S := by
      change (⅟ (2 : ℝ)) • ((x : D) + star (x : D)) ∈ S
      exact (S.restrictScalars ℝ).smul_mem _ (S.add_mem x.property (hs _ x.property))
    have hix : (imaginaryPart (x : D)).val ∈ S := by
      change (-Complex.I) • ((⅟ (2 : ℝ)) • ((x : D) - star (x : D))) ∈ S
      exact S.smul_mem _ ((S.restrictScalars ℝ).smul_mem _ (S.sub_mem x.property (hs _ x.property)))
    let r : S := ⟨_, hrx⟩
    let i : S := ⟨_, hix⟩
    have hx : r + Complex.I • i = x := Subtype.ext (realPart_add_I_smul_imaginaryPart _)
    have hR : g (realPart (x : D)).val = (f r).re := hg ⟨_, hrx, (realPart (x : D)).prop⟩
    have hI : g (imaginaryPart (x : D)).val = (f i).re := hg ⟨_, hix, (imaginaryPart (x : D)).prop⟩
    have er : ((f r).re : ℂ) = f r := Complex.ext rfl (by simpa using (him r (realPart (x : D)).prop).symm)
    have ei : ((f i).re : ℂ) = f i := Complex.ext rfl (by simpa using (him i (imaginaryPart (x : D)).prop).symm)
    change (g (realPart (x : D)).val : ℂ) + (g (imaginaryPart (x : D)).val : ℂ) * Complex.I = f x
    rw [hR, hI, er, ei, ← hx, map_add, map_smul, smul_eq_mul, mul_comm (f i)]
  · intro a ha
    obtain ⟨hr, hi⟩ := hcompl a (IsSelfAdjoint.of_nonneg ha)
    change 0 ≤ (g (realPart a).val : ℂ) + (g (imaginaryPart a).val : ℂ) * Complex.I
    rw [hr, hi]
    simpa [Complex.nonneg_iff] using hgp a ha
theorem spectral_factor {R : Type w} [NonUnitalCStarAlgebra R] {x : R}
    (hx : @LE.le R (CStarAlgebra.spectralOrder R).toLE 0 x) :
    ∃ r : R, x = star r * r := by
  letI : PartialOrder R := CStarAlgebra.spectralOrder R
  letI : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx

theorem scalar_map_star (F : D →ₗ[ℂ] ℂ) (hF : ∀ x, 0 ≤ x → 0 ≤ F x) (x : D) :
    F (star x) = star (F x) := by
  have hreal (a : selfAdjoint D) : star (F a.val) = F a.val := by
    have h := (IsSelfAdjoint.of_nonneg (hF _ (sub_nonneg.mpr a.prop.le_algebraMap_norm_self))).star_eq
    have h1 := (IsSelfAdjoint.of_nonneg (hF 1 zero_le_one)).star_eq
    rw [Algebra.algebraMap_eq_smul_one, map_sub, LinearMap.map_smul_of_tower, star_sub,
      star_smul, star_trivial, h1] at h
    exact sub_right_inj.mp h
  have he := realPart_add_I_smul_imaginaryPart x
  conv_lhs => rw [← he]
  conv_rhs => rw [← he]
  simp [star_add, star_smul, (realPart x).prop.star_eq, (imaginaryPart x).prop.star_eq, hreal]

open scoped MatrixOrder in
theorem matrix_scalar_nonneg (F : D →ₗ[ℂ] ℂ) (hF : ∀ x, 0 ≤ x → 0 ≤ F x)
    {n : ℕ} (m : CStarMatrix (Fin n) (Fin n) D) (hm : 0 ≤ m) : 0 ≤ m.map F := by
  let Q : Matrix (Fin n) (Fin n) ℂ := fun i j => F (m i j)
  have hQ : 0 ≤ Q := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_iff_dotProduct_mulVec.mpr (by
    constructor
    · have h := (IsSelfAdjoint.of_nonneg hm).star_eq
      ext i j
      change star (F (m j i)) = F (m i j)
      rw [← scalar_map_star F hF]
      exact congrArg F (congrArg (fun t : CStarMatrix (Fin n) (Fin n) D => t i j) h)
    · intro z
      by_cases hn : Nonempty (Fin n)
      · let w : CStarMatrix (Fin n) (Fin n) D :=
          CStarMatrix.ofMatrix fun i _ => algebraMap ℂ D (z i)
        have hw : ∀ i j, w i j = algebraMap ℂ D (z i) := fun _ _ => rfl
        obtain ⟨i⟩ := hn
        have h := hF _ (matrix_diag_nonneg (star_left_conjugate_nonneg hm w) i)
        convert h using 1
        simp only [dotProduct, Matrix.mulVec, Q, CStarMatrix.mul_apply,
          CStarMatrix.star_apply, hw, Algebra.algebraMap_eq_smul_one,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, star_smul, star_one,
          map_sum, map_smul, Finset.mul_sum, Pi.star_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      · letI : IsEmpty (Fin n) := not_nonempty_iff.mp hn
        simp [dotProduct]))
  change 0 ≤ CStarMatrix.ofMatrix Q
  apply nonneg_induction (P := fun r => (0 : CStarMatrix (Fin n) (Fin n) ℂ) ≤ CStarMatrix.ofMatrix r)
    _ _ _ hQ
  · exact le_rfl
  · intro r
    exact star_mul_self_nonneg (CStarMatrix.ofMatrix r)
  · intro a b _ _ ha hb
    exact add_nonneg ha hb

theorem scalar_cp_extension
    (S : Submodule ℂ D) (h1 : (1 : D) ∈ S)
    (hs : ∀ x ∈ S, star x ∈ S) (f : S →ₗ[ℂ] ℂ)
    (hf : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) S),
      0 ≤ M.map (fun x => (x : D)) → 0 ≤ M.map f) :
    ∃ F : D →CP ℂ, ∀ x : S, F x = f x := by
  obtain ⟨F, he, hp⟩ := scalar_extension S h1 hs f (nonneg_of_operator_system S f hf)
  exact ⟨⟨F, fun _ m hm => matrix_scalar_nonneg F hp m hm⟩, he⟩
theorem abs_square (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]

theorem seq_matrix_nonneg {k : ℕ} (m : CStarMatrix (Fin k) (Fin k) (Seq.{u} ℂ))
    (h : ∀ n : ℕ, 0 ≤ m.map (seqEval n)) : 0 ≤ m := by
  classical
  choose r hr using fun n => spectral_factor (h n)
  have hb (i j : Fin k) (n : ℕ) : ‖r n i j‖ ≤ ‖m j j‖ + 1 := by
    have H := congrArg (fun t : CStarMatrix (Fin k) (Fin k) ℂ => (t j j).re) (hr n)
    change ((m j j) ⟨n⟩).re = _ at H
    rw [CStarMatrix.mul_apply, Complex.re_sum] at H
    simp only [CStarMatrix.star_apply, abs_square] at H
    have H1 : ‖r n i j‖ ^ 2 ≤ ∑ t, ‖r n t j‖ ^ 2 :=
      Finset.single_le_sum (f := fun t => ‖r n t j‖ ^ 2)
        (fun t _ => sq_nonneg _) (Finset.mem_univ i)
    have H2 : ((m j j) ⟨n⟩).re ≤ ‖m j j‖ :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (BoundedContinuousFunction.norm_coe_le_norm _ _))
    nlinarith [sq_nonneg (‖r n i j‖ - 1)]
  let q : CStarMatrix (Fin k) (Fin k) (Seq.{u} ℂ) :=
    CStarMatrix.ofMatrix fun i j => seqMk (fun n => r n i j) _ (hb i j)
  have hq : m = star q * q := by
    apply CStarMatrix.ext
    intro i j
    apply BoundedContinuousFunction.ext
    rintro ⟨n⟩
    have H := congrArg (fun t : CStarMatrix (Fin k) (Fin k) ℂ => t i j) (hr n)
    change (m i j) ⟨n⟩ = _ at H
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply] at H
    change (m i j) ⟨n⟩ = seqEval n (∑ t, star (q t i) * q t j)
    rw [map_sum]
    exact H
  rw [hq]
  exact star_mul_self_nonneg _

theorem scalar_seq_injective : IsInjectiveCStarAlgebra (Seq.{u} ℂ) := by
  intro D _ _ _ S h1 hs f hf
  have hex (n : ℕ) : ∃ F : D →CP ℂ, ∀ x : S, F x = f x ⟨n⟩ := by
    let fn := (seqEval n).toLinearMap.comp f
    apply scalar_cp_extension S h1 hs fn
    intro k M hM
    exact matrix_map_nonneg (seqEval n) _ (hf k M hM)
  choose g hg using hex
  have hP (n : ℕ) : ‖g n (1 : D)‖ ≤ ‖f ⟨1, h1⟩‖ := by
    rw [hg n ⟨1,h1⟩]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _
  have bound (x : D) (n : ℕ) : ‖g n x‖ ≤ 4 * (‖f ⟨1,h1⟩‖ * ‖x‖) := by
    obtain ⟨p, hp, hn, he⟩ := CStarAlgebra.exists_sum_four_nonneg x
    have hh (i : Fin 4) : ‖g n (p i)‖ ≤ ‖f ⟨1,h1⟩‖ * ‖x‖ := by
      have h := cp_mono (g n) ((CStarAlgebra.norm_le_iff_le_algebraMap (p i)
        (norm_nonneg x) (hp i)).mp (hn i))
      rw [Algebra.algebraMap_eq_smul_one] at h
      change (g n).toLinearMap (p i) ≤ (g n).toLinearMap (‖x‖ • (1 : D)) at h
      rw [LinearMap.map_smul_of_tower] at h
      have hh := CStarAlgebra.norm_le_norm_of_nonneg_of_le (cp_nonneg (g n) (hp i)) h
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)] at hh
      exact hh.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hP n) (norm_nonneg _))
    conv_lhs => rw [he]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have ht (i : Fin 4) : ‖g n (Complex.I ^ (i : ℕ) • p i)‖ ≤ ‖f ⟨1,h1⟩‖ * ‖x‖ := by
      simpa [map_smul, norm_smul, norm_pow] using hh i
    exact (Finset.sum_le_sum fun i _ => ht i).trans (by simp)
  let F : D →ₗ[ℂ] Seq.{u} ℂ :=
    { toFun := fun x => seqMk (fun n => g n x) _ (bound x)
      map_add' := by
        intro a b
        apply BoundedContinuousFunction.ext
        rintro ⟨n⟩
        exact map_add (g n) _ _
      map_smul' := by
        intro c x
        apply BoundedContinuousFunction.ext
        rintro ⟨n⟩
        exact map_smul (g n) _ _ }
  refine ⟨⟨F, ?_⟩, ?_⟩
  · intro k M hM
    apply seq_matrix_nonneg
    intro n
    exact (g n).map_cstarMatrix_nonneg' k M hM
  · intro x
    apply BoundedContinuousFunction.ext
    rintro ⟨n⟩
    exact hg n x

abbrev PairSeq := Seq.{u} ℂ × Seq.{u} ℂ

noncomputable instance pairSeqOrder : PartialOrder PairSeq.{u} :=
  CStarAlgebra.spectralOrder _

instance pairSeqStarOrdered : StarOrderedRing PairSeq.{u} :=
  CStarAlgebra.spectralOrderedRing _

def first : PairSeq.{u} →⋆ₐ[ℂ] Seq.{u} ℂ where
  toFun := Prod.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def second : PairSeq.{u} →⋆ₐ[ℂ] Seq.{u} ℂ where
  toFun := Prod.snd
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem pair_seq_injective : IsInjectiveCStarAlgebra PairSeq.{u} := by
  intro D _ _ _ S h1 hs f hf
  obtain ⟨g, hg⟩ := scalar_seq_injective D S h1 hs (first.toLinearMap.comp f)
    (fun k M hM => matrix_map_nonneg first _ (hf k M hM))
  obtain ⟨h, hh⟩ := scalar_seq_injective D S h1 hs (second.toLinearMap.comp f)
    (fun k M hM => matrix_map_nonneg second _ (hf k M hM))
  refine ⟨⟨g.toLinearMap.prod h.toLinearMap, ?_⟩, ?_⟩
  · intro k M hM
    obtain ⟨x, hx⟩ := spectral_factor (g.map_cstarMatrix_nonneg' k M hM)
    obtain ⟨y, hy⟩ := spectral_factor (h.map_cstarMatrix_nonneg' k M hM)
    let r : CStarMatrix (Fin k) (Fin k) PairSeq.{u} := CStarMatrix.ofMatrix fun i j => (x i j, y i j)
    have he : M.map (g.toLinearMap.prod h.toLinearMap) = star r * r := by
      apply CStarMatrix.ext
      intro i j
      apply Prod.ext
      · have hfr : r.map first = x := CStarMatrix.ext fun _ _ => rfl
        have H := matrix_map_star_mul first r
        rw [hfr, ← hx] at H
        exact congrArg (fun t : CStarMatrix (Fin k) (Fin k) (Seq.{u} ℂ) => t i j) H.symm
      · have hsr : r.map second = y := CStarMatrix.ext fun _ _ => rfl
        have H := matrix_map_star_mul second r
        rw [hsr, ← hy] at H
        exact congrArg (fun t : CStarMatrix (Fin k) (Fin k) (Seq.{u} ℂ) => t i j) H.symm
    rw [he]
    exact star_mul_self_nonneg _
  · intro x
    exact Prod.ext (hg x) (hh x)
noncomputable def pairedEventually : StarSubalgebra ℂ PairSeq.{u} where
  carrier := {x | ∀ᶠ n in atTop, x.1 ⟨n⟩ = x.2 ⟨n⟩}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  one_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with n hn hm
    exact congrArg₂ (· + ·) hn hm
  mul_mem' := by
    intro x y hx hy
    filter_upwards [hx, hy] with n hn hm
    exact congrArg₂ (· * ·) hn hm
  algebraMap_mem' _ := Filter.Eventually.of_forall fun _ => rfl
  star_mem' := by
    intro x hx
    filter_upwards [hx] with n hn
    exact congrArg star hn

noncomputable abbrev Paired := pairedEventually.{u}.topologicalClosure

noncomputable instance pairedComplete : CompleteSpace Paired.{u} :=
  letI : IsClosed (Paired.{u} : Set PairSeq.{u}) := StarSubalgebra.isClosed_topologicalClosure _
  IsClosed.completeSpace_coe

noncomputable instance pairedCStar : CStarAlgebra Paired.{u} where
  toNormedRing := inferInstance
  toStarRing := inferInstance
  toCompleteSpace := inferInstance
  toCStarRing := inferInstance
  toNormedAlgebra := inferInstance
  toStarModule := inferInstance

noncomputable instance pairedOrder : PartialOrder Paired.{u} :=
  CStarAlgebra.spectralOrder _

instance pairedStarOrdered : StarOrderedRing Paired.{u} :=
  CStarAlgebra.spectralOrderedRing _

noncomputable def pairedInclusion : Paired.{u} →⋆ₐ[ℂ] PairSeq.{u} :=
  Paired.subtype

noncomputable def ofEventually (x : PairSeq.{u}) (hx : x ∈ pairedEventually) : Paired.{u} :=
  ⟨x, StarSubalgebra.le_topologicalClosure _ hx⟩

noncomputable def diagonal : Seq.{u} ℂ →⋆ₐ[ℂ] Paired.{u} where
  toFun x := ofEventually (x, x) (Filter.Eventually.of_forall fun _ => rfl)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

noncomputable def cutoff (n : ℕ) : Seq.{u} ℂ :=
  seqMk (fun j => if j < n then 1 else 0) 1 (by intro j; split <;> simp)

theorem cutoff_apply (n j : ℕ) : cutoff.{u} n ⟨j⟩ = (if j < n then 1 else 0) := rfl

noncomputable def initialProjection (n : ℕ) : Paired.{u} :=
  ofEventually (cutoff n, 0) (by
    change ∀ᶠ j in atTop, cutoff.{u} n ⟨j⟩ = (0 : Seq.{u} ℂ) ⟨j⟩
    filter_upwards [eventually_ge_atTop n] with j hj
    rw [cutoff_apply, if_neg (not_lt.mpr hj)]
    rfl)

theorem initialProjection_star (n : ℕ) : star (initialProjection.{u} n) = initialProjection n := by
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    rintro ⟨i⟩
    change star (cutoff.{u} n ⟨i⟩) = cutoff.{u} n ⟨i⟩
    rw [cutoff_apply]
    split <;> simp
  · exact star_zero _

theorem initialProjection_mul {n m : ℕ} (h : n ≤ m) :
    initialProjection.{u} n * initialProjection m = initialProjection n := by
  apply Subtype.ext
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    rintro ⟨i⟩
    change cutoff.{u} n ⟨i⟩ * cutoff.{u} m ⟨i⟩ = cutoff.{u} n ⟨i⟩
    simp only [cutoff_apply]
    split
    · rename_i hi
      simp [if_pos (hi.trans_le h)]
    · simp
  · exact zero_mul _

noncomputable def atom (n : ℕ) : Seq.{u} ℂ :=
  seqMk (fun j => if j = n then 1 else 0) 1 (by intro j; split <;> simp)

theorem atom_apply (n j : ℕ) : atom.{u} n ⟨j⟩ = (if j = n then 1 else 0) := rfl

noncomputable def coordinateProjection (left : Bool) (n : ℕ) : Paired.{u} :=
  ofEventually (if left then (atom n, 0) else (0, atom n)) (by
    have H : ∀ᶠ j in atTop, j ≠ n := by
      filter_upwards [eventually_gt_atTop n] with j hj
      exact hj.ne'
    change ∀ᶠ j in atTop, _ 
    filter_upwards [H] with j hj
    cases left <;> simp [atom_apply, hj])

theorem coordinateProjection_proj (b : Bool) (n : ℕ) :
    star (pairedInclusion.{u} (coordinateProjection b n)) *
      pairedInclusion (coordinateProjection b n) = pairedInclusion (coordinateProjection b n) := by
  have ha : star (atom.{u} n) * atom.{u} n = atom n := by
    apply BoundedContinuousFunction.ext
    rintro ⟨j⟩
    change star (atom.{u} n ⟨j⟩) * atom.{u} n ⟨j⟩ = _
    rw [atom_apply]
    split <;> simp
  change star (if b then (atom n, 0) else (0, atom n)) *
    (if b then (atom n, 0) else (0, atom n)) = _
  cases b
  · apply Prod.ext
    · change star (0 : Seq.{u} ℂ) * 0 = 0
      simp
    · exact ha
  · apply Prod.ext
    · exact ha
    · change star (0 : Seq.{u} ℂ) * 0 = 0
      simp

theorem paired_rigid (ψ : PairSeq.{u} →CP PairSeq.{u})
    (hψ : ∀ a : Paired.{u}, ψ (pairedInclusion a) = pairedInclusion a)
    (x : PairSeq.{u}) : ψ x = x := by
  have h1 : ψ 1 = 1 := by simpa using hψ 1
  have H (b : Bool) (n : ℕ) :
      ψ x * pairedInclusion (coordinateProjection b n) =
        x * pairedInclusion (coordinateProjection b n) := by
    let a := coordinateProjection.{u} b n
    let e := pairedInclusion a
    have he : ψ e = e := hψ a
    have ha : ψ (star e * e) = star (ψ e) * ψ e := by
      rw [he, coordinateProjection_proj, he]
    have hm := cp_mul_right ψ h1 e x ha
    rw [he] at hm
    rw [← hm]
    let c : ℂ := if b then x.1 ⟨n⟩ else x.2 ⟨n⟩
    have hz : x * e = c • e := by
      have hh (y : Seq.{u} ℂ) : y * atom.{u} n = y ⟨n⟩ • atom n := by
        apply BoundedContinuousFunction.ext
        rintro ⟨j⟩
        change y ⟨j⟩ * atom.{u} n ⟨j⟩ = y ⟨n⟩ * atom.{u} n ⟨j⟩
        rw [atom_apply]
        split
        · rename_i hj
          rw [hj]
        · simp
      change x * (if b then (atom n, 0) else (0, atom n)) =
        c • (if b then (atom n, 0) else (0, atom n))
      cases b
      · apply Prod.ext
        · change x.1 * 0 = x.2 ⟨n⟩ • (0 : Seq.{u} ℂ)
          simp
        · exact hh x.2
      · apply Prod.ext
        · exact hh x.1
        · change x.2 * 0 = x.1 ⟨n⟩ • (0 : Seq.{u} ℂ)
          simp
    rw [hz, map_smul, he]
  apply Prod.ext <;> apply BoundedContinuousFunction.ext
  · rintro ⟨n⟩
    have h := congrArg (fun y : PairSeq.{u} => y.1 ⟨n⟩) (H true n)
    change (ψ x).1 ⟨n⟩ * atom.{u} n ⟨n⟩ = x.1 ⟨n⟩ * atom.{u} n ⟨n⟩ at h
    simpa [atom_apply] using h
  · rintro ⟨n⟩
    have h := congrArg (fun y : PairSeq.{u} => y.2 ⟨n⟩) (H false n)
    change (ψ x).2 ⟨n⟩ * atom.{u} n ⟨n⟩ = x.2 ⟨n⟩ * atom.{u} n ⟨n⟩ at h
    simpa [atom_apply] using h

theorem paired_envelope : IsInjectiveEnvelope pairedInclusion.{u} :=
  ⟨Subtype.val_injective, pair_seq_injective, paired_rigid⟩

theorem paired_not_surjective : ¬ Function.Surjective pairedInclusion.{u} := by
  intro h
  obtain ⟨a, ha⟩ := h (1, 0)
  have hc : ((1, 0) : PairSeq.{u}) ∈ closure (pairedEventually.{u} : Set PairSeq.{u}) :=
    ha ▸ a.property
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hc (1 / 2) (by norm_num)
  change ∀ᶠ n in atTop, x.1 ⟨n⟩ = x.2 ⟨n⟩ at hx
  obtain ⟨n, hn⟩ := hx.exists
  rw [dist_eq_norm] at hd
  have h₁ := (BoundedContinuousFunction.norm_coe_le_norm ((1, 0) - x : PairSeq.{u}).1 ⟨n⟩).trans
    (norm_fst_le ((1, 0) - x : PairSeq.{u}))
  have h₂ := (BoundedContinuousFunction.norm_coe_le_norm ((1, 0) - x : PairSeq.{u}).2 ⟨n⟩).trans
    (norm_snd_le ((1, 0) - x : PairSeq.{u}))
  change ‖(1 : ℂ) - x.1 ⟨n⟩‖ ≤ _ at h₁
  change ‖(0 : ℂ) - x.2 ⟨n⟩‖ ≤ _ at h₂
  have htri := norm_sub_le ((1 : ℂ) - x.1 ⟨n⟩) (0 - x.2 ⟨n⟩)
  rw [← hn] at htri
  have he : (1 : ℂ) - x.1 ⟨n⟩ - (0 - x.1 ⟨n⟩) = 1 := by ring
  rw [he, norm_one] at htri
  rw [← hn] at h₂
  linarith only [h₁, h₂, hd, htri]
theorem paired_extensions (hC : IsInjectiveCStarAlgebra C)
    (φ : Paired.{v} →⋆ₐ[ℂ] C) :
    ∃ Φ : PairSeq.{v} →⋆ₐ[ℂ] C, ∀ a : Paired.{v}, Φ (pairedInclusion a) = φ a := by
  obtain ⟨E, hE⟩ := exists_sequence_limit hC
  have E_const (a : C) : E (seqConst a) = a :=
    hE _ _ (Filter.Eventually.of_forall fun _ => rfl)
  have E_one : E 1 = 1 := by simpa only [map_one] using E_const 1
  have E_left (a : C) (x : Seq.{v} C) : E (seqConst a * x) = a * E x := by
    have h := cp_mul_left E E_one (seqConst a) x (by
      simp only [← map_star, ← map_mul, E_const])
    simpa only [E_const] using h
  have E_right (a : C) (x : Seq.{v} C) : E (x * seqConst a) = E x * a := by
    have h := cp_mul_right E E_one (seqConst a) x (by
      simp only [← map_star, ← map_mul, E_const])
    simpa only [E_const] using h
  let ρ := φ.comp diagonal
  let f : ℕ → C := fun n => φ (initialProjection n)
  have hfs (n : ℕ) : star (f n) = f n := by
    change star (φ _) = _
    rw [← map_star, initialProjection_star]
  have hfm {n m : ℕ} (hm : n ≤ m) : f n * f m = f n := by
    change φ _ * φ _ = _
    rw [← map_mul, initialProjection_mul hm]
  have hfn (n : ℕ) : ‖f n‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := f n)
    rw [hfs, hfm le_rfl] at h
    nlinarith [norm_nonneg (f n)]
  let F : Seq.{v} C := seqMk f 1 hfn
  let p := E F
  have hpstar : star p = p := by
    have h : star F = F := by
      apply BoundedContinuousFunction.ext
      rintro ⟨n⟩
      exact hfs n
    change star (E F) = E F
    rw [← cp_star_of_one, h]
  have hpfix (n : ℕ) : p * f n = f n := by
    rw [← E_right]
    apply hE
    filter_upwards [eventually_ge_atTop n] with m hm
    change f m * f n = f n
    rw [← star_star (f m * f n), star_mul, hfs, hfs, hfm hm, hfs]
  have hpp : p * p = p := by
    rw [← E_left]
    have h : seqConst p * F = F := by
      apply BoundedContinuousFunction.ext
      rintro ⟨n⟩
      exact hpfix n
    rw [h]
  have hcomm (x : Seq.{v} ℂ) : ρ x * p = p * ρ x := by
    rw [← E_left, ← E_right]
    congr 1
    apply BoundedContinuousFunction.ext
    rintro ⟨n⟩
    change φ (diagonal x) * φ (initialProjection n) = φ (initialProjection n) * φ (diagonal x)
    rw [← map_mul, ← map_mul, mul_comm (diagonal x)]
  let q := 1 - p
  have hsum : p + q = 1 := by dsimp [q]; abel
  have hqq : q * q = q := by
    dsimp [q]
    rw [sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero]
  have hpq : p * q = 0 := by simp [q, mul_sub, hpp]
  have hqp : q * p = 0 := by simp [q, sub_mul, hpp]
  have hqstar : star q = q := by simp [q, star_sub, hpstar]
  have hcommq (x : Seq.{v} ℂ) : ρ x * q = q * ρ x := by
    simp [q, mul_sub, sub_mul, hcomm x]
  have rearrange (e a f b : C) (h : a * f = f * a) :
      (e * a) * (f * b) = (e * f) * (a * b) := by
    calc
      (e * a) * (f * b) = e * ((a * f) * b) := by simp only [mul_assoc]
      _ = (e * f) * (a * b) := by rw [h]; simp only [mul_assoc]
  let Φ : PairSeq.{v} →⋆ₐ[ℂ] C :=
    { toFun := fun x => p * ρ x.1 + q * ρ x.2
      map_zero' := by simp
      map_one' := by
        change p * ρ 1 + q * ρ 1 = 1
        simpa only [map_one, mul_one] using hsum
      map_add' := by
        intro x y
        change p * ρ (x.1 + y.1) + q * ρ (x.2 + y.2) = _
        simp only [map_add, mul_add]
        abel
      map_mul' := by
        intro x y
        change p * ρ (x.1 * y.1) + q * ρ (x.2 * y.2) =
          (p * ρ x.1 + q * ρ x.2) * (p * ρ y.1 + q * ρ y.2)
        rw [add_mul, mul_add, mul_add, rearrange _ _ _ _ (hcomm _),
          rearrange _ _ _ _ (hcommq _), rearrange _ _ _ _ (hcomm _),
          rearrange _ _ _ _ (hcommq _)]
        simp [hpp, hqq, hpq, hqp]
      commutes' := by
        intro c
        change p * ρ (algebraMap ℂ (Seq.{v} ℂ) c) + q * ρ (algebraMap ℂ (Seq.{v} ℂ) c) = _
        have hρ : ρ (algebraMap ℂ (Seq.{v} ℂ) c) = algebraMap ℂ C c := ρ.commutes c
        rw [hρ, ← add_mul, hsum, one_mul]
      map_star' := by
        intro x
        change p * ρ (star x.1) + q * ρ (star x.2) = star (p * ρ x.1 + q * ρ x.2)
        rw [star_add, star_mul, star_mul, hpstar, hqstar, ← map_star, ← map_star, hcomm, hcommq] }
  have hagree (x : PairSeq.{v}) (hx : x ∈ pairedEventually) :
      Φ x = φ (ofEventually x hx) := by
    let d := x.1 - x.2
    have hd : (d, (0 : Seq.{v} ℂ)) ∈ pairedEventually := by
      change ∀ᶠ n in atTop, x.1 ⟨n⟩ - x.2 ⟨n⟩ = 0
      change ∀ᶠ n in atTop, x.1 ⟨n⟩ = x.2 ⟨n⟩ at hx
      filter_upwards [hx] with n hn
      exact sub_eq_zero.mpr hn
    let a := ofEventually (d, 0) hd
    have hdecomp : ofEventually x hx = a + diagonal x.2 := by
      apply Subtype.ext
      exact Prod.ext (sub_add_cancel _ _).symm (zero_add _).symm
    have hl : p * ρ d = φ a := by
      rw [← E_right]
      apply hE
      obtain ⟨N, hN⟩ := eventually_atTop.mp hx
      filter_upwards [eventually_ge_atTop N] with n hn
      change φ (initialProjection n) * φ (diagonal d) = φ a
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      apply Prod.ext
      · apply BoundedContinuousFunction.ext
        rintro ⟨j⟩
        change cutoff.{v} n ⟨j⟩ * d ⟨j⟩ = d ⟨j⟩
        rw [cutoff_apply]
        split
        · exact one_mul _
        · rename_i hj
          have hzero : d ⟨j⟩ = 0 := sub_eq_zero.mpr (hN j (hn.trans (not_lt.mp hj)))
          rw [hzero, mul_zero]
      · exact zero_mul _
    change p * ρ x.1 + q * ρ x.2 = _
    rw [hdecomp, map_add, ← hl]
    change p * ρ x.1 + (1 - p) * ρ x.2 = p * ρ (x.1 - x.2) + ρ x.2
    simp only [map_sub, mul_sub, sub_mul, one_mul]
    abel
  refine ⟨Φ, ?_⟩
  let s : Set Paired.{v} := {a | Φ (pairedInclusion a) = φ a}
  have hs : IsClosed s := by
    exact isClosed_eq (map_continuous (Φ.comp pairedInclusion)) (map_continuous φ)
  have hclosed : IsClosed (Subtype.val '' s : Set PairSeq.{v}) := by
    exact (StarSubalgebra.isClosed_topologicalClosure pairedEventually).isClosedMap_subtype_val _ hs
  have hsub : (pairedEventually : Set PairSeq.{v}) ⊆ Subtype.val '' s := by
    intro x hx
    exact ⟨ofEventually x hx, hagree x hx, rfl⟩
  intro a
  obtain ⟨b, hb, he⟩ := closure_minimal hsub hclosed a.property
  have hab : b = a := Subtype.ext he
  exact hab ▸ hb

end OMA.Mo409884

open OMA.Mo409884

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409884.main) := by
  intro h
  apply paired_not_surjective
  apply h _ _ pairedInclusion paired_envelope
  intro B _ _ _ IB _ _ _ iB hB φ
  exact paired_extensions hB.2.1 (iB.comp φ)
