import OMAStatements.S_mo_104661

open OMA.S_mo_104661 Matrix Polynomial

namespace SL3Scratch

noncomputable section

def gen (t : HyperbolicTriple) (i : Fin 3) : TriangleGroup t := PresentedGroup.of i
def ga (t : HyperbolicTriple) : TriangleGroup t := gen t 0
def gb (t : HyperbolicTriple) : TriangleGroup t := gen t 1
def gc (t : HyperbolicTriple) : TriangleGroup t := gen t 2

theorem ga_pow (t : HyperbolicTriple) : ga t ^ t.p = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators t)
    (x := (FreeGroup.of (0 : Fin 3)) ^ t.p) (by simp [relators])
  simpa [ga, gen, PresentedGroup.of] using h

theorem gb_pow (t : HyperbolicTriple) : gb t ^ t.q = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators t)
    (x := (FreeGroup.of (1 : Fin 3)) ^ t.q) (by simp [relators])
  simpa [gb, gen, PresentedGroup.of] using h

theorem gc_pow (t : HyperbolicTriple) : gc t ^ t.r = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators t)
    (x := (FreeGroup.of (2 : Fin 3)) ^ t.r) (by simp [relators])
  simpa [gc, gen, PresentedGroup.of] using h

theorem ga_mul_gb_mul_gc (t : HyperbolicTriple) : ga t * gb t * gc t = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relators t)
    (x := FreeGroup.of (0 : Fin 3) * FreeGroup.of (1 : Fin 3) * FreeGroup.of (2 : Fin 3))
    (by simp [relators])
  simpa [ga, gb, gc, gen, PresentedGroup.of] using h

theorem gc_eq (t : HyperbolicTriple) : gc t = (ga t * gb t)⁻¹ := by
  have h := ga_mul_gb_mul_gc t
  exact eq_inv_of_mul_eq_one_right h

/-- Universal property in the two-generator form: a homomorphism out of a
triangle group is exactly a pair `x, y` with `x^p = y^q = (x*y)^r = 1`. -/
def triangleHom (t : HyperbolicTriple) {G : Type*} [Group G] (x y : G)
    (hx : x ^ t.p = 1) (hy : y ^ t.q = 1) (hxy : (x * y) ^ t.r = 1) :
    TriangleGroup t →* G :=
  PresentedGroup.toGroup (f := ![x, y, (x * y)⁻¹]) (by
    intro r hr
    simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa using hx
    · simpa using hy
    · simp only [map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      rw [inv_pow, hxy, inv_one]
    · simp)

@[simp] theorem triangleHom_ga (t : HyperbolicTriple) {G : Type*} [Group G] (x y : G)
    (hx : x ^ t.p = 1) (hy : y ^ t.q = 1) (hxy : (x * y) ^ t.r = 1) :
    triangleHom t x y hx hy hxy (ga t) = x := by simp [triangleHom, ga, gen]

@[simp] theorem triangleHom_gb (t : HyperbolicTriple) {G : Type*} [Group G] (x y : G)
    (hx : x ^ t.p = 1) (hy : y ^ t.q = 1) (hxy : (x * y) ^ t.r = 1) :
    triangleHom t x y hx hy hxy (gb t) = y := by simp [triangleHom, gb, gen]

theorem triangleHom_gc (t : HyperbolicTriple) {G : Type*} [Group G] (x y : G)
    (hx : x ^ t.p = 1) (hy : y ^ t.q = 1) (hxy : (x * y) ^ t.r = 1) :
    triangleHom t x y hx hy hxy (gc t) = (x * y)⁻¹ := by simp [triangleHom, gc, gen]

theorem triangle_ext (t : HyperbolicTriple) {G : Type*} [Group G]
    {φ ψ : TriangleGroup t →* G} (ha : φ (ga t) = ψ (ga t)) (hb : φ (gb t) = ψ (gb t)) :
    φ = ψ := by
  have hc : φ (gc t) = ψ (gc t) := by rw [gc_eq]; simp [ha, hb]
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · simpa [ga, gen] using ha
  · simpa [gb, gen] using hb
  · simpa [gc, gen] using hc

abbrev triple334 : HyperbolicTriple := ⟨3, 3, 4, by norm_num, by norm_num⟩
abbrev triple238 : HyperbolicTriple := ⟨2, 3, 8, by norm_num, by norm_num⟩


theorem pow_mul_eq_one_comm {G : Type*} [Group G] {x y : G} {n : ℕ}
    (h : (x * y) ^ n = 1) : (y * x) ^ n = 1 := by
  have h2 := congrArg (MulAut.conj y) h
  rw [map_pow] at h2
  simpa [MulAut.conj_apply, mul_assoc] using h2

abbrev S334 := TriangleGroup triple334
abbrev T238 := TriangleGroup triple238

theorem ga334_cube : ga triple334 ^ 3 = 1 := ga_pow _
theorem gb334_cube : gb triple334 ^ 3 = 1 := gb_pow _
theorem gab334_four : (ga triple334 * gb triple334) ^ 4 = 1 := by
  have h : ((ga triple334 * gb triple334)⁻¹) ^ 4 = 1 := by
    have h := gc_pow triple334; rwa [gc_eq] at h
  rwa [inv_pow, inv_eq_one] at h
theorem ga238_sq : ga triple238 ^ 2 = 1 := ga_pow _
theorem gb238_cube : gb triple238 ^ 3 = 1 := gb_pow _
theorem gab238_eight : (ga triple238 * gb triple238) ^ 8 = 1 := by
  have h : ((ga triple238 * gb triple238)⁻¹) ^ 8 = 1 := by
    have h := gc_pow triple238; rwa [gc_eq] at h
  rwa [inv_pow, inv_eq_one] at h

theorem ga238_mul_self : ga triple238 * ga triple238 = 1 := by
  have h := ga238_sq; rwa [pow_two] at h
theorem ga238_inv : (ga triple238)⁻¹ = ga triple238 :=
  inv_eq_of_mul_eq_one_left ga238_mul_self

/-- The involution of `Δ(3,3,4)` swapping its two order-three generators. -/
def swap334hom : S334 →* S334 :=
  triangleHom triple334 (gb triple334) (ga triple334) gb334_cube ga334_cube
    (pow_mul_eq_one_comm gab334_four)

def swap334 : S334 ≃* S334 :=
  MonoidHom.toMulEquiv swap334hom swap334hom
    (triangle_ext triple334 (by simp [swap334hom]) (by simp [swap334hom]))
    (triangle_ext triple334 (by simp [swap334hom]) (by simp [swap334hom]))

@[simp] theorem swap334_ga : swap334 (ga triple334) = gb triple334 := by
  simp [swap334, swap334hom]
@[simp] theorem swap334_gb : swap334 (gb triple334) = ga triple334 := by
  simp [swap334, swap334hom]
theorem swap334_swap334 (x : S334) : swap334 (swap334 x) = x := by
  have h : swap334hom.comp swap334hom = MonoidHom.id S334 :=
    triangle_ext triple334 (by simp [swap334hom]) (by simp [swap334hom])
  have := MonoidHom.ext_iff.mp h x
  simpa [swap334] using this


/-- The obvious map `Δ(3,3,4) → Δ(2,3,8)`, sending the order-three generators
to `a b a` and `b`.  Below it is proved injective with finite-index range. -/
def incl334 : S334 →* T238 :=
  triangleHom triple334 (ga triple238 * gb triple238 * ga triple238) (gb triple238)
    (by
      have he : ga triple238 * gb triple238 * ga triple238 =
          MulAut.conj (ga triple238) (gb triple238) := by
        simp [MulAut.conj_apply, ga238_inv, mul_assoc]
      rw [he, ← map_pow, gb238_cube]
      simp)
    gb238_cube
    (by
      have he : ga triple238 * gb triple238 * ga triple238 * gb triple238 =
          (ga triple238 * gb triple238) ^ 2 := by
        rw [pow_two]; simp [mul_assoc]
      rw [he, ← pow_mul]
      exact gab238_eight)

@[simp] theorem incl334_ga :
    incl334 (ga triple334) = ga triple238 * gb triple238 * ga triple238 := by
  simp [incl334]
@[simp] theorem incl334_gb : incl334 (gb triple334) = gb triple238 := by
  simp [incl334]

theorem ga238_conj_incl334 (x : S334) :
    ga triple238 * incl334 x * ga triple238 = incl334 (swap334 x) := by
  have h : ((MulAut.conj (ga triple238)).toMonoidHom.comp incl334) =
      incl334.comp swap334.toMonoidHom := by
    apply triangle_ext
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, incl334_ga, MulAut.conj_apply,
        ga238_inv, swap334_ga, incl334_gb]
      calc ga triple238 * (ga triple238 * gb triple238 * ga triple238) * ga triple238
          = (ga triple238 * ga triple238) * gb triple238 * (ga triple238 * ga triple238) := by
            simp [mul_assoc]
        _ = gb triple238 := by simp [ga238_mul_self]
    · simp [MulAut.conj_apply, ga238_inv, mul_assoc]
  have := MonoidHom.ext_iff.mp h x
  simpa [MulAut.conj_apply, ga238_inv, mul_assoc] using this


/-! ### Injectivity of the inclusion, via the regular action of the semidirect product -/

def leftPerm334 (x : S334) : Equiv.Perm (S334 × Bool) :=
  Equiv.prodCongr (Equiv.mulLeft x) (Equiv.refl Bool)

theorem leftPerm334_apply (x : S334) (p : S334 × Bool) :
    leftPerm334 x p = (x * p.1, p.2) := rfl

def leftHom334 : S334 →* Equiv.Perm (S334 × Bool) where
  toFun := leftPerm334
  map_one' := by ext ⟨x, b⟩ <;> simp [leftPerm334_apply]
  map_mul' x y := by ext ⟨z, b⟩ <;> simp [leftPerm334_apply, mul_assoc]

theorem leftHom334_apply (x : S334) (p : S334 × Bool) :
    leftHom334 x p = (x * p.1, p.2) := rfl

def actA238 : Equiv.Perm (S334 × Bool) :=
  Equiv.prodCongr swap334.toEquiv Equiv.boolNot

theorem actA238_apply (p : S334 × Bool) : actA238 p = (swap334 p.1, !p.2) := rfl

def actB238 : Equiv.Perm (S334 × Bool) := leftHom334 (gb triple334)

theorem actA238_sq : actA238 ^ 2 = 1 := by
  ext ⟨x, b⟩ <;> simp [pow_two, actA238_apply, swap334_swap334]

theorem actB238_cube : actB238 ^ 3 = 1 := by
  unfold actB238
  rw [← map_pow, gb334_cube, map_one]

theorem actAB238_sq : (actA238 * actB238) ^ 2 = leftHom334 (ga triple334 * gb triple334) := by
  ext ⟨x, b⟩ <;> simp [pow_two, actA238_apply, actB238, leftHom334_apply, mul_assoc,
    swap334_swap334]

theorem actAB238_eight : (actA238 * actB238) ^ 8 = 1 := by
  have h : (actA238 * actB238) ^ 8 = ((actA238 * actB238) ^ 2) ^ 4 := by
    rw [← pow_mul]
  rw [h, actAB238_sq, ← map_pow, gab334_four, map_one]

/-- Action of `Δ(2,3,8)` on `Δ(3,3,4) × Bool`: `b` acts by left multiplication
by its image in `Δ(3,3,4)`, and `a` acts by the swapping involution and
flips the sheet.  This is the regular representation of the semidirect product,
written without invoking a semidirect-product library. -/
def psi238 : T238 →* Equiv.Perm (S334 × Bool) :=
  triangleHom triple238 actA238 actB238 actA238_sq actB238_cube actAB238_eight

theorem psi238_comp_incl334 : psi238.comp incl334 = leftHom334 := by
  apply triangle_ext
  · ext ⟨x, b⟩
    · simp [psi238, actA238_apply, actB238, leftHom334_apply, mul_assoc, swap334_swap334]
    · simp [psi238, actA238_apply, actB238, leftHom334_apply]
  · rfl

theorem incl334_injective : Function.Injective incl334 := by
  intro x y h
  have h2 : leftHom334 x = leftHom334 y := by
    have := congrArg psi238 h
    have e := psi238_comp_incl334
    simpa [← e] using this
  have := congrFun (congrArg DFunLike.coe h2) (1, false)
  simpa [leftHom334_apply] using this


theorem conj_mem_range_incl334 {h : T238} (hh : h ∈ incl334.range) :
    ga triple238 * h * ga triple238 ∈ incl334.range := by
  rcases hh with ⟨x, rfl⟩
  exact ⟨swap334 x, (ga238_conj_incl334 x).symm⟩

theorem mem_or_ga_mul_mem_range (g : T238) :
    g ∈ incl334.range ∨ ga triple238 * g ∈ incl334.range := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 3 → T238)) := by
    rw [PresentedGroup.closure_range_of]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      fin_cases i
      · right
        change ga triple238 * PresentedGroup.of (0 : Fin 3) ∈ incl334.range
        have : ga triple238 * PresentedGroup.of (0 : Fin 3) = 1 := ga238_mul_self
        rw [this]; exact one_mem _
      · left; exact ⟨gb triple334, rfl⟩
      · right
        change ga triple238 * PresentedGroup.of (2 : Fin 3) ∈ incl334.range
        -- `a * c = a * b⁻¹ * a`, the inverse of the image of the first generator
        have he : ga triple238 * PresentedGroup.of (2 : Fin 3) =
            (incl334 (ga triple334))⁻¹ := by
          have hc : (PresentedGroup.of (2 : Fin 3) : T238) =
              (ga triple238 * gb triple238)⁻¹ := gc_eq triple238
          rw [hc]
          simp [_root_.mul_inv_rev, ga238_inv, mul_assoc]
        rw [he]; exact inv_mem ⟨ga triple334, rfl⟩
  | one => left; exact one_mem _
  | mul x y _ _ hx hy =>
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · left; exact mul_mem hx hy
      · right
        have he : ga triple238 * (x * y) =
            (ga triple238 * x * ga triple238) * (ga triple238 * y) := by
          conv_rhs => rw [show (ga triple238 * x * ga triple238) * (ga triple238 * y) =
              ga triple238 * x * (ga triple238 * ga triple238) * y by group, ga238_mul_self]
          group
        rw [he]; exact mul_mem (conj_mem_range_incl334 hx) hy
      · right
        have he : ga triple238 * (x * y) = (ga triple238 * x) * y := by group
        rw [he]; exact mul_mem hx hy
      · left
        have he : x * y =
            (ga triple238 * (ga triple238 * x) * ga triple238) * (ga triple238 * y) := by
          conv_rhs => rw [show (ga triple238 * (ga triple238 * x) * ga triple238) *
                (ga triple238 * y) =
              (ga triple238 * ga triple238) * x * (ga triple238 * ga triple238) * y by group,
              ga238_mul_self]
          group
        rw [he]; exact mul_mem (conj_mem_range_incl334 hx) hy
  | inv x _ hx =>
      rcases hx with hx | hx
      · left; exact inv_mem hx
      · right
        have he : ga triple238 * x⁻¹ =
            ga triple238 * (ga triple238 * x)⁻¹ * ga triple238 := by
          simp [_root_.mul_inv_rev, ga238_inv, mul_assoc, ga238_mul_self]
        rw [he]; exact conj_mem_range_incl334 (inv_mem hx)

instance : incl334.range.FiniteIndex := by
  have : Finite (T238 ⧸ incl334.range) := by
    apply Finite.of_surjective (f := fun b : Bool =>
      if b then QuotientGroup.mk (ga triple238) else QuotientGroup.mk (1 : T238))
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    rcases mem_or_ga_mul_mem_range g with h | h
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      apply QuotientGroup.eq.mpr
      simpa using h
    · refine ⟨true, ?_⟩
      simp only [if_true]
      apply QuotientGroup.eq.mpr
      simpa [ga238_inv] using h
  exact Subgroup.finiteIndex_of_finite_quotient

/-- The concrete finite-index inclusion used in the counterexample:
`Δ(3,3,4)` is (isomorphic to) a finite-index subgroup of `Δ(2,3,8)`. -/
theorem exists_finiteIndex_334_in_238 :
    ∃ H : Subgroup T238, H.FiniteIndex ∧ Nonempty (S334 ≃* H) :=
  ⟨incl334.range, inferInstance,
    ⟨incl334.ofInjective incl334_injective⟩⟩


/-! ### An explicit one-parameter family of `Δ(3,3,4)` representations

At `t = 0` these are the standard Tits matrices for the Coxeter triangle
`[3,3,4]` (with `silver = 1 + √2`): the first generator is `s₀s₁`, the second
is `s₁s₂`.  For general `t` (away from one pole) the same three relations hold,
but the trace below moves.  This is a concrete curve through the standard
point in the two-dimensional `SL(3,ℝ)` character variety of `Δ(3,3,4)`.
Faithfulness is proved below from scratch: Tits faithfulness at `t = 0`
via the positive-root descent lemma, then specialization at a
transcendental parameter via polynomial matrices. -/

def silver : ℝ := 1 + Real.sqrt 2
def qfam (t : ℝ) : ℝ := (2*t^2 + 2*silver*t + 2*silver + 2) / (2*silver - t^2)
def Xmat : Matrix (Fin 3) (Fin 3) ℝ := !![0,-1,silver; 1,-1,1; 0,0,1]
def Ymat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,0,0; silver*qfam t - 2*t - 1, t, -(1+t+t^2); qfam t, 1, -1-t]

theorem silver_sq : silver^2 = 2*silver+1 := by
  unfold silver
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h
theorem silver_pow3 : silver^3 = 5*silver+2 := by
  linear_combination silver*silver_sq + 2*silver_sq
theorem silver_pow4 : silver^4 = 12*silver+5 := by
  linear_combination (silver^2+2*silver+5)*silver_sq
theorem silver_pow5 : silver^5 = 29*silver+12 := by
  linear_combination (silver^3+2*silver^2+5*silver+12)*silver_sq
theorem silver_pow6 : silver^6 = 70*silver+29 := by
  linear_combination (silver^4+2*silver^3+5*silver^2+12*silver+29)*silver_sq
theorem silver_pow7 : silver^7 = 169*silver+70 := by
  linear_combination (silver^5+2*silver^4+5*silver^3+12*silver^2+29*silver+70)*silver_sq
theorem silver_pow8 : silver^8 = 408*silver+169 := by
  linear_combination
    (silver^6+2*silver^5+5*silver^4+12*silver^3+29*silver^2+70*silver+169)*silver_sq
theorem silver_pow9 : silver^9 = 985*silver+408 := by
  linear_combination
    (silver^7+2*silver^6+5*silver^5+12*silver^4+29*silver^3+70*silver^2+169*silver+408)*silver_sq
theorem silver_pow10 : silver^10 = 2378*silver+985 := by
  linear_combination
    (silver^8+2*silver^7+5*silver^6+12*silver^5+29*silver^4+70*silver^3+169*silver^2+408*silver+985)*silver_sq

theorem Xmat_cube : Xmat^3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xmat, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

theorem Ymat_cube (t : ℝ) : (Ymat t)^3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ymat, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem Xmat_det : Xmat.det = 1 := by
  simp [Xmat, Matrix.det_fin_three]
theorem Ymat_det (t : ℝ) : (Ymat t).det = 1 := by
  simp [Ymat, Matrix.det_fin_three]; ring


theorem Xmat_mul_Ymat_four (t : ℝ) (hD : 2*silver - t^2 ≠ 0) :
    (Xmat * Ymat t)^4 = 1 := by
  have hD2 : silver * 2 - t ^ 2 ≠ 0 := by
    intro h; apply hD; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xmat, Ymat, qfam, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hD2] <;> ring_nf <;>
    simp only [silver_pow8, silver_pow7, silver_pow6,
      silver_pow5, silver_pow4, silver_pow3, silver_sq] <;> ring


theorem trace_Xmat_sq_mul_Ymat (t : ℝ) :
    (Xmat^2 * Ymat t).trace = (2*silver - 1) * qfam t - 3*t + silver - 3 := by
  simp [Xmat, Ymat, pow_succ, Fin.sum_univ_three, Matrix.trace,
    Fin.sum_univ_three]
  ring

theorem qfam_zero : qfam 0 = Real.sqrt 2 := by
  have hs : silver ≠ 0 := by unfold silver; positivity
  unfold qfam
  field_simp
  unfold silver
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h]
  ring

theorem trace_fam_zero : (Xmat^2 * Ymat 0).trace = 2 + 2*Real.sqrt 2 := by
  rw [trace_Xmat_sq_mul_Ymat, qfam_zero]
  unfold silver
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination 2*h

theorem trace_fam_one : (Xmat^2 * Ymat 1).trace = 3 + 5*Real.sqrt 2 := by
  rw [trace_Xmat_sq_mul_Ymat]
  have hD : (2:ℝ)*silver - 1 ≠ 0 := by
    unfold silver
    have h : (1:ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    intro hc; linarith
  unfold qfam
  field_simp [hD]
  unfold silver
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  ring_nf

def Xsl : Matrix.SpecialLinearGroup (Fin 3) ℝ := ⟨Xmat, Xmat_det⟩
def Ysl (t : ℝ) : Matrix.SpecialLinearGroup (Fin 3) ℝ := ⟨Ymat t, Ymat_det t⟩

/-- The family as actual homomorphisms `Δ(3,3,4) → SL(3,ℝ)`. -/
def rep334 (t : ℝ) (hD : 2*silver - t^2 ≠ 0) :
    S334 →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  triangleHom triple334 Xsl (Ysl t)
    (by apply Subtype.ext; show Xmat^3 = 1; exact Xmat_cube)
    (by apply Subtype.ext; show (Ymat t)^3 = 1; exact Ymat_cube t)
    (by apply Subtype.ext; show (Xmat * Ymat t)^4 = 1; exact Xmat_mul_Ymat_four t hD)


theorem trace_fam_moves : (Xmat^2 * Ymat 0).trace ≠ (Xmat^2 * Ymat 1).trace := by
  rw [trace_fam_zero, trace_fam_one]
  have h : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro hc; linarith

theorem Ymat_zero :
    Ymat 0 = !![1,0,0; silver,0,-1; Real.sqrt 2,1,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Ymat, qfam_zero]
  unfold silver
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h


def traceSL (A : Matrix.SpecialLinearGroup (Fin 3) ℝ) : ℝ := A.val.trace

/-- **The complete reduction.**  The formal statement is false as soon as the
following two facts, both proved below, are supplied:

1. `Δ(3,3,4)` has a faithful `SL(3,ℝ)` representation in which some element
   has transcendental trace (the curve `rep334` above, at a transcendental
   parameter, using Tits faithfulness at `t = 0` and specialization); and
2. every faithful `SL(3,ℝ)` representation of the rigid group `Δ(2,3,8)`
   has all traces algebraic.

Note that no classification of the hypothetical overgroup, its index, or the
inclusion is needed: the transcendental-trace element itself would have to
be an element of a copy of `Δ(2,3,8)`. -/
theorem not_overgroupExists_three_of_transcendental_of_rigid
    (hfaith : ∃ (ρ : S334 →* Matrix.SpecialLinearGroup (Fin 3) ℝ) (w : S334),
      Function.Injective ρ ∧ ¬ IsAlgebraic ℚ (traceSL (ρ w)))
    (hrigid : ∀ (τ : T238 →* Matrix.SpecialLinearGroup (Fin 3) ℝ),
      Function.Injective τ → ∀ g : T238, IsAlgebraic ℚ (traceSL (τ g))) :
    ¬ OvergroupExists 3 := by
  rcases hfaith with ⟨ρ, w, hρ, htrans⟩
  intro hOver
  obtain ⟨Γ₁, hle, _hfin, ⟨e⟩⟩ :=
    hOver triple334 triple238 incl334.range inferInstance
      ⟨incl334.ofInjective incl334_injective⟩ ρ.range ⟨ρ.ofInjective hρ⟩
  have hmem : ρ w ∈ Γ₁ := hle ⟨w, rfl⟩
  obtain ⟨g, hg⟩ := e.surjective ⟨ρ w, hmem⟩
  let τ : T238 →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
    Γ₁.subtype.comp e.toMonoidHom
  have hτ : Function.Injective τ :=
    (Subgroup.subtype_injective Γ₁).comp e.injective
  have hval : τ g = ρ w := by
    show Γ₁.subtype (e g) = ρ w
    rw [hg]; rfl
  exact htrans (hval ▸ hrigid τ hτ g)


/-! ### Rigidity: rank-one projection algebra -/

theorem isAlgebraic_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n = 1) :
    IsAlgebraic ℚ z := by
  refine ⟨X ^ n - 1, ?_, ?_⟩
  · intro hc
    have := congrArg (fun p : ℚ[X] => p.coeff n) hc
    simp [Polynomial.coeff_one, hn] at this
  · simp [h]

theorem isAlgebraic_trace_of_pow_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} {n : ℕ}
    (hn : n ≠ 0) (h : M ^ n = 1) : IsAlgebraic ℚ M.trace := by
  let Mc : Matrix (Fin 3) (Fin 3) ℂ := (algebraMap ℝ ℂ).mapMatrix M
  have hMc : Mc ^ n = 1 := by
    show ((algebraMap ℝ ℂ).mapMatrix M) ^ n = 1
    rw [← map_pow, h, map_one]
  have htrace : Mc.trace = (M.trace : ℂ) := by
    simp [Mc, Matrix.trace, Matrix.diag, Finset.sum]
  have halg : IsAlgebraic ℚ Mc.trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    rw [isAlgebraic_iff_isIntegral]
    apply IsIntegral.multiset_sum
    intro z hz
    rw [← isAlgebraic_iff_isIntegral]
    apply isAlgebraic_of_pow_eq_one hn
    have hzroot : IsRoot Mc.charpoly z := by
      exact (Polynomial.mem_roots (Matrix.charpoly_monic Mc).ne_zero).mp hz
    have hzspec : z ∈ spectrum ℂ Mc := Matrix.mem_spectrum_of_isRoot_charpoly hzroot
    have := spectrum.pow_mem_pow Mc n hzspec
    rw [hMc, spectrum.one_eq] at this
    exact this
  rw [htrace] at halg
  exact (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).mp (by simpa using halg)

theorem cayley_hamilton_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M^3 - M.trace • M^2 + (adjugate M).trace • M - M.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace, Matrix.det_fin_three,
      Matrix.adjugate_fin_three] <;> ring

theorem polarized_cayley_three (P M : Matrix (Fin 3) (Fin 3) ℝ) :
    P^2*M + P*M*P + M*P^2 - P.trace • (P*M + M*P) - M.trace • P^2
      + (adjugate P).trace • M + (P.trace*M.trace - (P*M).trace) • P
      - (adjugate P * M).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace,
      Matrix.adjugate_fin_three, Matrix.vecMul_apply_eq_sum] <;> ring

theorem adjugate_three_eq (P : Matrix (Fin 3) (Fin 3) ℝ) :
    adjugate P = P^2 - P.trace • P + (adjugate P).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace,
      Matrix.adjugate_fin_three, Matrix.vecMul_apply_eq_sum] <;> ring

theorem eq_one_or_trace_eq_neg_one_of_involution {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A^2 = 1) (hdet : A.det = 1) : A = 1 ∨ A.trace = -1 := by
  have hadj : adjugate A = A := by
    have h := Matrix.mul_adjugate A
    rw [hdet, one_smul] at h
    calc adjugate A = A * (A * adjugate A) := by
            rw [← mul_assoc, ← pow_two, hA, one_mul]
      _ = A := by rw [h, mul_one]
  have hCH := cayley_hamilton_three A
  have hA3 : A^3 = A := by rw [pow_succ, hA, one_mul]
  rw [hA3, hA, hadj, hdet, one_smul, sub_eq_zero] at hCH
  by_cases ht : A.trace = -1
  · right; exact ht
  · left
    have hne : (1 + A.trace) ≠ 0 := by intro hc; apply ht; linarith
    have heq : (1 + A.trace) • A = (1 + A.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [add_smul, one_smul, add_smul, one_smul]
      calc A + A.trace • A
          = (A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) + A.trace • A) + A.trace • 1 := by abel
        _ = 1 + A.trace • 1 := by rw [hCH]
    exact smul_right_injective _ hne heq

theorem mul_mul_of_idempotent_trace_one {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P^2 = P) (htr : P.trace = 1) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    P * M * P = (P * M).trace • P := by
  have hP3 : P^3 = P := by rw [pow_succ, hP, ← pow_two, hP]
  have hCH := cayley_hamilton_three P
  rw [hP3, hP, htr, one_smul] at hCH
  -- hCH : P - P + e • P - d • 1 = 0
  have heP : (adjugate P).trace • P = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h := hCH
    rw [sub_self, zero_add, sub_eq_zero] at h
    exact h
  have he : (adjugate P).trace = P.det * 3 := by
    have h := congrArg Matrix.trace heP
    simpa [Matrix.trace_smul, htr, Matrix.trace_one] using h
  have hdet01 : P.det = 0 ∨ P.det = 1 := by
    have h : P.det ^ 2 = P.det := by
      have := congrArg Matrix.det hP
      simpa [Matrix.det_pow] using this
    have : P.det * (P.det - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · left; exact h0
    · right; linarith
  have hdet : P.det = 0 := by
    rcases hdet01 with h0 | h1
    · exact h0
    · exfalso
      rw [h1] at he heP
      norm_num at he
      rw [he, one_smul] at heP
      have h := congrArg Matrix.det heP
      simp [Matrix.det_smul, h1] at h
      norm_num at h
  have he0 : (adjugate P).trace = 0 := by rw [he, hdet]; norm_num
  have hadj : adjugate P = 0 := by
    rw [adjugate_three_eq, hP, htr, one_smul, he0, zero_smul, sub_self, zero_add]
  have hpol := polarized_cayley_three P M
  rw [hP, htr, one_smul, he0, zero_smul, hadj] at hpol
  simp only [Matrix.zero_mul, Matrix.trace_zero, zero_smul, sub_zero, add_zero] at hpol
  -- hpol : P*M + P*M*P + M*P - (P*M + M*P) - M.trace • P + (M.trace - (P*M).trace) • P = 0
  have h2 : P * M * P + ((1 : ℝ) * M.trace - (P*M).trace) • P = M.trace • P := by
    rw [← sub_eq_zero]
    calc P * M * P + ((1 : ℝ) * M.trace - (P*M).trace) • P - M.trace • P
        = P*M + P*M*P + M*P - (P*M + M*P) - M.trace • P
            + ((1 : ℝ) * M.trace - (P*M).trace) • P := by abel
      _ = 0 := hpol
  calc P * M * P = M.trace • P - ((1 : ℝ) * M.trace - (P*M).trace) • P := by
          rw [← h2]; abel
    _ = (P*M).trace • P := by
          rw [one_mul, sub_smul]; abel

noncomputable abbrev AlgR := algebraicClosure ℚ ℝ

def wordMats (B P : Matrix (Fin 3) (Fin 3) ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {1, B, B^2, P, P*B, P*B^2, B*P, B*P*B, B*P*B^2, B^2*P, B^2*P*B, B^2*P*B^2}

noncomputable def wordModule (B P : Matrix (Fin 3) (Fin 3) ℝ) : Submodule AlgR (Matrix (Fin 3) (Fin 3) ℝ) :=
  Submodule.span AlgR (wordMats B P)

theorem mem_wordModule_of_mem {B P X : Matrix (Fin 3) (Fin 3) ℝ} (h : X ∈ wordMats B P) :
    X ∈ wordModule B P := Submodule.subset_span h

theorem smul_mem_wordModule {B P X : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ}
    (hc : c ∈ AlgR) (hX : X ∈ wordModule B P) : c • X ∈ wordModule B P := by
  have he : c • X = (⟨c, hc⟩ : AlgR) • X := by
    ext i j; simp [Algebra.smul_def]
  rw [he]
  exact Submodule.smul_mem _ _ hX

theorem mul_smul_alg (c : AlgR) (B X : Matrix (Fin 3) (Fin 3) ℝ) :
    B * (c • X) = c • (B * X) := by
  ext i j; simp [Matrix.mul_apply, Finset.smul_sum]

theorem B_mul_mem_wordModule {B P : Matrix (Fin 3) (Fin 3) ℝ} (hB : B^3 = 1)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X ∈ wordModule B P) :
    B * X ∈ wordModule B P := by
  have h1 : B * B^2 = 1 := by rw [← pow_succ']; exact hB
  induction hX using Submodule.span_induction with
  | mem X hX =>
      simp only [wordMats, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply mem_wordModule_of_mem <;>
        simp [wordMats, ← mul_assoc, h1, ← pow_two]
  | zero => simp
  | add X Y _ _ ihX ihY => rw [Matrix.mul_add]; exact Submodule.add_mem _ ihX ihY
  | smul c X _ ih => rw [mul_smul_alg]; exact Submodule.smul_mem _ _ ih

theorem P_mul_mem_wordModule {B P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P^2 = P) (htr : P.trace = 1)
    (hc1 : (P*B).trace ∈ AlgR) (hc2 : (P*B^2).trace ∈ AlgR)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X ∈ wordModule B P) :
    P * X ∈ wordModule B P := by
  have h0 : P * P = P := by rw [← pow_two]; exact hP
  have h1 : P * B * P = (P*B).trace • P := mul_mul_of_idempotent_trace_one hP htr B
  have h2 : P * B^2 * P = (P*B^2).trace • P := mul_mul_of_idempotent_trace_one hP htr (B^2)
  induction hX using Submodule.span_induction with
  | mem X hX =>
      simp only [wordMats, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · apply mem_wordModule_of_mem; simp [wordMats]
      · apply mem_wordModule_of_mem; simp [wordMats]
      · apply mem_wordModule_of_mem; simp [wordMats]
      · rw [h0]; apply mem_wordModule_of_mem; simp [wordMats]
      · rw [← mul_assoc, h0]; apply mem_wordModule_of_mem; simp [wordMats]
      · rw [← mul_assoc, h0]; apply mem_wordModule_of_mem; simp [wordMats]
      · rw [← mul_assoc, h1]
        exact smul_mem_wordModule hc1 (mem_wordModule_of_mem (by simp [wordMats]))
      · have he : P * (B * P * B) = (P*B).trace • (P * B) := by
          calc P * (B * P * B) = (P * B * P) * B := by simp [mul_assoc]
            _ = (P*B).trace • (P * B) := by rw [h1, Matrix.smul_mul]
        rw [he]
        exact smul_mem_wordModule hc1 (mem_wordModule_of_mem (by simp [wordMats]))
      · have he : P * (B * P * B^2) = (P*B).trace • (P * B^2) := by
          calc P * (B * P * B^2) = (P * B * P) * B^2 := by simp [mul_assoc]
            _ = (P*B).trace • (P * B^2) := by rw [h1, Matrix.smul_mul]
        rw [he]
        exact smul_mem_wordModule hc1 (mem_wordModule_of_mem (by simp [wordMats]))
      · rw [← mul_assoc, h2]
        exact smul_mem_wordModule hc2 (mem_wordModule_of_mem (by simp [wordMats]))
      · have he : P * (B^2 * P * B) = (P*B^2).trace • (P * B) := by
          calc P * (B^2 * P * B) = (P * B^2 * P) * B := by simp [mul_assoc]
            _ = (P*B^2).trace • (P * B) := by rw [h2, Matrix.smul_mul]
        rw [he]
        exact smul_mem_wordModule hc2 (mem_wordModule_of_mem (by simp [wordMats]))
      · have he : P * (B^2 * P * B^2) = (P*B^2).trace • (P * B^2) := by
          calc P * (B^2 * P * B^2) = (P * B^2 * P) * B^2 := by simp [mul_assoc]
            _ = (P*B^2).trace • (P * B^2) := by rw [h2, Matrix.smul_mul]
        rw [he]
        exact smul_mem_wordModule hc2 (mem_wordModule_of_mem (by simp [wordMats]))
  | zero => simp
  | add X Y _ _ ihX ihY => rw [Matrix.mul_add]; exact Submodule.add_mem _ ihX ihY
  | smul c X _ ih => rw [mul_smul_alg]; exact Submodule.smul_mem _ _ ih

theorem trace_mem_of_mem_wordModule {B P : Matrix (Fin 3) (Fin 3) ℝ} (hB : B^3 = 1)
    (htr : P.trace = 1) (hBtr : B.trace ∈ AlgR) (hB2tr : (B^2).trace ∈ AlgR)
    (hc1 : (P*B).trace ∈ AlgR) (hc2 : (P*B^2).trace ∈ AlgR)
    {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X ∈ wordModule B P) :
    X.trace ∈ AlgR := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
      simp only [wordMats, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      have hB' : B * B^2 = 1 := by rw [← pow_succ']; exact hB
      have hB'' : B^2 * B = 1 := by rw [← pow_succ]; exact hB
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [Matrix.trace_one]
      · exact hBtr
      · exact hB2tr
      · rw [htr]; exact IntermediateField.one_mem _
      · exact hc1
      · exact hc2
      · rw [Matrix.trace_mul_comm]; exact hc1
      · have : (B * P * B).trace = (P * B^2).trace := by
          rw [show B * P * B = B * (P * B) by simp [mul_assoc], Matrix.trace_mul_comm]
          congr 1
          rw [mul_assoc, ← pow_two]
        rw [this]; exact hc2
      · have : (B * P * B^2).trace = 1 := by
          calc (B * P * B^2).trace = (P * (B^2 * B)).trace := by
                rw [show B * P * B^2 = B * (P * B^2) by simp [mul_assoc],
                  Matrix.trace_mul_comm]; simp [mul_assoc]
            _ = 1 := by rw [hB'', mul_one, htr]
        rw [this]; exact IntermediateField.one_mem _
      · rw [Matrix.trace_mul_comm]; exact hc2
      · have : (B^2 * P * B).trace = 1 := by
          calc (B^2 * P * B).trace = (P * (B * B^2)).trace := by
                rw [show B^2 * P * B = B^2 * (P * B) by simp [mul_assoc],
                  Matrix.trace_mul_comm]; simp [mul_assoc]
            _ = 1 := by rw [hB', mul_one, htr]
        rw [this]; exact IntermediateField.one_mem _
      · have : (B^2 * P * B^2).trace = (P * B).trace := by
          calc (B^2 * P * B^2).trace = (P * (B^2 * B^2)).trace := by
                rw [show B^2 * P * B^2 = B^2 * (P * B^2) by simp [mul_assoc],
                  Matrix.trace_mul_comm]; simp [mul_assoc]
            _ = (P * B).trace := by
                congr 1
                have : B^2 * B^2 = B := by
                  calc B^2 * B^2 = (B^2 * B) * B := by simp [pow_two, mul_assoc]
                    _ = B := by rw [hB'', one_mul]
                rw [this]
        rw [this]; exact hc1
  | zero => simp
  | add X Y _ _ ihX ihY => rw [Matrix.trace_add]; exact add_mem ihX ihY
  | smul c X _ ih =>
      have he : (c • X).trace = (c : ℝ) * X.trace := by
        simp [Matrix.trace, Matrix.diag, Algebra.smul_def, Finset.mul_sum]
      rw [he]
      exact mul_mem c.property ih

/-! ### Tits representation -/

def M334 : CoxeterMatrix (Fin 3) where
  M := !![1,3,4; 3,1,3; 4,3,1]
  off_diagonal := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

abbrev W334 := M334.Group
abbrev cs334 : CoxeterSystem M334 W334 := M334.toCoxeterSystem

def refl334 : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![-1,1,Real.sqrt 2; 0,1,0; 0,0,1],
    !![1,0,0; 1,-1,1; 0,0,1],
    !![1,0,0; 0,1,0; Real.sqrt 2,1,-1]]

theorem refl334_liftable : CoxeterMatrix.IsLiftable M334 refl334 := by
  intro i j
  have hr : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    ext x y <;> fin_cases x <;> fin_cases y <;>
    simp [M334, refl334, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring_nf <;> simp [hr] <;> ring

def tits334 : W334 →* Matrix (Fin 3) (Fin 3) ℝ :=
  cs334.lift ⟨refl334, refl334_liftable⟩

@[simp] theorem tits334_simple (i : Fin 3) : tits334 (cs334.simple i) = refl334 i :=
  CoxeterSystem.lift_apply_simple _ _ _

def basisVec (i : Fin 3) : Fin 3 → ℝ := fun k => if k = i then 1 else 0

def coeff334 (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then Real.sqrt 2 else 1

def PosVec (v : Fin 3 → ℝ) : Prop := (∀ k, 0 ≤ v k) ∧ v ≠ 0

theorem coeff334_pos (i j : Fin 3) : 0 < coeff334 i j := by
  unfold coeff334; split
  · exact Real.sqrt_pos.mpr (by norm_num)
  · norm_num

theorem coeff334_sq (i j : Fin 3) : coeff334 i j ^ 2 = 1 ∨ coeff334 i j ^ 2 = 2 := by
  unfold coeff334; split
  · right; exact Real.sq_sqrt (by norm_num)
  · left; norm_num

theorem posVec_basis (i : Fin 3) : PosVec (basisVec i) := by
  constructor
  · intro k; unfold basisVec; split <;> norm_num
  · intro h
    have := congrFun h i
    simp [basisVec] at this

theorem posVec_add {v w : Fin 3 → ℝ} (hv : PosVec v) (hw : ∀ k, 0 ≤ w k) :
    PosVec (v + w) := by
  constructor
  · intro k; exact add_nonneg (hv.1 k) (hw k)
  · intro h
    apply hv.2
    ext k
    have hk := congrFun h k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    have := hv.1 k
    have := hw k
    simp only [Pi.zero_apply]
    linarith

theorem posVec_add' {v w : Fin 3 → ℝ} (hv : ∀ k, 0 ≤ v k) (hw : PosVec w) :
    PosVec (v + w) := by
  rw [add_comm]; exact posVec_add hw hv

theorem nonneg_smul {c : ℝ} (hc : 0 ≤ c) {v : Fin 3 → ℝ} (hv : PosVec v) :
    ∀ k, 0 ≤ (c • v) k := by
  intro k; simp [mul_nonneg hc (hv.1 k)]

theorem posVec_smul {c : ℝ} (hc : 0 < c) {v : Fin 3 → ℝ} (hv : PosVec v) :
    PosVec (c • v) := by
  constructor
  · exact nonneg_smul hc.le hv
  · intro h
    apply hv.2
    ext k
    have hk := congrFun h k
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
    exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt hc)

theorem refl334_basis_self (j : Fin 3) :
    refl334 j *ᵥ basisVec j = -basisVec j := by
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [refl334, basisVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem refl334_basis_of_ne {i j : Fin 3} (h : i ≠ j) :
    refl334 j *ᵥ basisVec i = basisVec i + coeff334 i j • basisVec j := by
  fin_cases i <;> fin_cases j <;> simp_all [coeff334] <;>
    ext k <;> fin_cases k <;>
    simp [refl334, basisVec, coeff334, Matrix.mulVec, dotProduct, Fin.sum_univ_three]



theorem coeff334_symm (i j : Fin 3) : coeff334 j i = coeff334 i j := by
  unfold coeff334
  by_cases h : (j = 0 ∧ i = 2) ∨ (j = 2 ∧ i = 0)
  · rw [if_pos h, if_pos (by tauto)]
  · rw [if_neg h, if_neg (by tauto)]

theorem refl334_two {i j : Fin 3} (h : i ≠ j) :
    refl334 i *ᵥ (refl334 j *ᵥ basisVec i) =
      (coeff334 i j ^ 2 - 1) • basisVec i + coeff334 i j • basisVec j := by
  rw [refl334_basis_of_ne h, Matrix.mulVec_add, Matrix.mulVec_smul,
    refl334_basis_self, refl334_basis_of_ne (Ne.symm h), coeff334_symm]
  module

theorem refl334_three_of_sq_two {i j : Fin 3} (h : i ≠ j)
    (ha : coeff334 i j ^ 2 = 2) :
    refl334 j *ᵥ (refl334 i *ᵥ (refl334 j *ᵥ basisVec i)) = basisVec i := by
  rw [refl334_two h, ha]
  norm_num only [show (2:ℝ)-1 = 1 by norm_num, one_smul]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, refl334_basis_of_ne h, refl334_basis_self]
  module

theorem M334_cases {i j : Fin 3} (h : i ≠ j) :
    (M334 i j = 3 ∧ coeff334 i j ^ 2 = 1) ∨ (M334 i j = 4 ∧ coeff334 i j ^ 2 = 2) := by
  fin_cases i <;> fin_cases j <;> simp_all [M334, coeff334, Real.sq_sqrt]

theorem braid_three {i j : Fin 3} (hM : M334 i j = 3) :
    cs334.simple i * cs334.simple j * cs334.simple i =
      cs334.simple j * cs334.simple i * cs334.simple j := by
  set a := cs334.simple i
  set b := cs334.simple j
  have ha : a * a = 1 := cs334.simple_mul_simple_self i
  have hb : b * b = 1 := cs334.simple_mul_simple_self j
  have h : (a * b) ^ 3 = 1 := by
    have := cs334.simple_mul_simple_pow i j
    rwa [hM] at this
  have h2 : (a*b*a) * (b*a*b) = 1 := by
    calc (a*b*a) * (b*a*b) = (a*b)^3 := by simp [pow_succ, mul_assoc]
      _ = 1 := h
  have h3 : (b*a*b) * (b*a*b) = 1 := by
    calc (b*a*b) * (b*a*b) = b * (a * (b*b) * a) * b := by group
      _ = 1 := by simp [hb, ha]
  calc a*b*a = (a*b*a) * ((b*a*b) * (b*a*b)) := by rw [h3, mul_one]
    _ = b*a*b := by rw [← mul_assoc, h2, one_mul]

theorem braid_four {i j : Fin 3} (hM : M334 i j = 4) :
    cs334.simple i * cs334.simple j * cs334.simple i * cs334.simple j =
      cs334.simple j * cs334.simple i * cs334.simple j * cs334.simple i := by
  set a := cs334.simple i
  set b := cs334.simple j
  have ha : a * a = 1 := cs334.simple_mul_simple_self i
  have hb : b * b = 1 := cs334.simple_mul_simple_self j
  have h : (a * b) ^ 4 = 1 := by
    have := cs334.simple_mul_simple_pow i j
    rwa [hM] at this
  have h2 : (a*b*a*b) * (a*b*a*b) = 1 := by
    calc (a*b*a*b) * (a*b*a*b) = (a*b)^4 := by simp [pow_succ, mul_assoc]
      _ = 1 := h
  have h3 : (b*a*b*a) * (a*b*a*b) = 1 := by
    calc (b*a*b*a) * (a*b*a*b) = b * (a * (b * (a*a) * b) * a) * b := by group
      _ = 1 := by simp [ha, hb]
  calc a*b*a*b = ((b*a*b*a) * (a*b*a*b)) * (a*b*a*b) := by rw [h3, one_mul]
    _ = b*a*b*a := by rw [mul_assoc, h2, mul_one]


abbrev s334 (i : Fin 3) : W334 := cs334.simple i

theorem tits_mul_simple_mulVec (w : W334) (i : Fin 3) (v : Fin 3 → ℝ) :
    tits334 (w * s334 i) *ᵥ v = tits334 w *ᵥ (refl334 i *ᵥ v) := by
  simp [Matrix.mulVec_mulVec]

theorem pos_mulVec_add_smul {w : W334} {i j : Fin 3} {c d : ℝ}
    (hi : PosVec (tits334 w *ᵥ basisVec i)) (hj : PosVec (tits334 w *ᵥ basisVec j))
    (hc : 0 ≤ c) (hd : 0 < d) :
    PosVec (tits334 w *ᵥ (c • basisVec i + d • basisVec j)) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact posVec_add' (nonneg_smul hc hi) (posVec_smul hd hj)

theorem length_mul_simple_le (w : W334) (i : Fin 3) :
    cs334.length (w * s334 i) ≤ cs334.length w + 1 := by
  have h := cs334.length_mul_le w (s334 i)
  rwa [cs334.length_simple] at h

theorem length_mul_two_simple_le (w : W334) (i j : Fin 3) :
    cs334.length (w * s334 i * s334 j) ≤ cs334.length w + 2 := by
  have h1 := length_mul_simple_le (w * s334 i) j
  have h2 := length_mul_simple_le w i
  omega

theorem length_mul_three_simple_le (w : W334) (i j k : Fin 3) :
    cs334.length (w * s334 i * s334 j * s334 k) ≤ cs334.length w + 3 := by
  have h1 := length_mul_simple_le (w * s334 i * s334 j) k
  have h2 := length_mul_two_simple_le w i j
  omega


theorem descent_aux (n : ℕ) : ∀ w : W334, cs334.length w = n → ∀ i : Fin 3,
    (¬ cs334.IsRightDescent w i → PosVec (tits334 w *ᵥ basisVec i)) ∧
    (cs334.IsRightDescent w i → PosVec (-(tits334 w *ᵥ basisVec i))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw i
    constructor
    · -- not a descent: the root is positive
      intro hnot
      by_cases hw1 : w = 1
      · subst hw1; simpa using posVec_basis i
      obtain ⟨j, hj⟩ := cs334.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hnot (h ▸ hj)
      set u := w * s334 j with hu
      have hwu : w = u * s334 j := by simp [u, mul_assoc]
      have hlu : cs334.length u + 1 = n := by
        have h := cs334.isRightDescent_iff.mp hj; rw [← hu] at h; omega
      have huj : ¬ cs334.IsRightDescent u j :=
        cs334.isRightDescent_iff_not_isRightDescent_mul.mp hj
      by_cases hui : ¬ cs334.IsRightDescent u i
      · rw [hwu, tits_mul_simple_mulVec, refl334_basis_of_ne hij]
        simpa using pos_mulVec_add_smul
          ((ih _ (by omega) u rfl i).1 hui) ((ih _ (by omega) u rfl j).1 huj)
          (by norm_num : (0:ℝ) ≤ 1) (coeff334_pos i j)
      · push_neg at hui
        set v := u * s334 i with hv
        have huv : u = v * s334 i := by simp [v, mul_assoc]
        have hlv : cs334.length v + 1 = cs334.length u :=
          cs334.isRightDescent_iff.mp hui
        have hvi : ¬ cs334.IsRightDescent v i :=
          cs334.isRightDescent_iff_not_isRightDescent_mul.mp hui
        by_cases hvj : ¬ cs334.IsRightDescent v j
        · have hwv : w = v * s334 i * s334 j := by rw [hwu, huv]
          rw [hwv, tits_mul_simple_mulVec, tits_mul_simple_mulVec, refl334_two hij]
          apply pos_mulVec_add_smul ((ih _ (by omega) v rfl i).1 hvi)
            ((ih _ (by omega) v rfl j).1 hvj) _ (coeff334_pos i j)
          rcases coeff334_sq i j with h | h <;> rw [h] <;> norm_num
        · push_neg at hvj
          set v₁ := v * s334 j with hv₁
          have hvv₁ : v = v₁ * s334 j := by simp [v₁, mul_assoc]
          have hlv₁ : cs334.length v₁ + 1 = cs334.length v :=
            cs334.isRightDescent_iff.mp hvj
          have hwv₁ : w = v₁ * s334 j * s334 i * s334 j := by rw [hwu, huv, hvv₁]
          rcases M334_cases hij with ⟨hM, -⟩ | ⟨hM, ha⟩
          · -- m = 3: the alternating suffix is longest, so i would be a descent
            exfalso
            apply hnot
            have hM' : M334 j i = 3 := by rw [M334.symmetric]; exact hM
            have hbraid := braid_three hM'
            have heq : w * s334 i = v₁ * s334 i * s334 j := by
              rw [hwv₁]
              calc v₁ * s334 j * s334 i * s334 j * s334 i
                  = v₁ * (s334 j * s334 i * s334 j) * s334 i := by group
                _ = v₁ * (s334 i * s334 j * s334 i) * s334 i := by rw [hbraid]
                _ = v₁ * s334 i * s334 j := by simp [mul_assoc]
            unfold CoxeterSystem.IsRightDescent
            rw [heq]
            have hle := length_mul_two_simple_le v₁ i j
            omega
          · by_cases hv₁i : ¬ cs334.IsRightDescent v₁ i
            · rw [hwv₁, tits_mul_simple_mulVec, tits_mul_simple_mulVec,
                tits_mul_simple_mulVec, refl334_three_of_sq_two hij ha]
              exact (ih _ (by omega) v₁ rfl i).1 hv₁i
            · push_neg at hv₁i
              exfalso
              apply hnot
              set v₂ := v₁ * s334 i with hv₂
              have hv₁v₂ : v₁ = v₂ * s334 i := by simp [v₂, mul_assoc]
              have hlv₂ : cs334.length v₂ + 1 = cs334.length v₁ :=
                cs334.isRightDescent_iff.mp hv₁i
              have hwv₂ : w = v₂ * s334 i * s334 j * s334 i * s334 j := by
                rw [hwv₁, hv₁v₂]
              have hbraid := braid_four hM
              have heq : w * s334 i = v₂ * s334 j * s334 i * s334 j := by
                rw [hwv₂]
                calc v₂ * s334 i * s334 j * s334 i * s334 j * s334 i
                    = v₂ * (s334 i * s334 j * s334 i * s334 j) * s334 i := by group
                  _ = v₂ * (s334 j * s334 i * s334 j * s334 i) * s334 i := by rw [hbraid]
                  _ = v₂ * s334 j * s334 i * s334 j := by simp [mul_assoc]
              unfold CoxeterSystem.IsRightDescent
              rw [heq]
              have hle := length_mul_three_simple_le v₂ j i j
              omega
    · -- a descent: the root is negative
      intro hdes
      set u := w * s334 i with hu
      have hwu : w = u * s334 i := by simp [u, mul_assoc]
      have hlu : cs334.length u + 1 = n := by
        have h := cs334.isRightDescent_iff.mp hdes; rw [← hu] at h; omega
      have hui : ¬ cs334.IsRightDescent u i :=
        cs334.isRightDescent_iff_not_isRightDescent_mul.mp hdes
      have hpos := (ih _ (by omega) u rfl i).1 hui
      rw [hwu, tits_mul_simple_mulVec, refl334_basis_self]
      simpa [Matrix.mulVec_neg] using hpos

theorem posVec_tits_of_not_descent {w : W334} {i : Fin 3}
    (h : ¬ cs334.IsRightDescent w i) : PosVec (tits334 w *ᵥ basisVec i) :=
  (descent_aux _ w rfl i).1 h

theorem tits334_injective : Function.Injective tits334 := by
  have hker : ∀ w : W334, tits334 w = 1 → w = 1 := by
    intro w hw
    by_contra hw1
    obtain ⟨i, hi⟩ := cs334.exists_rightDescent_of_ne_one hw1
    have hpos := (descent_aux _ w rfl i).2 hi
    rw [hw] at hpos
    simp only [Matrix.one_mulVec] at hpos
    have h1 := hpos.1 i
    simp [basisVec] at h1
    norm_num at h1
  intro x y h
  have : tits334 (x⁻¹ * y) = 1 := by
    rw [map_mul, ← h]
    have h1 : tits334 x⁻¹ * tits334 x = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    exact h1
  have := hker _ this
  exact eq_of_inv_mul_eq_one this



/-- Inversion involution of `Δ(3,3,4)`, induced by conjugation by a reflection. -/
def invHom334 : S334 →* S334 :=
  triangleHom triple334 (ga triple334)⁻¹ (gb triple334)⁻¹
    (by rw [inv_pow, ga334_cube, inv_one])
    (by rw [inv_pow, gb334_cube, inv_one])
    (by
      have h : (gb triple334 * ga triple334) ^ 4 = 1 := pow_mul_eq_one_comm gab334_four
      have he : (ga triple334)⁻¹ * (gb triple334)⁻¹ = (gb triple334 * ga triple334)⁻¹ := by
        rw [_root_.mul_inv_rev]
      rw [he, inv_pow, h, inv_one])

def invAut334 : S334 ≃* S334 :=
  MonoidHom.toMulEquiv invHom334 invHom334
    (triangle_ext triple334 (by simp [invHom334]) (by simp [invHom334]))
    (triangle_ext triple334 (by simp [invHom334]) (by simp [invHom334]))

@[simp] theorem invAut334_ga : invAut334 (ga triple334) = (ga triple334)⁻¹ := by
  simp [invAut334, invHom334]
@[simp] theorem invAut334_gb : invAut334 (gb triple334) = (gb triple334)⁻¹ := by
  simp [invAut334, invHom334]
theorem invAut334_invAut334 (x : S334) : invAut334 (invAut334 x) = x := by
  have h : invHom334.comp invHom334 = MonoidHom.id S334 :=
    triangle_ext triple334 (by simp [invHom334]) (by simp [invHom334])
  have := MonoidHom.ext_iff.mp h x
  simpa [invAut334] using this

def inclCox334 : S334 →* W334 :=
  triangleHom triple334 (s334 0 * s334 1) (s334 1 * s334 2)
    (by have h := cs334.simple_mul_simple_pow (0 : Fin 3) 1; simpa [M334, s334] using h)
    (by have h := cs334.simple_mul_simple_pow (1 : Fin 3) 2; simpa [M334, s334] using h)
    (by
      have h := cs334.simple_mul_simple_pow (0 : Fin 3) 2
      have he : (s334 0 * s334 1) * (s334 1 * s334 2) = s334 0 * s334 2 := by
        simp [mul_assoc]
      rw [he]; simpa [M334, s334] using h)

def flip334 : Equiv.Perm (S334 × Bool) :=
  Equiv.prodCongr invAut334.toEquiv Equiv.boolNot

theorem flip334_apply (p : S334 × Bool) : flip334 p = (invAut334 p.1, !p.2) := rfl

def reflPerm334 : Fin 3 → Equiv.Perm (S334 × Bool) :=
  ![leftHom334 (ga triple334) * flip334, flip334, flip334 * leftHom334 (gb triple334)]

theorem flip334_mul_self : flip334 * flip334 = 1 := by
  ext ⟨x, b⟩ <;> simp [flip334_apply, invAut334_invAut334]

theorem flip334_leftHom_flip334 (x : S334) :
    flip334 * leftHom334 x * flip334 = leftHom334 (invAut334 x) := by
  ext ⟨y, b⟩ <;> simp [flip334_apply, leftHom334_apply, invAut334_invAut334]


theorem reflPerm334_liftable : CoxeterMatrix.IsLiftable M334 reflPerm334 := by
  have hF := flip334_mul_self
  have hconj := flip334_leftHom_flip334
  have hL : ∀ x : S334, ∀ n : ℕ, x ^ n = 1 → (leftHom334 x) ^ n = 1 := by
    intro x n h; rw [← map_pow, h, map_one]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [M334, reflPerm334]
  · -- 0 0
    calc (leftHom334 (ga triple334) * flip334) * (leftHom334 (ga triple334) * flip334)
        = leftHom334 (ga triple334) * (flip334 * leftHom334 (ga triple334) * flip334) := by group
      _ = 1 := by
          rw [hconj]; simp [← map_mul]
  · -- 0 1
    have he : (leftHom334 (ga triple334) * flip334) * flip334 = leftHom334 (ga triple334) := by
      rw [mul_assoc, hF, mul_one]
    rw [he]; exact hL _ _ ga334_cube
  · -- 0 2
    have he : (leftHom334 (ga triple334) * flip334) * (flip334 * leftHom334 (gb triple334))
        = leftHom334 (ga triple334 * gb triple334) := by
      calc (leftHom334 (ga triple334) * flip334) * (flip334 * leftHom334 (gb triple334))
          = leftHom334 (ga triple334) * leftHom334 (gb triple334) := by
            rw [show (leftHom334 (ga triple334) * flip334) * (flip334 * leftHom334 (gb triple334))
              = leftHom334 (ga triple334) * ((flip334 * flip334) * leftHom334 (gb triple334)) by group,
              hF, one_mul]
        _ = leftHom334 (ga triple334 * gb triple334) := by rw [map_mul]
    rw [he]; exact hL _ _ gab334_four
  · -- 1 0
    have he : flip334 * (leftHom334 (ga triple334) * flip334) = leftHom334 (ga triple334)⁻¹ := by
      have h := hconj (ga triple334)
      simpa [mul_assoc] using h
    rw [he]
    apply hL
    rw [inv_pow, ga334_cube, inv_one]
  · exact hF
  · -- 1 2
    have he : flip334 * (flip334 * leftHom334 (gb triple334)) = leftHom334 (gb triple334) := by
      rw [← mul_assoc, hF, one_mul]
    rw [he]; exact hL _ _ gb334_cube
  · -- 2 0
    have he : (flip334 * leftHom334 (gb triple334)) * (leftHom334 (ga triple334) * flip334)
        = leftHom334 (invAut334 (gb triple334 * ga triple334)) := by
      calc (flip334 * leftHom334 (gb triple334)) * (leftHom334 (ga triple334) * flip334)
          = flip334 * leftHom334 (gb triple334 * ga triple334) * flip334 := by
            rw [map_mul]; group
        _ = leftHom334 (invAut334 (gb triple334 * ga triple334)) := hconj _
    rw [he]
    apply hL
    rw [← map_pow, pow_mul_eq_one_comm gab334_four, map_one]
  · -- 2 1
    have he : (flip334 * leftHom334 (gb triple334)) * flip334 = leftHom334 (gb triple334)⁻¹ := by
      have h := hconj (gb triple334)
      simpa using h
    rw [he]
    apply hL
    rw [inv_pow, gb334_cube, inv_one]
  · -- 2 2
    calc (flip334 * leftHom334 (gb triple334)) * (flip334 * leftHom334 (gb triple334))
        = (flip334 * leftHom334 (gb triple334) * flip334) * leftHom334 (gb triple334) := by group
      _ = 1 := by rw [hconj]; simp [← map_mul]

def actCox334 : W334 →* Equiv.Perm (S334 × Bool) :=
  cs334.lift ⟨reflPerm334, reflPerm334_liftable⟩

theorem actCox334_comp_incl : actCox334.comp inclCox334 = leftHom334 := by
  apply triangle_ext
  · show actCox334 (s334 0 * s334 1) = leftHom334 (ga triple334)
    simp [actCox334, reflPerm334, mul_assoc, flip334_mul_self]
  · show actCox334 (s334 1 * s334 2) = leftHom334 (gb triple334)
    simp [actCox334, reflPerm334, ← mul_assoc, flip334_mul_self]

theorem inclCox334_injective : Function.Injective inclCox334 := by
  intro x y h
  have h2 : leftHom334 x = leftHom334 y := by
    have := congrArg actCox334 h
    have e := actCox334_comp_incl
    simpa [← e] using this
  have := congrFun (congrArg DFunLike.coe h2) (1, false)
  simpa [leftHom334_apply] using this


theorem Xmat_eq_refl : Xmat = refl334 0 * refl334 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xmat, refl334, silver, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem Ymat_zero_eq_refl : Ymat 0 = refl334 1 * refl334 2 := by
  rw [Ymat_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [refl334, silver, Matrix.mul_apply, Fin.sum_univ_three] <;> ring


theorem triangle_closure_ga_gb (t : HyperbolicTriple) :
    Subgroup.closure {ga t, gb t} = ⊤ := by
  apply eq_top_iff.mpr
  intro w _
  have hw : w ∈ Subgroup.closure (Set.range (PresentedGroup.of : Fin 3 → TriangleGroup t)) := by
    rw [PresentedGroup.closure_range_of]; exact Subgroup.mem_top w
  apply (Subgroup.closure_le _).mpr _ hw
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Subgroup.subset_closure (by simp [ga, gen])
  · exact Subgroup.subset_closure (by simp [gb, gen])
  · have he : (PresentedGroup.of (2 : Fin 3) : TriangleGroup t) = (ga t * gb t)⁻¹ := gc_eq t
    change PresentedGroup.of (2 : Fin 3) ∈ Subgroup.closure {ga t, gb t}
    rw [he]
    exact inv_mem (mul_mem (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)))

theorem S334_monoid_ext {M : Type*} [Monoid M] {φ ψ : S334 →* M}
    (ha : φ (ga triple334) = ψ (ga triple334)) (hb : φ (gb triple334) = ψ (gb triple334)) :
    φ = ψ := by
  ext w
  have hw : w ∈ Subgroup.closure {ga triple334, gb triple334} := by
    rw [triangle_closure_ga_gb]; exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction_left with
  | one => simp
  | mul_left x hx y _ ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [map_mul, ha, hb, ih]
  | inv_mul_cancel x hx y _ ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have hga : (ga triple334)⁻¹ = (ga triple334)^2 :=
        (eq_inv_of_mul_eq_one_left (by
          calc (ga triple334)^2 * ga triple334 = (ga triple334)^3 := by rw [← pow_succ]
            _ = 1 := ga334_cube)).symm
      have hgb : (gb triple334)⁻¹ = (gb triple334)^2 :=
        (eq_inv_of_mul_eq_one_left (by
          calc (gb triple334)^2 * gb triple334 = (gb triple334)^3 := by rw [← pow_succ]
            _ = 1 := gb334_cube)).symm
      rcases hx with rfl | rfl <;> simp [hga, hgb, map_mul, map_pow, ha, hb, ih]

theorem rep334_zero_injective (hD : 2*silver - (0:ℝ)^2 ≠ 0) :
    Function.Injective (rep334 0 hD) := by
  have heq : Matrix.SpecialLinearGroup.coeMonoidHom.comp (rep334 0 hD) =
      tits334.comp inclCox334 := by
    apply S334_monoid_ext
    · simp [rep334, inclCox334, Xsl, triangleHom, ga, gen]
      exact Xmat_eq_refl
    · simp [rep334, inclCox334, Ysl, triangleHom, gb, gen]
      exact Ymat_zero_eq_refl
  intro x y h
  apply inclCox334_injective
  apply tits334_injective
  have h1 := MonoidHom.ext_iff.mp heq x
  have h2 := MonoidHom.ext_iff.mp heq y
  simp only [MonoidHom.comp_apply] at h1 h2
  rw [← h1, ← h2, h]


theorem two_mem_algR : (2:ℝ) ∈ AlgR := by
  exact_mod_cast IntermediateField.natCast_mem AlgR 2

theorem rigid_traces_238 (τ : T238 →* Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (hτ : Function.Injective τ) (g : T238) : IsAlgebraic ℚ (traceSL (τ g)) := by
  let Φ : T238 →* Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.SpecialLinearGroup.coeMonoidHom.comp τ
  set A := Φ (ga triple238) with hAdef
  set B := Φ (gb triple238) with hBdef
  have hA2 : A^2 = 1 := by
    show Φ (ga triple238) ^ 2 = 1
    rw [← map_pow, ga238_sq, map_one]
  have hB3 : B^3 = 1 := by
    show Φ (gb triple238) ^ 3 = 1
    rw [← map_pow, gb238_cube, map_one]
  have hAB8 : (A * B)^8 = 1 := by
    have h : Φ (ga triple238 * gb triple238) ^ 8 = 1 := by
      rw [← map_pow, gab238_eight, map_one]
    simpa [map_mul] using h
  have hdetA : A.det = 1 := (τ (ga triple238)).property
  have hAne : A ≠ 1 := by
    intro hA1
    have hga : ga triple238 ≠ 1 := by
      intro hc
      have h := congrArg psi238 hc
      simp [psi238, actA238_apply] at h
      have h2 := congrFun (congrArg DFunLike.coe h) (1, false)
      simp [actA238_apply] at h2
    apply hga
    apply hτ
    apply Subtype.ext
    simpa [Φ, A] using hA1
  have htrA : A.trace = -1 := by
    rcases eq_one_or_trace_eq_neg_one_of_involution hA2 hdetA with h | h
    · exact absurd h hAne
    · exact h
  set P : Matrix (Fin 3) (Fin 3) ℝ := (1/2 : ℝ) • (1 + A) with hPdef
  have hP : P^2 = P := by
    rw [hPdef, pow_two, Matrix.smul_mul, Matrix.mul_smul]
    have he : (1 + A) * (1 + A) = (2:ℝ) • (1 + A) := by
      rw [add_mul, mul_add, mul_add]
      simp [← pow_two, hA2]
      module
    rw [he]
    module
  have htrP : P.trace = 1 := by
    simp [hPdef, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrA]
    norm_num
  have hBtr : B.trace ∈ AlgR :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_trace_of_pow_eq_one (by norm_num) hB3)
  have hB2tr : (B^2).trace ∈ AlgR :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_trace_of_pow_eq_one (by norm_num)
      (show (B^2)^3 = 1 by rw [← pow_mul, mul_comm, pow_mul, hB3, one_pow]))
  have hABtr : (A*B).trace ∈ AlgR :=
    mem_algebraicClosure_iff.mpr (isAlgebraic_trace_of_pow_eq_one (by norm_num) hAB8)
  have hAB2tr : (A*B^2).trace ∈ AlgR := by
    have he : (A*B)^7 = B^2 * A := by
      have h1 : (B^2 * A) * (A * B) = 1 := by
        calc (B^2 * A) * (A * B) = B^2 * ((A * A) * B) := by group
          _ = 1 := by
              have hAA : A * A = 1 := by rw [← pow_two]; exact hA2
              rw [hAA, one_mul, ← pow_succ, hB3]
      calc (A*B)^7 = ((B^2 * A) * (A * B)) * (A*B)^7 := by rw [h1, one_mul]
        _ = B^2 * A := by
            rw [mul_assoc]
            have h2 : (A * B) * (A*B)^7 = 1 := by
              rw [← pow_succ']; exact hAB8
            rw [h2, mul_one]
    have htr : (A*B^2).trace = ((A*B)^7).trace := by
      rw [he, Matrix.trace_mul_comm]
    rw [htr]
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_trace_of_pow_eq_one (by norm_num)
      (show ((A*B)^7)^8 = 1 by rw [← pow_mul, mul_comm, pow_mul, hAB8, one_pow]))
  have hc1 : (P*B).trace ∈ AlgR := by
    have he : (P*B).trace = (B.trace + (A*B).trace) / 2 := by
      simp [hPdef, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
      ring
    rw [he]
    exact div_mem (add_mem hBtr hABtr) two_mem_algR
  have hc2 : (P*B^2).trace ∈ AlgR := by
    have he : (P*B^2).trace = ((B^2).trace + (A*B^2).trace) / 2 := by
      simp [hPdef, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
      ring
    rw [he]
    exact div_mem (add_mem hB2tr hAB2tr) two_mem_algR
  have hAmul : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, X ∈ wordModule B P → A * X ∈ wordModule B P := by
    intro X hX
    have hAeq : A = (2:ℝ) • P - 1 := by
      rw [hPdef]
      module
    rw [hAeq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    exact Submodule.sub_mem _
      (smul_mem_wordModule two_mem_algR (P_mul_mem_wordModule hP htrP hc1 hc2 hX)) hX
  have hmem : Φ g ∈ wordModule B P := by
    have hg : g ∈ Subgroup.closure {ga triple238, gb triple238} := by
      rw [triangle_closure_ga_gb]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction_left with
    | one => simpa using mem_wordModule_of_mem (B := B) (P := P) (by simp [wordMats])
    | mul_left x hx y _ ih =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rw [map_mul]
        rcases hx with rfl | rfl
        · exact hAmul _ ih
        · exact B_mul_mem_wordModule hB3 ih
    | inv_mul_cancel x hx y _ ih =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        have hga : (ga triple238)⁻¹ = ga triple238 := ga238_inv
        have hgb : (gb triple238)⁻¹ = (gb triple238)^2 :=
          (eq_inv_of_mul_eq_one_left (by
            calc (gb triple238)^2 * gb triple238 = (gb triple238)^3 := by rw [← pow_succ]
              _ = 1 := gb238_cube)).symm
        rcases hx with rfl | rfl
        · rw [hga, map_mul]; exact hAmul _ ih
        · rw [hgb, map_mul, map_pow]
          have he : B^2 * Φ y = B * (B * Φ y) := by rw [pow_two, mul_assoc]
          rw [he]
          exact B_mul_mem_wordModule hB3 (B_mul_mem_wordModule hB3 ih)
  have htrace := trace_mem_of_mem_wordModule hB3 htrP hBtr hB2tr hc1 hc2 hmem
  exact mem_algebraicClosure_iff.mp htrace



theorem silver_mem_algR : silver ∈ AlgR := by
  apply mem_algebraicClosure_iff.mpr
  refine ⟨X^2 - 2*X - 1, ?_, ?_⟩
  · intro h
    have := congrArg (fun p : ℚ[X] => p.coeff 2) h
    simp [Polynomial.coeff_X, Polynomial.coeff_one] at this
  · simp [silver_sq, map_ofNat]

def silverK : AlgR := ⟨silver, silver_mem_algR⟩

def Dpoly : AlgR[X] := C (2 * silverK) - X^2
def Qpoly : AlgR[X] := 2 * X^2 + C (2 * silverK) * X + C (2 * silverK + 2)

def Xpoly : Matrix (Fin 3) (Fin 3) AlgR[X] :=
  !![0,-1,C silverK; 1,-1,1; 0,0,1]

def Ypoly : Matrix (Fin 3) (Fin 3) AlgR[X] :=
  !![Dpoly, 0, 0;
     C silverK * Qpoly - (2*X+1) * Dpoly, X * Dpoly, -(1+X+X^2) * Dpoly;
     Qpoly, Dpoly, -(1+X) * Dpoly]

def evalMat (t : ℝ) (P : Matrix (Fin 3) (Fin 3) AlgR[X]) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Polynomial.aeval t).toRingHom.mapMatrix P

theorem evalMat_mul (t : ℝ) (P Q : Matrix (Fin 3) (Fin 3) AlgR[X]) :
    evalMat t (P * Q) = evalMat t P * evalMat t Q := by
  simp [evalMat, map_mul]

theorem evalMat_one (t : ℝ) : evalMat t 1 = 1 := by simp [evalMat]

theorem aeval_Dpoly (t : ℝ) : Polynomial.aeval t Dpoly = 2*silver - t^2 := by
  simp [Dpoly, silverK, map_ofNat]

theorem aeval_Qpoly (t : ℝ) :
    Polynomial.aeval t Qpoly = 2*t^2 + 2*silver*t + 2*silver + 2 := by
  simp [Qpoly, silverK, map_ofNat]
  ring

theorem evalMat_Xpoly (t : ℝ) : evalMat t Xpoly = Xmat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalMat, Xpoly, Xmat, silverK]

theorem evalMat_Ypoly (t : ℝ) (hD : 2*silver - t^2 ≠ 0) :
    evalMat t Ypoly = (2*silver - t^2) • Ymat t := by
  have hD2 : silver * 2 - t ^ 2 ≠ 0 := by intro h; apply hD; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evalMat, Ypoly, Ymat, qfam, aeval_Dpoly, aeval_Qpoly, silverK, map_ofNat] <;>
    field_simp [hD2] <;> ring

theorem rep334_ga_val (t : ℝ) (hD : 2*silver - t^2 ≠ 0) :
    (rep334 t hD (ga triple334)).val = Xmat := by
  simp [rep334, Xsl, triangleHom, ga, gen]

theorem rep334_gb_val (t : ℝ) (hD : 2*silver - t^2 ≠ 0) :
    (rep334 t hD (gb triple334)).val = Ymat t := by
  simp [rep334, Ysl, triangleHom, gb, gen]

theorem exists_poly_rep334 (w : S334) :
    ∃ (P : Matrix (Fin 3) (Fin 3) AlgR[X]) (n : ℕ),
      ∀ (t : ℝ) (hD : 2*silver - t^2 ≠ 0),
        (rep334 t hD w).val = ((2*silver - t^2)^n)⁻¹ • evalMat t P := by
  have stepA : ∀ {y : S334} {P : Matrix (Fin 3) (Fin 3) AlgR[X]} {n : ℕ},
      (∀ (t : ℝ) (hD : 2*silver - t^2 ≠ 0),
        (rep334 t hD y).val = ((2*silver - t^2)^n)⁻¹ • evalMat t P) →
      ∃ (P' : Matrix (Fin 3) (Fin 3) AlgR[X]) (n' : ℕ),
        ∀ (t : ℝ) (hD : 2*silver - t^2 ≠ 0),
          (rep334 t hD (ga triple334 * y)).val = ((2*silver - t^2)^n')⁻¹ • evalMat t P' := by
    intro y P n h
    refine ⟨Xpoly * P, n, fun t hD => ?_⟩
    have he : (rep334 t hD (ga triple334 * y)).val = Xmat * (rep334 t hD y).val := by
      rw [map_mul]
      show (rep334 t hD (ga triple334)).val * (rep334 t hD y).val = _
      rw [rep334_ga_val]
    rw [he, h t hD, evalMat_mul, evalMat_Xpoly, Matrix.mul_smul]
  have stepB : ∀ {y : S334} {P : Matrix (Fin 3) (Fin 3) AlgR[X]} {n : ℕ},
      (∀ (t : ℝ) (hD : 2*silver - t^2 ≠ 0),
        (rep334 t hD y).val = ((2*silver - t^2)^n)⁻¹ • evalMat t P) →
      ∃ (P' : Matrix (Fin 3) (Fin 3) AlgR[X]) (n' : ℕ),
        ∀ (t : ℝ) (hD : 2*silver - t^2 ≠ 0),
          (rep334 t hD (gb triple334 * y)).val = ((2*silver - t^2)^n')⁻¹ • evalMat t P' := by
    intro y P n h
    refine ⟨Ypoly * P, n+1, fun t hD => ?_⟩
    have he : (rep334 t hD (gb triple334 * y)).val = Ymat t * (rep334 t hD y).val := by
      rw [map_mul]
      show (rep334 t hD (gb triple334)).val * (rep334 t hD y).val = _
      rw [rep334_gb_val]
    have hY : Ymat t = (2*silver - t^2)⁻¹ • evalMat t Ypoly := by
      rw [evalMat_Ypoly t hD, smul_smul, inv_mul_cancel₀ hD, one_smul]
    rw [he, h t hD, hY, evalMat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [pow_succ (2*silver - t^2) n, mul_inv, mul_comm]
  have hw : w ∈ Subgroup.closure {ga triple334, gb triple334} := by
    rw [triangle_closure_ga_gb]; exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction_left with
  | one =>
      refine ⟨1, 0, fun t hD => ?_⟩
      simp [evalMat_one]
  | mul_left x hx y _ ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases ih with ⟨P, n, h⟩
      rcases hx with rfl | rfl
      · exact stepA h
      · exact stepB h
  | inv_mul_cancel x hx y _ ih =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have hga : (ga triple334)⁻¹ = (ga triple334)^2 :=
        (eq_inv_of_mul_eq_one_left (by
          calc (ga triple334)^2 * ga triple334 = (ga triple334)^3 := by rw [← pow_succ]
            _ = 1 := ga334_cube)).symm
      have hgb : (gb triple334)⁻¹ = (gb triple334)^2 :=
        (eq_inv_of_mul_eq_one_left (by
          calc (gb triple334)^2 * gb triple334 = (gb triple334)^3 := by rw [← pow_succ]
            _ = 1 := gb334_cube)).symm
      rcases ih with ⟨P, n, h⟩
      rcases hx with rfl | rfl
      · rw [hga, pow_two, mul_assoc]
        rcases stepA h with ⟨P', n', h'⟩
        exact stepA h'
      · rw [hgb, pow_two, mul_assoc]
        rcases stepB h with ⟨P', n', h'⟩
        exact stepB h'


theorem exists_transcendental_real : ∃ t : ℝ, ¬ IsAlgebraic AlgR t := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ¬ IsAlgebraic ℚ t := by
    by_contra h
    push Not at h
    have hc := Algebraic.countable ℚ ℝ
    have heq : {x : ℝ | IsAlgebraic ℚ x} = Set.univ := by ext x; simp [h x]
    rw [heq] at hc
    exact Cardinal.not_countable_real hc
  refine ⟨t, fun halg => ht ?_⟩
  have hmem : t ∈ algebraicClosure AlgR ℝ := mem_algebraicClosure_iff.mpr halg
  rw [algebraicClosure.algebraicClosure_eq_bot] at hmem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  rw [← hc]
  exact mem_algebraicClosure_iff.mp c.property


theorem eq_zero_of_aeval_eq_zero_of_transcendental {t : ℝ} (ht : ¬ IsAlgebraic AlgR t)
    {P : AlgR[X]} (h : Polynomial.aeval t P = 0) : P = 0 := by
  by_contra hne
  exact ht ⟨P, hne, h⟩

theorem rep334_injective_of_transcendental {t : ℝ} (ht : ¬ IsAlgebraic AlgR t)
    (hD : 2*silver - t^2 ≠ 0) : Function.Injective (rep334 t hD) := by
  have hker : ∀ w : S334, rep334 t hD w = 1 → w = 1 := by
    intro w hw
    obtain ⟨P, n, hP⟩ := exists_poly_rep334 w
    have heval : evalMat t P = ((2*silver - t^2)^n) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      have h := hP t hD
      rw [hw] at h
      have hDn : (2*silver - t^2)^n ≠ 0 := pow_ne_zero n hD
      calc evalMat t P = ((2*silver - t^2)^n) • (((2*silver - t^2)^n)⁻¹ • evalMat t P) := by
              rw [smul_smul, mul_inv_cancel₀ hDn, one_smul]
        _ = ((2*silver - t^2)^n) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
              rw [← h]; rfl
    have hpoly : ∀ i j : Fin 3, P i j = if i = j then Dpoly^n else 0 := by
      intro i j
      have hzero : P i j - (if i = j then Dpoly^n else 0) = 0 := by
        apply eq_zero_of_aeval_eq_zero_of_transcendental ht
        have hentry := congrFun (congrFun heval i) j
        simp only [evalMat, RingHom.mapMatrix_apply, Matrix.map_apply,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hentry
        by_cases hij : i = j
        · subst hij
          simp [hentry, aeval_Dpoly]
        · simp [hij] at hentry ⊢
          exact hentry
      exact sub_eq_zero.mp hzero
    have hD0 : 2*silver - (0:ℝ)^2 ≠ 0 := by
      simp [silver]
      positivity
    have h0 : rep334 0 hD0 w = 1 := by
      apply Subtype.ext
      rw [hP 0 hD0]
      have heval0 : evalMat 0 P =
          ((2*silver - (0:ℝ)^2)^n) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext i j
        have hentry : evalMat 0 P i j = Polynomial.aeval (0:ℝ) (P i j) := rfl
        rw [hentry, hpoly i j]
        by_cases hij : i = j
        · subst hij; simp [aeval_Dpoly]
        · simp [hij]
      rw [heval0, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hD0), one_smul]
      rfl
    have hinj := rep334_zero_injective hD0
    exact hinj (by rw [h0, map_one])
  intro x y h
  apply eq_of_inv_mul_eq_one
  apply hker
  rw [map_mul, map_inv, h, inv_mul_cancel]


theorem trace_rep334_not_algebraic {t : ℝ} (ht : ¬ IsAlgebraic AlgR t)
    (hD : 2*silver - t^2 ≠ 0) :
    ¬ IsAlgebraic ℚ (traceSL (rep334 t hD ((ga triple334)^2 * gb triple334))) := by
  intro halg
  set c := traceSL (rep334 t hD ((ga triple334)^2 * gb triple334)) with hcdef
  have hc_mem : c ∈ AlgR := mem_algebraicClosure_iff.mpr halg
  let cK : AlgR := ⟨c, hc_mem⟩
  have hc : c = (2*silver - 1) * qfam t - 3*t + silver - 3 := by
    have hval : (rep334 t hD ((ga triple334)^2 * gb triple334)).val = Xmat^2 * Ymat t := by
      rw [map_mul, map_pow]
      show (rep334 t hD (ga triple334)).val^2 * (rep334 t hD (gb triple334)).val = _
      rw [rep334_ga_val, rep334_gb_val]
    unfold c traceSL
    rw [hval, trace_Xmat_sq_mul_Ymat]
  let P : AlgR[X] := C (-3)*X^3 + C (-cK-3*silverK-1)*X^2
    + C (8*silverK-4*silverK^2)*X + C (2*silverK*cK-6*silverK^2+4*silverK+2)
  have hPne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff 3 = -3 := by
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    rw [h0] at hcoeff
    simp at hcoeff
  apply ht
  refine ⟨P, hPne, ?_⟩
  have heq : (3*t + (c - silver + 3)) * (2*silver - t^2)
      - (2*silver - 1) * (2*t^2 + 2*silver*t + 2*silver + 2) = 0 := by
    rw [hc]
    unfold qfam
    field_simp [hD]
    ring
  simp only [P, silverK, cK]
  simp [map_ofNat]
  linear_combination heq


theorem not_overgroupExists_three : ¬ OvergroupExists 3 := by
  obtain ⟨t, ht⟩ := exists_transcendental_real
  have hD : 2*silver - t^2 ≠ 0 := by
    intro h0
    apply ht
    refine ⟨Dpoly, ?_, ?_⟩
    · intro hP
      have hcoeff : Dpoly.coeff 2 = -1 := by
        simp only [Dpoly, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_X_pow]
        norm_num
      rw [hP] at hcoeff
      simp at hcoeff
    · rw [aeval_Dpoly]; exact h0
  exact not_overgroupExists_three_of_transcendental_of_rigid
    ⟨rep334 t hD, (ga triple334)^2 * gb triple334,
      rep334_injective_of_transcendental ht hD, trace_rep334_not_algebraic ht hD⟩
    (fun τ hτ g => rigid_traces_238 τ hτ g)


end
end SL3Scratch

theorem OMA.sl3_disproof : ¬ OMA.S_mo_104661.OvergroupExists 3 :=
  SL3Scratch.not_overgroupExists_three

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104661.main) := fun h => OMA.sl3_disproof h.1
