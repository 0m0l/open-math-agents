import OMAStatements.S_mo_272503
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210W1.P272503

open OMA.S_mo_272503

section general

variable {k : Type} [Field k]

theorem pull_eq (X : FieldStack k) {F E : Type} [Field F] [Field E] {sF : k →+* F} {sE : k →+* E}
    (φ φ' : F →+* E) (hφ : φ = φ') (h : φ.comp sF = sE) (h' : φ'.comp sF = sE) (y : X.Obj F sF) :
    Nonempty (X.Iso (X.pull φ h y) (X.pull φ' h' y)) := by
  subst hφ
  exact ⟨X.isoRefl _⟩

theorem same_refl (X : FieldStack k) {L : Type} [Field L] {sL : k →+* L} (x : X.Obj L sL) :
    SamePoint X x x :=
  ⟨L, inferInstance, sL, RingHom.id L, RingHom.id_comp sL, RingHom.id L, RingHom.id_comp sL,
    ⟨X.isoRefl _⟩⟩

theorem same_pull (X : FieldStack k) {L F E : Type} [Field L] [Field F] [Field E]
    {sL : k →+* L} {sF : k →+* F} {sE : k →+* E} (x : X.Obj L sL) (y : X.Obj F sF)
    (φ : F →+* E) (hφ : φ.comp sF = sE) (ψ : L →+* E) (hψ : ψ.comp sL = sE)
    (i : X.Iso (X.pull φ hφ y) (X.pull ψ hψ x)) :
    SamePoint X (X.pull φ hφ y) x :=
  ⟨E, inferInstance, sE, RingHom.id E, RingHom.id_comp sE, ψ, hψ,
    ⟨X.isoTrans (X.pullId _) i⟩⟩

theorem part1 {L K : Type} [Field L] [Field K]
      {sL : k →+* L} {sK : k →+* K}
      (X : FieldStack k) (x : X.Obj L sL) (G : ResidualGerbe X x K sK) :
      ∃ ι : K →+* L,
        Function.Injective ι ∧
        ι.comp sK = sL ∧
        Set.range ι ⊆ isoFieldIntersection X x ∧
        isoFieldIntersection X x ⊆ fieldOfModuliDef X x ∧
        Set.range ι ⊆ autoEqualizer X x ∧
        ((∃ (y₀ : X.Obj K sK) (E : Type) (_ : Field E) (sE : k →+* E)
            (ψ : L →+* E) (hψ : ψ.comp sL = sE) (hψι : (ψ.comp ι).comp sK = sE),
            Nonempty (X.Iso (X.pull (ψ.comp ι) hψι y₀) (X.pull ψ hψ x))) →
          Set.range ι = isoFieldIntersection X x) := by
  have hx := G.mem_of_samePoint x (same_refl X x)
  set ι := G.resMap x hx with hιdef
  -- key: range ι lies in every iso-field of definition
  have hiso : Set.range ι ⊆ isoFieldIntersection X x := by
    rintro _ ⟨c, rfl⟩ F ⟨sF, hF, y, E, _, sE, ψ, hψ, ⟨i⟩⟩
    have hy : G.inGerbe y := G.mem_of_samePoint y ⟨E, inferInstance, sE, _, _, ψ, hψ, ⟨i⟩⟩
    have hpy := G.mem_of_samePoint _ (same_pull X x y _ _ ψ hψ i)
    have hpx := G.mem_of_samePoint _ (same_pull X x x ψ hψ ψ hψ (X.isoRefl _))
    have e1 := G.resMap_pull _ _ y hy hpy
    have e2 := G.resMap_pull ψ hψ x hx hpx
    have e3 := G.resMap_iso hpy hpx i
    rw [e1, e2] at e3
    have e4 := congrArg (fun f => f c) e3
    simp only [RingHom.comp_apply] at e4
    have e5 := ψ.injective e4
    rw [← hιdef] at e5
    rw [← e5]
    exact (G.resMap y hy c).2
  refine ⟨ι, ι.injective, G.resMap_base x hx, hiso, ?_, ?_, ?_⟩
  · intro a ha F ⟨sF, hF, y, ⟨i⟩⟩
    apply ha F
    refine ⟨sF, hF, y, L, inferInstance, sL, RingHom.id L, RingHom.id_comp sL, ?_⟩
    obtain ⟨j⟩ := pull_eq X ((RingHom.id L).comp F.subtype) F.subtype (RingHom.id_comp _)
      (by rw [RingHom.comp_assoc, hF, RingHom.id_comp]) hF y
    exact ⟨X.isoTrans j (X.isoTrans i (X.isoSymm (X.pullId x)))⟩
  · rintro _ ⟨c, rfl⟩ σ _ hσ ⟨i⟩
    have hpx := G.mem_of_samePoint _ (same_pull X x x σ hσ (RingHom.id L) (RingHom.id_comp sL)
      (X.isoTrans i (X.isoSymm (X.pullId x))))
    have e1 := G.resMap_pull σ hσ x hx hpx
    have e3 := G.resMap_iso hpx hx i
    rw [e1] at e3
    have e4 := congrArg (fun f => f c) e3
    simpa using e4
  · rintro ⟨y₀, E, _, sE, ψ, hψ, hψι, ⟨i⟩⟩
    apply le_antisymm hiso
    intro a ha
    let e : K →+* ι.fieldRange := ι.rangeRestrictField
    have hF : ι.fieldRange.subtype.comp (e.comp sK) = sL := by
      rw [← RingHom.comp_assoc]
      exact G.resMap_base x hx
    have := ha ι.fieldRange ⟨e.comp sK, hF, X.pull e rfl y₀, E, inferInstance, sE, ψ, hψ, ?_⟩
    · obtain ⟨c, hc⟩ := (RingHom.mem_fieldRange).mp this
      exact ⟨c, hc⟩
    · have j1 := X.pullComp e rfl (ψ.comp ι.fieldRange.subtype)
        (by rw [RingHom.comp_assoc, hF, hψ]) y₀
      obtain ⟨j2⟩ := pull_eq X ((ψ.comp ι.fieldRange.subtype).comp e) (ψ.comp ι)
        (by ext c; rfl) (by rw [RingHom.comp_assoc, RingHom.comp_assoc, hF, hψ]) hψι y₀
      exact ⟨X.isoTrans j1 (X.isoTrans j2 i)⟩

end general

end OMA.X210W1.P272503

namespace OMA.X210W1.P272503

open OMA.S_mo_272503

theorem qi_ext {x y : Qi} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance qiAdd : Add Qi := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance qiMul : Mul Qi := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance qiNeg : Neg Qi := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance qiZero : Zero Qi := ⟨⟨0, 0⟩⟩
instance qiOne : One Qi := ⟨⟨1, 0⟩⟩
instance qiInv : Inv Qi :=
  ⟨fun x => ⟨x.re / (x.re ^ 2 + x.im ^ 2), -x.im / (x.re ^ 2 + x.im ^ 2)⟩⟩

@[simp] theorem re_add (x y : Qi) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : Qi) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_mul (x y : Qi) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem im_mul (x y : Qi) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem re_neg (x : Qi) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : Qi) : (-x).im = -x.im := rfl
@[simp] theorem re_zero' : (Zero.zero : Qi).re = 0 := rfl
@[simp] theorem im_zero' : (Zero.zero : Qi).im = 0 := rfl
@[simp] theorem re_one' : (One.one : Qi).re = 1 := rfl
@[simp] theorem im_one' : (One.one : Qi).im = 0 := rfl
@[simp] theorem re_inv (x : Qi) : (x⁻¹).re = x.re / (x.re ^ 2 + x.im ^ 2) := rfl
@[simp] theorem im_inv (x : Qi) : (x⁻¹).im = -x.im / (x.re ^ 2 + x.im ^ 2) := rfl

instance qiCommRing : CommRing Qi where
  add_assoc a b c := qi_ext (by simp; ring) (by simp; ring)
  zero_add a := qi_ext (by simp; rfl) (by simp; rfl)
  add_zero a := qi_ext (by simp; rfl) (by simp; rfl)
  add_comm a b := qi_ext (by simp; ring) (by simp; ring)
  neg_add_cancel a := qi_ext (by simp; rfl) (by simp; rfl)
  mul_assoc a b c := qi_ext (by simp; ring) (by simp; ring)
  one_mul a := qi_ext (by show 1 * a.re - 0 * a.im = a.re; ring) (by show 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := qi_ext (by show a.re * 1 - a.im * 0 = a.re; ring) (by show a.re * 0 + a.im * 1 = a.im; ring)
  left_distrib a b c := qi_ext (by simp; ring) (by simp; ring)
  right_distrib a b c := qi_ext (by simp; ring) (by simp; ring)
  zero_mul a := qi_ext (by show 0 * a.re - 0 * a.im = 0; ring) (by show 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := qi_ext (by show a.re * 0 - a.im * 0 = 0; ring) (by show a.re * 0 + a.im * 0 = 0; ring)
  mul_comm a b := qi_ext (by simp; ring) (by simp; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem re_zero : (0 : Qi).re = 0 := rfl
@[simp] theorem im_zero : (0 : Qi).im = 0 := rfl
@[simp] theorem re_one : (1 : Qi).re = 1 := rfl
@[simp] theorem im_one : (1 : Qi).im = 0 := rfl

instance qiField : Field Qi where
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg Qi.re h; simp at this⟩
  mul_inv_cancel a ha := by
    have hn : a.re ^ 2 + a.im ^ 2 ≠ 0 := by
      intro h0
      apply ha
      have h1 : a.re = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
      have h2 : a.im = 0 := by nlinarith [sq_nonneg a.re, sq_nonneg a.im]
      exact qi_ext h1 h2
    apply qi_ext
    · simp; field_simp; ring
    · simp; field_simp; ring
  inv_zero := qi_ext (by simp) (by simp)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[simp] theorem re_sub (x y : Qi) : (x - y).re = x.re - y.re := by
  rw [sub_eq_add_neg]; simp; ring
@[simp] theorem im_sub (x y : Qi) : (x - y).im = x.im - y.im := by
  rw [sub_eq_add_neg]; simp; ring

/-- The rational embedding. -/
def emb : ℚ →+* Qi where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_mul' a b := qi_ext (by simp) (by simp)
  map_zero' := rfl
  map_add' a b := qi_ext (by simp) (by simp)

@[simp] theorem emb_re (q : ℚ) : (emb q).re = q := rfl
@[simp] theorem emb_im (q : ℚ) : (emb q).im = 0 := rfl

/-- Complex conjugation. -/
def conj : Qi →+* Qi where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := qi_ext (by simp) (by simp)
  map_mul' a b := qi_ext (by simp) (by simp; ring)
  map_zero' := qi_ext (by simp) (by simp)
  map_add' a b := qi_ext (by simp) (by simp; ring)

@[simp] theorem conj_re (x : Qi) : (conj x).re = x.re := rfl
@[simp] theorem conj_im (x : Qi) : (conj x).im = -x.im := rfl

theorem real_contra (a b c e f g : ℚ) (h1 : a*a + b*c = -1) (h2 : e*e + f*g = -1)
    (h3 : 2*a*e + b*g + f*c = 0) : False := by
  set u := (b+c)/2
  set w := (b-c)/2
  set u' := (f+g)/2
  set w' := (f-g)/2
  have P : w^2 = a^2+u^2+1 := by simp only [u, w]; linear_combination -h1
  have Q : w'^2 = e^2+u'^2+1 := by simp only [u', w']; linear_combination -h2
  have S : w*w' = a*e+u*u' := by simp only [u, w, u', w']; linear_combination (-1/2 : ℚ) * h3
  have key : (a*e+u*u')^2 = (a^2+u^2+1)*(e^2+u'^2+1) := by rw [← S, ← P, ← Q]; ring
  nlinarith [sq_nonneg (a*u'-u*e), sq_nonneg a, sq_nonneg u, sq_nonneg e, sq_nonneg u']

theorem no_real_quat (F : Subfield Qi) (hF : ∀ z ∈ F, z.im = 0) (y : QuatObj F) : False := by
  have E1 := congrArg (fun M : Mat2 F => ((M.a : F) : Qi).re) y.hI
  have E2 := congrArg (fun M : Mat2 F => ((M.a : F) : Qi).re) y.hJ
  have E9 := congrArg (fun M : Mat2 F => ((M.a : F) : Qi).re) y.hIJ
  have h1 := hF _ y.I.a.2
  have h2 := hF _ y.I.b.2
  have h3 := hF _ y.I.c.2
  have h4 := hF _ y.J.a.2
  have h5 := hF _ y.J.b.2
  have h6 := hF _ y.J.c.2
  simp [Mat2.mul, Mat2.add, h1, h2, h3, h4, h5, h6] at E1 E2 E9
  exact real_contra (y.I.a : Qi).re (y.I.b : Qi).re (y.I.c : Qi).re (y.J.a : Qi).re
    (y.J.b : Qi).re (y.J.c : Qi).re (by linear_combination E1) (by linear_combination E2)
    (by linear_combination E9)

theorem quat_full (F : Subfield Qi) (y : QuatObj F) (a : Qi) : a ∈ F := by
  by_cases h : ∃ z ∈ F, z.im ≠ 0
  · obtain ⟨z, hz, hzi⟩ := h
    have hemb : ∀ q : ℚ, emb q ∈ F := fun q => by
      rw [eq_ratCast emb q]; exact SubfieldClass.ratCast_mem F q
    have hi : (⟨0, 1⟩ : Qi) ∈ F := by
      have : (⟨0, 1⟩ : Qi) = (z - emb z.re) * emb (z.im⁻¹) :=
        qi_ext (by simp only [re_mul, im_mul, re_sub, im_sub, emb_re, emb_im]; ring)
          (by simp only [re_mul, im_mul, re_sub, im_sub, emb_re, emb_im]; field_simp; ring)
      rw [this]; exact F.mul_mem (F.sub_mem hz (hemb _)) (hemb _)
    have : a = emb a.re + emb a.im * ⟨0, 1⟩ :=
      qi_ext (by simp only [re_mul, im_mul, re_add, im_add, emb_re, emb_im]; ring)
        (by simp only [re_mul, im_mul, re_add, im_add, emb_re, emb_im]; ring)
    rw [this]; exact F.add_mem (hemb _) (F.mul_mem (hemb _) hi)
  · push Not at h
    exact (no_real_quat F h y).elim

/-- Map a matrix along a ring hom. -/
def mapMat {F E : Type} [Field F] [Field E] (φ : F →+* E) (M : Mat2 F) : Mat2 E :=
  ⟨φ M.a, φ M.b, φ M.c, φ M.d⟩

theorem mapMat_mul {F E : Type} [Field F] [Field E] (φ : F →+* E) (M N : Mat2 F) :
    mapMat φ (Mat2.mul M N) = Mat2.mul (mapMat φ M) (mapMat φ N) := by
  simp [mapMat, Mat2.mul]

theorem mapMat_add {F E : Type} [Field F] [Field E] (φ : F →+* E) (M N : Mat2 F) :
    mapMat φ (Mat2.add M N) = Mat2.add (mapMat φ M) (mapMat φ N) := by
  simp [mapMat, Mat2.add]

/-- Pull back a quaternion object. -/
def quatMap {F E : Type} [Field F] [Field E] (φ : F →+* E) (y : QuatObj F) : QuatObj E where
  I := mapMat φ y.I
  J := mapMat φ y.J
  hI := by rw [← mapMat_mul, y.hI]; simp [mapMat]
  hJ := by rw [← mapMat_mul, y.hJ]; simp [mapMat]
  hIJ := by rw [← mapMat_mul, ← mapMat_mul, ← mapMat_add, y.hIJ]; simp [mapMat]

/-- The quaternion gerbe stack. -/
def quatStack : FieldStack ℚ where
  Obj F _ _ := QuatObj F
  Iso _ _ := Unit
  isoRefl _ := ()
  isoSymm _ := ()
  isoTrans _ _ := ()
  pull φ _ y := quatMap φ y
  pullIso _ _ := fun _ => ()
  pullId _ := ()
  pullComp _ _ _ _ _ := ()

/-- The imaginary unit. -/
def qiI : Qi := ⟨0, 1⟩

/-- The splitting point. -/
def x0 : QuatObj Qi where
  I := ⟨qiI, 0, 0, -qiI⟩
  J := ⟨0, 1, -1, 0⟩
  hI := by
    simp only [Mat2.mul, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply qi_ext <;> simp [qiI]
  hJ := by
    simp only [Mat2.mul, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply qi_ext <;> simp
  hIJ := by
    simp only [Mat2.mul, Mat2.add, Mat2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply qi_ext <;> simp [qiI]

/-- The residual gerbe. -/
def quatGerbe : ResidualGerbe quatStack (sL := emb) x0 ℚ (RingHom.id ℚ) where
  inGerbe _ := True
  mem_of_samePoint _ _ := trivial
  resMap := @fun _ _ sF _ _ => sF
  resMap_base _ _ := RingHom.comp_id _
  resMap_pull _ hφ _ _ _ := hφ.symm
  resMap_iso _ _ _ := rfl

theorem part2 :
    ∃ (_ : Field Qi) (sQi : ℚ →+* Qi) (X : FieldStack ℚ) (x₀ : X.Obj Qi sQi)
      (G : ResidualGerbe X x₀ ℚ (RingHom.id ℚ)),
      (∀ (F : Type) [Field F] (sF : ℚ →+* F), X.Obj F sF = QuatObj F) ∧
      Function.Injective sQi ∧
      Set.range sQi ⊂ isoFieldIntersection X x₀ ∧
      Set.range sQi ⊂ fieldOfModuliDef X x₀ ∧
      isoFieldIntersection X x₀ = Set.univ ∧
      fieldOfModuliDef X x₀ = Set.univ ∧
      autoEqualizer X x₀ = Set.range sQi := by
  have hU1 : isoFieldIntersection quatStack (sL := emb) x0 = Set.univ :=
    Set.eq_univ_of_forall fun a F ⟨_, _, y, _⟩ => quat_full F y a
  have hU2 : fieldOfModuliDef quatStack (sL := emb) x0 = Set.univ :=
    Set.eq_univ_of_forall fun a F ⟨_, _, y, _⟩ => quat_full F y a
  have hne : Set.range emb ⊂ Set.univ := by
    rw [Set.ssubset_univ_iff]
    intro h
    have : qiI ∈ Set.range emb := h ▸ Set.mem_univ _
    obtain ⟨q, hq⟩ := this
    have := congrArg Qi.im hq
    simp only [emb_im, qiI] at this
    norm_num at this
  refine ⟨qiField, emb, quatStack, x0, quatGerbe, fun F _ sF => rfl, emb.injective,
    hU1 ▸ hne, hU2 ▸ hne, hU1, hU2, ?_⟩
  ext a
  constructor
  · intro ha
    have hc : conj.comp emb = emb := RingHom.ext fun q => qi_ext (by simp) (by simp)
    have hb : Function.Bijective conj := by
      refine ⟨fun x y h => ?_, fun x => ⟨conj x, qi_ext (by simp) (by simp)⟩⟩
      exact qi_ext (by simpa using congrArg Qi.re h) (by simpa using congrArg Qi.im h)
    have h1 := ha conj hb hc ⟨()⟩
    have h2 : a.im = 0 := by
      have := congrArg Qi.im h1
      simp at this
      linarith
    exact ⟨a.re, qi_ext (by rw [emb_re]) (by rw [emb_im, h2])⟩
  · rintro ⟨q, rfl⟩ σ _ hσ _
    exact congrArg (fun f => f q) hσ

end OMA.X210W1.P272503

open OMA.X210W1.P272503 in
theorem OMA.solution : type_of% @OMA.S_mo_272503.main :=
  ⟨fun X x G => part1 X x G, part2⟩
