import OMAStatements.S_mo_17182
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_17182.Pf

open OMA.S_mo_17182

instance kZero (K : FieldCharNe23) : Zero K.carrier := ⟨K.zero⟩
instance kOne (K : FieldCharNe23) : One K.carrier := ⟨K.one⟩
instance kAdd (K : FieldCharNe23) : Add K.carrier := ⟨K.add⟩
instance kNeg (K : FieldCharNe23) : Neg K.carrier := ⟨K.neg⟩
instance kMul (K : FieldCharNe23) : Mul K.carrier := ⟨K.mul⟩

lemma k_add_zero (K : FieldCharNe23) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

lemma k_mul_one (K : FieldCharNe23) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

lemma k_right_distrib (K : FieldCharNe23) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

lemma k_mul_zero (K : FieldCharNe23) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2

instance kCommRing (K : FieldCharNe23) : CommRing K.carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := k_add_zero K
  neg_add_cancel := K.add_left_neg
  add_comm := K.add_comm
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := k_mul_one K
  left_distrib := K.left_distrib
  right_distrib := k_right_distrib K
  zero_mul a := by rw [show (0 : K.carrier) * a = K.mul K.zero a from rfl, K.mul_comm]; exact k_mul_zero K a
  mul_zero := k_mul_zero K
  mul_comm := K.mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma k_isField (K : FieldCharNe23) : IsField K.carrier where
  exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
  mul_comm := K.mul_comm
  mul_inv_cancel {a} ha := ⟨K.inv a, K.mul_inv_cancel a ha⟩

noncomputable instance kField (K : FieldCharNe23) : Field K.carrier := (k_isField K).toField

lemma two_ne (K : FieldCharNe23) : (2 : K.carrier) ≠ 0 := by
  rw [← one_add_one_eq_two]; exact K.two_ne_zero

lemma three_ne (K : FieldCharNe23) : (3 : K.carrier) ≠ 0 := by
  have : (3 : K.carrier) = 1 + 1 + 1 := by norm_num
  rw [this]; exact K.three_ne_zero

def toLin {K : FieldCharNe23} {m n : Nat} (f : LinMap K m n) :
    (Fin m → K.carrier) →ₗ[K.carrier] (Fin n → K.carrier) where
  toFun := f.toFun
  map_add' x y := f.map_add x y
  map_smul' c x := f.map_smul c x

lemma le_of_inj {K : FieldCharNe23} {m n : Nat} (f : LinMap K m n) (g : LinMap K n m)
    (h : ∀ u, g.toFun (f.toFun u) = u) : m ≤ n := by
  have hinj : Function.Injective (toLin f) := by
    intro a b hab
    have := congrArg g.toFun hab
    change g.toFun (f.toFun a) = g.toFun (f.toFun b) at this
    rwa [h, h] at this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

lemma split_le {K : FieldCharNe23} {m n : Nat} (S : LinSplitInj K m n) : m ≤ n :=
  le_of_inj S.incl S.retr S.retr_incl

lemma equiv_ge {K : FieldCharNe23} {m n : Nat} (E : LinEquiv K m n) : n ≤ m :=
  le_of_inj E.invMap E.toMap E.right_inv

def ratField : FieldCharNe23 where
  carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  decEq := inferInstance
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel a ha := mul_inv_cancel₀ ha
  two_ne_zero := by norm_num
  three_ne_zero := by norm_num

lemma hodge_vals : (hilb2Hodge K3Hodge).dim 0 0 = 1 ∧
      (hilb2Hodge K3Hodge).dim 0 1 = 0 ∧
      (hilb2Hodge K3Hodge).dim 0 2 = 1 ∧
      (hilb2Hodge K3Hodge).dim 0 3 = 0 ∧
      (hilb2Hodge K3Hodge).dim 0 4 = 1 ∧
      (hilb2Hodge K3Hodge).dim 2 0 = 1 ∧
      (hilb2Hodge K3Hodge).dim 2 2 = 232 := by decide

lemma crit1 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (h : D.hodge.dim 0 2 < D.hodge.dim 2 2) : ¬ VogelDerivedSimple1 D := by
  intro hV
  obtain ⟨E⟩ := hV 2
  have h1 := equiv_ge E
  have h2 := split_le (D.omega2Summand 2)
  omega

lemma crit1' (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (h : D.hodge = hilb2Hodge K3Hodge) : 232 ≤ D.extTT 2 ∧ ¬ VogelDerivedSimple1 D := by
  have h22 : D.hodge.dim 2 2 = 232 := by rw [h]; exact hodge_vals.2.2.2.2.2.2
  have h02 : D.hodge.dim 0 2 = 1 := by rw [h]; exact hodge_vals.2.2.1
  refine ⟨?_, crit1 K D (by omega)⟩
  have := split_le (D.omega2Summand 2)
  omega

lemma crit2 (K : FieldCharNe23) (D : DerivedSymplecticTangentData K)
    (h : 2 ≤ D.h1S3T) : ¬ VogelDerivedSimple2 D := by
  intro ⟨E⟩
  have h1 := equiv_ge E
  have h2 := split_le D.sym3Summand
  omega

lemma kadd_eq (K : FieldCharNe23) (a b : K.carrier) : K.add a b = a + b := rfl
lemma kmul_eq (K : FieldCharNe23) (a b : K.carrier) : K.mul a b = a * b := rfl
lemma kneg_eq (K : FieldCharNe23) (a : K.carrier) : K.neg a = -a := rfl
lemma kzero_eq (K : FieldCharNe23) : K.zero = 0 := rfl
lemma kone_eq (K : FieldCharNe23) : K.one = 1 := rfl
lemma vadd_eq (K : FieldCharNe23) {n : Nat} (u v : Vec K n) : vecAdd K u v = u + v := rfl
lemma vsmul_eq (K : FieldCharNe23) {n : Nat} (c : K.carrier) (u : Vec K n) : vecSmul K c u = c • u := rfl

section symp
variable {K : FieldCharNe23} {n : Nat} (S : SymplecticSpace K n)

lemma s_addl (u₁ u₂ v : Vec K n) : S.form.eval (u₁ + u₂) v = S.form.eval u₁ v + S.form.eval u₂ v :=
  S.form.add_left u₁ u₂ v
lemma s_addr (u v₁ v₂ : Vec K n) : S.form.eval u (v₁ + v₂) = S.form.eval u v₁ + S.form.eval u v₂ :=
  S.form.add_right u v₁ v₂
lemma s_smull (c : K.carrier) (u v : Vec K n) : S.form.eval (c • u) v = c * S.form.eval u v :=
  S.form.smul_left c u v
lemma s_smulr (c : K.carrier) (u v : Vec K n) : S.form.eval u (c • v) = c * S.form.eval u v :=
  S.form.smul_right c u v

lemma s_skew (u v : Vec K n) : S.form.eval u v = -S.form.eval v u := by
  have h := S.alt (u + v)
  rw [s_addl, s_addr, s_addr, S.alt u, S.alt v] at h
  change 0 + _ + (_ + 0) = (0 : K.carrier) at h
  linear_combination h

lemma sharp_spec (α : Vec K n → K.carrier) (h1 : ∀ u v, α (u + v) = α u + α v)
    (h2 : ∀ (c : K.carrier) u, α (c • u) = c * α u) (u : Vec K n) :
    S.form.eval u (S.sharp α) = α u :=
  S.form_sharp α h1 h2 u

lemma sharp_add (α β : Vec K n → K.carrier) (h1 : ∀ u v, α (u + v) = α u + α v)
    (h2 : ∀ (c : K.carrier) u, α (c • u) = c * α u) (h3 : ∀ u v, β (u + v) = β u + β v)
    (h4 : ∀ (c : K.carrier) u, β (c • u) = c * β u) :
    S.sharp (fun u => α u + β u) = S.sharp α + S.sharp β := by
  apply S.sharp_unique
  intro u
  rw [s_addr, sharp_spec S _ h1 h2, sharp_spec S _ h3 h4,
    sharp_spec S _ (fun u v => by simp only [h1, h3]; ring) (fun c u => by simp only [h2, h4]; ring)]

lemma sharp_smul (c : K.carrier) (α : Vec K n → K.carrier) (h1 : ∀ u v, α (u + v) = α u + α v)
    (h2 : ∀ (c : K.carrier) u, α (c • u) = c * α u) :
    S.sharp (fun u => c * α u) = c • S.sharp α := by
  apply S.sharp_unique
  intro u
  rw [s_smulr, sharp_spec S _ h1 h2,
    sharp_spec S _ (fun u v => by simp only [h1]; ring) (fun d u => by simp only [h2]; ring)]

lemma linmap_ext {m : Nat} {f g : LinMap K m n} (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  obtain ⟨f1, _, _⟩ := f
  obtain ⟨g1, _, _⟩ := g
  have : f1 = g1 := funext h
  subst this; rfl

lemma alt2_ext {A B : Alt2Form K n} (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) :
    A = B := by
  obtain ⟨⟨a, _, _, _, _⟩, _⟩ := A
  obtain ⟨⟨b, _, _, _, _⟩, _⟩ := B
  have : a = b := funext fun u => funext fun v => h u v
  subst this; rfl

lemma sym2_ext {A B : Sym2Form K n} (h : ∀ u v, A.toBilin.eval u v = B.toBilin.eval u v) :
    A = B := by
  obtain ⟨⟨a, _, _, _, _⟩, _⟩ := A
  obtain ⟨⟨b, _, _, _, _⟩, _⟩ := B
  have : a = b := funext fun u => funext fun v => h u v
  subst this; rfl

lemma sym3_ext {A B : Sym3Form K n} (h : ∀ u v w, A.eval u v w = B.eval u v w) : A = B := by
  obtain ⟨a, _, _, _, _⟩ := A
  obtain ⟨b, _, _, _, _⟩ := B
  have : a = b := funext fun u => funext fun v => funext fun w => h u v w
  subst this; rfl

lemma lm_add (f : LinMap K n n) (u v : Vec K n) : f.toFun (u + v) = f.toFun u + f.toFun v :=
  f.map_add u v
lemma lm_smul (f : LinMap K n n) (c : K.carrier) (u : Vec K n) : f.toFun (c • u) = c • f.toFun u :=
  f.map_smul c u

noncomputable def toAltF (f : LinMap K n n) : Alt2Form K n where
  toBilin := {
    eval := fun u v => (S.form.eval u (f.toFun v) - S.form.eval v (f.toFun u)) / 2
    add_left := fun u₁ u₂ v => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_addl, lm_add, s_addr]; ring
    smul_left := fun c u v => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_smull, lm_smul, s_smulr]; ring
    add_right := fun u v₁ v₂ => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_addl, lm_add, s_addr]; ring
    smul_right := fun c u v => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_smull, lm_smul, s_smulr]; ring }
  isAlt := fun u v => by
    simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
    ring

noncomputable def toSymF (f : LinMap K n n) : Sym2Form K n where
  toBilin := {
    eval := fun u v => (S.form.eval u (f.toFun v) + S.form.eval v (f.toFun u)) / 2
    add_left := fun u₁ u₂ v => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_addl, lm_add, s_addr]; ring
    smul_left := fun c u v => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_smull, lm_smul, s_smulr]; ring
    add_right := fun u v₁ v₂ => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_addl, lm_add, s_addr]; ring
    smul_right := fun c u v => by
      simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
      rw [s_smull, lm_smul, s_smulr]; ring }
  isSym := fun u v => by
    ring

lemma bl_addl (B : BilinForm K n) (u₁ u₂ v : Vec K n) : B.eval (u₁ + u₂) v = B.eval u₁ v + B.eval u₂ v :=
  B.add_left u₁ u₂ v
lemma bl_addr (B : BilinForm K n) (u v₁ v₂ : Vec K n) : B.eval u (v₁ + v₂) = B.eval u v₁ + B.eval u v₂ :=
  B.add_right u v₁ v₂
lemma bl_smull (B : BilinForm K n) (c : K.carrier) (u v : Vec K n) : B.eval (c • u) v = c * B.eval u v :=
  B.smul_left c u v
lemma bl_smulr (B : BilinForm K n) (c : K.carrier) (u v : Vec K n) : B.eval u (c • v) = c * B.eval u v :=
  B.smul_right c u v

noncomputable def fromPairF (A : Alt2Form K n) (B : Sym2Form K n) : LinMap K n n where
  toFun v := S.sharp (fun u => A.toBilin.eval u v + B.toBilin.eval u v)
  map_add u v := by
    simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
    have e : (fun w => A.toBilin.eval w (u + v) + B.toBilin.eval w (u + v)) =
        fun w => (A.toBilin.eval w u + B.toBilin.eval w u) + (A.toBilin.eval w v + B.toBilin.eval w v) := by
      funext w; rw [bl_addr, bl_addr]; ring
    change S.sharp (fun w => A.toBilin.eval w (u + v) + B.toBilin.eval w (u + v)) = _
    rw [e, sharp_add S (fun w => A.toBilin.eval w u + B.toBilin.eval w u)
      (fun w => A.toBilin.eval w v + B.toBilin.eval w v)]
    · intro x y; rw [bl_addl, bl_addl]; ring
    · intro c x; rw [bl_smull, bl_smull]; ring
    · intro x y; rw [bl_addl, bl_addl]; ring
    · intro c x; rw [bl_smull, bl_smull]; ring
  map_smul c v := by
    simp only [kadd_eq, kmul_eq, kneg_eq, kzero_eq, vadd_eq, vsmul_eq]
    have e : (fun w => A.toBilin.eval w (c • v) + B.toBilin.eval w (c • v)) =
        fun w => c * (A.toBilin.eval w v + B.toBilin.eval w v) := by
      funext w; rw [bl_smulr, bl_smulr]; ring
    change S.sharp (fun w => A.toBilin.eval w (c • v) + B.toBilin.eval w (c • v)) = _
    rw [e, sharp_smul S c (fun w => A.toBilin.eval w v + B.toBilin.eval w v)]
    · intro x y; rw [bl_addl, bl_addl]; ring
    · intro c x; rw [bl_smull, bl_smull]; ring

lemma fromPair_spec (A : Alt2Form K n) (B : Sym2Form K n) (u v : Vec K n) :
    S.form.eval u ((fromPairF S A B).toFun v) = A.toBilin.eval u v + B.toBilin.eval u v := by
  apply sharp_spec S
  · intro x y; rw [bl_addl, bl_addl]; ring
  · intro c x; rw [bl_smull, bl_smull]; ring

lemma end_split : HasSymplecticEndSplitting K n S := by
  have two := two_ne K
  refine ⟨toAltF S, toSymF S, fromPairF S, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    apply linmap_ext
    intro v
    apply S.sharp_unique
    intro u
    rw [fromPair_spec]
    show (S.form.eval u (f.toFun v) - S.form.eval v (f.toFun u)) / 2 +
      (S.form.eval u (f.toFun v) + S.form.eval v (f.toFun u)) / 2 = _
    field_simp; ring
  · intro A B
    apply alt2_ext
    intro u v
    show (S.form.eval u ((fromPairF S A B).toFun v) - S.form.eval v ((fromPairF S A B).toFun u)) / 2 = _
    rw [fromPair_spec, fromPair_spec, A.isAlt v u, B.isSym v u]
    change (_ + _ - (-_ + _)) / 2 = _
    field_simp; ring
  · intro A B
    apply sym2_ext
    intro u v
    show (S.form.eval u ((fromPairF S A B).toFun v) + S.form.eval v ((fromPairF S A B).toFun u)) / 2 = _
    rw [fromPair_spec, fromPair_spec, A.isAlt v u, B.isSym v u]
    change (_ + _ + (-_ + _)) / 2 = _
    field_simp; ring
  · intro u v
    show (S.form.eval u v - S.form.eval v u) / 2 = _
    rw [s_skew S v u]
    field_simp; ring
  · apply sym2_ext
    intro u v
    show (S.form.eval u v + S.form.eval v u) / 2 = (0 : K.carrier)
    rw [s_skew S v u]
    ring

lemma c3_addf (C : Sym3Form K n) (u₁ u₂ v w : Vec K n) :
    C.eval (u₁ + u₂) v w = C.eval u₁ v w + C.eval u₂ v w := C.add_first u₁ u₂ v w
lemma c3_smulf (C : Sym3Form K n) (c : K.carrier) (u v w : Vec K n) :
    C.eval (c • u) v w = c * C.eval u v w := C.smul_first c u v w
lemma c3_rot (C : Sym3Form K n) (u v w : Vec K n) : C.eval u v w = C.eval w v u := by
  rw [C.sym23, C.sym12, C.sym23]

lemma a2_addl (α : Sym2ToVec K n) (u₁ u₂ v : Vec K n) : α.eval (u₁ + u₂) v = α.eval u₁ v + α.eval u₂ v :=
  α.add_left u₁ u₂ v
lemma a2_smull (α : Sym2ToVec K n) (c : K.carrier) (u v : Vec K n) : α.eval (c • u) v = c • α.eval u v :=
  α.smul_left c u v
lemma a2_addr (α : Sym2ToVec K n) (u v₁ v₂ : Vec K n) : α.eval u (v₁ + v₂) = α.eval u v₁ + α.eval u v₂ := by
  rw [α.sym, a2_addl, α.sym v₁, α.sym v₂]
lemma a2_smulr (α : Sym2ToVec K n) (c : K.carrier) (u v : Vec K n) : α.eval u (c • v) = c • α.eval u v := by
  rw [α.sym, a2_smull, α.sym v]

noncomputable def inclF (C : Sym3Form K n) : Sym2ToVec K n where
  eval u v := S.sharp (fun w => -C.eval u v w)
  add_left u₁ u₂ v := by
    simp only [vadd_eq]
    have e : (fun w => -C.eval (u₁ + u₂) v w) = fun w => (-C.eval u₁ v w) + (-C.eval u₂ v w) := by
      funext w; rw [c3_addf]; ring
    rw [e, sharp_add S (fun w => -C.eval u₁ v w) (fun w => -C.eval u₂ v w)]
    · intro x y; rw [c3_rot, c3_addf, c3_rot C x, c3_rot C y]; ring
    · intro c x; rw [c3_rot, c3_smulf, c3_rot C x]; ring
    · intro x y; rw [c3_rot, c3_addf, c3_rot C x, c3_rot C y]; ring
    · intro c x; rw [c3_rot, c3_smulf, c3_rot C x]; ring
  smul_left c u v := by
    simp only [vsmul_eq]
    have e : (fun w => -C.eval (c • u) v w) = fun w => c * (-C.eval u v w) := by
      funext w; rw [c3_smulf]; ring
    rw [e, sharp_smul S c (fun w => -C.eval u v w)]
    · intro x y; rw [c3_rot, c3_addf, c3_rot C x, c3_rot C y]; ring
    · intro c x; rw [c3_rot, c3_smulf, c3_rot C x]; ring
  sym u v := by
    simp only [C.sym12 u v]

noncomputable def projF (α : Sym2ToVec K n) : Sym3Form K n where
  eval u v w := (S.form.eval (α.eval u v) w + S.form.eval (α.eval v w) u +
    S.form.eval (α.eval w u) v) / 3
  add_first u₁ u₂ v w := by
    simp only [kadd_eq, vadd_eq]
    rw [a2_addl, a2_addr, s_addl, s_addr, s_addl]; ring
  smul_first c u v w := by
    simp only [kmul_eq, vsmul_eq]
    rw [a2_smull, a2_smulr, s_smull, s_smulr, s_smull]; ring
  sym12 u v w := by
    rw [α.sym u v, α.sym v w, α.sym w u]; ring
  sym23 u v w := by
    rw [α.sym u v, α.sym v w, α.sym w u, α.sym u w, α.sym w v, α.sym v u]; ring

lemma cubic_split : HasCubicSymmetrySplitting K n S := by
  have three := three_ne K
  refine ⟨inclF S, projF S, ?_, ?_⟩
  · intro C
    apply sym3_ext
    intro u v w
    have key : ∀ a b c, S.form.eval ((inclF S C).eval a b) c = C.eval a b c := by
      intro a b c
      show S.form.eval (S.sharp (fun w => -C.eval a b w)) c = _
      rw [s_skew, sharp_spec S]
      · ring
      · intro x y; rw [c3_rot, c3_addf, c3_rot C x, c3_rot C y]; ring
      · intro c x; rw [c3_rot, c3_smulf, c3_rot C x]; ring
    show (S.form.eval ((inclF S C).eval u v) w + S.form.eval ((inclF S C).eval v w) u +
      S.form.eval ((inclF S C).eval w u) v) / 3 = _
    have h1 : C.eval v w u = C.eval u v w := by
      rw [C.sym12 v w u, C.sym23 w v u, C.sym12 w u v, C.sym23 u w v]
    have h2 : C.eval w u v = C.eval u v w := by rw [C.sym12 w u v, C.sym23 u w v]
    rw [key, key, key, h1, h2]
    field_simp; ring
  · intro α
    constructor
    · intro h u v w
      show (S.form.eval (α.eval u v) w + S.form.eval (α.eval v w) u +
        S.form.eval (α.eval w u) v) / 3 = _
      rw [h v w u, α.sym w u, h u w v]
      try rw [α.sym v u]
      field_simp; ring
    · intro h u v w
      rw [← h u v w, ← h u w v]
      exact (projF S α).sym23 u v w

end symp

section sl2
variable (K : FieldCharNe23)

lemma v3_ext {u v : Vec K 3} (h0 : u ⟨0, by decide⟩ = v ⟨0, by decide⟩)
    (h1 : u ⟨1, by decide⟩ = v ⟨1, by decide⟩) (h2 : u ⟨2, by decide⟩ = v ⟨2, by decide⟩) :
    u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

lemma br0 (u v : Vec K 3) : sl2Bracket K u v ⟨0, by decide⟩ =
    u ⟨1, by decide⟩ * v ⟨2, by decide⟩ - u ⟨2, by decide⟩ * v ⟨1, by decide⟩ :=
  (sub_eq_add_neg _ _).symm
lemma br1 (u v : Vec K 3) : sl2Bracket K u v ⟨1, by decide⟩ =
    2 * (u ⟨0, by decide⟩ * v ⟨1, by decide⟩ - u ⟨1, by decide⟩ * v ⟨0, by decide⟩) := by
  rw [show (2 : K.carrier) = 1 + 1 from one_add_one_eq_two.symm, sub_eq_add_neg]; rfl
lemma br2 (u v : Vec K 3) : sl2Bracket K u v ⟨2, by decide⟩ =
    2 * (u ⟨2, by decide⟩ * v ⟨0, by decide⟩ - u ⟨0, by decide⟩ * v ⟨2, by decide⟩) := by
  rw [show (2 : K.carrier) = 1 + 1 from one_add_one_eq_two.symm, sub_eq_add_neg]; rfl
lemma fm (u v : Vec K 3) : sl2FormEval K u v =
    2 * (u ⟨0, by decide⟩ * v ⟨0, by decide⟩) +
      (u ⟨1, by decide⟩ * v ⟨2, by decide⟩ + u ⟨2, by decide⟩ * v ⟨1, by decide⟩) := by
  rw [show (2 : K.carrier) = 1 + 1 from one_add_one_eq_two.symm]; rfl

lemma pa (u v : Vec K 3) (i : Fin 3) : (u + v) i = u i + v i := rfl
lemma ps (c : K.carrier) (u : Vec K 3) (i : Fin 3) : (c • u) i = c * u i := rfl
lemma vadd_app {n : Nat} (u v : Vec K n) (i : Fin n) : vecAdd K u v i = u i + v i := rfl
lemma vsmul_app {n : Nat} (c : K.carrier) (u : Vec K n) (i : Fin n) : vecSmul K c u i = c * u i := rfl
lemma zero_app {n : Nat} (i : Fin n) : (fun _ : Fin n => K.zero) i = 0 := rfl

noncomputable def sl2Lie : QuadraticLieAlg K 3 where
  br := sl2Bracket K
  br_add_left u₁ u₂ v := by
    apply v3_ext <;> simp only [br0, br1, br2, vadd_app] <;> ring
  br_smul_left c u v := by
    apply v3_ext <;> simp only [br0, br1, br2, vsmul_app] <;> ring
  br_add_right u v₁ v₂ := by
    apply v3_ext <;> simp only [br0, br1, br2, vadd_app] <;> ring
  br_smul_right c u v := by
    apply v3_ext <;> simp only [br0, br1, br2, vsmul_app] <;> ring
  br_alt u := by
    apply v3_ext <;> simp only [br0, br1, br2, zero_app] <;> ring
  jacobi u v w := by
    apply v3_ext <;> simp only [br0, br1, br2, vadd_app, zero_app] <;> ring
  form := {
    eval := sl2FormEval K
    add_left := fun u₁ u₂ v => by simp only [fm, vadd_app, kadd_eq]; ring
    smul_left := fun c u v => by simp only [fm, vsmul_app, kmul_eq]; ring
    add_right := fun u v₁ v₂ => by simp only [fm, vadd_app, kadd_eq]; ring
    smul_right := fun c u v => by simp only [fm, vsmul_app, kmul_eq]; ring }
  form_sym u v := by simp only [fm]; ring
  form_nondeg u h := by
    have two := two_ne K
    have e0 := h (fun i => if i.val = 0 then 1 else 0)
    have e1 := h (fun i => if i.val = 1 then 1 else 0)
    have e2 := h (fun i => if i.val = 2 then 1 else 0)
    simp only [fm, kzero_eq] at e0 e1 e2
    norm_num at e0 e1 e2
    apply v3_ext
    · rcases e0 with h | h
      · exact absurd h two
      · exact h
    · exact e2
    · exact e1
  form_inv u v w := by
    simp only [fm, br0, br1, br2]; ring

def mk3 (a b c : K.carrier) : Vec K 3 := fun i => match i.val with
  | 0 => a
  | 1 => b
  | _ => c

lemma mk0 (a b c : K.carrier) : mk3 K a b c ⟨0, by decide⟩ = a := rfl
lemma mk1 (a b c : K.carrier) : mk3 K a b c ⟨1, by decide⟩ = b := rfl
lemma mk2 (a b c : K.carrier) : mk3 K a b c ⟨2, by decide⟩ = c := rfl

lemma expand3 (F : Vec K 3 → Vec K 3) (hadd : ∀ u v, F (u + v) = F u + F v)
    (hsmul : ∀ (c : K.carrier) u, F (c • u) = c • F u) (x : Vec K 3) :
    F x = x ⟨0, by decide⟩ • F (mk3 K 1 0 0) + x ⟨1, by decide⟩ • F (mk3 K 0 1 0) +
      x ⟨2, by decide⟩ • F (mk3 K 0 0 1) := by
  have hx : x = x ⟨0, by decide⟩ • mk3 K 1 0 0 + x ⟨1, by decide⟩ • mk3 K 0 1 0 +
      x ⟨2, by decide⟩ • mk3 K 0 0 1 := by
    apply v3_ext <;> simp only [pa, ps, mk0, mk1, mk2] <;> ring
  conv_lhs => rw [hx]
  rw [hadd, hadd, hsmul, hsmul, hsmul]

lemma simple1 (f : LinMap K 3 3) (hf : IsLieEnd (sl2Lie K) f) :
    ∃ c : K.carrier, ∀ x, f.toFun x = vecSmul K c x := by
  have two := two_ne K
  have fadd : ∀ u v, f.toFun (u + v) = f.toFun u + f.toFun v := fun u v => f.map_add u v
  have fsmul : ∀ (c : K.carrier) u, f.toFun (c • u) = c • f.toFun u := fun c u => f.map_smul c u
  have hb : ∀ x y, f.toFun (sl2Bracket K x y) = sl2Bracket K x (f.toFun y) := hf
  set E0 := mk3 K 1 0 0
  set E1 := mk3 K 0 1 0
  set E2 := mk3 K 0 0 1
  have b01 : sl2Bracket K E0 E1 = (2 : K.carrier) • E1 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E1, mk0, mk1, mk2] <;> ring
  have b02 : sl2Bracket K E0 E2 = (-2 : K.carrier) • E2 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E2, mk0, mk1, mk2] <;> ring
  have b12 : sl2Bracket K E1 E2 = E0 := by
    apply v3_ext <;> simp only [br0, br1, br2, E0, E1, E2, mk0, mk1, mk2] <;> ring
  have b10 : sl2Bracket K E1 E0 = (-2 : K.carrier) • E1 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E1, mk0, mk1, mk2] <;> ring
  have i1 := hb E0 E1
  have i2 := hb E0 E2
  have i3 := hb E1 E2
  have i4 := hb E1 E0
  rw [b01, fsmul] at i1
  rw [b02, fsmul] at i2
  rw [b12] at i3
  rw [b10, fsmul] at i4
  have c10 := congrFun i1 ⟨0, by decide⟩
  have c12 := congrFun i1 ⟨2, by decide⟩
  have c20 := congrFun i2 ⟨0, by decide⟩
  have c21 := congrFun i2 ⟨1, by decide⟩
  have c30 := congrFun i3 ⟨0, by decide⟩
  have c31 := congrFun i3 ⟨1, by decide⟩
  have c32 := congrFun i3 ⟨2, by decide⟩
  have c41 := congrFun i4 ⟨1, by decide⟩
  simp only [br0, br1, br2, ps, E0, E1, E2, mk0, mk1, mk2] at c10 c12 c20 c21 c30 c31 c32 c41
  set p := f.toFun E1
  set q := f.toFun E2
  set r := f.toFun E0
  have hp0 : p ⟨0, by decide⟩ = 0 := by
    have : 2 * p ⟨0, by decide⟩ = 0 := by linear_combination c10
    simpa [two] using this
  have hp2 : p ⟨2, by decide⟩ = 0 := by
    have : 2 * (2 * p ⟨2, by decide⟩) = 0 := by linear_combination c12
    simpa [two] using this
  have hq0 : q ⟨0, by decide⟩ = 0 := by
    have : 2 * q ⟨0, by decide⟩ = 0 := by linear_combination -c20
    simpa [two] using this
  have hq1 : q ⟨1, by decide⟩ = 0 := by
    have : 2 * (2 * q ⟨1, by decide⟩) = 0 := by linear_combination -c21
    simpa [two] using this
  have hp1 : p ⟨1, by decide⟩ = q ⟨2, by decide⟩ := by
    have : 2 * (p ⟨1, by decide⟩ - q ⟨2, by decide⟩) = 0 := by
      linear_combination -c41 + 2 * c30
    have := (mul_eq_zero.mp this).resolve_left two
    linear_combination this
  refine ⟨q ⟨2, by decide⟩, fun x => ?_⟩
  rw [expand3 K f.toFun fadd fsmul x, show f.toFun (mk3 K 1 0 0) = r from rfl,
    show f.toFun (mk3 K 0 1 0) = p from rfl, show f.toFun (mk3 K 0 0 1) = q from rfl]
  apply v3_ext <;> simp only [pa, ps, vsmul_app] <;> simp only [c30, c31, c32] <;> simp only [hp0, hp1, hp2, hq0, hq1] <;> ring

lemma simple2 (φ : LieAlt2Map (sl2Lie K)) :
    ∃ c : K.carrier, ∀ x y, φ.eval x y = vecSmul K c ((sl2Lie K).br x y) := by
  have two := two_ne K
  have addl : ∀ u₁ u₂ v, φ.eval (u₁ + u₂) v = φ.eval u₁ v + φ.eval u₂ v := φ.add_left
  have addr : ∀ u v₁ v₂, φ.eval u (v₁ + v₂) = φ.eval u v₁ + φ.eval u v₂ := φ.add_right
  have smull : ∀ (c : K.carrier) u v, φ.eval (c • u) v = c • φ.eval u v := φ.smul_left
  have smulr : ∀ (c : K.carrier) u v, φ.eval u (c • v) = c • φ.eval u v := φ.smul_right
  have alt0 : ∀ u, φ.eval u u = 0 := φ.alt
  have anti : ∀ u v, φ.eval v u = -φ.eval u v := by
    intro u v
    have h := alt0 (u + v)
    rw [addl, addr, addr, alt0, alt0] at h
    rw [eq_neg_iff_add_eq_zero]
    calc φ.eval v u + φ.eval u v = 0 + φ.eval u v + (φ.eval v u + 0) := by abel
      _ = 0 := h
  have eqv : ∀ x y z, sl2Bracket K x (φ.eval y z) =
      φ.eval (sl2Bracket K x y) z + φ.eval y (sl2Bracket K x z) := φ.equivariant
  set E0 := mk3 K 1 0 0
  set E1 := mk3 K 0 1 0
  set E2 := mk3 K 0 0 1
  have b00 : sl2Bracket K E0 E0 = (0 : K.carrier) • E0 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, mk0, mk1, mk2] <;> ring
  have b01 : sl2Bracket K E0 E1 = (2 : K.carrier) • E1 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E1, mk0, mk1, mk2] <;> ring
  have b02 : sl2Bracket K E0 E2 = (-2 : K.carrier) • E2 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E2, mk0, mk1, mk2] <;> ring
  have b12 : sl2Bracket K E1 E2 = E0 := by
    apply v3_ext <;> simp only [br0, br1, br2, E0, E1, E2, mk0, mk1, mk2] <;> ring
  have b10 : sl2Bracket K E1 E0 = (-2 : K.carrier) • E1 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E1, mk0, mk1, mk2] <;> ring
  have b20 : sl2Bracket K E2 E0 = (2 : K.carrier) • E2 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E2, mk0, mk1, mk2] <;> ring
  have b21 : sl2Bracket K E2 E1 = (-1 : K.carrier) • E0 := by
    apply v3_ext <;> simp only [br0, br1, br2, ps, E0, E1, E2, mk0, mk1, mk2] <;> ring
  have i1 := eqv E0 E0 E1
  have i2 := eqv E0 E0 E2
  have i3 := eqv E0 E1 E2
  have i4 := eqv E1 E0 E2
  have i5 := eqv E2 E0 E1
  rw [b00, b01, smull, smulr] at i1
  rw [b00, b02, smull, smulr] at i2
  rw [b01, b02, smull, smulr] at i3
  rw [b10, b12, smull, alt0] at i4
  rw [b20, b21, smull, smulr, alt0, anti E1 E2] at i5
  set P := φ.eval E0 E1
  set Q := φ.eval E0 E2
  set R := φ.eval E1 E2
  have c10 := congrFun i1 ⟨0, by decide⟩
  have c12 := congrFun i1 ⟨2, by decide⟩
  have c20 := congrFun i2 ⟨0, by decide⟩
  have c21 := congrFun i2 ⟨1, by decide⟩
  have c31 := congrFun i3 ⟨1, by decide⟩
  have c32 := congrFun i3 ⟨2, by decide⟩
  have c40 := congrFun i4 ⟨0, by decide⟩
  have c50 := congrFun i5 ⟨0, by decide⟩
  simp only [br0, br1, br2, pa, ps, E0, E1, E2, mk0, mk1, mk2, Pi.zero_apply, Pi.neg_apply]
    at c10 c12 c20 c21 c31 c32 c40 c50
  have z : ∀ a : K.carrier, 2 * a = 0 → a = 0 := fun a h => (mul_eq_zero.mp h).resolve_left two
  have hP0 : P ⟨0, by decide⟩ = 0 := z _ (by linear_combination -c10)
  have hP2 : P ⟨2, by decide⟩ = 0 := z _ (z _ (by linear_combination -c12))
  have hQ0 : Q ⟨0, by decide⟩ = 0 := z _ (by linear_combination c20)
  have hQ1 : Q ⟨1, by decide⟩ = 0 := z _ (z _ (by linear_combination c21))
  have hR1 : R ⟨1, by decide⟩ = 0 := z _ (by linear_combination c31)
  have hR2 : R ⟨2, by decide⟩ = 0 := z _ (by linear_combination -c32)
  have hQ2 : Q ⟨2, by decide⟩ = -2 * R ⟨0, by decide⟩ := by linear_combination c40
  have hP1 : P ⟨1, by decide⟩ = 2 * R ⟨0, by decide⟩ := by linear_combination -c50
  set c := R ⟨0, by decide⟩
  have eP : P = mk3 K 0 (2 * c) 0 := v3_ext K hP0 hP1 hP2
  have eQ : Q = mk3 K 0 0 (-2 * c) := v3_ext K hQ0 hQ1 hQ2
  have eR : R = mk3 K c 0 0 := v3_ext K rfl hR1 hR2
  refine ⟨c, fun x y => ?_⟩
  rw [expand3 K (fun u => φ.eval u y) (fun u v => addl u v y) (fun c u => smull c u y) x]
  rw [expand3 K (φ.eval (mk3 K 1 0 0)) (addr _) (fun c v => smulr c _ v) y,
    expand3 K (φ.eval (mk3 K 0 1 0)) (addr _) (fun c v => smulr c _ v) y,
    expand3 K (φ.eval (mk3 K 0 0 1)) (addr _) (fun c v => smulr c _ v) y]
  rw [show φ.eval (mk3 K 1 0 0) (mk3 K 1 0 0) = 0 from alt0 _,
    show φ.eval (mk3 K 0 1 0) (mk3 K 0 1 0) = 0 from alt0 _,
    show φ.eval (mk3 K 0 0 1) (mk3 K 0 0 1) = 0 from alt0 _,
    anti (mk3 K 1 0 0) (mk3 K 0 0 1), anti (mk3 K 1 0 0) (mk3 K 0 1 0),
    anti (mk3 K 0 1 0) (mk3 K 0 0 1),
    show φ.eval (mk3 K 1 0 0) (mk3 K 0 1 0) = P from rfl,
    show φ.eval (mk3 K 1 0 0) (mk3 K 0 0 1) = Q from rfl,
    show φ.eval (mk3 K 0 1 0) (mk3 K 0 0 1) = R from rfl, eP, eQ, eR]
  apply v3_ext <;>
    simp only [pa, ps, vsmul_app, mk0, mk1, mk2, Pi.zero_apply, Pi.neg_apply, br0, br1, br2,
      show (sl2Lie K).br = sl2Bracket K from rfl] <;> ring

end sl2

end OMA.S_mo_17182.Pf

theorem OMA.solution : type_of% @OMA.S_mo_17182.main :=
  ⟨⟨OMA.S_mo_17182.Pf.ratField⟩,
   fun K n S => ⟨OMA.S_mo_17182.Pf.end_split S, OMA.S_mo_17182.Pf.cubic_split S⟩,
   fun K => ⟨OMA.S_mo_17182.Pf.sl2Lie K, rfl, rfl, OMA.S_mo_17182.Pf.simple1 K,
     OMA.S_mo_17182.Pf.simple2 K⟩,
   OMA.S_mo_17182.Pf.hodge_vals,
   fun K D h => OMA.S_mo_17182.Pf.crit1 K D h,
   fun K D h => OMA.S_mo_17182.Pf.crit1' K D h,
   fun K D h => OMA.S_mo_17182.Pf.crit2 K D h⟩
