import OMAStatements.S_mo_364321

open TensorProduct
open OMA.S_mo_364321

namespace OMA.P_mo_364321

/-! ## Section 1: Uniqueness and Functoriality of Projective Covers and Syzygies -/

lemma isProjectiveCover_comp_equiv {R P M M' : Type} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {f : P →ₗ[R] M} (hf : IsProjectiveCover f) (e : M ≃ₗ[R] M') :
    IsProjectiveCover (e.toLinearMap.comp f) := by
  refine ⟨hf.1, e.surjective.comp hf.2.1, ?_⟩
  intro N hN
  apply hf.2.2
  have hker : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
    ext x
    simp
  rwa [hker] at hN

lemma isProjectiveCover_equiv_ker {R P Q M : Type} [Ring R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup M] [Module R M]
    {f : P →ₗ[R] M} {g : Q →ₗ[R] M} (hf : IsProjectiveCover f) (hg : IsProjectiveCover g) :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker g) := by
  have : Module.Projective R P := hf.1
  have : Module.Projective R Q := hg.1
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g f hg.2.1
  have hsurj : Function.Surjective h := by
    have hsup : LinearMap.range h ⊔ LinearMap.ker g = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨p, hp⟩ := hf.2.1 (g q)
      have hsub : q - h p ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : g (h p) = f p := LinearMap.congr_fun hh p
        rw [h1, hp, sub_self]
      have hdecomp : q = h p + (q - h p) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨p, rfl⟩ hsub
    have htop := hg.2.2 (LinearMap.range h) hsup
    rw [LinearMap.range_eq_top] at htop
    exact htop
  obtain ⟨s, hs⟩ := Module.projective_lifting_property h (LinearMap.id : Q →ₗ[R] Q) hsurj
  have hssurj : Function.Surjective s := by
    have hsup : LinearMap.range s ⊔ LinearMap.ker f = ⊤ := by
      rw [eq_top_iff]
      intro p _
      have hsub : p - s (h p) ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker]
        have h1 : f (p - s (h p)) = g (h (p - s (h p))) := (LinearMap.congr_fun hh _).symm
        rw [h1, map_sub]
        have h2 : h (s (h p)) = h p := LinearMap.congr_fun hs (h p)
        rw [h2, sub_self, map_zero]
      have hdecomp : p = s (h p) + (p - s (h p)) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨h p, rfl⟩ hsub
    have htop := hf.2.2 (LinearMap.range s) hsup
    rw [LinearMap.range_eq_top] at htop
    exact htop
  have hinj : Function.Injective h := by
    intro p1 p2 hp
    obtain ⟨q1, rfl⟩ := hssurj p1
    obtain ⟨q2, rfl⟩ := hssurj p2
    have hq1 : h (s q1) = q1 := LinearMap.congr_fun hs q1
    have hq2 : h (s q2) = q2 := LinearMap.congr_fun hs q2
    rw [hq1, hq2] at hp
    rw [hp]
  let e : P ≃ₗ[R] Q := LinearEquiv.ofBijective h ⟨hinj, hsurj⟩
  refine ⟨{
    toFun := fun x => ⟨e x.1, by
      rw [LinearMap.mem_ker]
      have h1 : g (e x.1) = f x.1 := LinearMap.congr_fun hh x.1
      rw [h1, LinearMap.mem_ker.mp x.2]⟩
    invFun := fun y => ⟨e.symm y.1, by
      rw [LinearMap.mem_ker]
      have h1 : f (e.symm y.1) = g (e (e.symm y.1)) := (LinearMap.congr_fun hh (e.symm y.1)).symm
      rw [h1, e.apply_symm_apply, LinearMap.mem_ker.mp y.2]⟩
    map_add' := fun x y => by ext; exact e.map_add x.1 y.1
    map_smul' := fun r x => by ext; exact e.map_smul r x.1
    left_inv := fun x => by ext; exact e.symm_apply_apply x.1
    right_inv := fun y => by ext; exact e.apply_symm_apply y.1
  }⟩

lemma isSyzygy_congr_right {R M N1 N2 : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N1] [Module R N1] [AddCommGroup N2] [Module R N2]
    {n : ℕ} (h : IsSyzygy R M n N1) (e : N1 ≃ₗ[R] N2) : IsSyzygy R M n N2 := by
  cases n with
  | zero =>
    obtain ⟨e0⟩ := h
    exact ⟨e0.trans e⟩
  | succ k =>
    obtain ⟨K, _, _, P, _, _, f, hK, hf, ⟨ef⟩⟩ := h
    exact ⟨K, inferInstance, inferInstance, P, inferInstance, inferInstance, f, hK, hf, ⟨ef.trans e⟩⟩

lemma isSyzygy_congr_left {R M1 M2 N : Type} [Ring R]
    [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2] [AddCommGroup N] [Module R N]
    {n : ℕ} (e : M1 ≃ₗ[R] M2) (h : IsSyzygy R M1 n N) : IsSyzygy R M2 n N := by
  induction n generalizing N with
  | zero =>
    obtain ⟨e0⟩ := h
    exact ⟨e.symm.trans e0⟩
  | succ k ih =>
    obtain ⟨K, _, _, P, _, _, f, hK, hf, hN⟩ := h
    exact ⟨K, inferInstance, inferInstance, P, inferInstance, inferInstance, f, ih hK, hf, hN⟩

lemma isSyzygy_unique {R M : Type} [Ring R] [AddCommGroup M] [Module R M] :
    ∀ (n : ℕ) (N1 : Type) [AddCommGroup N1] [Module R N1]
      (N2 : Type) [AddCommGroup N2] [Module R N2],
      IsSyzygy R M n N1 → IsSyzygy R M n N2 → Nonempty (N1 ≃ₗ[R] N2)
  | 0, _, _, _, _, _, _, ⟨e1⟩, ⟨e2⟩ => ⟨e1.symm.trans e2⟩
  | n + 1, _, _, _, _, _, _, h1, h2 => by
    obtain ⟨K1, _, _, P1, _, _, f1, hK1, hf1, ⟨e1⟩⟩ := h1
    obtain ⟨K2, _, _, P2, _, _, f2, hK2, hf2, ⟨e2⟩⟩ := h2
    obtain ⟨eK⟩ := isSyzygy_unique n K1 K2 hK1 hK2
    have hf1' : IsProjectiveCover (eK.toLinearMap.comp f1) := isProjectiveCover_comp_equiv hf1 eK
    obtain ⟨eker⟩ := isProjectiveCover_equiv_ker hf1' hf2
    have hkerEq : LinearMap.ker (eK.toLinearMap.comp f1) = LinearMap.ker f1 := by
      ext x; simp
    let eker1 : LinearMap.ker f1 ≃ₗ[R] LinearMap.ker (eK.toLinearMap.comp f1) :=
      LinearEquiv.ofEq _ _ hkerEq.symm
    exact ⟨e1.symm.trans (eker1.trans (eker.trans e2))⟩

lemma isSyzygy_add {R M K N : Type} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K] [AddCommGroup N] [Module R N]
    {m n : ℕ} (h1 : IsSyzygy R M m K) (h2 : IsSyzygy R K n N) : IsSyzygy R M (m + n) N := by
  induction n generalizing N with
  | zero =>
    obtain ⟨e⟩ := h2
    exact isSyzygy_congr_right h1 e
  | succ k ih =>
    obtain ⟨K', _, _, P, _, _, f, hK', hf, hN⟩ := h2
    exact ⟨K', inferInstance, inferInstance, P, inferInstance, inferInstance, f, ih hK', hf, hN⟩

lemma hasPeriod_of_equiv {R M1 M2 : Type} [Ring R]
    [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2] {n : ℕ}
    (e : M1 ≃ₗ[R] M2) (h : HasPeriod R M1 n) : HasPeriod R M2 n := by
  refine ⟨h.1, isSyzygy_congr_right (isSyzygy_congr_left e h.2.1) e, ?_⟩
  intro k hk0 hkn hM2
  exact h.2.2 k hk0 hkn (isSyzygy_congr_right (isSyzygy_congr_left e.symm hM2) e.symm)

/-! ## Section 2: Concrete Field F4 and 6-Dimensional Symmetric F2-Algebra SkewAlg -/

structure F4 where
  re : ZMod 2
  im : ZMod 2
  deriving DecidableEq

lemma F4.ext {a b : F4} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

def F4.equivProd : F4 ≃ ZMod 2 × ZMod 2 where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

instance : Fintype F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) F4.equivProd.symm

lemma F4.card : Fintype.card F4 = 4 := by
  rw [Fintype.card_congr F4.equivProd]
  decide

def F4.w : F4 := ⟨0, 1⟩

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg F4 := ⟨fun a => a⟩
instance : Sub F4 := ⟨fun a b => a + b⟩
instance : Mul F4 := ⟨fun a b => ⟨a.re * b.re + a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩⟩

@[simp] lemma F4.zero_re : (0 : F4).re = 0 := rfl
@[simp] lemma F4.zero_im : (0 : F4).im = 0 := rfl
@[simp] lemma F4.one_re : (1 : F4).re = 1 := rfl
@[simp] lemma F4.one_im : (1 : F4).im = 0 := rfl
@[simp] lemma F4.add_re (a b : F4) : (a + b).re = a.re + b.re := rfl
@[simp] lemma F4.add_im (a b : F4) : (a + b).im = a.im + b.im := rfl
@[simp] lemma F4.neg_re (a : F4) : (-a).re = a.re := rfl
@[simp] lemma F4.neg_im (a : F4) : (-a).im = a.im := rfl
@[simp] lemma F4.mul_re (a b : F4) : (a * b).re = a.re * b.re + a.im * b.im := rfl
@[simp] lemma F4.mul_im (a b : F4) : (a * b).im = a.re * b.im + a.im * b.re + a.im * b.im := rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

instance : CommRing F4 where
  add_assoc a b c := by apply F4.ext <;> simp [add_assoc]
  zero_add a := by apply F4.ext <;> simp
  add_zero a := by apply F4.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply F4.ext <;> simp [zmod2_add_self]
  add_comm a b := by apply F4.ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by apply F4.ext <;> simp <;> ring
  one_mul a := by apply F4.ext <;> simp
  mul_one a := by apply F4.ext <;> simp
  zero_mul a := by apply F4.ext <;> simp
  mul_zero a := by apply F4.ext <;> simp
  left_distrib a b c := by apply F4.ext <;> simp <;> ring
  right_distrib a b c := by apply F4.ext <;> simp <;> ring
  mul_comm a b := by apply F4.ext <;> simp <;> ring

@[simp] lemma F4.add_self (a : F4) : a + a = 0 := by
  apply F4.ext <;> simp [zmod2_add_self]

lemma F4.eq_of_add_eq_zero {a b : F4} (h : a + b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rwa [add_assoc, F4.add_self, add_zero, zero_add] at h1

def F4.inv (a : F4) : F4 :=
  if a.im = 0 then a else ⟨a.re + a.im, a.im⟩

lemma F4.mul_inv_cancel {a : F4} (ha : a ≠ 0) : a * F4.inv a = 1 := by
  rcases a with ⟨r, i⟩
  fin_cases r <;> fin_cases i
  · exact absurd rfl ha
  · decide
  · decide
  · decide

lemma F4.inv_mul_cancel {a : F4} (ha : a ≠ 0) : F4.inv a * a = 1 := by
  rw [mul_comm]; exact F4.mul_inv_cancel ha

def F4.phi (a : F4) : F4 := ⟨a.re + a.im, a.im⟩

@[simp] lemma F4.phi_zero : F4.phi 0 = 0 := rfl
@[simp] lemma F4.phi_one : F4.phi 1 = 1 := rfl
@[simp] lemma F4.phi_add (a b : F4) : F4.phi (a + b) = F4.phi a + F4.phi b := by
  apply F4.ext
  · simp [F4.phi]; ring
  · simp [F4.phi]
@[simp] lemma F4.phi_mul (a b : F4) : F4.phi (a * b) = F4.phi a * F4.phi b := by
  rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩
  fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;> decide
@[simp] lemma F4.phi_phi (a : F4) : F4.phi (F4.phi a) = a := by
  apply F4.ext <;> simp [F4.phi, add_assoc, zmod2_add_self]

def F4.phiBool (b : Bool) (a : F4) : F4 :=
  if b then F4.phi a else a

@[simp] lemma F4.phiBool_false (a : F4) : F4.phiBool false a = a := rfl
@[simp] lemma F4.phiBool_true (a : F4) : F4.phiBool true a = F4.phi a := rfl
@[simp] lemma F4.phiBool_add (b : Bool) (x y : F4) :
    F4.phiBool b (x + y) = F4.phiBool b x + F4.phiBool b y := by
  cases b <;> simp
@[simp] lemma F4.phiBool_mul (b : Bool) (x y : F4) :
    F4.phiBool b (x * y) = F4.phiBool b x * F4.phiBool b y := by
  cases b <;> simp
@[simp] lemma F4.phiBool_zero (b : Bool) : F4.phiBool b 0 = 0 := by
  cases b <;> simp
@[simp] lemma F4.phiBool_one (b : Bool) : F4.phiBool b 1 = 1 := by
  cases b <;> simp
@[simp] lemma F4.phiBool_phiBool (b1 b2 : Bool) (a : F4) :
    F4.phiBool b1 (F4.phiBool b2 a) = F4.phiBool (xor b1 b2) a := by
  cases b1 <;> cases b2 <;> simp
@[simp] lemma F4.phi_phiBool (b : Bool) (a : F4) :
    F4.phi (F4.phiBool b a) = F4.phiBool (!b) a := by
  cases b <;> simp

def F4.tr (a : F4) : ZMod 2 := a.im

@[simp] lemma F4.tr_add (a b : F4) : F4.tr (a + b) = F4.tr a + F4.tr b := rfl
lemma F4.tr_mul_phi (a b : F4) : F4.tr (a * F4.phi b) = F4.tr (b * F4.phi a) := by
  rcases a with ⟨r1, i1⟩; rcases b with ⟨r2, i2⟩
  fin_cases r1 <;> fin_cases i1 <;> fin_cases r2 <;> fin_cases i2 <;> decide
lemma F4.exists_tr_mul_eq_one {a : F4} (ha : a ≠ 0) : ∃ b : F4, F4.tr (a * b) = 1 := by
  rcases a with ⟨r, i⟩
  fin_cases r <;> fin_cases i
  · exact absurd rfl ha
  · exact ⟨1, by decide⟩
  · exact ⟨F4.w, by decide⟩
  · exact ⟨1, by decide⟩

def F4.ofZMod2 (r : ZMod 2) : F4 := ⟨r, 0⟩

@[simp] lemma F4.ofZMod2_zero : F4.ofZMod2 0 = 0 := rfl
@[simp] lemma F4.ofZMod2_one : F4.ofZMod2 1 = 1 := rfl
@[simp] lemma F4.ofZMod2_add (r s : ZMod 2) :
    F4.ofZMod2 (r + s) = F4.ofZMod2 r + F4.ofZMod2 s := by
  apply F4.ext <;> simp [F4.ofZMod2]
@[simp] lemma F4.ofZMod2_mul (r s : ZMod 2) :
    F4.ofZMod2 (r * s) = F4.ofZMod2 r * F4.ofZMod2 s := by
  apply F4.ext <;> simp [F4.ofZMod2]
@[simp] lemma F4.phi_ofZMod2 (r : ZMod 2) : F4.phi (F4.ofZMod2 r) = F4.ofZMod2 r := by
  apply F4.ext <;> simp [F4.phi, F4.ofZMod2]
@[simp] lemma F4.phiBool_ofZMod2 (b : Bool) (r : ZMod 2) :
    F4.phiBool b (F4.ofZMod2 r) = F4.ofZMod2 r := by
  cases b <;> simp
@[simp] lemma F4.tr_ofZMod2_mul (r : ZMod 2) (a : F4) :
    F4.tr (F4.ofZMod2 r * a) = r * F4.tr a := by
  simp [F4.tr, F4.ofZMod2]

/-! ### The 6-dimensional F2-algebra SkewAlg = F4[x; phi] / (x^3) -/

structure SkewAlg where
  c0 : F4
  c1 : F4
  c2 : F4
  deriving DecidableEq

lemma SkewAlg.ext {a b : SkewAlg} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by
  cases a; cases b; simp_all

def SkewAlg.equivProd : SkewAlg ≃ F4 × F4 × F4 where
  toFun a := (a.c0, a.c1, a.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by cases p; rfl

instance : Fintype SkewAlg := Fintype.ofEquiv (F4 × F4 × F4) SkewAlg.equivProd.symm

lemma SkewAlg.card : Fintype.card SkewAlg = 64 := by
  rw [Fintype.card_congr SkewAlg.equivProd, Fintype.card_prod, Fintype.card_prod, F4.card]

instance : Zero SkewAlg := ⟨⟨0, 0, 0⟩⟩
instance : One SkewAlg := ⟨⟨1, 0, 0⟩⟩
instance : Add SkewAlg := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg SkewAlg := ⟨fun a => a⟩
instance : Sub SkewAlg := ⟨fun a b => a + b⟩
instance : Mul SkewAlg := ⟨fun a b =>
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * F4.phi b.c0,
   a.c0 * b.c2 + a.c1 * F4.phi b.c1 + a.c2 * b.c0⟩⟩

@[simp] lemma SkewAlg.zero_c0 : (0 : SkewAlg).c0 = 0 := rfl
@[simp] lemma SkewAlg.zero_c1 : (0 : SkewAlg).c1 = 0 := rfl
@[simp] lemma SkewAlg.zero_c2 : (0 : SkewAlg).c2 = 0 := rfl
@[simp] lemma SkewAlg.one_c0 : (1 : SkewAlg).c0 = 1 := rfl
@[simp] lemma SkewAlg.one_c1 : (1 : SkewAlg).c1 = 0 := rfl
@[simp] lemma SkewAlg.one_c2 : (1 : SkewAlg).c2 = 0 := rfl
@[simp] lemma SkewAlg.add_c0 (a b : SkewAlg) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma SkewAlg.add_c1 (a b : SkewAlg) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma SkewAlg.add_c2 (a b : SkewAlg) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma SkewAlg.neg_c0 (a : SkewAlg) : (-a).c0 = a.c0 := rfl
@[simp] lemma SkewAlg.neg_c1 (a : SkewAlg) : (-a).c1 = a.c1 := rfl
@[simp] lemma SkewAlg.neg_c2 (a : SkewAlg) : (-a).c2 = a.c2 := rfl
@[simp] lemma SkewAlg.mul_c0 (a b : SkewAlg) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma SkewAlg.mul_c1 (a b : SkewAlg) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * F4.phi b.c0 := rfl
@[simp] lemma SkewAlg.mul_c2 (a b : SkewAlg) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * F4.phi b.c1 + a.c2 * b.c0 := rfl

instance : Ring SkewAlg where
  add_assoc a b c := by apply SkewAlg.ext <;> simp [add_assoc]
  zero_add a := by apply SkewAlg.ext <;> simp
  add_zero a := by apply SkewAlg.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply SkewAlg.ext <;> simp
  add_comm a b := by apply SkewAlg.ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := rfl
  mul_assoc a b c := by
    apply SkewAlg.ext
    · simp [mul_assoc]
    · simp; ring
    · simp; ring
  one_mul a := by apply SkewAlg.ext <;> simp
  mul_one a := by apply SkewAlg.ext <;> simp
  zero_mul a := by apply SkewAlg.ext <;> simp
  mul_zero a := by apply SkewAlg.ext <;> simp
  left_distrib a b c := by
    apply SkewAlg.ext
    · simp; ring
    · simp; ring
    · simp; ring
  right_distrib a b c := by
    apply SkewAlg.ext
    · simp; ring
    · simp; ring
    · simp; ring

instance : Nontrivial SkewAlg := ⟨⟨0, 1, by decide⟩⟩

instance : SMul (ZMod 2) SkewAlg :=
  ⟨fun r a => ⟨F4.ofZMod2 r * a.c0, F4.ofZMod2 r * a.c1, F4.ofZMod2 r * a.c2⟩⟩

@[simp] lemma SkewAlg.smul_c0 (r : ZMod 2) (a : SkewAlg) : (r • a).c0 = F4.ofZMod2 r * a.c0 := rfl
@[simp] lemma SkewAlg.smul_c1 (r : ZMod 2) (a : SkewAlg) : (r • a).c1 = F4.ofZMod2 r * a.c1 := rfl
@[simp] lemma SkewAlg.smul_c2 (r : ZMod 2) (a : SkewAlg) : (r • a).c2 = F4.ofZMod2 r * a.c2 := rfl

def SkewAlg.ofZMod2RingHom : ZMod 2 →+* SkewAlg where
  toFun r := ⟨F4.ofZMod2 r, 0, 0⟩
  map_one' := rfl
  map_mul' r s := by apply SkewAlg.ext <;> simp
  map_zero' := rfl
  map_add' r s := by apply SkewAlg.ext <;> simp

@[simp] lemma SkewAlg.ofZMod2RingHom_c0 (r : ZMod 2) :
    (SkewAlg.ofZMod2RingHom r).c0 = F4.ofZMod2 r := rfl
@[simp] lemma SkewAlg.ofZMod2RingHom_c1 (r : ZMod 2) : (SkewAlg.ofZMod2RingHom r).c1 = 0 := rfl
@[simp] lemma SkewAlg.ofZMod2RingHom_c2 (r : ZMod 2) : (SkewAlg.ofZMod2RingHom r).c2 = 0 := rfl

instance : Algebra (ZMod 2) SkewAlg where
  algebraMap := SkewAlg.ofZMod2RingHom
  commutes' r a := by
    apply SkewAlg.ext <;> simp [mul_comm]
  smul_def' r a := by
    apply SkewAlg.ext <;> simp

instance : Module.Finite (ZMod 2) SkewAlg := Module.Finite.of_finite

lemma SkewAlg.isSymmetric : IsSymmetricAlgebra (ZMod 2) SkewAlg := by
  let φ : SkewAlg →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun a => F4.tr a.c2
    map_add' := fun a b => by simp
    map_smul' := fun r a => by simp
  }
  refine ⟨φ, ?_, ?_⟩
  · intro a b
    change F4.tr (a.c0 * b.c2 + a.c1 * F4.phi b.c1 + a.c2 * b.c0) =
           F4.tr (b.c0 * a.c2 + b.c1 * F4.phi a.c1 + b.c2 * a.c0)
    simp only [F4.tr_add]
    rw [mul_comm a.c0 b.c2, mul_comm a.c2 b.c0, F4.tr_mul_phi a.c1 b.c1]
    ring
  · intro a ha
    by_contra hne
    have hcases : a.c0 ≠ 0 ∨ a.c1 ≠ 0 ∨ a.c2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (SkewAlg.ext h.1 h.2.1 h.2.2)
    rcases hcases with h0 | h1 | h2
    · obtain ⟨b, hb⟩ := F4.exists_tr_mul_eq_one h0
      have h0' := ha ⟨0, 0, b⟩
      change F4.tr (a.c0 * b + a.c1 * F4.phi 0 + a.c2 * 0) = 0 at h0'
      simp [hb] at h0'
    · obtain ⟨b, hb⟩ := F4.exists_tr_mul_eq_one h1
      have h1' := ha ⟨0, F4.phi b, 0⟩
      change F4.tr (a.c0 * 0 + a.c1 * F4.phi (F4.phi b) + a.c2 * 0) = 0 at h1'
      simp [hb] at h1'
    · obtain ⟨b, hb⟩ := F4.exists_tr_mul_eq_one h2
      have h2' := ha ⟨b, 0, 0⟩
      change F4.tr (a.c0 * 0 + a.c1 * F4.phi 0 + a.c2 * b) = 0 at h2'
      simp [hb] at h2'

lemma SkewAlg.exists_left_inv {a : SkewAlg} (ha : a.c0 ≠ 0) : ∃ b : SkewAlg, b * a = 1 := by
  let u := F4.inv a.c0
  have hu : u * a.c0 = 1 := F4.inv_mul_cancel ha
  have hphiu : F4.phi u * F4.phi a.c0 = 1 := by rw [← F4.phi_mul, hu, F4.phi_one]
  let v1 := u * a.c1 * F4.phi u
  let v2 := (u * a.c2 + v1 * F4.phi a.c1) * u
  refine ⟨⟨u, v1, v2⟩, ?_⟩
  apply SkewAlg.ext
  · exact hu
  · show u * a.c1 + v1 * F4.phi a.c0 = 0
    dsimp only [v1]
    rw [mul_assoc, hphiu, mul_one, F4.add_self]
  · show u * a.c2 + v1 * F4.phi a.c1 + v2 * a.c0 = 0
    have hmul : v2 * a.c0 = u * a.c2 + v1 * F4.phi a.c1 := by
      dsimp only [v2]
      rw [mul_assoc, hu, mul_one]
    rw [hmul, F4.add_self]

def SkewAlg.rad : Submodule SkewAlg SkewAlg where
  carrier := {a | a.c0 = 0}
  add_mem' ha hb := by simp at ha hb ⊢; rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' r a ha := by simp at ha ⊢; rw [ha, mul_zero]

lemma SkewAlg.ideal_le_rad {I : Submodule SkewAlg SkewAlg} (hI : I ≠ ⊤) : I ≤ SkewAlg.rad := by
  intro a ha
  change a.c0 = 0
  by_contra h0
  obtain ⟨b, hb⟩ := SkewAlg.exists_left_inv h0
  have h1 : (1 : SkewAlg) ∈ I := by
    rw [← hb]
    exact I.smul_mem b ha
  apply hI
  rw [eq_top_iff]
  intro x _
  have hx : x = x • (1 : SkewAlg) := by simp
  rw [hx]
  exact I.smul_mem x h1

lemma SkewAlg.rad_ne_top : SkewAlg.rad ≠ ⊤ := by
  intro h
  have h1 : (1 : SkewAlg) ∈ SkewAlg.rad := by rw [h]; trivial
  have h10 : (1 : F4) = 0 := h1
  exact absurd h10 (by decide)

/-! ## Section 3: Every Simple SkewAlg-Module Has Period 2 -/

structure SimpleMod where
  val : F4
  deriving DecidableEq

lemma SimpleMod.ext {x y : SimpleMod} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

def SimpleMod.equivF4 : SimpleMod ≃ F4 where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype SimpleMod := Fintype.ofEquiv F4 SimpleMod.equivF4.symm

lemma SimpleMod.card : Fintype.card SimpleMod = 4 := by
  rw [Fintype.card_congr SimpleMod.equivF4, F4.card]

instance : Zero SimpleMod := ⟨⟨0⟩⟩
instance : Add SimpleMod := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg SimpleMod := ⟨fun x => x⟩
instance : Sub SimpleMod := ⟨fun x y => x + y⟩

@[simp] lemma SimpleMod.zero_val : (0 : SimpleMod).val = 0 := rfl
@[simp] lemma SimpleMod.add_val (x y : SimpleMod) : (x + y).val = x.val + y.val := rfl
@[simp] lemma SimpleMod.neg_val (x : SimpleMod) : (-x).val = x.val := rfl

instance : AddCommGroup SimpleMod where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply SimpleMod.ext; exact add_assoc _ _ _
  zero_add a := by apply SimpleMod.ext; exact zero_add _
  add_zero a := by apply SimpleMod.ext; exact add_zero _
  neg_add_cancel a := by apply SimpleMod.ext; exact F4.add_self _
  add_comm a b := by apply SimpleMod.ext; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

instance : Module SkewAlg SimpleMod where
  smul a x := ⟨a.c0 * x.val⟩
  one_smul x := by apply SimpleMod.ext; exact one_mul _
  mul_smul a b x := by apply SimpleMod.ext; exact mul_assoc _ _ _
  smul_zero a := by apply SimpleMod.ext; exact mul_zero _
  smul_add a x y := by apply SimpleMod.ext; exact mul_add _ _ _
  add_smul a b x := by apply SimpleMod.ext; exact add_mul _ _ _
  zero_smul x := by apply SimpleMod.ext; exact zero_mul _

def piSimple : SkewAlg →ₗ[SkewAlg] SimpleMod where
  toFun a := ⟨a.c0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_piSimple : LinearMap.ker piSimple = SkewAlg.rad := by
  ext a
  constructor
  · intro h
    exact congrArg SimpleMod.val (LinearMap.mem_ker.mp h)
  · intro h
    rw [LinearMap.mem_ker]
    exact SimpleMod.ext h

lemma isProjectiveCover_piSimple : IsProjectiveCover piSimple := by
  refine ⟨inferInstance, fun y => ⟨⟨y.val, 0, 0⟩, rfl⟩, ?_⟩
  intro N hN
  by_contra hne
  have hle : N ≤ SkewAlg.rad := SkewAlg.ideal_le_rad hne
  have hsup : N ⊔ LinearMap.ker piSimple ≤ SkewAlg.rad := by
    rw [ker_piSimple]
    exact sup_le hle le_rfl
  rw [hN] at hsup
  exact SkewAlg.rad_ne_top (top_le_iff.mp hsup)

def kerPiEquiv : LinearMap.ker piSimple ≃ F4 × F4 where
  toFun a := (a.1.c1, a.1.c2)
  invFun p := ⟨⟨0, p.1, p.2⟩, rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply SkewAlg.ext
    · exact (congrArg SimpleMod.val (LinearMap.mem_ker.mp a.2)).symm
    · rfl
    · rfl
  right_inv _ := rfl

instance : Fintype (LinearMap.ker piSimple) := Fintype.ofEquiv (F4 × F4) kerPiEquiv.symm

lemma card_ker_piSimple : Fintype.card (LinearMap.ker piSimple) = 16 := by
  rw [Fintype.card_congr kerPiEquiv, Fintype.card_prod, F4.card]

def rxMap : SkewAlg →ₗ[SkewAlg] LinearMap.ker piSimple where
  toFun a := ⟨a * ⟨0, 1, 0⟩, by
    rw [LinearMap.mem_ker]
    apply SimpleMod.ext
    show a.c0 * 0 = 0
    exact mul_zero _⟩
  map_add' a b := by
    apply Subtype.ext
    exact add_mul a b ⟨0, 1, 0⟩
  map_smul' r a := by
    apply Subtype.ext
    exact mul_assoc r a ⟨0, 1, 0⟩

lemma isProjectiveCover_rxMap : IsProjectiveCover rxMap := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro y
    refine ⟨⟨y.1.c1, y.1.c2, 0⟩, ?_⟩
    apply Subtype.ext
    apply SkewAlg.ext
    · have hy0 : y.1.c0 = 0 := congrArg SimpleMod.val (LinearMap.mem_ker.mp y.2)
      simp [rxMap, hy0]
    · simp [rxMap]
    · simp [rxMap]
  · intro N hN
    by_contra hne
    have hle : N ≤ SkewAlg.rad := SkewAlg.ideal_le_rad hne
    have hker : LinearMap.ker rxMap ≤ SkewAlg.rad := by
      intro a ha
      have hmul : a * ⟨0, 1, 0⟩ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
      have h1 : (a * ⟨0, 1, 0⟩).c1 = 0 := congrArg SkewAlg.c1 hmul
      change a.c0 = 0
      simpa using h1
    have hsup : N ⊔ LinearMap.ker rxMap ≤ SkewAlg.rad := sup_le hle hker
    rw [hN] at hsup
    exact SkewAlg.rad_ne_top (top_le_iff.mp hsup)

def kerRxEquivSimple : LinearMap.ker rxMap ≃ₗ[SkewAlg] SimpleMod where
  toFun a := ⟨a.1.c2⟩
  invFun s := ⟨⟨0, 0, s.val⟩, by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    apply SkewAlg.ext <;> simp [rxMap]⟩
  map_add' _ _ := rfl
  map_smul' r a := by
    apply SimpleMod.ext
    have hmul : a.1 * ⟨0, 1, 0⟩ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp a.2)
    have h0 : a.1.c0 = 0 := by
      have h := congrArg SkewAlg.c1 hmul
      simpa using h
    have h1 : a.1.c1 = 0 := by
      have h := congrArg SkewAlg.c2 hmul
      simpa using h
    show r.c0 * a.1.c2 + r.c1 * F4.phi a.1.c1 + r.c2 * a.1.c0 = r.c0 * a.1.c2
    simp [h0, h1]
  left_inv a := by
    apply Subtype.ext
    have hmul : a.1 * ⟨0, 1, 0⟩ = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp a.2)
    have h0 : a.1.c0 = 0 := by
      have h := congrArg SkewAlg.c1 hmul
      simpa using h
    have h1 : a.1.c1 = 0 := by
      have h := congrArg SkewAlg.c2 hmul
      simpa using h
    exact SkewAlg.ext h0.symm h1.symm rfl
  right_inv _ := rfl

lemma simpleMod_hasPeriod_two : HasPeriod SkewAlg SimpleMod 2 := by
  have h1 : IsSyzygy SkewAlg SimpleMod 1 (LinearMap.ker piSimple) :=
    ⟨SimpleMod, inferInstance, inferInstance, SkewAlg, inferInstance, inferInstance,
      piSimple, ⟨LinearEquiv.refl _ _⟩, isProjectiveCover_piSimple, ⟨LinearEquiv.refl _ _⟩⟩
  have h2 : IsSyzygy SkewAlg SimpleMod 2 SimpleMod :=
    ⟨LinearMap.ker piSimple, inferInstance, inferInstance, SkewAlg, inferInstance, inferInstance,
      rxMap, h1, isProjectiveCover_rxMap, ⟨kerRxEquivSimple⟩⟩
  refine ⟨by decide, h2, ?_⟩
  intro k hk0 hk2 hS
  have hk1 : k = 1 := by omega
  subst hk1
  obtain ⟨e⟩ := isSyzygy_unique 1 (LinearMap.ker piSimple) SimpleMod h1 hS
  have hcard : Fintype.card (LinearMap.ker piSimple) = Fintype.card SimpleMod :=
    Fintype.card_congr e.toEquiv
  rw [card_ker_piSimple, SimpleMod.card] at hcard
  omega

lemma simple_equiv_simpleMod (S : Type) [AddCommGroup S] [Module SkewAlg S]
    (hS : IsSimpleModule SkewAlg S) : Nonempty (S ≃ₗ[SkewAlg] SimpleMod) := by
  have hbot_ne_top : (⊥ : Submodule SkewAlg S) ≠ ⊤ := bot_ne_top
  obtain ⟨v, hv⟩ : ∃ v : S, v ≠ 0 := by
    by_contra h
    push Not at h
    apply hbot_ne_top
    ext x
    simp [h x]
  let ev : SkewAlg →ₗ[SkewAlg] S := LinearMap.toSpanSingleton SkewAlg S v
  have hrange : LinearMap.range ev = ⊤ := by
    rcases eq_bot_or_eq_top (LinearMap.range ev) with hbot | htop
    · exfalso
      have hvmem : v ∈ LinearMap.range ev := ⟨1, by simp [ev]⟩
      rw [hbot] at hvmem
      exact hv hvmem
    · exact htop
  have hker_ne_top : LinearMap.ker ev ≠ ⊤ := by
    intro htop
    have h1 : (1 : SkewAlg) ∈ LinearMap.ker ev := by rw [htop]; trivial
    have hv0 : v = 0 := by simpa [ev] using h1
    exact hv hv0
  have hker_le_rad : LinearMap.ker ev ≤ SkewAlg.rad := SkewAlg.ideal_le_rad hker_ne_top
  have hker_eq_rad : LinearMap.ker ev = SkewAlg.rad := by
    let I := Submodule.map ev SkewAlg.rad
    rcases eq_bot_or_eq_top I with hbot | htop
    · apply le_antisymm hker_le_rad
      intro a ha
      rw [LinearMap.mem_ker]
      have hmem : ev a ∈ I := ⟨a, ha, rfl⟩
      rw [hbot] at hmem
      exact hmem
    · exfalso
      have hvmem : v ∈ I := by rw [htop]; trivial
      obtain ⟨r, hr, hrv⟩ := hvmem
      have hsub : (1 - r : SkewAlg) ∈ LinearMap.ker ev := by
        rw [LinearMap.mem_ker, map_sub]
        have h1 : ev 1 = v := by simp [ev]
        rw [h1, hrv, sub_self]
      have hsubrad : (1 - r : SkewAlg) ∈ SkewAlg.rad := hker_le_rad hsub
      have h1rad : (1 : SkewAlg) ∈ SkewAlg.rad := by
        have hsum : (1 : SkewAlg) = (1 - r) + r := by abel
        rw [hsum]
        exact SkewAlg.rad.add_mem hsubrad hr
      have h10 : (1 : F4) = 0 := h1rad
      exact absurd h10 (by decide)
  have hsurj : Function.Surjective ev := LinearMap.range_eq_top.mp hrange
  let e1 : (SkewAlg ⧸ LinearMap.ker ev) ≃ₗ[SkewAlg] S :=
    LinearMap.quotKerEquivOfSurjective ev hsurj
  let e2 : (SkewAlg ⧸ LinearMap.ker piSimple) ≃ₗ[SkewAlg] SimpleMod :=
    LinearMap.quotKerEquivOfSurjective piSimple (fun y => ⟨⟨y.val, 0, 0⟩, rfl⟩)
  have hkerEq : LinearMap.ker ev = LinearMap.ker piSimple := by
    rw [hker_eq_rad, ker_piSimple]
  let e3 : (SkewAlg ⧸ LinearMap.ker ev) ≃ₗ[SkewAlg] (SkewAlg ⧸ LinearMap.ker piSimple) :=
    Submodule.quotEquivOfEq _ _ hkerEq
  exact ⟨e1.symm.trans (e3.trans e2)⟩

lemma every_simple_hasPeriod_two (S : Type) [AddCommGroup S] [Module SkewAlg S]
    (hS : IsSimpleModule SkewAlg S) : HasPeriod SkewAlg S 2 := by
  obtain ⟨e⟩ := simple_equiv_simpleMod S hS
  exact hasPeriod_of_equiv e.symm simpleMod_hasPeriod_two

/-! ## Section 4: Enveloping Algebra Ae, TwistedA, and Projective Bimodules P0, P1 -/

abbrev Ae := SkewAlg ⊗[ZMod 2] SkewAlgᵐᵒᵖ

lemma ae_zero_smul {M : Type} [AddCommGroup M] [Module Ae M] (m : M) :
    (0 : Ae) • m = 0 := by
  have h : (0 : Ae) • m + (0 : Ae) • m = (0 : Ae) • m + 0 := by
    rw [← add_smul, add_zero, add_zero]
  exact add_left_cancel h

def phiA : SkewAlg ≃ₐ[ZMod 2] SkewAlg where
  toFun a := ⟨F4.phi a.c0, F4.phi a.c1, F4.phi a.c2⟩
  invFun a := ⟨F4.phi a.c0, F4.phi a.c1, F4.phi a.c2⟩
  left_inv a := by apply SkewAlg.ext <;> simp
  right_inv a := by apply SkewAlg.ext <;> simp
  map_mul' a b := by apply SkewAlg.ext <;> simp
  map_add' a b := by apply SkewAlg.ext <;> simp
  commutes' r := by apply SkewAlg.ext <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp] lemma phiA_phiA (a : SkewAlg) : phiA (phiA a) = a := by
  apply SkewAlg.ext <;> simp [phiA]

structure RegBimod where
  val : SkewAlg
  deriving DecidableEq

lemma RegBimod.ext {x y : RegBimod} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

def RegBimod.equivSkewAlg : RegBimod ≃ SkewAlg where
  toFun x := x.val
  invFun a := ⟨a⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype RegBimod := Fintype.ofEquiv SkewAlg RegBimod.equivSkewAlg.symm

lemma RegBimod.card : Fintype.card RegBimod = 64 := by
  rw [Fintype.card_congr RegBimod.equivSkewAlg, SkewAlg.card]

instance : Zero RegBimod := ⟨⟨0⟩⟩
instance : Add RegBimod := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg RegBimod := ⟨fun x => x⟩
instance : Sub RegBimod := ⟨fun x y => x + y⟩

@[simp] lemma RegBimod.zero_val : (0 : RegBimod).val = 0 := rfl
@[simp] lemma RegBimod.add_val (x y : RegBimod) : (x + y).val = x.val + y.val := rfl
@[simp] lemma RegBimod.neg_val (x : RegBimod) : (-x).val = x.val := rfl

instance : AddCommGroup RegBimod where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply RegBimod.ext; exact add_assoc _ _ _
  zero_add a := by apply RegBimod.ext; exact zero_add _
  add_zero a := by apply RegBimod.ext; exact add_zero _
  neg_add_cancel a := by apply RegBimod.ext; exact neg_add_cancel _
  add_comm a b := by apply RegBimod.ext; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

instance : Module (ZMod 2) RegBimod where
  smul r x := ⟨r • x.val⟩
  one_smul x := by apply RegBimod.ext; exact one_smul _ _
  mul_smul r s x := by apply RegBimod.ext; exact mul_smul _ _ _
  smul_zero r := by apply RegBimod.ext; exact smul_zero _
  smul_add r x y := by apply RegBimod.ext; exact smul_add _ _ _
  add_smul r s x := by apply RegBimod.ext; exact add_smul _ _ _
  zero_smul x := by apply RegBimod.ext; exact zero_smul _ _

def regBimodLAct : SkewAlg →ₐ[ZMod 2] Module.End (ZMod 2) RegBimod where
  toFun a := {
    toFun := fun x => ⟨a * x.val⟩
    map_add' := fun x y => by apply RegBimod.ext; exact mul_add _ _ _
    map_smul' := fun r x => by apply RegBimod.ext; exact Algebra.mul_smul_comm r a x.val
  }
  map_one' := by ext x; apply RegBimod.ext; exact one_mul _
  map_mul' a b := by ext x; apply RegBimod.ext; exact mul_assoc _ _ _
  map_zero' := by ext x; apply RegBimod.ext; exact zero_mul _
  map_add' a b := by ext x; apply RegBimod.ext; exact add_mul _ _ _
  commutes' r := by ext x; apply RegBimod.ext; exact (Algebra.smul_def r x.val).symm

def regBimodRAct : SkewAlgᵐᵒᵖ →ₐ[ZMod 2] Module.End (ZMod 2) RegBimod where
  toFun b := {
    toFun := fun x => ⟨x.val * b.unop⟩
    map_add' := fun x y => by apply RegBimod.ext; exact add_mul _ _ _
    map_smul' := fun r x => by apply RegBimod.ext; exact Algebra.smul_mul_assoc r x.val b.unop
  }
  map_one' := by ext x; apply RegBimod.ext; exact mul_one _
  map_mul' a b := by ext x; apply RegBimod.ext; exact (mul_assoc _ _ _).symm
  map_zero' := by ext x; apply RegBimod.ext; exact mul_zero _
  map_add' a b := by ext x; apply RegBimod.ext; exact mul_add _ _ _
  commutes' r := by
    ext x
    apply RegBimod.ext
    change x.val * algebraMap (ZMod 2) SkewAlg r = r • x.val
    rw [← Algebra.commutes, ← Algebra.smul_def]

noncomputable def regBimodAct : Ae →ₐ[ZMod 2] Module.End (ZMod 2) RegBimod :=
  Algebra.TensorProduct.lift regBimodLAct regBimodRAct (fun a b => by
    ext x
    apply RegBimod.ext
    exact (mul_assoc a x.val b.unop).symm)

noncomputable instance : Module Ae RegBimod :=
  Module.compHom RegBimod regBimodAct.toRingHom

@[simp] lemma regBimod_tmul_smul (a b : SkewAlg) (x : RegBimod) :
    ((a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • x) = ⟨a * x.val * b⟩ := by
  change regBimodAct (a ⊗ₜ[ZMod 2] MulOpposite.op b) x = ⟨a * x.val * b⟩
  apply RegBimod.ext
  simp [regBimodAct, regBimodLAct, regBimodRAct, mul_assoc]

@[simp] lemma regBimod_tmul_one_smul (a : SkewAlg) (x : RegBimod) :
    ((a ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) : Ae) • x) = ⟨a * x.val⟩ := by
  have h := regBimod_tmul_smul a 1 x
  simpa using h

structure TwistedA where
  val : SkewAlg
  deriving DecidableEq

lemma TwistedA.ext {x y : TwistedA} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance : Zero TwistedA := ⟨⟨0⟩⟩
instance : Add TwistedA := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg TwistedA := ⟨fun x => x⟩
instance : Sub TwistedA := ⟨fun x y => x + y⟩

@[simp] lemma TwistedA.zero_val : (0 : TwistedA).val = 0 := rfl
@[simp] lemma TwistedA.add_val (x y : TwistedA) : (x + y).val = x.val + y.val := rfl
@[simp] lemma TwistedA.neg_val (x : TwistedA) : (-x).val = x.val := rfl

instance : AddCommGroup TwistedA where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply TwistedA.ext; exact add_assoc _ _ _
  zero_add a := by apply TwistedA.ext; exact zero_add _
  add_zero a := by apply TwistedA.ext; exact add_zero _
  neg_add_cancel a := by apply TwistedA.ext; exact neg_add_cancel _
  add_comm a b := by apply TwistedA.ext; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

instance : Module (ZMod 2) TwistedA where
  smul r x := ⟨r • x.val⟩
  one_smul x := by apply TwistedA.ext; exact one_smul _ _
  mul_smul r s x := by apply TwistedA.ext; exact mul_smul _ _ _
  smul_zero r := by apply TwistedA.ext; exact smul_zero _
  smul_add r x y := by apply TwistedA.ext; exact smul_add _ _ _
  add_smul r s x := by apply TwistedA.ext; exact add_smul _ _ _
  zero_smul x := by apply TwistedA.ext; exact zero_smul _ _

def twistedLAct : SkewAlg →ₐ[ZMod 2] Module.End (ZMod 2) TwistedA where
  toFun a := {
    toFun := fun x => ⟨a * x.val⟩
    map_add' := fun x y => by apply TwistedA.ext; exact mul_add _ _ _
    map_smul' := fun r x => by apply TwistedA.ext; exact Algebra.mul_smul_comm r a x.val
  }
  map_one' := by ext x; apply TwistedA.ext; exact one_mul _
  map_mul' a b := by ext x; apply TwistedA.ext; exact mul_assoc _ _ _
  map_zero' := by ext x; apply TwistedA.ext; exact zero_mul _
  map_add' a b := by ext x; apply TwistedA.ext; exact add_mul _ _ _
  commutes' r := by ext x; apply TwistedA.ext; exact (Algebra.smul_def r x.val).symm

def twistedRAct : SkewAlgᵐᵒᵖ →ₐ[ZMod 2] Module.End (ZMod 2) TwistedA where
  toFun b := {
    toFun := fun x => ⟨x.val * phiA b.unop⟩
    map_add' := fun x y => by apply TwistedA.ext; exact add_mul _ _ _
    map_smul' := fun r x => by apply TwistedA.ext; exact Algebra.smul_mul_assoc r x.val _
  }
  map_one' := by ext x; apply TwistedA.ext; simp
  map_mul' a b := by ext x; apply TwistedA.ext; simp [mul_assoc]
  map_zero' := by ext x; apply TwistedA.ext; simp
  map_add' a b := by ext x; apply TwistedA.ext; simp [mul_add]
  commutes' r := by
    ext x
    apply TwistedA.ext
    change x.val * phiA (algebraMap (ZMod 2) SkewAlg r) = r • x.val
    rw [phiA.commutes, ← Algebra.commutes, ← Algebra.smul_def]

noncomputable def twistedAct : Ae →ₐ[ZMod 2] Module.End (ZMod 2) TwistedA :=
  Algebra.TensorProduct.lift twistedLAct twistedRAct (fun a b => by
    ext x
    apply TwistedA.ext
    exact (mul_assoc a x.val (phiA b.unop)).symm)

noncomputable instance : Module Ae TwistedA :=
  Module.compHom TwistedA twistedAct.toRingHom

@[simp] lemma twistedA_tmul_smul (a b : SkewAlg) (x : TwistedA) :
    ((a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • x) = ⟨a * x.val * phiA b⟩ := by
  change twistedAct (a ⊗ₜ[ZMod 2] MulOpposite.op b) x = ⟨a * x.val * phiA b⟩
  apply TwistedA.ext
  simp [twistedAct, twistedLAct, twistedRAct, mul_assoc]

@[simp] lemma twistedA_tmul_one_smul (a : SkewAlg) (x : TwistedA) :
    ((a ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) : Ae) • x) = ⟨a * x.val⟩ := by
  have h := twistedA_tmul_smul a 1 x
  simpa using h

lemma not_equiv_regBimod_twistedA : ¬ Nonempty (RegBimod ≃ₗ[Ae] TwistedA) := by
  rintro ⟨e⟩
  let u : SkewAlg := (e ⟨1⟩).val
  obtain ⟨⟨a⟩, ha⟩ := e.surjective ⟨1⟩
  have hau : a * u = 1 := by
    have h1 : (a ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) : Ae) • (⟨1⟩ : RegBimod) = ⟨a⟩ := by
      simp
    have h2 := congrArg e h1
    rw [e.map_smul, ha] at h2
    have h3 := congrArg TwistedA.val h2
    simpa [u] using h3
  have hu0 : u.c0 ≠ 0 := by
    intro h0
    have hc0 := congrArg SkewAlg.c0 hau
    simp [h0] at hc0
    exact absurd hc0 (by decide)
  let wA : SkewAlg := ⟨F4.w, 0, 0⟩
  have hcomm :
      (wA ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) : Ae) • (⟨1⟩ : RegBimod) =
      ((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op wA : Ae) • (⟨1⟩ : RegBimod) := by
    simp
  have hcomm' := congrArg e hcomm
  rw [e.map_smul, e.map_smul] at hcomm'
  have hval := congrArg TwistedA.val hcomm'
  simp only [twistedA_tmul_one_smul, twistedA_tmul_smul, one_mul] at hval
  have hc0 := congrArg SkewAlg.c0 hval
  change F4.w * u.c0 = u.c0 * F4.phi F4.w at hc0
  have hcancel : F4.w = F4.phi F4.w := by
    have h1 : F4.inv u.c0 * (F4.w * u.c0) = F4.inv u.c0 * (u.c0 * F4.phi F4.w) :=
      congrArg (F4.inv u.c0 * ·) hc0
    rw [mul_comm F4.w u.c0, ← mul_assoc, ← mul_assoc, F4.inv_mul_cancel hu0, one_mul, one_mul] at h1
    exact h1
  exact absurd hcancel (by decide)

/-! ### Projective Bimodules ProjBimod t (P0 for t = false, P1 for t = true) -/

structure ProjBimod (t : Bool) where
  f : Fin 3 → Fin 3 → F4
  deriving DecidableEq

lemma ProjBimod.ext {t : Bool} {m1 m2 : ProjBimod t} (h : ∀ i j, m1.f i j = m2.f i j) :
    m1 = m2 := by
  cases m1; cases m2
  congr
  funext i j
  exact h i j

instance (t : Bool) : Zero (ProjBimod t) := ⟨⟨fun _ _ => 0⟩⟩
instance (t : Bool) : Add (ProjBimod t) := ⟨fun m1 m2 => ⟨fun i j => m1.f i j + m2.f i j⟩⟩
instance (t : Bool) : Neg (ProjBimod t) := ⟨fun m => m⟩
instance (t : Bool) : Sub (ProjBimod t) := ⟨fun m1 m2 => m1 + m2⟩
instance (t : Bool) : SMul (ZMod 2) (ProjBimod t) := ⟨fun r m => ⟨fun i j => F4.ofZMod2 r * m.f i j⟩⟩

@[simp] lemma ProjBimod.zero_f (t : Bool) (i j : Fin 3) : (0 : ProjBimod t).f i j = 0 := rfl
@[simp] lemma ProjBimod.add_f {t : Bool} (m1 m2 : ProjBimod t) (i j : Fin 3) :
    (m1 + m2).f i j = m1.f i j + m2.f i j := rfl
@[simp] lemma ProjBimod.neg_f {t : Bool} (m : ProjBimod t) (i j : Fin 3) :
    (-m).f i j = m.f i j := rfl
@[simp] lemma ProjBimod.smul_zmod2_f {t : Bool} (r : ZMod 2) (m : ProjBimod t) (i j : Fin 3) :
    (r • m).f i j = F4.ofZMod2 r * m.f i j := rfl

instance (t : Bool) : AddCommGroup (ProjBimod t) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply ProjBimod.ext; intro i j; exact add_assoc _ _ _
  zero_add a := by apply ProjBimod.ext; intro i j; exact zero_add _
  add_zero a := by apply ProjBimod.ext; intro i j; exact add_zero _
  neg_add_cancel a := by apply ProjBimod.ext; intro i j; exact F4.add_self _
  add_comm a b := by apply ProjBimod.ext; intro i j; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

instance (t : Bool) : Module (ZMod 2) (ProjBimod t) where
  one_smul m := by apply ProjBimod.ext; intro i j; simp
  mul_smul r s m := by apply ProjBimod.ext; intro i j; simp [mul_assoc]
  smul_zero r := by apply ProjBimod.ext; intro i j; simp
  smul_add r m1 m2 := by apply ProjBimod.ext; intro i j; simp [mul_add]
  add_smul r s m := by apply ProjBimod.ext; intro i j; simp [add_mul]
  zero_smul m := by apply ProjBimod.ext; intro i j; simp

def fin3Odd (i : Fin 3) : Bool := decide (i = 1)

def projLActFun {t : Bool} (a : SkewAlg) (m : ProjBimod t) : ProjBimod t :=
  ⟨fun i j =>
    match i.1 with
    | 0 => a.c0 * m.f 0 j
    | 1 => a.c0 * m.f 1 j + a.c1 * F4.phi (m.f 0 j)
    | _ => a.c0 * m.f 2 j + a.c1 * F4.phi (m.f 1 j) + a.c2 * m.f 0 j⟩

def projRActFun {t : Bool} (b : SkewAlg) (m : ProjBimod t) : ProjBimod t :=
  ⟨fun i j =>
    let p := xor (fin3Odd i) t
    match j.1 with
    | 0 => m.f i 0 * F4.phiBool p b.c0
    | 1 => m.f i 1 * F4.phiBool (!p) b.c0 + m.f i 0 * F4.phiBool p b.c1
    | _ => m.f i 2 * F4.phiBool p b.c0 + m.f i 1 * F4.phiBool (!p) b.c1 +
           m.f i 0 * F4.phiBool p b.c2⟩

def projLAct (t : Bool) : SkewAlg →ₐ[ZMod 2] Module.End (ZMod 2) (ProjBimod t) where
  toFun a := {
    toFun := projLActFun a
    map_add' := fun m1 m2 => by
      apply ProjBimod.ext; intro i j
      fin_cases i <;> simp [projLActFun] <;> ring
    map_smul' := fun r m => by
      apply ProjBimod.ext; intro i j
      fin_cases i <;> simp [projLActFun] <;> ring
  }
  map_one' := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases i <;> simp [projLActFun]
  map_mul' a b := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases i <;> simp [projLActFun] <;> ring
  map_zero' := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases i <;> simp [projLActFun]
  map_add' a b := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases i <;> simp [projLActFun] <;> ring
  commutes' r := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases i <;> simp [projLActFun, Algebra.algebraMap_eq_smul_one]

def projRAct (t : Bool) : SkewAlgᵐᵒᵖ →ₐ[ZMod 2] Module.End (ZMod 2) (ProjBimod t) where
  toFun b := {
    toFun := projRActFun b.unop
    map_add' := fun m1 m2 => by
      apply ProjBimod.ext; intro i j
      fin_cases j <;> simp [projRActFun] <;> ring
    map_smul' := fun r m => by
      apply ProjBimod.ext; intro i j
      fin_cases j <;> simp [projRActFun] <;> ring
  }
  map_one' := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases j <;> simp [projRActFun]
  map_mul' a b := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> cases t <;>
      simp [projRActFun, fin3Odd] <;> ring
  map_zero' := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases j <;> simp [projRActFun]
  map_add' a b := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases j <;> simp [projRActFun] <;> ring
  commutes' r := by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases j <;> simp [projRActFun, Algebra.algebraMap_eq_smul_one, mul_comm]

noncomputable def projAct (t : Bool) : Ae →ₐ[ZMod 2] Module.End (ZMod 2) (ProjBimod t) :=
  Algebra.TensorProduct.lift (projLAct t) (projRAct t) (fun a b => by
    ext m
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> cases t <;>
      simp [projLAct, projRAct, projLActFun, projRActFun, fin3Odd] <;> ring)

noncomputable instance (t : Bool) : Module Ae (ProjBimod t) :=
  Module.compHom (ProjBimod t) (projAct t).toRingHom

@[simp] lemma projBimod_tmul_smul {t : Bool} (a b : SkewAlg) (m : ProjBimod t) :
    ((a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • m) = projLActFun a (projRActFun b m) := by
  change projAct t (a ⊗ₜ[ZMod 2] MulOpposite.op b) m = projLActFun a (projRActFun b m)
  simp [projAct, projLAct, projRAct]

@[simp] lemma projBimod_tmul_one_smul {t : Bool} (a : SkewAlg) (m : ProjBimod t) :
    ((a ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) : Ae) • m) = projLActFun a m := by
  have h := projBimod_tmul_smul a 1 m
  have hr : projRActFun (t := t) 1 m = m := by
    apply ProjBimod.ext; intro i j
    fin_cases j <;> simp [projRActFun]
  simpa [hr] using h

def projBasis {t : Bool} (i0 j0 : Fin 3) : ProjBimod t :=
  ⟨fun i j => if i = i0 ∧ j = j0 then 1 else 0⟩

def projGen (t : Bool) : ProjBimod t := projBasis 0 0

def xPow (i : Fin 3) : SkewAlg :=
  match i.1 with
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

lemma projBimod_basis_smul {t : Bool} (c : F4) (i j : Fin 3) :
    ((((⟨c, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j) : Ae) • projGen t) =
      ⟨fun i' j' => if i' = i ∧ j' = j then c else 0⟩ := by
  apply ProjBimod.ext; intro i' j'
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp [projGen, projBasis, xPow, projLActFun, projRActFun]

def idemAe (t : Bool) : Ae :=
  ((⟨if t then ⟨0, 1⟩ else ⟨1, 1⟩, 0, 0⟩ : SkewAlg) ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ)) +
  ((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op (⟨F4.w, 0, 0⟩ : SkewAlg))

lemma idemAe_smul_gen (t : Bool) : idemAe t • projGen t = projGen t := by
  rw [idemAe, add_smul, projBimod_tmul_one_smul, projBimod_tmul_smul]
  apply ProjBimod.ext; intro i j
  cases t <;> fin_cases i <;> fin_cases j <;>
    simp [projGen, projBasis, projLActFun, projRActFun, fin3Odd, F4.w] <;> decide

lemma ae_add_self (z : Ae) : z + z = 0 := by
  have h : (1 + 1 : ZMod 2) • z = 0 := by
    have h20 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h20, zero_smul]
  rwa [add_smul, one_smul] at h

lemma idemAe_right_w (t : Bool) :
    idemAe t * ((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op (⟨F4.w, 0, 0⟩ : SkewAlg)) =
    ((⟨F4.phiBool t F4.w, 0, 0⟩ : SkewAlg) ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ)) * idemAe t := by
  let wA : SkewAlg := ⟨⟨0, 1⟩, 0, 0⟩
  let w1A : SkewAlg := ⟨⟨1, 1⟩, 0, 0⟩
  have hw1 : w1A = 1 + wA := by decide
  have hww : wA * wA = w1A := by decide
  have hww1 : wA * w1A = 1 := by decide
  have hw1w : w1A * wA = 1 := by decide
  cases t
  · change (w1A ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + 1 ⊗ₜ[ZMod 2] MulOpposite.op wA) *
        (1 ⊗ₜ[ZMod 2] MulOpposite.op wA) =
      (wA ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ)) *
        (w1A ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + 1 ⊗ₜ[ZMod 2] MulOpposite.op wA)
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ← MulOpposite.op_mul, hww, hww1]
    calc w1A ⊗ₜ[ZMod 2] MulOpposite.op wA + 1 ⊗ₜ[ZMod 2] MulOpposite.op w1A
        = (1 + wA) ⊗ₜ[ZMod 2] MulOpposite.op wA +
          1 ⊗ₜ[ZMod 2] (1 + MulOpposite.op wA) := by
            rw [hw1, MulOpposite.op_add, MulOpposite.op_one]
      _ = (1 ⊗ₜ[ZMod 2] MulOpposite.op wA + 1 ⊗ₜ[ZMod 2] MulOpposite.op wA) +
          (1 ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + wA ⊗ₜ[ZMod 2] MulOpposite.op wA) := by
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      _ = 1 ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + wA ⊗ₜ[ZMod 2] MulOpposite.op wA := by
            rw [ae_add_self, zero_add]
  · change (wA ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + 1 ⊗ₜ[ZMod 2] MulOpposite.op wA) *
        (1 ⊗ₜ[ZMod 2] MulOpposite.op wA) =
      (w1A ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ)) *
        (wA ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + 1 ⊗ₜ[ZMod 2] MulOpposite.op wA)
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ← MulOpposite.op_mul, hww, hw1w]
    calc wA ⊗ₜ[ZMod 2] MulOpposite.op wA + 1 ⊗ₜ[ZMod 2] MulOpposite.op w1A
        = wA ⊗ₜ[ZMod 2] MulOpposite.op wA +
          1 ⊗ₜ[ZMod 2] (1 + MulOpposite.op wA) := by
            rw [hw1, MulOpposite.op_add, MulOpposite.op_one]
      _ = 1 ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + (1 + wA) ⊗ₜ[ZMod 2] MulOpposite.op wA := by
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]; abel
      _ = 1 ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ) + w1A ⊗ₜ[ZMod 2] MulOpposite.op wA := by
            rw [← hw1]

lemma idemAe_right_scalar (t : Bool) (c : F4) :
    idemAe t * ((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op (⟨c, 0, 0⟩ : SkewAlg)) =
    ((⟨F4.phiBool t c, 0, 0⟩ : SkewAlg) ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ)) * idemAe t := by
  have hcases : c = 0 ∨ c = F4.w ∨ c = 1 ∨ c = 1 + F4.w := by
    rcases c with ⟨r, i⟩
    fin_cases r <;> fin_cases i <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · have h0 : (⟨0, 0, 0⟩ : SkewAlg) = 0 := rfl
    rw [F4.phiBool_zero, h0, MulOpposite.op_zero, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, mul_zero, zero_mul]
  · exact idemAe_right_w t
  · have h1 : (⟨1, 0, 0⟩ : SkewAlg) = 1 := rfl
    rw [F4.phiBool_one, h1, MulOpposite.op_one]
    change idemAe t * 1 = 1 * idemAe t
    rw [mul_one, one_mul]
  · have hsum : (⟨1 + F4.w, 0, 0⟩ : SkewAlg) = 1 + ⟨F4.w, 0, 0⟩ := rfl
    have hsum' : (⟨F4.phiBool t (1 + F4.w), 0, 0⟩ : SkewAlg) = 1 + ⟨F4.phiBool t F4.w, 0, 0⟩ := by
      rw [F4.phiBool_add, F4.phiBool_one]; rfl
    rw [hsum, hsum', MulOpposite.op_add, MulOpposite.op_one, TensorProduct.tmul_add,
      TensorProduct.add_tmul, mul_add, add_mul, idemAe_right_w t]
    change idemAe t * 1 + _ = 1 * idemAe t + _
    rw [mul_one, one_mul]

lemma xPow_mul_scalar (i : Fin 3) (c : F4) :
    xPow i * (⟨c, 0, 0⟩ : SkewAlg) = (⟨F4.phiBool (fin3Odd i) c, 0, 0⟩ : SkewAlg) * xPow i := by
  fin_cases i <;> apply SkewAlg.ext <;> simp [xPow, fin3Odd]

noncomputable def projSplitFun (t : Bool) (m : ProjBimod t) : Ae :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (((⟨m.f i j, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) * idemAe t

lemma projSplitFun_add (t : Bool) (m1 m2 : ProjBimod t) :
    projSplitFun t (m1 + m2) = projSplitFun t m1 + projSplitFun t m2 := by
  simp only [projSplitFun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hadd : (⟨m1.f i j + m2.f i j, 0, 0⟩ : SkewAlg) = ⟨m1.f i j, 0, 0⟩ + ⟨m2.f i j, 0, 0⟩ := rfl
  change (((⟨m1.f i j + m2.f i j, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) *
    idemAe t = _
  rw [hadd, add_mul, TensorProduct.add_tmul, add_mul]

lemma projSplitFun_smul_left (t : Bool) (a : SkewAlg) (m : ProjBimod t) :
    projSplitFun t (projLActFun a m) =
      ((a ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ)) : Ae) * projSplitFun t m := by
  simp only [projSplitFun, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← add_mul,
    ← TensorProduct.add_tmul]
  congr 2
  apply SkewAlg.ext <;> simp [projLActFun, xPow] <;> ring

lemma idemAe_comm_right_scalar (t : Bool) (d : F4) :
    ((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op (⟨d, 0, 0⟩ : SkewAlg)) * idemAe t =
    idemAe t * ((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op (⟨d, 0, 0⟩ : SkewAlg)) := by
  simp only [idemAe, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    ← MulOpposite.op_mul]
  congr 3
  apply SkewAlg.ext <;> simp [mul_comm]

lemma projSplitFun_smul_right (t : Bool) (b : SkewAlg) (m : ProjBimod t) :
    projSplitFun t (projRActFun b m) =
      (((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op b) : Ae) * projSplitFun t m := by
  simp only [projSplitFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hterm : ∀ (j : Fin 3) (c : F4),
      (((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op b) : Ae) *
        (((((⟨c, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) : Ae) * idemAe t) =
      ((((⟨c, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j * b)) : Ae) * idemAe t := by
    intro j c
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← MulOpposite.op_mul]
  rw [hterm 0, hterm 1, hterm 2]
  have hmove : ∀ (j : Fin 3) (c d : F4),
      ((((⟨c, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (⟨d, 0, 0⟩ * xPow j)) : Ae) * idemAe t =
      ((((⟨c * F4.phiBool (xor (fin3Odd i) t) d, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) : Ae) * idemAe t := by
    intro j c d
    have hsplit : ((((⟨c, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (⟨d, 0, 0⟩ * xPow j)) : Ae) =
        ((((⟨c, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) : Ae) *
        ((1 : SkewAlg) ⊗ₜ[ZMod 2] MulOpposite.op (⟨d, 0, 0⟩ : SkewAlg)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← MulOpposite.op_mul]
    rw [hsplit, mul_assoc, idemAe_comm_right_scalar t d, idemAe_right_scalar t d, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    congr 2
    rw [mul_assoc, xPow_mul_scalar i (F4.phiBool t d), ← mul_assoc, F4.phiBool_phiBool]
    congr 1
    apply SkewAlg.ext <;> simp
  have hb0 : xPow 0 * b = ⟨b.c0, 0, 0⟩ * xPow 0 + ⟨b.c1, 0, 0⟩ * xPow 1 + ⟨b.c2, 0, 0⟩ * xPow 2 := by
    apply SkewAlg.ext <;> simp [xPow]
  have hb1 : xPow 1 * b = ⟨F4.phi b.c0, 0, 0⟩ * xPow 1 + ⟨F4.phi b.c1, 0, 0⟩ * xPow 2 := by
    apply SkewAlg.ext <;> simp [xPow]
  have hb2 : xPow 2 * b = ⟨b.c0, 0, 0⟩ * xPow 2 := by
    apply SkewAlg.ext <;> simp [xPow]
  rw [hb0, hb1, hb2]
  simp only [MulOpposite.op_add, TensorProduct.tmul_add, add_mul, hmove]
  have hcomb : ∀ (j : Fin 3) (u v : F4),
      ((((⟨u, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) : Ae) * idemAe t +
      ((((⟨v, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) : Ae) * idemAe t =
      ((((⟨u + v, 0, 0⟩ : SkewAlg) * xPow i) ⊗ₜ[ZMod 2] MulOpposite.op (xPow j)) : Ae) * idemAe t := by
    intro j u v
    rw [← add_mul, ← TensorProduct.add_tmul, ← add_mul]
    rfl
  have hphi_shift : ∀ (d : F4),
      F4.phiBool (xor (fin3Odd i) t) (F4.phi d) = F4.phiBool (!(xor (fin3Odd i) t)) d := by
    intro d
    cases (xor (fin3Odd i) t) <;> simp
  dsimp only [projRActFun, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [hphi_shift]
  rw [← hcomb 1, ← hcomb 2, ← hcomb 2]
  abel

noncomputable def projSplit (t : Bool) : ProjBimod t →ₗ[Ae] Ae where
  toFun := projSplitFun t
  map_add' := projSplitFun_add t
  map_smul' r m := by
    induction r using TensorProduct.induction_on with
    | zero =>
      simp only [RingHom.id_apply]
      rw [ae_zero_smul, ae_zero_smul]
      simp only [projSplitFun, ProjBimod.zero_f]
      have h0 : (⟨0, 0, 0⟩ : SkewAlg) = 0 := rfl
      simp [h0]
    | tmul a b =>
      induction b using MulOpposite.rec' with
      | h b =>
        simp only [RingHom.id_apply, projBimod_tmul_smul]
        rw [projSplitFun_smul_left, projSplitFun_smul_right, ← mul_assoc,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rfl
    | add r1 r2 ih1 ih2 =>
      simp only [RingHom.id_apply, add_smul] at ih1 ih2 ⊢
      rw [projSplitFun_add, ih1, ih2]

noncomputable def projSurj (t : Bool) : Ae →ₗ[Ae] ProjBimod t where
  toFun r := r • projGen t
  map_add' r1 r2 := add_smul r1 r2 (projGen t)
  map_smul' r1 r2 := mul_smul r1 r2 (projGen t)

lemma projBimod_sum_f {t : Bool} (s : Finset (Fin 3)) (g : Fin 3 → ProjBimod t) (i0 j0 : Fin 3) :
    (∑ x ∈ s, g x).f i0 j0 = ∑ x ∈ s, (g x).f i0 j0 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ProjBimod.add_f, ih]

lemma projSurj_comp_projSplit (t : Bool) :
    (projSurj t).comp (projSplit t) = LinearMap.id := by
  ext m
  change (projSplitFun t m) • projGen t = m
  simp only [projSplitFun, Finset.sum_smul, mul_smul, idemAe_smul_gen, projBimod_basis_smul]
  apply ProjBimod.ext; intro i0 j0
  rw [projBimod_sum_f]
  simp_rw [projBimod_sum_f]
  fin_cases i0 <;> fin_cases j0 <;> simp [Fin.sum_univ_three]

lemma projBimod_projective (t : Bool) : Module.Projective Ae (ProjBimod t) :=
  Module.Projective.of_split (projSplit t) (projSurj t) (projSurj_comp_projSplit t)

lemma projBimod_eq_top_of_c00_ne_zero {t : Bool} {N : Submodule Ae (ProjBimod t)}
    {m : ProjBimod t} (hm : m ∈ N) (h00 : m.f 0 0 ≠ 0) : N = ⊤ := by
  have hsc : ∀ (c : F4) (v : ProjBimod t), v ∈ N →
      (⟨fun i j => c * v.f i j⟩ : ProjBimod t) ∈ N := by
    intro c v hv
    have hmem := N.smul_mem ((⟨c, 0, 0⟩ : SkewAlg) ⊗ₜ[ZMod 2] (1 : SkewAlgᵐᵒᵖ)) hv
    convert hmem using 1
    rw [projBimod_tmul_one_smul]
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projLActFun]
  let m' : ProjBimod t := ⟨fun i j => F4.inv (m.f 0 0) * m.f i j⟩
  have hm' : m' ∈ N := hsc (F4.inv (m.f 0 0)) m hm
  have hm'00 : m'.f 0 0 = 1 := F4.inv_mul_cancel h00
  have hact : ∀ (p q : Fin 3),
      ((xPow p ⊗ₜ[ZMod 2] MulOpposite.op (xPow q) : Ae) • m') ∈ N :=
    fun p q => N.smul_mem _ hm'
  have hb22 : projBasis (t := t) 2 2 ∈ N := by
    convert hact 2 2 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hsub : ∀ {v : ProjBimod t} {i0 j0 : Fin 3} (c : F4),
      v ∈ N → projBasis (t := t) i0 j0 ∈ N →
      (⟨fun i j => v.f i j + if i = i0 ∧ j = j0 then c else 0⟩ : ProjBimod t) ∈ N := by
    intro v i0 j0 c hv hb
    have hc : (⟨fun i j => c * (projBasis (t := t) i0 j0).f i j⟩ : ProjBimod t) ∈ N :=
      hsc c _ hb
    convert N.add_mem hv hc using 1
    apply ProjBimod.ext; intro i j
    by_cases h : i = i0 ∧ j = j0 <;> simp [projBasis, h]
  have hb21 : projBasis (t := t) 2 1 ∈ N := by
    have h1 := hact 2 1
    have h2 := hsub (m'.f 0 1) h1 hb22
    convert h2 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hb12 : projBasis (t := t) 1 2 ∈ N := by
    have h1 := hact 1 2
    have h2 := hsub (F4.phi (m'.f 1 0)) h1 hb22
    convert h2 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hb20 : projBasis (t := t) 2 0 ∈ N := by
    have h1 := hact 2 0
    have h2 := hsub (m'.f 0 1) h1 hb21
    have h3 := hsub (m'.f 0 2) h2 hb22
    convert h3 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hb11 : projBasis (t := t) 1 1 ∈ N := by
    have h1 := hact 1 1
    have h2 := hsub (F4.phi (m'.f 0 1)) h1 hb12
    have h3 := hsub (F4.phi (m'.f 1 0)) h2 hb21
    have h4 := hsub (F4.phi (m'.f 1 1)) h3 hb22
    convert h4 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hb02 : projBasis (t := t) 0 2 ∈ N := by
    have h1 := hact 0 2
    have h2 := hsub (m'.f 1 0) h1 hb12
    have h3 := hsub (m'.f 2 0) h2 hb22
    convert h3 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hb10 : projBasis (t := t) 1 0 ∈ N := by
    have h1 := hact 1 0
    have h2 := hsub (F4.phi (m'.f 0 1)) h1 hb11
    have h3 := hsub (F4.phi (m'.f 0 2)) h2 hb12
    have h4 := hsub (F4.phi (m'.f 1 0)) h3 hb20
    have h5 := hsub (F4.phi (m'.f 1 1)) h4 hb21
    have h6 := hsub (F4.phi (m'.f 1 2)) h5 hb22
    convert h6 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hb01 : projBasis (t := t) 0 1 ∈ N := by
    have h1 := hact 0 1
    have h2 := hsub (m'.f 0 1) h1 hb02
    have h3 := hsub (m'.f 1 0) h2 hb11
    have h4 := hsub (m'.f 1 1) h3 hb12
    have h5 := hsub (m'.f 2 0) h4 hb21
    have h6 := hsub (m'.f 2 1) h5 hb22
    convert h6 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, xPow, projLActFun, projRActFun, hm'00]
  have hb00 : projBasis (t := t) 0 0 ∈ N := by
    have h1 := hsub (m'.f 0 1) hm' hb01
    have h2 := hsub (m'.f 0 2) h1 hb02
    have h3 := hsub (m'.f 1 0) h2 hb10
    have h4 := hsub (m'.f 1 1) h3 hb11
    have h5 := hsub (m'.f 1 2) h4 hb12
    have h6 := hsub (m'.f 2 0) h5 hb20
    have h7 := hsub (m'.f 2 1) h6 hb21
    have h8 := hsub (m'.f 2 2) h7 hb22
    convert h8 using 1
    apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [projBasis, hm'00]
  have hall : ∀ i j : Fin 3, projBasis (t := t) i j ∈ N := by
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  rw [eq_top_iff]
  intro v _
  have hdecomp : v = ∑ i : Fin 3, ∑ j : Fin 3,
      (⟨fun i' j' => v.f i j * (projBasis (t := t) i j).f i' j'⟩ : ProjBimod t) := by
    apply ProjBimod.ext; intro i0 j0
    rw [projBimod_sum_f]
    simp_rw [projBimod_sum_f]
    fin_cases i0 <;> fin_cases j0 <;> simp [Fin.sum_univ_three, projBasis]
  rw [hdecomp]
  exact N.sum_mem fun i _ => N.sum_mem fun j _ => hsc (v.f i j) _ (hall i j)

lemma projBimod_superfluous {t : Bool} {K : Submodule Ae (ProjBimod t)}
    (hK : ∀ k ∈ K, k.f 0 0 = 0) :
    ∀ N : Submodule Ae (ProjBimod t), N ⊔ K = ⊤ → N = ⊤ := by
  intro N hN
  have hmem : projGen t ∈ N ⊔ K := by rw [hN]; trivial
  obtain ⟨n, hn, k, hk, hnk⟩ := Submodule.mem_sup.mp hmem
  have h00 : n.f 0 0 = 1 := by
    have h := congrArg (fun v : ProjBimod t => v.f 0 0) hnk
    change n.f 0 0 + k.f 0 0 = 1 at h
    rw [hK k hk, add_zero] at h
    exact h
  exact projBimod_eq_top_of_c00_ne_zero hn (by rw [h00]; decide)

/-! ## Section 5: The Exact Minimal Resolution 0 → TwistedA → P1 → P0 → RegBimod → 0 -/

def muFun (m : ProjBimod false) : RegBimod :=
  ⟨⟨m.f 0 0, m.f 1 0 + m.f 0 1, m.f 2 0 + m.f 1 1 + m.f 0 2⟩⟩

noncomputable def muMap : ProjBimod false →ₗ[Ae] RegBimod where
  toFun := muFun
  map_add' m1 m2 := by
    apply RegBimod.ext; apply SkewAlg.ext <;> simp [muFun] <;> ring
  map_smul' r m := by
    induction r using TensorProduct.induction_on with
    | zero =>
      simp only [RingHom.id_apply]
      rw [ae_zero_smul, ae_zero_smul]
      apply RegBimod.ext; apply SkewAlg.ext <;> simp [muFun]
    | tmul a b =>
      induction b using MulOpposite.rec' with
      | h b =>
        simp only [RingHom.id_apply, projBimod_tmul_smul, regBimod_tmul_smul]
        apply RegBimod.ext; apply SkewAlg.ext <;>
          simp [muFun, projLActFun, projRActFun, fin3Odd] <;> ring
    | add r1 r2 ih1 ih2 =>
      simp only [RingHom.id_apply, add_smul] at ih1 ih2 ⊢
      have hadd : muFun (r1 • m + r2 • m) = muFun (r1 • m) + muFun (r2 • m) := by
        apply RegBimod.ext; apply SkewAlg.ext <;> simp [muFun] <;> ring
      rw [hadd, ih1, ih2]

lemma isProjectiveCover_muMap : IsProjectiveCover muMap := by
  refine ⟨projBimod_projective false, ?_, ?_⟩
  · intro ⟨a⟩
    refine ⟨⟨fun i j =>
      if i = 0 ∧ j = 0 then a.c0
      else if i = 1 ∧ j = 0 then a.c1
      else if i = 2 ∧ j = 0 then a.c2
      else 0⟩, ?_⟩
    apply RegBimod.ext; apply SkewAlg.ext <;> simp [muMap, muFun]
  · exact projBimod_superfluous fun k hk => by
      have h := congrArg (fun x : RegBimod => x.val.c0) (LinearMap.mem_ker.mp hk)
      exact h

def kerMuEquiv : LinearMap.ker muMap ≃ (Fin 6 → F4) where
  toFun k := ![k.1.f 0 1, k.1.f 1 1, k.1.f 0 2, k.1.f 2 1, k.1.f 1 2, k.1.f 2 2]
  invFun v := ⟨⟨fun i j =>
    match i.1, j.1 with
    | 0, 0 => 0
    | 1, 0 => v 0
    | 0, 1 => v 0
    | 2, 0 => v 1 + v 2
    | 1, 1 => v 1
    | 0, 2 => v 2
    | 2, 1 => v 3
    | 1, 2 => v 4
    | _, _ => v 5⟩, by
    rw [LinearMap.mem_ker]
    apply RegBimod.ext; apply SkewAlg.ext
    · rfl
    · simp [muMap, muFun]
    · show (v 1 + v 2) + v 1 + v 2 = 0
      calc (v 1 + v 2) + v 1 + v 2 = (v 1 + v 1) + (v 2 + v 2) := by abel
        _ = 0 := by simp⟩
  left_inv k := by
    apply Subtype.ext
    apply ProjBimod.ext
    have hk := LinearMap.mem_ker.mp k.2
    have h0 : k.1.f 0 0 = 0 := congrArg (fun x : RegBimod => x.val.c0) hk
    have h1 : k.1.f 1 0 + k.1.f 0 1 = 0 := congrArg (fun x : RegBimod => x.val.c1) hk
    have h2 : k.1.f 2 0 + (k.1.f 1 1 + k.1.f 0 2) = 0 := by
      rw [← add_assoc]
      exact congrArg (fun x : RegBimod => x.val.c2) hk
    have h1' : k.1.f 1 0 = k.1.f 0 1 := F4.eq_of_add_eq_zero h1
    have h2' : k.1.f 2 0 = k.1.f 1 1 + k.1.f 0 2 := F4.eq_of_add_eq_zero h2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1', h2']
  right_inv v := by
    funext idx
    fin_cases idx <;> rfl

instance : Fintype (LinearMap.ker muMap) := Fintype.ofEquiv (Fin 6 → F4) kerMuEquiv.symm

lemma card_ker_muMap : Fintype.card (LinearMap.ker muMap) = 4096 := by
  rw [Fintype.card_congr kerMuEquiv, Fintype.card_fun, F4.card, Fintype.card_fin]
  decide

def d1Raw (m : ProjBimod true) : ProjBimod false :=
  ⟨fun i j =>
    match i.1, j.1 with
    | 0, 0 => 0
    | 1, 0 => m.f 0 0
    | 0, 1 => m.f 0 0
    | 2, 0 => m.f 1 0
    | 1, 1 => m.f 0 1 + m.f 1 0
    | 0, 2 => m.f 0 1
    | 2, 1 => m.f 1 1 + m.f 2 0
    | 1, 2 => m.f 0 2 + m.f 1 1
    | _, _ => m.f 1 2 + m.f 2 1⟩

lemma d1Raw_mem_ker (m : ProjBimod true) : d1Raw m ∈ LinearMap.ker muMap := by
  rw [LinearMap.mem_ker]
  apply RegBimod.ext; apply SkewAlg.ext
  · rfl
  · simp [muMap, muFun, d1Raw]
  · show m.f 1 0 + (m.f 0 1 + m.f 1 0) + m.f 0 1 = 0
    calc m.f 1 0 + (m.f 0 1 + m.f 1 0) + m.f 0 1
        = (m.f 1 0 + m.f 1 0) + (m.f 0 1 + m.f 0 1) := by abel
      _ = 0 := by simp

noncomputable def d1Map : ProjBimod true →ₗ[Ae] LinearMap.ker muMap where
  toFun m := ⟨d1Raw m, d1Raw_mem_ker m⟩
  map_add' m1 m2 := by
    apply Subtype.ext; apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [d1Raw] <;> ring
  map_smul' r m := by
    induction r using TensorProduct.induction_on with
    | zero =>
      simp only [RingHom.id_apply]
      rw [ae_zero_smul]
      apply Subtype.ext
      change d1Raw 0 = (0 : Ae) • d1Raw m
      rw [ae_zero_smul]
      apply ProjBimod.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [d1Raw]
    | tmul a b =>
      induction b using MulOpposite.rec' with
      | h b =>
        simp only [RingHom.id_apply]
        apply Subtype.ext
        change d1Raw ((a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • m) =
          (a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • d1Raw m
        rw [projBimod_tmul_smul, projBimod_tmul_smul]
        apply ProjBimod.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [d1Raw, projLActFun, projRActFun, fin3Odd] <;> ring
    | add r1 r2 ih1 ih2 =>
      simp only [RingHom.id_apply, add_smul] at ih1 ih2 ⊢
      have hadd : (⟨d1Raw (r1 • m + r2 • m), d1Raw_mem_ker _⟩ : LinearMap.ker muMap) =
          ⟨d1Raw (r1 • m), d1Raw_mem_ker _⟩ + ⟨d1Raw (r2 • m), d1Raw_mem_ker _⟩ := by
        apply Subtype.ext; apply ProjBimod.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [d1Raw] <;> ring
      rw [hadd, ih1, ih2]

lemma isProjectiveCover_d1Map :
    @IsProjectiveCover Ae (ProjBimod true) (LinearMap.ker muMap) _ _ _ _ _ d1Map := by
  refine ⟨projBimod_projective true, ?_, ?_⟩
  · intro k
    have hk := LinearMap.mem_ker.mp k.2
    have h0 : k.1.f 0 0 = 0 := congrArg (fun x : RegBimod => x.val.c0) hk
    have h1 : k.1.f 1 0 + k.1.f 0 1 = 0 := congrArg (fun x : RegBimod => x.val.c1) hk
    have h2 : k.1.f 2 0 + k.1.f 1 1 + k.1.f 0 2 = 0 := congrArg (fun x : RegBimod => x.val.c2) hk
    have h1' : k.1.f 1 0 = k.1.f 0 1 := F4.eq_of_add_eq_zero h1
    have h2' : k.1.f 0 2 + k.1.f 2 0 = k.1.f 1 1 := by
      apply F4.eq_of_add_eq_zero
      calc (k.1.f 0 2 + k.1.f 2 0) + k.1.f 1 1 = k.1.f 2 0 + k.1.f 1 1 + k.1.f 0 2 := by abel
        _ = 0 := h2
    refine ⟨⟨fun i j =>
      match i.1, j.1 with
      | 0, 0 => k.1.f 1 0
      | 1, 0 => k.1.f 2 0
      | 0, 1 => k.1.f 0 2
      | 2, 0 => 0
      | 1, 1 => k.1.f 2 1
      | 0, 2 => k.1.f 1 2 + k.1.f 2 1
      | 2, 1 => 0
      | 1, 2 => k.1.f 2 2
      | _, _ => 0⟩, ?_⟩
    apply Subtype.ext; apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [d1Map, d1Raw, h0, h1', h2']
    calc k.1.f 1 2 + k.1.f 2 1 + k.1.f 2 1
        = k.1.f 1 2 + (k.1.f 2 1 + k.1.f 2 1) := by abel
      _ = k.1.f 1 2 := by rw [F4.add_self, add_zero]
  · exact projBimod_superfluous fun k hk => by
      have h := congrArg (fun v : LinearMap.ker muMap => v.1.f 1 0) (LinearMap.mem_ker.mp hk)
      exact h

def iotaRaw (x : TwistedA) : ProjBimod true :=
  ⟨fun i j =>
    match i.1, j.1 with
    | 2, 0 => x.val.c0
    | 1, 1 => x.val.c0
    | 0, 2 => x.val.c0
    | 2, 1 => x.val.c1
    | 1, 2 => x.val.c1
    | 2, 2 => x.val.c2
    | _, _ => 0⟩

lemma iotaRaw_mem_ker (x : TwistedA) : iotaRaw x ∈ LinearMap.ker d1Map := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext; apply ProjBimod.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [d1Map, d1Raw, iotaRaw]

noncomputable def twistedEquivKerD1 : TwistedA ≃ₗ[Ae] LinearMap.ker d1Map where
  toFun x := ⟨iotaRaw x, iotaRaw_mem_ker x⟩
  invFun m := ⟨⟨m.1.f 2 0, m.1.f 2 1, m.1.f 2 2⟩⟩
  map_add' x y := by
    apply Subtype.ext; apply ProjBimod.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [iotaRaw]
  map_smul' r x := by
    induction r using TensorProduct.induction_on with
    | zero =>
      simp only [RingHom.id_apply]
      rw [ae_zero_smul]
      apply Subtype.ext
      change iotaRaw 0 = (0 : Ae) • iotaRaw x
      rw [ae_zero_smul]
      apply ProjBimod.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [iotaRaw]
    | tmul a b =>
      induction b using MulOpposite.rec' with
      | h b =>
        simp only [RingHom.id_apply]
        apply Subtype.ext
        change iotaRaw ((a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • x) =
          (a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • iotaRaw x
        rw [twistedA_tmul_smul, projBimod_tmul_smul]
        apply ProjBimod.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [iotaRaw, projLActFun, projRActFun, fin3Odd, phiA] <;> ring
    | add r1 r2 ih1 ih2 =>
      simp only [RingHom.id_apply, add_smul] at ih1 ih2 ⊢
      have hadd : (⟨iotaRaw (r1 • x + r2 • x), iotaRaw_mem_ker _⟩ : LinearMap.ker d1Map) =
          ⟨iotaRaw (r1 • x), iotaRaw_mem_ker _⟩ + ⟨iotaRaw (r2 • x), iotaRaw_mem_ker _⟩ := by
        apply Subtype.ext; apply ProjBimod.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [iotaRaw]
      rw [hadd, ih1, ih2]
  left_inv x := by
    apply TwistedA.ext; apply SkewAlg.ext <;> rfl
  right_inv m := by
    apply Subtype.ext; apply ProjBimod.ext
    have hm := LinearMap.mem_ker.mp m.2
    have h : ∀ i j, (d1Raw m.1).f i j = 0 := fun i j =>
      congrArg (fun v : LinearMap.ker muMap => v.1.f i j) hm
    have h00 : m.1.f 0 0 = 0 := h 1 0
    have h10 : m.1.f 1 0 = 0 := h 2 0
    have h01 : m.1.f 0 1 = 0 := h 0 2
    have h11 : m.1.f 1 1 = m.1.f 2 0 := F4.eq_of_add_eq_zero (h 2 1)
    have h02 : m.1.f 0 2 = m.1.f 2 0 := by
      have h12 := h 1 2
      simp only [d1Raw] at h12
      rw [h11] at h12
      exact F4.eq_of_add_eq_zero h12
    have h12 : m.1.f 1 2 = m.1.f 2 1 := F4.eq_of_add_eq_zero (h 2 2)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [iotaRaw, h00, h10, h01, h11, h02, h12]

lemma isSyzygy_regBimod_1 : IsSyzygy Ae RegBimod 1 (LinearMap.ker muMap) :=
  ⟨RegBimod, inferInstance, inferInstance, ProjBimod false, inferInstance, inferInstance,
    muMap, ⟨LinearEquiv.refl _ _⟩, isProjectiveCover_muMap, ⟨LinearEquiv.refl _ _⟩⟩

lemma isSyzygy_regBimod_2 : IsSyzygy Ae RegBimod 2 TwistedA :=
  ⟨LinearMap.ker muMap, inferInstance, inferInstance, ProjBimod true, inferInstance, inferInstance,
    d1Map, isSyzygy_regBimod_1, isProjectiveCover_d1Map, ⟨twistedEquivKerD1.symm⟩⟩

lemma not_isSyzygy_regBimod_1 : ¬ IsSyzygy Ae RegBimod 1 RegBimod := by
  intro h
  obtain ⟨e⟩ := isSyzygy_unique 1 (LinearMap.ker muMap) RegBimod isSyzygy_regBimod_1 h
  have hcard := Fintype.card_congr e.toEquiv
  rw [card_ker_muMap, RegBimod.card] at hcard
  omega

lemma not_isSyzygy_regBimod_2 : ¬ IsSyzygy Ae RegBimod 2 RegBimod := by
  intro h
  obtain ⟨e⟩ := isSyzygy_unique 2 RegBimod TwistedA h isSyzygy_regBimod_2
  exact not_equiv_regBimod_twistedA ⟨e⟩

/-! ## Section 6: Ring Automorphism Twist and Period 4 of SkewAlg -/

def phiAOp : SkewAlgᵐᵒᵖ ≃ₐ[ZMod 2] SkewAlgᵐᵒᵖ where
  toFun b := MulOpposite.op (phiA b.unop)
  invFun b := MulOpposite.op (phiA b.unop)
  left_inv b := by induction b using MulOpposite.rec' with | h b => simp
  right_inv b := by induction b using MulOpposite.rec' with | h b => simp
  map_mul' a b := by
    induction a using MulOpposite.rec' with
    | h a => induction b using MulOpposite.rec' with | h b => simp
  map_add' a b := by
    induction a using MulOpposite.rec' with
    | h a => induction b using MulOpposite.rec' with | h b => simp
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

noncomputable def tauAe : Ae ≃+* Ae :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : SkewAlg ≃ₐ[ZMod 2] SkewAlg) phiAOp).toRingEquiv

@[simp] lemma tauAe_tmul (a b : SkewAlg) :
    tauAe (a ⊗ₜ[ZMod 2] MulOpposite.op b) = a ⊗ₜ[ZMod 2] MulOpposite.op (phiA b) := rfl

lemma tauAe_tauAe (r : Ae) : tauAe (tauAe r) = r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction b using MulOpposite.rec' with
    | h b => simp
  | add r1 r2 ih1 ih2 => simp [ih1, ih2]

structure TwistMod (M : Type) where
  val : M

instance {M : Type} [AddCommGroup M] : Zero (TwistMod M) := ⟨⟨0⟩⟩
instance {M : Type} [AddCommGroup M] : Add (TwistMod M) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance {M : Type} [AddCommGroup M] : Neg (TwistMod M) := ⟨fun x => ⟨-x.val⟩⟩
instance {M : Type} [AddCommGroup M] : Sub (TwistMod M) := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance {M : Type} [AddCommGroup M] : AddCommGroup (TwistMod M) where
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg TwistMod.mk (add_assoc _ _ _)
  zero_add _ := congrArg TwistMod.mk (zero_add _)
  add_zero _ := congrArg TwistMod.mk (add_zero _)
  neg_add_cancel _ := congrArg TwistMod.mk (neg_add_cancel _)
  add_comm _ _ := congrArg TwistMod.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg TwistMod.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg TwistMod.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg TwistMod.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg TwistMod.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg TwistMod.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg TwistMod.mk (SubNegMonoid.zsmul_neg' _ _)

noncomputable instance {M : Type} [AddCommGroup M] [Module Ae M] : SMul Ae (TwistMod M) :=
  ⟨fun r x => ⟨tauAe r • x.val⟩⟩

noncomputable instance {M : Type} [AddCommGroup M] [Module Ae M] : Module Ae (TwistMod M) where
  one_smul x := congrArg TwistMod.mk (by
    change tauAe 1 • x.val = x.val
    rw [map_one, one_smul])
  mul_smul r s x := congrArg TwistMod.mk (by
    change tauAe (r * s) • x.val = tauAe r • (tauAe s • x.val)
    rw [map_mul, mul_smul])
  smul_zero r := congrArg TwistMod.mk (smul_zero _)
  smul_add r x y := congrArg TwistMod.mk (smul_add _ _ _)
  add_smul r s x := congrArg TwistMod.mk (by
    change tauAe (r + s) • x.val = tauAe r • x.val + tauAe s • x.val
    rw [map_add, add_smul])
  zero_smul x := congrArg TwistMod.mk (by
    change tauAe 0 • x.val = 0
    rw [map_zero, ae_zero_smul])

def twistModEquiv {M : Type} : TwistMod M ≃ M where
  toFun x := x.val
  invFun x := ⟨x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

noncomputable def twistLinearMap {M N : Type} [AddCommGroup M] [Module Ae M]
    [AddCommGroup N] [Module Ae N] (f : M →ₗ[Ae] N) : TwistMod M →ₗ[Ae] TwistMod N where
  toFun x := ⟨f x.val⟩
  map_add' x y := congrArg TwistMod.mk (f.map_add x.val y.val)
  map_smul' r x := congrArg TwistMod.mk (f.map_smul (tauAe r) x.val)

noncomputable def twistLinearEquiv {M N : Type} [AddCommGroup M] [Module Ae M]
    [AddCommGroup N] [Module Ae N] (e : M ≃ₗ[Ae] N) : TwistMod M ≃ₗ[Ae] TwistMod N where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  map_add' x y := congrArg TwistMod.mk (e.map_add x.val y.val)
  map_smul' r x := congrArg TwistMod.mk (e.map_smul (tauAe r) x.val)
  left_inv x := congrArg TwistMod.mk (e.symm_apply_apply x.val)
  right_inv y := congrArg TwistMod.mk (e.apply_symm_apply y.val)

noncomputable def untwistSubmodule {M : Type} [AddCommGroup M] [Module Ae M]
    (N : Submodule Ae (TwistMod M)) : Submodule Ae M where
  carrier := {x | (⟨x⟩ : TwistMod M) ∈ N}
  add_mem' hx hy := N.add_mem hx hy
  zero_mem' := N.zero_mem
  smul_mem' r x hx := by
    have h := N.smul_mem (tauAe r) hx
    change (⟨tauAe (tauAe r) • x⟩ : TwistMod M) ∈ N at h
    rwa [tauAe_tauAe] at h

lemma twistMod_projective {P : Type} [AddCommGroup P] [Module Ae P]
    (hP : Module.Projective Ae P) : Module.Projective Ae (TwistMod P) := by
  have := hP
  apply Module.Projective.of_lifting_property
  intro M N _ _ _ _ f g hf
  let f' : TwistMod M →ₗ[Ae] TwistMod N := twistLinearMap f
  let g' : P →ₗ[Ae] TwistMod N := {
    toFun := fun p => ⟨g ⟨p⟩⟩
    map_add' := fun x y => congrArg TwistMod.mk (g.map_add ⟨x⟩ ⟨y⟩)
    map_smul' := fun r x => by
      simp only [RingHom.id_apply]
      have h : g (tauAe r • (⟨x⟩ : TwistMod P)) = tauAe r • g ⟨x⟩ := g.map_smul (tauAe r) ⟨x⟩
      have hx : (tauAe r • (⟨x⟩ : TwistMod P)) = ⟨r • x⟩ :=
        congrArg TwistMod.mk (by rw [tauAe_tauAe])
      rw [hx] at h
      exact congrArg TwistMod.mk h
  }
  have hf' : Function.Surjective f' := fun ⟨n⟩ => by
    obtain ⟨m, hm⟩ := hf n
    exact ⟨⟨m⟩, congrArg TwistMod.mk hm⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f' g' hf'
  refine ⟨{
    toFun := fun x => (h x.val).val
    map_add' := fun x y => congrArg TwistMod.val (h.map_add x.val y.val)
    map_smul' := fun r x => by
      simp only [RingHom.id_apply]
      have h1 : h (tauAe r • x.val) = tauAe r • h x.val := h.map_smul (tauAe r) x.val
      have h2 : (h (tauAe r • x.val)).val = (tauAe r • h x.val).val := congrArg TwistMod.val h1
      change (h (tauAe r • x.val)).val = r • (h x.val).val
      rw [h2]
      change tauAe (tauAe r) • (h x.val).val = r • (h x.val).val
      rw [tauAe_tauAe]
  }, ?_⟩
  ext x
  have h1 := LinearMap.congr_fun hh x.val
  exact congrArg TwistMod.val h1

lemma isProjectiveCover_twist {P M : Type} [AddCommGroup P] [Module Ae P]
    [AddCommGroup M] [Module Ae M] {f : P →ₗ[Ae] M} (hf : IsProjectiveCover f) :
    IsProjectiveCover (twistLinearMap f) := by
  refine ⟨twistMod_projective hf.1, fun ⟨m⟩ => by
    obtain ⟨p, hp⟩ := hf.2.1 m
    exact ⟨⟨p⟩, congrArg TwistMod.mk hp⟩, ?_⟩
  intro N hN
  have hsup : untwistSubmodule N ⊔ LinearMap.ker f = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hmem : (⟨p⟩ : TwistMod P) ∈ N ⊔ LinearMap.ker (twistLinearMap f) := by
      rw [hN]; trivial
    obtain ⟨⟨n⟩, hn, ⟨k⟩, hk, hnk⟩ := Submodule.mem_sup.mp hmem
    have hp : n + k = p := congrArg TwistMod.val hnk
    rw [← hp]
    refine Submodule.add_mem_sup hn ?_
    rw [LinearMap.mem_ker]
    exact congrArg TwistMod.val (LinearMap.mem_ker.mp hk)
  have htop := hf.2.2 (untwistSubmodule N) hsup
  rw [eq_top_iff]
  intro ⟨p⟩ _
  have hp : p ∈ untwistSubmodule N := by rw [htop]; trivial
  exact hp

noncomputable def kerTwistEquiv {P M : Type} [AddCommGroup P] [Module Ae P]
    [AddCommGroup M] [Module Ae M] (f : P →ₗ[Ae] M) :
    LinearMap.ker (twistLinearMap f) ≃ₗ[Ae] TwistMod (LinearMap.ker f) where
  toFun x := ⟨⟨x.1.val, congrArg TwistMod.val (LinearMap.mem_ker.mp x.2)⟩⟩
  invFun y := ⟨⟨y.val.1⟩, by
    rw [LinearMap.mem_ker]
    exact congrArg TwistMod.mk (LinearMap.mem_ker.mp y.val.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by cases x with | mk v hv => cases v; rfl
  right_inv y := by cases y with | mk v => cases v; rfl

lemma isSyzygy_twist {M N : Type} [AddCommGroup M] [Module Ae M]
    [AddCommGroup N] [Module Ae N] {n : ℕ} (h : IsSyzygy Ae M n N) :
    IsSyzygy Ae (TwistMod M) n (TwistMod N) := by
  induction n generalizing N with
  | zero =>
    obtain ⟨e⟩ := h
    exact ⟨twistLinearEquiv e⟩
  | succ k ih =>
    obtain ⟨K, _, _, P, _, _, f, hK, hf, ⟨ef⟩⟩ := h
    exact ⟨TwistMod K, inferInstance, inferInstance, TwistMod P, inferInstance, inferInstance,
      twistLinearMap f, ih hK, isProjectiveCover_twist hf,
      ⟨(kerTwistEquiv f).trans (twistLinearEquiv ef)⟩⟩

noncomputable def twistRegEquivTwisted : TwistMod RegBimod ≃ₗ[Ae] TwistedA where
  toFun x := ⟨x.val.val⟩
  invFun y := ⟨⟨y.val⟩⟩
  map_add' _ _ := rfl
  map_smul' r x := by
    induction r using TensorProduct.induction_on with
    | zero =>
      simp only [RingHom.id_apply]
      rw [ae_zero_smul, ae_zero_smul]
      rfl
    | tmul a b =>
      induction b using MulOpposite.rec' with
      | h b =>
        simp only [RingHom.id_apply]
        change (⟨((a ⊗ₜ[ZMod 2] MulOpposite.op (phiA b) : Ae) • x.val).val⟩ : TwistedA) =
          (a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • (⟨x.val.val⟩ : TwistedA)
        rw [regBimod_tmul_smul, twistedA_tmul_smul]
    | add r1 r2 ih1 ih2 =>
      simp only [RingHom.id_apply, add_smul] at ih1 ih2 ⊢
      change (⟨(r1 • x).val.val⟩ : TwistedA) + ⟨(r2 • x).val.val⟩ = _
      exact congrArg₂ (· + ·) ih1 ih2
  left_inv x := by cases x with | mk v => cases v; rfl
  right_inv y := by cases y; rfl

noncomputable def twistTwistedEquivReg : TwistMod TwistedA ≃ₗ[Ae] RegBimod where
  toFun x := ⟨x.val.val⟩
  invFun y := ⟨⟨y.val⟩⟩
  map_add' _ _ := rfl
  map_smul' r x := by
    induction r using TensorProduct.induction_on with
    | zero =>
      simp only [RingHom.id_apply]
      rw [ae_zero_smul, ae_zero_smul]
      rfl
    | tmul a b =>
      induction b using MulOpposite.rec' with
      | h b =>
        simp only [RingHom.id_apply]
        change (⟨((a ⊗ₜ[ZMod 2] MulOpposite.op (phiA b) : Ae) • x.val).val⟩ : RegBimod) =
          (a ⊗ₜ[ZMod 2] MulOpposite.op b : Ae) • (⟨x.val.val⟩ : RegBimod)
        rw [twistedA_tmul_smul, regBimod_tmul_smul, phiA_phiA]
    | add r1 r2 ih1 ih2 =>
      simp only [RingHom.id_apply, add_smul] at ih1 ih2 ⊢
      change (⟨(r1 • x).val.val⟩ : RegBimod) + ⟨(r2 • x).val.val⟩ = _
      exact congrArg₂ (· + ·) ih1 ih2
  left_inv x := by cases x with | mk v => cases v; rfl
  right_inv y := by cases y; rfl

lemma regBimod_hasPeriod_four : HasPeriod Ae RegBimod 4 := by
  have h3_step : IsSyzygy Ae TwistedA 1 (TwistMod (LinearMap.ker muMap)) :=
    isSyzygy_congr_left twistRegEquivTwisted (isSyzygy_twist isSyzygy_regBimod_1)
  have h3 : IsSyzygy Ae RegBimod 3 (TwistMod (LinearMap.ker muMap)) :=
    isSyzygy_add isSyzygy_regBimod_2 h3_step
  have h4_step : IsSyzygy Ae TwistedA 2 RegBimod :=
    isSyzygy_congr_right
      (isSyzygy_congr_left twistRegEquivTwisted (isSyzygy_twist isSyzygy_regBimod_2))
      twistTwistedEquivReg
  have h4 : IsSyzygy Ae RegBimod 4 RegBimod :=
    isSyzygy_add isSyzygy_regBimod_2 h4_step
  refine ⟨by decide, h4, ?_⟩
  intro k hk0 hk4 hk
  have hkcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hkcases with rfl | rfl | rfl
  · exact not_isSyzygy_regBimod_1 hk
  · exact not_isSyzygy_regBimod_2 hk
  · obtain ⟨e⟩ := isSyzygy_unique 3 (TwistMod (LinearMap.ker muMap)) RegBimod h3 hk
    let : Fintype (TwistMod (LinearMap.ker muMap)) :=
      Fintype.ofEquiv (LinearMap.ker muMap) twistModEquiv.symm
    have hcard := Fintype.card_congr e.toEquiv
    have hcardTwist : Fintype.card (TwistMod (LinearMap.ker muMap)) = 4096 := by
      rw [Fintype.card_congr twistModEquiv, card_ker_muMap]
    rw [hcardTwist, RegBimod.card] at hcard
    omega

lemma regBimod_equiv_envSkewAlg :
    let : Module Ae SkewAlg := Module.compHom SkewAlg (envAction (ZMod 2) SkewAlg).toRingHom
    Nonempty (RegBimod ≃ₗ[Ae] SkewAlg) := by
  let : Module Ae SkewAlg := Module.compHom SkewAlg (envAction (ZMod 2) SkewAlg).toRingHom
  refine ⟨{
    toFun := fun x => x.val
    invFun := fun a => ⟨a⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => by
      induction r using TensorProduct.induction_on with
      | zero =>
        simp only [RingHom.id_apply]
        rw [ae_zero_smul, ae_zero_smul]
        rfl
      | tmul a b =>
        induction b using MulOpposite.rec' with
        | h b =>
          simp only [RingHom.id_apply, regBimod_tmul_smul]
          change a * x.val * b = (envAction (ZMod 2) SkewAlg) (a ⊗ₜ[ZMod 2] MulOpposite.op b) x.val
          simp [envAction, rmulOp, mul_assoc]
      | add r1 r2 ih1 ih2 =>
        simp only [RingHom.id_apply, add_smul] at ih1 ih2 ⊢
        change (r1 • x).val + (r2 • x).val = _
        exact congrArg₂ (· + ·) ih1 ih2
    left_inv := fun x => by cases x; rfl
    right_inv := fun _ => rfl
  }⟩

lemma skewAlg_hasAlgebraPeriod_four : HasAlgebraPeriod (ZMod 2) SkewAlg 4 := by
  dsimp only [HasAlgebraPeriod]
  let : Module Ae SkewAlg := Module.compHom SkewAlg (envAction (ZMod 2) SkewAlg).toRingHom
  obtain ⟨e⟩ := regBimod_equiv_envSkewAlg
  exact hasPeriod_of_equiv e regBimod_hasPeriod_four

lemma skewAlg_not_hasAlgebraPeriod_two : ¬ HasAlgebraPeriod (ZMod 2) SkewAlg 2 := by
  dsimp only [HasAlgebraPeriod]
  let : Module Ae SkewAlg := Module.compHom SkewAlg (envAction (ZMod 2) SkewAlg).toRingHom
  intro h2
  obtain ⟨e⟩ := regBimod_equiv_envSkewAlg
  have hreg2 : HasPeriod Ae RegBimod 2 := hasPeriod_of_equiv e.symm h2
  exact not_isSyzygy_regBimod_2 hreg2.2.1

end OMA.P_mo_364321

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364321.main) := by
  intro hmain
  have h2 := hmain (ZMod 2) OMA.P_mo_364321.SkewAlg 2
    OMA.P_mo_364321.SkewAlg.isSymmetric
    OMA.P_mo_364321.every_simple_hasPeriod_two
    ⟨4, OMA.P_mo_364321.skewAlg_hasAlgebraPeriod_four⟩
  exact OMA.P_mo_364321.skewAlg_not_hasAlgebraPeriod_two h2
