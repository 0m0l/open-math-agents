import OMAStatements.S_mo_481811

namespace OMA.P_mo_481811

open OMA.S_mo_481811

abbrev k2 := ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

lemma k2_add_self (a : k2) : a + a = 0 := by
  fin_cases a <;> decide

lemma k2_neg_eq (a : k2) : -a = a :=
  neg_eq_of_add_eq_zero_left (k2_add_self a)

lemma k2_sub_eq_add (a b : k2) : a - b = a + b := by
  rw [sub_eq_add_neg, k2_neg_eq]

/-- The 3-dimensional commutative local Frobenius algebra `A3 = 𝔽₂[x]/(x³)`. -/
structure A3 where
  c0 : k2
  c1 : k2
  c2 : k2
  deriving DecidableEq

lemma A3.ext {a b : A3} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; simp only at h0 h1 h2; subst h0; subst h1; subst h2; rfl

def a3Equiv : A3 ≃ k2 × k2 × k2 where
  toFun a := (a.c0, a.c1, a.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl

instance : Fintype A3 := Fintype.ofEquiv (k2 × k2 × k2) a3Equiv.symm

instance : Zero A3 := ⟨⟨0, 0, 0⟩⟩
instance : One A3 := ⟨⟨1, 0, 0⟩⟩
instance : Add A3 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg A3 := ⟨fun a => a⟩
instance : Sub A3 := ⟨fun a b => a + b⟩
instance : Mul A3 := ⟨fun a b =>
  ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩
instance : SMul k2 A3 := ⟨fun c a => ⟨c * a.c0, c * a.c1, c * a.c2⟩⟩

@[simp] lemma A3.zero_c0 : (0 : A3).c0 = 0 := rfl
@[simp] lemma A3.zero_c1 : (0 : A3).c1 = 0 := rfl
@[simp] lemma A3.zero_c2 : (0 : A3).c2 = 0 := rfl
@[simp] lemma A3.one_c0 : (1 : A3).c0 = 1 := rfl
@[simp] lemma A3.one_c1 : (1 : A3).c1 = 0 := rfl
@[simp] lemma A3.one_c2 : (1 : A3).c2 = 0 := rfl
@[simp] lemma A3.add_c0 (a b : A3) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma A3.add_c1 (a b : A3) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma A3.add_c2 (a b : A3) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma A3.neg_c0 (a : A3) : (-a).c0 = a.c0 := rfl
@[simp] lemma A3.neg_c1 (a : A3) : (-a).c1 = a.c1 := rfl
@[simp] lemma A3.neg_c2 (a : A3) : (-a).c2 = a.c2 := rfl
@[simp] lemma A3.sub_c0 (a b : A3) : (a - b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma A3.sub_c1 (a b : A3) : (a - b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma A3.sub_c2 (a b : A3) : (a - b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma A3.mul_c0 (a b : A3) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma A3.mul_c1 (a b : A3) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma A3.mul_c2 (a b : A3) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma A3.smul_c0 (c : k2) (a : A3) : (c • a).c0 = c * a.c0 := rfl
@[simp] lemma A3.smul_c1 (c : k2) (a : A3) : (c • a).c1 = c * a.c1 := rfl
@[simp] lemma A3.smul_c2 (c : k2) (a : A3) : (c • a).c2 = c * a.c2 := rfl

instance : CommRing A3 where
  add := (· + ·)
  add_assoc a b c := by apply A3.ext <;> simp <;> ring
  zero := 0
  zero_add a := by apply A3.ext <;> simp
  add_zero a := by apply A3.ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel a := by
    apply A3.ext
    · exact k2_add_self a.c0
    · exact k2_add_self a.c1
    · exact k2_add_self a.c2
  add_comm a b := by apply A3.ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by apply A3.ext <;> simp <;> ring
  right_distrib a b c := by apply A3.ext <;> simp <;> ring
  zero_mul a := by apply A3.ext <;> simp
  mul_zero a := by apply A3.ext <;> simp
  mul_assoc a b c := by apply A3.ext <;> simp <;> ring
  one := 1
  one_mul a := by apply A3.ext <;> simp
  mul_one a := by apply A3.ext <;> simp
  mul_comm a b := by apply A3.ext <;> simp <;> ring

instance : Algebra k2 A3 where
  algebraMap :=
    { toFun := fun c => ⟨c, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by apply A3.ext <;> simp
      map_zero' := rfl
      map_add' := fun a b => by apply A3.ext <;> simp }
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' c a := by apply A3.ext <;> simp [mul_comm]

@[simp] lemma A3.algebraMap_c0 (c : k2) : (algebraMap k2 A3 c).c0 = c := rfl
@[simp] lemma A3.algebraMap_c1 (c : k2) : (algebraMap k2 A3 c).c1 = 0 := rfl
@[simp] lemma A3.algebraMap_c2 (c : k2) : (algebraMap k2 A3 c).c2 = 0 := rfl

def a3LinearEquiv : A3 ≃ₗ[k2] k2 × k2 × k2 where
  toFun a := (a.c0, a.c1, a.c2)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨_, _, _⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional k2 A3 := a3LinearEquiv.symm.finiteDimensional

def xA3 : A3 := ⟨0, 1, 0⟩
def xA3sq : A3 := ⟨0, 0, 1⟩

@[simp] lemma xA3_c0 : xA3.c0 = 0 := rfl
@[simp] lemma xA3_c1 : xA3.c1 = 1 := rfl
@[simp] lemma xA3_c2 : xA3.c2 = 0 := rfl
@[simp] lemma xA3sq_c0 : xA3sq.c0 = 0 := rfl
@[simp] lemma xA3sq_c1 : xA3sq.c1 = 0 := rfl
@[simp] lemma xA3sq_c2 : xA3sq.c2 = 1 := rfl

lemma xA3_mul_xA3 : xA3 * xA3 = xA3sq := by apply A3.ext <;> simp
lemma xA3_mul_xA3sq : xA3 * xA3sq = 0 := by apply A3.ext <;> simp
lemma xA3sq_mul_xA3 : xA3sq * xA3 = 0 := by apply A3.ext <;> simp
lemma xA3sq_mul_xA3sq : xA3sq * xA3sq = 0 := by apply A3.ext <;> simp

lemma a3_decomp (a : A3) : a = a.c0 • (1 : A3) + a.c1 • xA3 + a.c2 • xA3sq := by
  apply A3.ext <;> simp

lemma a3_add_self (a : A3) : a + a = 0 := by
  apply A3.ext <;> exact k2_add_self _

lemma modA3_add_self {M : Type} [AddCommGroup M] [Module A3 M] (m : M) : m + m = 0 := by
  calc m + m = (1 : A3) • m + (1 : A3) • m := by simp
    _ = ((1 : A3) + (1 : A3)) • m := (add_smul _ _ _).symm
    _ = (0 : A3) • m := by rw [a3_add_self]
    _ = 0 := zero_smul _ _

lemma modA3_neg_eq {M : Type} [AddCommGroup M] [Module A3 M] (m : M) : -m = m :=
  neg_eq_of_add_eq_zero_left (modA3_add_self m)

lemma modK2_add_self {V : Type} [AddCommGroup V] [Module k2 V] (v : V) : v + v = 0 := by
  calc v + v = (1 : k2) • v + (1 : k2) • v := by simp
    _ = ((1 : k2) + (1 : k2)) • v := (add_smul _ _ _).symm
    _ = (0 : k2) • v := by rw [k2_add_self]
    _ = 0 := zero_smul _ _

lemma modK2_neg_eq {V : Type} [AddCommGroup V] [Module k2 V] (v : V) : -v = v :=
  neg_eq_of_add_eq_zero_left (modK2_add_self v)

/-- Frobenius trace functional `λ(a₀ + a₁ x + a₂ x²) = a₂`. -/
def lambdaA3 : A3 →ₗ[k2] k2 where
  toFun a := a.c2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `A3` is self-injective as a left `A3`-module via the Frobenius form `λ`. -/
instance instInjectiveA3Left : Module.Injective A3 A3 := by
  refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
  let _ : Module k2 X := Module.compHom X (algebraMap k2 A3)
  let _ : Module k2 Y := Module.compHom Y (algebraMap k2 A3)
  have _ : IsScalarTower k2 A3 X := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower k2 A3 Y := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hker : (f.restrictScalars k2).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hf
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (f.restrictScalars k2) hker
  let ψ : Y →ₗ[k2] k2 := lambdaA3.comp ((g.restrictScalars k2).comp r)
  have hψ_f : ∀ x : X, ψ (f x) = lambdaA3 (g x) := fun x => by
    change lambdaA3 (g (r (f x))) = lambdaA3 (g x)
    have hrf : r (f x) = x := LinearMap.congr_fun hr x
    rw [hrf]
  let h : Y →ₗ[A3] A3 :=
    { toFun := fun y => ⟨ψ (xA3sq • y), ψ (xA3 • y), ψ y⟩
      map_add' := fun y₁ y₂ => by
        apply A3.ext <;> simp [smul_add, map_add]
      map_smul' := fun a y => by
        have h1 : xA3sq • (a • y) = a.c0 • (xA3sq • y) := by
          rw [smul_smul]
          have e : xA3sq * a = a.c0 • xA3sq := by apply A3.ext <;> simp
          rw [e, smul_assoc]
        have h2 : xA3 • (a • y) = a.c0 • (xA3 • y) + a.c1 • (xA3sq • y) := by
          rw [smul_smul]
          have e : xA3 * a = a.c0 • xA3 + a.c1 • xA3sq := by apply A3.ext <;> simp
          rw [e, add_smul, smul_assoc, smul_assoc]
        have h3 : a • y = a.c0 • y + a.c1 • (xA3 • y) + a.c2 • (xA3sq • y) := by
          conv_lhs => rw [a3_decomp a]
          simp [add_smul, smul_assoc]
        apply A3.ext
        · change ψ (xA3sq • (a • y)) = a.c0 * ψ (xA3sq • y)
          rw [h1, ψ.map_smul, smul_eq_mul]
        · change ψ (xA3 • (a • y)) = a.c0 * ψ (xA3 • y) + a.c1 * ψ (xA3sq • y)
          rw [h2, map_add, ψ.map_smul, ψ.map_smul, smul_eq_mul, smul_eq_mul]
        · change ψ (a • y) =
            a.c0 * ψ y + a.c1 * ψ (xA3 • y) + a.c2 * ψ (xA3sq • y)
          rw [h3, map_add, map_add, ψ.map_smul, ψ.map_smul, ψ.map_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul] }
  refine ⟨h, fun x => ?_⟩
  have heq : ∀ b : A3, ψ (b • f x) = lambdaA3 (b * g x) := fun b => by
    rw [← f.map_smul b x, hψ_f, g.map_smul b x, smul_eq_mul]
  apply A3.ext
  · change ψ (xA3sq • f x) = (g x).c0
    rw [heq xA3sq]; change (xA3sq * g x).c2 = (g x).c0; simp
  · change ψ (xA3 • f x) = (g x).c1
    rw [heq xA3]; change (xA3 * g x).c2 = (g x).c1; simp
  · change ψ (f x) = (g x).c2
    rw [hψ_f]; rfl

/-- `A3` is self-injective as a right `A3`-module (since `A3` is commutative). -/
instance instInjectiveA3Right : Module.Injective A3ᵐᵒᵖ A3 := by
  refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
  let opHom : A3 →+* A3ᵐᵒᵖ :=
    { toFun := MulOpposite.op
      map_one' := rfl
      map_mul' := fun a b => by rw [← MulOpposite.op_mul, mul_comm]
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let mX : Module A3 X := Module.compHom X opHom
  let mY : Module A3 Y := Module.compHom Y opHom
  let fL : @LinearMap A3 A3 _ _ (RingHom.id A3) X Y _ _ mX mY :=
    { toFun := f
      map_add' := f.map_add'
      map_smul' := fun a x => f.map_smul' (MulOpposite.op a) x }
  let gL : @LinearMap A3 A3 _ _ (RingHom.id A3) X A3 _ _ mX inferInstance :=
    { toFun := g
      map_add' := g.map_add'
      map_smul' := fun a x => by
        have hg : g (MulOpposite.op a • x) = MulOpposite.op a • g x :=
          g.map_smul (MulOpposite.op a) x
        change g (MulOpposite.op a • x) = a * g x
        rw [hg]
        change g x * a = a * g x
        exact mul_comm _ _ }
  obtain ⟨hL, hhL⟩ := @Module.Injective.out A3 _ A3 _ _ instInjectiveA3Left X Y _ _ mX mY fL hf gL
  let h : Y →ₗ[A3ᵐᵒᵖ] A3 :=
    { toFun := hL
      map_add' := hL.map_add'
      map_smul' := fun a y => by
        rcases MulOpposite.op_surjective a with ⟨a0, rfl⟩
        have hh : hL (MulOpposite.op a0 • y) = a0 * hL y := hL.map_smul a0 y
        change hL (MulOpposite.op a0 • y) = hL y * a0
        rw [hh, mul_comm] }
  exact ⟨h, hhL⟩

/-! ### Part 2: The three standard `A3`-modules and Euler-characteristic obstruction -/

/-- Zero `A3`-module over `k2`. -/
def zeroMod : FinMod k2 A3 where
  carrier := PUnit
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

instance : Subsingleton zeroMod.carrier := inferInstanceAs (Subsingleton PUnit)

/-- Simple `A3`-module `M1 = A3 / (x)` of dimension 1. -/
structure M1Carrier where
  val : k2
  deriving DecidableEq

lemma M1Carrier.ext {u v : M1Carrier} (h : u.val = v.val) : u = v := by
  cases u; cases v; simp only at h; subst h; rfl

instance : Zero M1Carrier := ⟨⟨0⟩⟩
instance : Add M1Carrier := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg M1Carrier := ⟨fun u => u⟩
instance : Sub M1Carrier := ⟨fun u v => u + v⟩
instance : SMul k2 M1Carrier := ⟨fun c u => ⟨c * u.val⟩⟩
instance : SMul A3 M1Carrier := ⟨fun a u => ⟨a.c0 * u.val⟩⟩

@[simp] lemma M1Carrier.zero_val : (0 : M1Carrier).val = 0 := rfl
@[simp] lemma M1Carrier.add_val (u v : M1Carrier) : (u + v).val = u.val + v.val := rfl
@[simp] lemma M1Carrier.neg_val (u : M1Carrier) : (-u).val = u.val := rfl
@[simp] lemma M1Carrier.sub_val (u v : M1Carrier) : (u - v).val = u.val + v.val := rfl
@[simp] lemma M1Carrier.smul_k2_val (c : k2) (u : M1Carrier) : (c • u).val = c * u.val := rfl
@[simp] lemma M1Carrier.smul_A3_val (a : A3) (u : M1Carrier) : (a • u).val = a.c0 * u.val := rfl

instance : AddCommGroup M1Carrier where
  add := (· + ·)
  add_assoc u v w := by apply M1Carrier.ext; simp [add_assoc]
  zero := 0
  zero_add u := by apply M1Carrier.ext; simp
  add_zero u := by apply M1Carrier.ext; simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel u := by apply M1Carrier.ext; exact k2_add_self u.val
  add_comm u v := by apply M1Carrier.ext; simp [add_comm]

instance : Module k2 M1Carrier where
  one_smul u := by apply M1Carrier.ext; simp
  mul_smul c d u := by apply M1Carrier.ext; simp [mul_assoc]
  smul_zero c := by apply M1Carrier.ext; simp
  smul_add c u v := by apply M1Carrier.ext; simp [mul_add]
  add_smul c d u := by apply M1Carrier.ext; simp [add_mul]
  zero_smul u := by apply M1Carrier.ext; simp

instance : Module A3 M1Carrier where
  one_smul u := by apply M1Carrier.ext; simp
  mul_smul a b u := by apply M1Carrier.ext; simp [mul_assoc]
  smul_zero a := by apply M1Carrier.ext; simp
  smul_add a u v := by apply M1Carrier.ext; simp [mul_add]
  add_smul a b u := by apply M1Carrier.ext; simp [add_mul]
  zero_smul u := by apply M1Carrier.ext; simp

instance : IsScalarTower k2 A3 M1Carrier :=
  IsScalarTower.of_algebraMap_smul fun c u => by apply M1Carrier.ext; simp

def m1LinearEquiv : M1Carrier ≃ₗ[k2] k2 where
  toFun u := u.val
  invFun c := ⟨c⟩
  left_inv u := by cases u; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional k2 M1Carrier := m1LinearEquiv.symm.finiteDimensional

def M1 : FinMod k2 A3 where
  carrier := M1Carrier
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

def m1One : M1.carrier := (⟨1⟩ : M1Carrier)

/-- Uniserial `A3`-module `M2 = A3 / (x²)` of dimension 2. -/
structure M2Carrier where
  fst : k2
  snd : k2
  deriving DecidableEq

lemma M2Carrier.ext {u v : M2Carrier} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) : u = v := by
  cases u; cases v; simp only at h1 h2; subst h1; subst h2; rfl

instance : Zero M2Carrier := ⟨⟨0, 0⟩⟩
instance : Add M2Carrier := ⟨fun u v => ⟨u.fst + v.fst, u.snd + v.snd⟩⟩
instance : Neg M2Carrier := ⟨fun u => u⟩
instance : Sub M2Carrier := ⟨fun u v => u + v⟩
instance : SMul k2 M2Carrier := ⟨fun c u => ⟨c * u.fst, c * u.snd⟩⟩
instance : SMul A3 M2Carrier := ⟨fun a u => ⟨a.c0 * u.fst, a.c0 * u.snd + a.c1 * u.fst⟩⟩

@[simp] lemma M2Carrier.zero_fst : (0 : M2Carrier).fst = 0 := rfl
@[simp] lemma M2Carrier.zero_snd : (0 : M2Carrier).snd = 0 := rfl
@[simp] lemma M2Carrier.add_fst (u v : M2Carrier) : (u + v).fst = u.fst + v.fst := rfl
@[simp] lemma M2Carrier.add_snd (u v : M2Carrier) : (u + v).snd = u.snd + v.snd := rfl
@[simp] lemma M2Carrier.neg_fst (u : M2Carrier) : (-u).fst = u.fst := rfl
@[simp] lemma M2Carrier.neg_snd (u : M2Carrier) : (-u).snd = u.snd := rfl
@[simp] lemma M2Carrier.sub_fst (u v : M2Carrier) : (u - v).fst = u.fst + v.fst := rfl
@[simp] lemma M2Carrier.sub_snd (u v : M2Carrier) : (u - v).snd = u.snd + v.snd := rfl
@[simp] lemma M2Carrier.smul_k2_fst (c : k2) (u : M2Carrier) : (c • u).fst = c * u.fst := rfl
@[simp] lemma M2Carrier.smul_k2_snd (c : k2) (u : M2Carrier) : (c • u).snd = c * u.snd := rfl
@[simp] lemma M2Carrier.smul_A3_fst (a : A3) (u : M2Carrier) : (a • u).fst = a.c0 * u.fst := rfl
@[simp] lemma M2Carrier.smul_A3_snd (a : A3) (u : M2Carrier) :
    (a • u).snd = a.c0 * u.snd + a.c1 * u.fst := rfl

instance : AddCommGroup M2Carrier where
  add := (· + ·)
  add_assoc u v w := by apply M2Carrier.ext <;> simp [add_assoc]
  zero := 0
  zero_add u := by apply M2Carrier.ext <;> simp
  add_zero u := by apply M2Carrier.ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel u := by apply M2Carrier.ext <;> exact k2_add_self _
  add_comm u v := by apply M2Carrier.ext <;> simp [add_comm]

instance : Module k2 M2Carrier where
  one_smul u := by apply M2Carrier.ext <;> simp
  mul_smul c d u := by apply M2Carrier.ext <;> simp [mul_assoc]
  smul_zero c := by apply M2Carrier.ext <;> simp
  smul_add c u v := by apply M2Carrier.ext <;> simp [mul_add]
  add_smul c d u := by apply M2Carrier.ext <;> simp [add_mul]
  zero_smul u := by apply M2Carrier.ext <;> simp

instance : Module A3 M2Carrier where
  one_smul u := by apply M2Carrier.ext <;> simp
  mul_smul a b u := by apply M2Carrier.ext <;> simp <;> ring
  smul_zero a := by apply M2Carrier.ext <;> simp
  smul_add a u v := by apply M2Carrier.ext <;> simp <;> ring
  add_smul a b u := by apply M2Carrier.ext <;> simp <;> ring
  zero_smul u := by apply M2Carrier.ext <;> simp

instance : IsScalarTower k2 A3 M2Carrier :=
  IsScalarTower.of_algebraMap_smul fun c u => by apply M2Carrier.ext <;> simp

def m2LinearEquiv : M2Carrier ≃ₗ[k2] k2 × k2 where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv u := by cases u; rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional k2 M2Carrier := m2LinearEquiv.symm.finiteDimensional

def M2 : FinMod k2 A3 where
  carrier := M2Carrier
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

def m2E1 : M2.carrier := (⟨1, 0⟩ : M2Carrier)
def m2E2 : M2.carrier := (⟨0, 1⟩ : M2Carrier)

/-- Regular `A3`-module `M3 = A3` of dimension 3. -/
def M3 : FinMod k2 A3 where
  carrier := A3
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

/-- Bounded complex concentrated in a single degree `0`. -/
def singleComplex (M : FinMod k2 A3) : BComplex k2 A3 where
  obj n := if n = 0 then M else zeroMod
  d _ := 0
  d_comp_d _ _ := rfl
  lo := 0
  hi := 0
  zero_lt n h := by
    have hn : n ≠ 0 := by omega
    simp only [if_neg hn]
    change Subsingleton PUnit
    infer_instance
  zero_gt n h := by
    have hn : n ≠ 0 := by omega
    simp only [if_neg hn]
    change Subsingleton PUnit
    infer_instance

/-- Left multiplication by `xA3` as an `A3`-linear endomorphism of `M`. -/
def mulX (M : FinMod k2 A3) : M.carrier →ₗ[A3] M.carrier where
  toFun v := xA3 • v
  map_add' u v := smul_add xA3 u v
  map_smul' a v := by simp [smul_smul, mul_comm]

/-- Left multiplication by `xA3²` as an `A3`-linear endomorphism of `M`. -/
def mulX2 (M : FinMod k2 A3) : M.carrier →ₗ[A3] M.carrier where
  toFun v := xA3sq • v
  map_add' u v := smul_add xA3sq u v
  map_smul' a v := by simp [smul_smul, mul_comm]

/-- Right multiplication by `xA3` on a bimodule `N`, as a left `A3`-linear map. -/
def mulR (N : FinBimod k2 A3 A3) : N.carrier →ₗ[A3] N.carrier where
  toFun v := MulOpposite.op xA3 • v
  map_add' u v := smul_add _ u v
  map_smul' a v := (smul_comm a (MulOpposite.op xA3) v).symm

/-- Right multiplication by `xA3²` on a bimodule `N`, as a left `A3`-linear map. -/
def mulR2 (N : FinBimod k2 A3 A3) : N.carrier →ₗ[A3] N.carrier where
  toFun v := MulOpposite.op xA3sq • v
  map_add' u v := smul_add _ u v
  map_smul' a v := (smul_comm a (MulOpposite.op xA3sq) v).symm

lemma mulR2_eq_comp (N : FinBimod k2 A3 A3) (v : N.carrier) :
    mulR2 N v = mulR N (mulR N v) := by
  change MulOpposite.op xA3sq • v = MulOpposite.op xA3 • (MulOpposite.op xA3 • v)
  rw [smul_smul, ← MulOpposite.op_mul, xA3_mul_xA3]

lemma mulR_mulR2 (N : FinBimod k2 A3 A3) (v : N.carrier) :
    mulR N (mulR2 N v) = 0 := by
  change MulOpposite.op xA3 • (MulOpposite.op xA3sq • v) = 0
  rw [smul_smul, ← MulOpposite.op_mul, xA3sq_mul_xA3]
  exact zero_smul _ _

/-- Helper: `k2`-scalar multiplication commutes with `Submodule.Quotient.mk` on an `A3`-module. -/
lemma quot_mk_smul_k2 {M : Type} [AddCommGroup M] [Module k2 M] [Module A3 M]
    [IsScalarTower k2 A3 M] (S : Submodule A3 M) (c : k2) (m : M) :
    (Submodule.Quotient.mk (c • m) : M ⧸ S) = c • Submodule.Quotient.mk m := by
  rw [← algebraMap_smul A3 c m, ← algebraMap_smul A3 c (Submodule.Quotient.mk m)]
  rfl

/-- The three `k2`-dimension invariants `d₀(M) = dim M`, `d₁(M) = dim(xM)`, `d₂(M) = dim(x²M)`. -/
noncomputable def d0 (M : FinMod k2 A3) : ℤ := (Module.finrank k2 M.carrier : ℤ)
noncomputable def d1 (M : FinMod k2 A3) : ℤ :=
  (Module.finrank k2 ((mulX M).restrictScalars k2).range : ℤ)
noncomputable def d2 (M : FinMod k2 A3) : ℤ :=
  (Module.finrank k2 ((mulX2 M).restrictScalars k2).range : ℤ)

/-- Parity sign `(-1)^n` in `ℤ`. -/
def zsign (n : ℤ) : ℤ := if Even n then 1 else -1

lemma zsign_add_one (n : ℤ) : zsign (n + 1) = -zsign n := by
  unfold zsign
  by_cases h : Even n
  · have h1 : ¬ Even (n + 1) := by rcases h with ⟨r, rfl⟩; rintro ⟨s, hs⟩; omega
    simp [h, h1]
  · have h1 : Even (n + 1) := by
      rcases Int.even_or_odd n with he | ⟨r, rfl⟩
      · exact (h he).elim
      · exact ⟨r + 1, by omega⟩
    simp [h, h1]

noncomputable def chi (φ : FinMod k2 A3 → ℤ) (X : BComplex k2 A3) : ℤ :=
  ∑ n ∈ Finset.Icc X.lo X.hi, zsign n * φ (X.obj n)

noncomputable def chi0 (X : BComplex k2 A3) : ℤ := chi d0 X
noncomputable def chi1 (X : BComplex k2 A3) : ℤ := chi d1 X
noncomputable def chi2 (X : BComplex k2 A3) : ℤ := chi d2 X
noncomputable def chiA1 (X : BComplex k2 A3) : ℤ := chi0 X - 2 * chi1 X + chi2 X
noncomputable def chiA2 (X : BComplex k2 A3) : ℤ := chi1 X - 2 * chi2 X

lemma d0_subsingleton (M : FinMod k2 A3) [Subsingleton M.carrier] : d0 M = 0 := by
  unfold d0; simp [Module.finrank_zero_of_subsingleton]

lemma d1_subsingleton (M : FinMod k2 A3) [Subsingleton M.carrier] : d1 M = 0 := by
  unfold d1
  have : Subsingleton ((mulX M).restrictScalars k2).range :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  simp [Module.finrank_zero_of_subsingleton]

lemma d2_subsingleton (M : FinMod k2 A3) [Subsingleton M.carrier] : d2 M = 0 := by
  unfold d2
  have : Subsingleton ((mulX2 M).restrictScalars k2).range :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  simp [Module.finrank_zero_of_subsingleton]

lemma d0_congr {M N : FinMod k2 A3} (e : M.carrier ≃ₗ[A3] N.carrier) : d0 M = d0 N := by
  unfold d0; exact_mod_cast (e.restrictScalars k2).finrank_eq

lemma d1_congr {M N : FinMod k2 A3} (e : M.carrier ≃ₗ[A3] N.carrier) : d1 M = d1 N := by
  unfold d1
  let eR : ((mulX M).restrictScalars k2).range ≃ₗ[k2] ((mulX N).restrictScalars k2).range :=
    { toFun := fun v => ⟨e v.1, by
        rcases v.2 with ⟨x, hx⟩
        exact ⟨e x, by
          change xA3 • e x = e v.1
          rw [← hx]; exact (e.map_smul xA3 x).symm⟩⟩
      invFun := fun w => ⟨e.symm w.1, by
        rcases w.2 with ⟨y, hy⟩
        exact ⟨e.symm y, by
          change xA3 • e.symm y = e.symm w.1
          rw [← hy]; exact (e.symm.map_smul xA3 y).symm⟩⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun c v => Subtype.ext (by
        change e (c • v.1) = c • e v.1
        rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]) }
  exact_mod_cast eR.finrank_eq

lemma d2_congr {M N : FinMod k2 A3} (e : M.carrier ≃ₗ[A3] N.carrier) : d2 M = d2 N := by
  unfold d2
  let eR : ((mulX2 M).restrictScalars k2).range ≃ₗ[k2] ((mulX2 N).restrictScalars k2).range :=
    { toFun := fun v => ⟨e v.1, by
        rcases v.2 with ⟨x, hx⟩
        exact ⟨e x, by
          change xA3sq • e x = e v.1
          rw [← hx]; exact (e.map_smul xA3sq x).symm⟩⟩
      invFun := fun w => ⟨e.symm w.1, by
        rcases w.2 with ⟨y, hy⟩
        exact ⟨e.symm y, by
          change xA3sq • e.symm y = e.symm w.1
          rw [← hy]; exact (e.symm.map_smul xA3sq y).symm⟩⟩
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (e.apply_symm_apply w.1)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun c v => Subtype.ext (by
        change e (c • v.1) = c • e v.1
        rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]) }
  exact_mod_cast eR.finrank_eq

/-- Bounded cochain complex of finite-dimensional `k2`-vector spaces, used to prove homotopy
invariance of `chi0, chi1, chi2` uniformly. -/
structure K2Complex where
  obj : ℤ → Type
  addComm : ∀ n, AddCommGroup (obj n)
  modK : ∀ n, Module k2 (obj n)
  finDim : ∀ n, FiniteDimensional k2 (obj n)
  d : ∀ n, obj n →ₗ[k2] obj (n + 1)
  d_comp_d : ∀ n x, d (n + 1) (d n x) = 0
  lo : ℤ
  hi : ℤ
  zero_lt : ∀ n < lo, Subsingleton (obj n)
  zero_gt : ∀ n > hi, Subsingleton (obj n)

instance (V : K2Complex) (n : ℤ) : AddCommGroup (V.obj n) := V.addComm n
instance (V : K2Complex) (n : ℤ) : Module k2 (V.obj n) := V.modK n
instance (V : K2Complex) (n : ℤ) : FiniteDimensional k2 (V.obj n) := V.finDim n

/-- Coboundary submodule `B^n(V) = im(d^{n-1})` inside `ker(d^n)`. -/
def k2Coboundary (V : K2Complex) (n : ℤ) : Submodule k2 (V.d (n + 1)).ker :=
  ((V.d n).range).comap ((V.d (n + 1)).ker.subtype)

/-- Cohomology `H^{n+1}(V) = ker(d^{n+1}) / im(d^n)`. -/
abbrev k2Cohom (V : K2Complex) (n : ℤ) : Type :=
  (V.d (n + 1)).ker ⧸ k2Coboundary V n

lemma k2_finrank_eq_cohom_add_ranges (V : K2Complex) (n : ℤ) :
    (Module.finrank k2 (V.obj (n + 1)) : ℤ) =
    (Module.finrank k2 (k2Cohom V n) : ℤ) +
    (Module.finrank k2 (V.d n).range : ℤ) +
    (Module.finrank k2 (V.d (n + 1)).range : ℤ) := by
  have h1 : Module.finrank k2 (V.d (n + 1)).range + Module.finrank k2 (V.d (n + 1)).ker =
      Module.finrank k2 (V.obj (n + 1)) :=
    LinearMap.finrank_range_add_finrank_ker (V.d (n + 1))
  have h2 : Module.finrank k2 (k2Cohom V n) + Module.finrank k2 (k2Coboundary V n) =
      Module.finrank k2 (V.d (n + 1)).ker :=
    Submodule.finrank_quotient_add_finrank (k2Coboundary V n)
  have hle : (V.d n).range ≤ (V.d (n + 1)).ker := by
    rintro _ ⟨x, rfl⟩
    exact V.d_comp_d n x
  have h3 : Module.finrank k2 (k2Coboundary V n) = Module.finrank k2 (V.d n).range := by
    have he : (k2Coboundary V n) ≃ₗ[k2] (V.d n).range :=
      { toFun := fun z => ⟨z.1.1, z.2⟩
        invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact he.finrank_eq
  omega

lemma k2_euler_eq_cohom_sum (V : K2Complex) (a b : ℤ) (ha : a ≤ V.lo - 1) (hb : V.hi ≤ b) :
    ∑ m ∈ Finset.Icc a b, zsign m * (Module.finrank k2 (V.obj m) : ℤ) =
    ∑ n ∈ Finset.Icc (a - 1) (b - 1), zsign (n + 1) * (Module.finrank k2 (k2Cohom V n) : ℤ) := by
  have hshift :
      ∑ m ∈ Finset.Icc a b, zsign m * (Module.finrank k2 (V.obj m) : ℤ) =
      ∑ n ∈ Finset.Icc (a - 1) (b - 1),
        zsign (n + 1) * (Module.finrank k2 (V.obj (n + 1)) : ℤ) := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; omega
    · intro n hn; exact ⟨n + 1, by simp only [Finset.mem_Icc] at hn ⊢; omega, by omega⟩
    · intro m _; rw [sub_add_cancel]
  rw [hshift]
  have hstep : ∀ n : ℤ,
      zsign (n + 1) * (Module.finrank k2 (V.obj (n + 1)) : ℤ) =
      zsign (n + 1) * (Module.finrank k2 (k2Cohom V n) : ℤ) +
      (zsign (n + 1) * (Module.finrank k2 (V.d (n + 1)).range : ℤ) -
       zsign n * (Module.finrank k2 (V.d n).range : ℤ)) := fun n => by
    rw [k2_finrank_eq_cohom_add_ranges V n, zsign_add_one n]
    ring
  simp_rw [hstep]
  rw [Finset.sum_add_distrib]
  have htele :
      ∑ n ∈ Finset.Icc (a - 1) (b - 1),
        (zsign (n + 1) * (Module.finrank k2 (V.d (n + 1)).range : ℤ) -
         zsign n * (Module.finrank k2 (V.d n).range : ℤ)) = 0 := by
    let g : ℤ → ℤ := fun n => zsign n * (Module.finrank k2 (V.d n).range : ℤ)
    have hga : g (a - 1) = 0 := by
      have _ := V.zero_lt (a - 1) (by omega)
      have : Subsingleton (V.d (a - 1)).range :=
        ⟨fun u v => by
          rcases u with ⟨_, ⟨x, rfl⟩⟩; rcases v with ⟨_, ⟨y, rfl⟩⟩
          exact Subtype.ext (congrArg (V.d (a - 1)) (Subsingleton.elim x y))⟩
      simp [g, Module.finrank_zero_of_subsingleton]
    have hgb : g b = 0 := by
      have _ := V.zero_gt (b + 1) (by omega)
      have : Subsingleton (V.d b).range :=
        ⟨fun u v => Subtype.ext (Subsingleton.elim u.1 v.1)⟩
      simp [g, Module.finrank_zero_of_subsingleton]
    have hsum : ∀ k : ℕ, ∀ s : ℤ,
        ∑ i ∈ Finset.range k, (g (s + i + 1) - g (s + i)) = g (s + k) - g s := by
      intro k s
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have e : s + (k : ℤ) + 1 = s + ((k : ℤ) + 1) := by ring
        rw [e]; ring
    by_cases hab : a - 1 ≤ b - 1
    · have hk : ((b - a + 1).toNat : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
      have hbij :
          ∑ n ∈ Finset.Icc (a - 1) (b - 1), (g (n + 1) - g n) =
          ∑ i ∈ Finset.range (b - a + 1).toNat, (g ((a - 1) + i + 1) - g ((a - 1) + i)) := by
        refine Finset.sum_bij (fun n _ => (n - (a - 1)).toNat) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
          omega
        · intro n₁ hn₁ n₂ hn₂ h
          simp only [Finset.mem_Icc] at hn₁ hn₂
          omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          refine ⟨(a - 1) + i, ?_, by omega⟩
          simp only [Finset.mem_Icc]; omega
        · intro n hn
          simp only [Finset.mem_Icc] at hn
          have e : (a - 1) + ((n - (a - 1)).toNat : ℤ) = n := by omega
          rw [e]
      rw [hbij, hsum, hk]
      have eb : a - 1 + (b - a + 1) = b := by ring
      rw [eb, hgb, hga, sub_self]
    · have hemp : Finset.Icc (a - 1) (b - 1) = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty]
  rw [htele, add_zero]

lemma k2_cohom_equiv_of_homotopy (V W : K2Complex)
    (f : ∀ n, V.obj n →ₗ[k2] W.obj n)
    (hf : ∀ n x, W.d n (f n x) = f (n + 1) (V.d n x))
    (g : ∀ n, W.obj n →ₗ[k2] V.obj n)
    (hg : ∀ n y, V.d n (g n y) = g (n + 1) (W.d n y))
    (hV : ∀ n, V.obj (n + 1) →ₗ[k2] V.obj n)
    (hhV : ∀ n x, g (n + 1) (f (n + 1) x) - x = V.d n (hV n x) + hV (n + 1) (V.d (n + 1) x))
    (hW : ∀ n, W.obj (n + 1) →ₗ[k2] W.obj n)
    (hhW : ∀ n y, f (n + 1) (g (n + 1) y) - y = W.d n (hW n y) + hW (n + 1) (W.d (n + 1) y))
    (n : ℤ) :
    Nonempty (k2Cohom V n ≃ₗ[k2] k2Cohom W n) := by
  let fK : (V.d (n + 1)).ker →ₗ[k2] (W.d (n + 1)).ker :=
    { toFun := fun x => ⟨f (n + 1) x.1, by rw [LinearMap.mem_ker, hf, x.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let gK : (W.d (n + 1)).ker →ₗ[k2] (V.d (n + 1)).ker :=
    { toFun := fun y => ⟨g (n + 1) y.1, by rw [LinearMap.mem_ker, hg, y.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  have hfB : k2Coboundary V n ≤ (k2Coboundary W n).comap fK := by
    rintro x ⟨u, hu⟩
    have hu' : V.d n u = x.1 := hu
    exact ⟨f n u, by change W.d n (f n u) = f (n + 1) x.1; rw [hf, hu']⟩
  have hgB : k2Coboundary W n ≤ (k2Coboundary V n).comap gK := by
    rintro y ⟨v, hv⟩
    have hv' : W.d n v = y.1 := hv
    exact ⟨g n v, by change V.d n (g n v) = g (n + 1) y.1; rw [hg, hv']⟩
  let F : k2Cohom V n →ₗ[k2] k2Cohom W n := Submodule.mapQ _ _ fK hfB
  let G : k2Cohom W n →ₗ[k2] k2Cohom V n := Submodule.mapQ _ _ gK hgB
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_⟩
  · apply LinearMap.ext; intro y
    refine Submodule.Quotient.induction_on _ y fun y₀ => ?_
    change Submodule.Quotient.mk (fK (gK y₀)) = Submodule.Quotient.mk y₀
    rw [Submodule.Quotient.eq]
    refine ⟨hW n y₀.1, ?_⟩
    have h0 := hhW n y₀.1
    rw [y₀.2, map_zero, add_zero] at h0
    exact h0.symm
  · apply LinearMap.ext; intro x
    refine Submodule.Quotient.induction_on _ x fun x₀ => ?_
    change Submodule.Quotient.mk (gK (fK x₀)) = Submodule.Quotient.mk x₀
    rw [Submodule.Quotient.eq]
    refine ⟨hV n x₀.1, ?_⟩
    have h0 := hhV n x₀.1
    rw [x₀.2, map_zero, add_zero] at h0
    exact h0.symm

lemma k2_euler_eq_of_homotopy (V W : K2Complex)
    (f : ∀ n, V.obj n →ₗ[k2] W.obj n)
    (hf : ∀ n x, W.d n (f n x) = f (n + 1) (V.d n x))
    (g : ∀ n, W.obj n →ₗ[k2] V.obj n)
    (hg : ∀ n y, V.d n (g n y) = g (n + 1) (W.d n y))
    (hV : ∀ n, V.obj (n + 1) →ₗ[k2] V.obj n)
    (hhV : ∀ n x, g (n + 1) (f (n + 1) x) - x = V.d n (hV n x) + hV (n + 1) (V.d (n + 1) x))
    (hW : ∀ n, W.obj (n + 1) →ₗ[k2] W.obj n)
    (hhW : ∀ n y, f (n + 1) (g (n + 1) y) - y = W.d n (hW n y) + hW (n + 1) (W.d (n + 1) y)) :
    ∑ m ∈ Finset.Icc V.lo V.hi, zsign m * (Module.finrank k2 (V.obj m) : ℤ) =
    ∑ m ∈ Finset.Icc W.lo W.hi, zsign m * (Module.finrank k2 (W.obj m) : ℤ) := by
  let a := min (V.lo - 1) (W.lo - 1)
  let b := max V.hi W.hi
  have hV_ext :
      ∑ m ∈ Finset.Icc V.lo V.hi, zsign m * (Module.finrank k2 (V.obj m) : ℤ) =
      ∑ m ∈ Finset.Icc a b, zsign m * (Module.finrank k2 (V.obj m) : ℤ) := by
    refine Finset.sum_subset (fun m hm => ?_) (fun m _ hnot => ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have _ : Subsingleton (V.obj m) := by
        rcases hnot with hlt | hgt
        · exact V.zero_lt m hlt
        · exact V.zero_gt m hgt
      simp [Module.finrank_zero_of_subsingleton]
  have hW_ext :
      ∑ m ∈ Finset.Icc W.lo W.hi, zsign m * (Module.finrank k2 (W.obj m) : ℤ) =
      ∑ m ∈ Finset.Icc a b, zsign m * (Module.finrank k2 (W.obj m) : ℤ) := by
    refine Finset.sum_subset (fun m hm => ?_) (fun m _ hnot => ?_)
    · simp only [Finset.mem_Icc] at hm ⊢; omega
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have _ : Subsingleton (W.obj m) := by
        rcases hnot with hlt | hgt
        · exact W.zero_lt m hlt
        · exact W.zero_gt m hgt
      simp [Module.finrank_zero_of_subsingleton]
  rw [hV_ext, hW_ext, k2_euler_eq_cohom_sum V a b (by omega) (by omega),
    k2_euler_eq_cohom_sum W a b (by omega) (by omega)]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨e⟩ := k2_cohom_equiv_of_homotopy V W f hf g hg hV hhV hW hhW n
  rw [e.finrank_eq]

/-- Restrict a `BComplex k2 A3` to the `k2`-complex `a • X` (for `a = 1`, `xA3`, or `xA3sq`). -/
def smulSubComplex (a : A3) (X : BComplex k2 A3) : K2Complex where
  obj n := ((LinearMap.lsmul A3 (X.obj n).carrier a).restrictScalars k2).range
  addComm _ := inferInstance
  modK _ := inferInstance
  finDim _ := inferInstance
  d n :=
    { toFun := fun v => ⟨X.d n v.1, by
        rcases v.2 with ⟨u, hu⟩
        refine ⟨X.d n u, ?_⟩
        change a • X.d n u = X.d n v.1
        rw [← hu]
        exact ((X.d n).map_smul a u).symm⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun c v => Subtype.ext (by
        change X.d n (c • v.1) = c • X.d n v.1
        rw [← algebraMap_smul A3 c v.1, map_smul, algebraMap_smul]) }
  d_comp_d n v := Subtype.ext (X.d_comp_d n v.1)
  lo := X.lo
  hi := X.hi
  zero_lt n h := by
    have _ := X.zero_lt n h
    exact ⟨fun u v => Subtype.ext (Subsingleton.elim u.1 v.1)⟩
  zero_gt n h := by
    have _ := X.zero_gt n h
    exact ⟨fun u v => Subtype.ext (Subsingleton.elim u.1 v.1)⟩

lemma chi_smulSubComplex_eq_of_homotopyEquiv (a : A3) {X Y : BComplex k2 A3}
    (H : HomotopyEquiv X Y) :
    ∑ m ∈ Finset.Icc X.lo X.hi,
      zsign m * (Module.finrank k2 ((smulSubComplex a X).obj m) : ℤ) =
    ∑ m ∈ Finset.Icc Y.lo Y.hi,
      zsign m * (Module.finrank k2 ((smulSubComplex a Y).obj m) : ℤ) := by
  rcases H with ⟨f, g, ⟨hX, hhX⟩, ⟨hY, hhY⟩⟩
  refine k2_euler_eq_of_homotopy (smulSubComplex a X) (smulSubComplex a Y)
    (fun n =>
      { toFun := fun v => ⟨f.f n v.1, by
          rcases v.2 with ⟨u, hu⟩
          refine ⟨f.f n u, ?_⟩
          change a • f.f n u = f.f n v.1
          rw [← hu]; exact ((f.f n).map_smul a u).symm⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v => Subtype.ext (by
          change f.f n (c • v.1) = c • f.f n v.1
          rw [← algebraMap_smul A3 c v.1, map_smul, algebraMap_smul]) })
    (fun n v => Subtype.ext (f.comm n v.1))
    (fun n =>
      { toFun := fun v => ⟨g.f n v.1, by
          rcases v.2 with ⟨u, hu⟩
          refine ⟨g.f n u, ?_⟩
          change a • g.f n u = g.f n v.1
          rw [← hu]; exact ((g.f n).map_smul a u).symm⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v => Subtype.ext (by
          change g.f n (c • v.1) = c • g.f n v.1
          rw [← algebraMap_smul A3 c v.1, map_smul, algebraMap_smul]) })
    (fun n v => Subtype.ext (g.comm n v.1))
    (fun n =>
      { toFun := fun v => ⟨hX n v.1, by
          rcases v.2 with ⟨u, hu⟩
          refine ⟨hX n u, ?_⟩
          change a • hX n u = hX n v.1
          rw [← hu]; exact ((hX n).map_smul a u).symm⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v => Subtype.ext (by
          change hX n (c • v.1) = c • hX n v.1
          rw [← algebraMap_smul A3 c v.1, map_smul, algebraMap_smul]) })
    (fun n v => Subtype.ext (hhX n v.1))
    (fun n =>
      { toFun := fun v => ⟨hY n v.1, by
          rcases v.2 with ⟨u, hu⟩
          refine ⟨hY n u, ?_⟩
          change a • hY n u = hY n v.1
          rw [← hu]; exact ((hY n).map_smul a u).symm⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v => Subtype.ext (by
          change hY n (c • v.1) = c • hY n v.1
          rw [← algebraMap_smul A3 c v.1, map_smul, algebraMap_smul]) })
    (fun n v => Subtype.ext (hhY n v.1))

lemma chi_eq_of_homotopyEquiv {X Y : BComplex k2 A3} (H : HomotopyEquiv X Y) :
    chi0 X = chi0 Y ∧ chi1 X = chi1 Y ∧ chi2 X = chi2 Y := by
  have h0 : chi0 X = chi0 Y := by
    have h := chi_smulSubComplex_eq_of_homotopyEquiv (1 : A3) H
    have hrange : ∀ (Z : BComplex k2 A3) (m : ℤ),
        Module.finrank k2 ((smulSubComplex (1 : A3) Z).obj m) =
        Module.finrank k2 (Z.obj m).carrier := fun Z m => by
      have htop :
          ((LinearMap.lsmul A3 (Z.obj m).carrier (1 : A3)).restrictScalars k2).range = ⊤ := by
        ext v; exact ⟨fun _ => trivial, fun _ => ⟨v, one_smul A3 v⟩⟩
      change Module.finrank k2
        ((LinearMap.lsmul A3 (Z.obj m).carrier (1 : A3)).restrictScalars k2).range = _
      rw [htop]
      exact finrank_top k2 (Z.obj m).carrier
    simpa only [chi0, chi, d0, hrange] using h
  have h1 : chi1 X = chi1 Y := by
    have h := chi_smulSubComplex_eq_of_homotopyEquiv xA3 H
    exact h
  have h2 : chi2 X = chi2 Y := by
    have h := chi_smulSubComplex_eq_of_homotopyEquiv xA3sq H
    exact h
  exact ⟨h0, h1, h2⟩

lemma chiA_eq_of_homotopyEquiv {X Y : BComplex k2 A3} (H : HomotopyEquiv X Y) :
    chiA1 X = chiA1 Y ∧ chiA2 X = chiA2 Y := by
  rcases chi_eq_of_homotopyEquiv H with ⟨h0, h1, h2⟩
  exact ⟨by unfold chiA1; omega, by unfold chiA2; omega⟩

/-- Exactness of multiplication by `x` and `x²` on any projective left `A3`-module. -/
lemma projective_left_exact (N : FinMod k2 A3) [hP : Module.Projective A3 N.carrier] :
    (mulX N).ker = (mulX2 N).range ∧ (mulX2 N).ker = (mulX N).range := by
  obtain ⟨s, hs⟩ := hP.out
  constructor
  · ext v
    constructor
    · intro hv
      have hv' : xA3 • v = 0 := hv
      have hsv : xA3 • s v = 0 := by rw [← map_smul, hv', map_zero]
      let w0 : N.carrier →₀ A3 :=
        Finsupp.mapRange (fun a : A3 => (⟨a.c2, 0, 0⟩ : A3)) rfl (s v)
      have hw0 : xA3sq • w0 = s v := by
        ext u
        have hu : xA3 * (s v u) = 0 := by
          have h1 := DFunLike.congr_fun hsv u
          rw [Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h1
          exact h1
        have hc0 : (s v u).c0 = 0 := by
          have := congrArg A3.c1 hu; simpa using this
        have hc1 : (s v u).c1 = 0 := by
          have := congrArg A3.c2 hu; simpa using this
        rw [Finsupp.smul_apply, smul_eq_mul]
        change xA3sq * ⟨(s v u).c2, 0, 0⟩ = s v u
        apply A3.ext <;> simp [hc0, hc1]
      refine ⟨Finsupp.linearCombination A3 id w0, ?_⟩
      change xA3sq • Finsupp.linearCombination A3 id w0 = v
      rw [← map_smul, hw0]
      exact hs v
    · rintro ⟨u, rfl⟩
      change xA3 • (xA3sq • u) = 0
      rw [smul_smul, xA3_mul_xA3sq, zero_smul]
  · ext v
    constructor
    · intro hv
      have hv' : xA3sq • v = 0 := hv
      have hsv : xA3sq • s v = 0 := by rw [← map_smul, hv', map_zero]
      let w1 : N.carrier →₀ A3 :=
        Finsupp.mapRange (fun a : A3 => (⟨a.c1, a.c2, 0⟩ : A3)) rfl (s v)
      have hw1 : xA3 • w1 = s v := by
        ext u
        have hu : xA3sq * (s v u) = 0 := by
          have h1 := DFunLike.congr_fun hsv u
          rw [Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h1
          exact h1
        have hc0 : (s v u).c0 = 0 := by
          have := congrArg A3.c2 hu; simpa using this
        rw [Finsupp.smul_apply, smul_eq_mul]
        change xA3 * ⟨(s v u).c1, (s v u).c2, 0⟩ = s v u
        apply A3.ext <;> simp [hc0]
      refine ⟨Finsupp.linearCombination A3 id w1, ?_⟩
      change xA3 • Finsupp.linearCombination A3 id w1 = v
      rw [← map_smul, hw1]
      exact hs v
    · rintro ⟨u, rfl⟩
      change xA3sq • (xA3 • u) = 0
      rw [smul_smul, xA3sq_mul_xA3, zero_smul]

/-- Exactness of right multiplication by `x` and `x²` on any projective right `A3`-module. -/
lemma projective_right_exact (N : FinBimod k2 A3 A3) [hP : Module.Projective A3ᵐᵒᵖ N.carrier] :
    (mulR N).ker = (mulR2 N).range ∧ (mulR2 N).ker = (mulR N).range := by
  obtain ⟨s, hs⟩ := hP.out
  constructor
  · ext v
    constructor
    · intro hv
      have hv' : MulOpposite.op xA3 • v = 0 := hv
      have hsv : MulOpposite.op xA3 • s v = 0 := by rw [← map_smul, hv', map_zero]
      let w0 : N.carrier →₀ A3ᵐᵒᵖ :=
        Finsupp.mapRange (fun a : A3ᵐᵒᵖ => MulOpposite.op (⟨(MulOpposite.unop a).c2, 0, 0⟩ : A3))
          rfl (s v)
      have hw0 : MulOpposite.op xA3sq • w0 = s v := by
        ext u
        have hu : (MulOpposite.unop (s v u)) * xA3 = 0 := by
          have h1 := DFunLike.congr_fun hsv u
          rw [Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h1
          exact congrArg MulOpposite.unop h1
        have hc0 : (MulOpposite.unop (s v u)).c0 = 0 := by
          have := congrArg A3.c1 hu; simpa using this
        have hc1 : (MulOpposite.unop (s v u)).c1 = 0 := by
          have := congrArg A3.c2 hu; simpa using this
        apply MulOpposite.unop_injective
        rw [Finsupp.smul_apply, smul_eq_mul]
        change (⟨(MulOpposite.unop (s v u)).c2, 0, 0⟩ : A3) * xA3sq = MulOpposite.unop (s v u)
        apply A3.ext <;> simp [hc0, hc1]
      refine ⟨Finsupp.linearCombination A3ᵐᵒᵖ id w0, ?_⟩
      change MulOpposite.op xA3sq • Finsupp.linearCombination A3ᵐᵒᵖ id w0 = v
      rw [← map_smul, hw0]
      exact hs v
    · rintro ⟨u, rfl⟩
      exact mulR_mulR2 N u
  · ext v
    constructor
    · intro hv
      have hv' : MulOpposite.op xA3sq • v = 0 := hv
      have hsv : MulOpposite.op xA3sq • s v = 0 := by rw [← map_smul, hv', map_zero]
      let w1 : N.carrier →₀ A3ᵐᵒᵖ :=
        Finsupp.mapRange
          (fun a : A3ᵐᵒᵖ =>
            MulOpposite.op (⟨(MulOpposite.unop a).c1, (MulOpposite.unop a).c2, 0⟩ : A3))
          rfl (s v)
      have hw1 : MulOpposite.op xA3 • w1 = s v := by
        ext u
        have hu : (MulOpposite.unop (s v u)) * xA3sq = 0 := by
          have h1 := DFunLike.congr_fun hsv u
          rw [Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul] at h1
          exact congrArg MulOpposite.unop h1
        have hc0 : (MulOpposite.unop (s v u)).c0 = 0 := by
          have := congrArg A3.c2 hu; simpa using this
        apply MulOpposite.unop_injective
        rw [Finsupp.smul_apply, smul_eq_mul]
        change (⟨(MulOpposite.unop (s v u)).c1, (MulOpposite.unop (s v u)).c2, 0⟩ : A3) * xA3 =
          MulOpposite.unop (s v u)
        apply A3.ext <;> simp [hc0]
      refine ⟨Finsupp.linearCombination A3ᵐᵒᵖ id w1, ?_⟩
      change MulOpposite.op xA3 • Finsupp.linearCombination A3ᵐᵒᵖ id w1 = v
      rw [← map_smul, hw1]
      exact hs v
    · rintro ⟨u, rfl⟩
      change MulOpposite.op xA3sq • (MulOpposite.op xA3 • u) = 0
      rw [smul_smul, ← MulOpposite.op_mul, xA3_mul_xA3sq]
      exact zero_smul _ _

/-- `N ⊗_{A3} M1 ≃ₗ[A3] N / (N · x)`. -/
noncomputable def bimodTensorM1Equiv (N : FinBimod k2 A3 A3) :
    (bimodTensor N M1).carrier ≃ₗ[A3] N.carrier ⧸ (mulR N).range := by
  let qmk : N.carrier →ₗ[A3] N.carrier ⧸ (mulR N).range := Submodule.mkQ (mulR N).range
  let tmk : TensorProduct k2 N.carrier M1.carrier →ₗ[A3] (bimodTensor N M1).carrier :=
    Submodule.mkQ (bimodTensorRel N M1)
  let raw : TensorProduct k2 N.carrier M1.carrier →ₗ[k2] N.carrier ⧸ (mulR N).range :=
    TensorProduct.lift
      { toFun := fun n =>
          { toFun := fun (u : M1.carrier) => u.val • qmk n
            map_add' := fun u v => add_smul u.val v.val (qmk n)
            map_smul' := fun c u => by
              change (c * u.val) • qmk n = c • (u.val • qmk n)
              exact mul_smul c u.val (qmk n) }
        map_add' := fun n₁ n₂ => by
          apply LinearMap.ext; intro u
          change u.val • qmk (n₁ + n₂) = u.val • qmk n₁ + u.val • qmk n₂
          rw [map_add, smul_add]
        map_smul' := fun c n => by
          apply LinearMap.ext; intro u
          change u.val • qmk (c • n) = c • (u.val • qmk n)
          rw [← algebraMap_smul A3 c n, map_smul, algebraMap_smul, smul_comm] }
  have hraw_tmul : ∀ (n : N.carrier) (u : M1.carrier),
      raw (TensorProduct.tmul k2 n u) = u.val • qmk n := fun _ _ => rfl
  let rawA : TensorProduct k2 N.carrier M1.carrier →ₗ[A3] N.carrier ⧸ (mulR N).range :=
    { toFun := raw
      map_add' := raw.map_add'
      map_smul' := fun a t => by
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro n u
          change raw (TensorProduct.tmul k2 (a • n) u) = a • raw (TensorProduct.tmul k2 n u)
          rw [hraw_tmul, hraw_tmul, map_smul, ← algebraMap_smul A3 u.val,
            ← algebraMap_smul A3 u.val (qmk n), smul_smul, smul_smul, mul_comm]
        · intro u v hu hv; simp [map_add, smul_add, hu, hv] }
  have hker : bimodTensorRel N M1 ≤ rawA.ker := by
    refine Submodule.span_le.mpr fun t ht => ?_
    rcases ht with ⟨n, a, u, rfl⟩
    change raw (TensorProduct.tmul k2 (MulOpposite.op a • n) u -
      TensorProduct.tmul k2 n (a • u)) = 0
    rw [map_sub, hraw_tmul, hraw_tmul, sub_eq_zero]
    change u.val • qmk (MulOpposite.op a • n) = (a.c0 * u.val) • qmk n
    have ha : MulOpposite.op a • n - a.c0 • n ∈ (mulR N).range := by
      have hd : MulOpposite.op a = MulOpposite.op (a.c0 • (1 : A3)) +
          MulOpposite.op (a.c1 • (1 : A3) + a.c2 • xA3) * MulOpposite.op xA3 := by
        apply MulOpposite.unop_injective
        change a = a.c0 • (1 : A3) + xA3 * (a.c1 • (1 : A3) + a.c2 • xA3)
        apply A3.ext <;> simp
      rw [hd, add_smul, add_sub_assoc]
      have h0 : MulOpposite.op (a.c0 • (1 : A3)) • n = a.c0 • n := by
        rw [Algebra.smul_def, mul_one]
        exact algebraMap_smul A3ᵐᵒᵖ a.c0 n
      rw [h0]
      have hsub : a.c0 • n + ((MulOpposite.op (a.c1 • (1 : A3) + a.c2 • xA3) *
          MulOpposite.op xA3) • n - a.c0 • n) =
          (MulOpposite.op (a.c1 • (1 : A3) + a.c2 • xA3) * MulOpposite.op xA3) • n := by abel
      rw [hsub]
      refine ⟨MulOpposite.op (a.c1 • (1 : A3) + a.c2 • xA3) • n, ?_⟩
      change MulOpposite.op xA3 • (MulOpposite.op (a.c1 • (1 : A3) + a.c2 • xA3) • n) = _
      rw [smul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_comm]
    have hq : qmk (MulOpposite.op a • n) = qmk (a.c0 • n) := by
      change Submodule.Quotient.mk (MulOpposite.op a • n) = Submodule.Quotient.mk (a.c0 • n)
      rw [Submodule.Quotient.eq]; exact ha
    rw [hq, ← algebraMap_smul A3 a.c0 n, map_smul, algebraMap_smul, smul_smul, mul_comm]
  let fwd : (bimodTensor N M1).carrier →ₗ[A3] N.carrier ⧸ (mulR N).range :=
    Submodule.liftQ (bimodTensorRel N M1) rawA hker
  let bwdRaw : N.carrier →ₗ[A3] (bimodTensor N M1).carrier :=
    { toFun := fun n => tmk (TensorProduct.tmul k2 n m1One)
      map_add' := fun n₁ n₂ => by
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun _ _ => rfl }
  have hbwd_ker : (mulR N).range ≤ bwdRaw.ker := by
    rintro _ ⟨n, rfl⟩
    change (Submodule.Quotient.mk
      (TensorProduct.tmul k2 (MulOpposite.op xA3 • n) m1One) : (bimodTensor N M1).carrier) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hrel : TensorProduct.tmul k2 (MulOpposite.op xA3 • n) m1One -
        TensorProduct.tmul k2 n (xA3 • m1One) ∈ bimodTensorRel N M1 :=
      Submodule.subset_span ⟨n, xA3, m1One, rfl⟩
    have hx1 : xA3 • m1One = (0 : M1.carrier) := by
      apply M1Carrier.ext; rfl
    rw [hx1, TensorProduct.tmul_zero, sub_zero] at hrel
    exact hrel
  let bwd : N.carrier ⧸ (mulR N).range →ₗ[A3] (bimodTensor N M1).carrier :=
    Submodule.liftQ (mulR N).range bwdRaw hbwd_ker
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on _ q fun n => ?_
    change fwd (bwd (qmk n)) = qmk n
    have hb : bwd (qmk n) = tmk (TensorProduct.tmul k2 n m1One) := rfl
    rw [hb]
    change raw (TensorProduct.tmul k2 n m1One) = qmk n
    rw [hraw_tmul]
    exact one_smul k2 (qmk n)
  · apply LinearMap.ext; intro z
    refine Submodule.Quotient.induction_on _ z fun t => ?_
    change bwd (fwd (tmk t)) = tmk t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · rw [map_zero, map_zero, map_zero]
    · intro n u
      have hf : fwd (tmk (TensorProduct.tmul k2 n u)) = u.val • qmk n := rfl
      rw [hf, ← algebraMap_smul A3 u.val, map_smul, algebraMap_smul]
      have hb : bwd (qmk n) = tmk (TensorProduct.tmul k2 n m1One) := rfl
      rw [hb, ← algebraMap_smul A3 u.val, ← map_smul, algebraMap_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      have hu : u.val • m1One = u := by
        apply M1Carrier.ext; change u.val * 1 = u.val; exact mul_one _
      rw [hu]
    · intro u v hu hv
      rw [map_add, map_add, map_add, hu, hv]

/-- `N ⊗_{A3} M2 ≃ₗ[A3] N / (N · x²)`. -/
noncomputable def bimodTensorM2Equiv (N : FinBimod k2 A3 A3) :
    (bimodTensor N M2).carrier ≃ₗ[A3] N.carrier ⧸ (mulR2 N).range := by
  let qmk : N.carrier →ₗ[A3] N.carrier ⧸ (mulR2 N).range := Submodule.mkQ (mulR2 N).range
  let tmk : TensorProduct k2 N.carrier M2.carrier →ₗ[A3] (bimodTensor N M2).carrier :=
    Submodule.mkQ (bimodTensorRel N M2)
  let raw : TensorProduct k2 N.carrier M2.carrier →ₗ[k2] N.carrier ⧸ (mulR2 N).range :=
    TensorProduct.lift
      { toFun := fun n =>
          { toFun := fun (p : M2.carrier) => p.fst • qmk n + p.snd • qmk (mulR N n)
            map_add' := fun p q => by
              change (p.fst + q.fst) • qmk n + (p.snd + q.snd) • qmk (mulR N n) =
                (p.fst • qmk n + p.snd • qmk (mulR N n)) +
                (q.fst • qmk n + q.snd • qmk (mulR N n))
              rw [add_smul, add_smul]; abel
            map_smul' := fun c p => by
              change (c * p.fst) • qmk n + (c * p.snd) • qmk (mulR N n) =
                c • (p.fst • qmk n + p.snd • qmk (mulR N n))
              rw [smul_add, mul_smul, mul_smul] }
        map_add' := fun n₁ n₂ => by
          apply LinearMap.ext; intro p
          change p.fst • qmk (n₁ + n₂) + p.snd • qmk (mulR N (n₁ + n₂)) =
            (p.fst • qmk n₁ + p.snd • qmk (mulR N n₁)) +
            (p.fst • qmk n₂ + p.snd • qmk (mulR N n₂))
          rw [map_add, map_add, map_add, smul_add, smul_add]; abel
        map_smul' := fun c n => by
          apply LinearMap.ext; intro p
          change p.fst • qmk (c • n) + p.snd • qmk (mulR N (c • n)) =
            c • (p.fst • qmk n + p.snd • qmk (mulR N n))
          have h1 : mulR N (c • n) = c • mulR N n := by
            rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
          have hq : ∀ m : N.carrier, qmk (c • m) = c • qmk m := fun m => by
            rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
          rw [h1, hq, hq, smul_add, smul_comm p.fst c, smul_comm p.snd c] }
  have hraw_tmul : ∀ (n : N.carrier) (p : M2.carrier),
      raw (TensorProduct.tmul k2 n p) = p.fst • qmk n + p.snd • qmk (mulR N n) := fun _ _ => rfl
  let rawA : TensorProduct k2 N.carrier M2.carrier →ₗ[A3] N.carrier ⧸ (mulR2 N).range :=
    { toFun := raw
      map_add' := raw.map_add'
      map_smul' := fun a t => by
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · simp
        · intro n p
          change raw (TensorProduct.tmul k2 (a • n) p) = a • raw (TensorProduct.tmul k2 n p)
          rw [hraw_tmul, hraw_tmul, map_smul, map_smul, map_smul, smul_add,
            ← algebraMap_smul A3 p.fst, ← algebraMap_smul A3 p.snd,
            ← algebraMap_smul A3 p.fst (qmk n), ← algebraMap_smul A3 p.snd (qmk (mulR N n)),
            smul_smul, smul_smul, smul_smul, smul_smul, mul_comm a, mul_comm a]
        · intro u v hu hv; simp [map_add, smul_add, hu, hv] }
  have hker : bimodTensorRel N M2 ≤ rawA.ker := by
    refine Submodule.span_le.mpr fun t ht => ?_
    rcases ht with ⟨n, a, p, rfl⟩
    change raw (TensorProduct.tmul k2 (MulOpposite.op a • n) p -
      TensorProduct.tmul k2 n (a • p)) = 0
    rw [map_sub, hraw_tmul, hraw_tmul, sub_eq_zero]
    change p.fst • qmk (MulOpposite.op a • n) + p.snd • qmk (mulR N (MulOpposite.op a • n)) =
      (a.c0 * p.fst) • qmk n + (a.c0 * p.snd + a.c1 * p.fst) • qmk (mulR N n)
    have hq_k2 : ∀ (c : k2) (m : N.carrier), qmk (c • m) = c • qmk m := fun c m => by
      rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
    have h1 : qmk (MulOpposite.op a • n) = a.c0 • qmk n + a.c1 • qmk (mulR N n) := by
      rw [← hq_k2, ← hq_k2, ← map_add]
      change (Submodule.Quotient.mk (MulOpposite.op a • n) : N.carrier ⧸ (mulR2 N).range) =
        Submodule.Quotient.mk (a.c0 • n + a.c1 • mulR N n)
      rw [Submodule.Quotient.eq]
      have hd : MulOpposite.op a • n =
          a.c0 • n + a.c1 • mulR N n + a.c2 • mulR2 N n := by
        have ha : a = a.c0 • (1 : A3) + a.c1 • xA3 + a.c2 • xA3sq := a3_decomp a
        conv_lhs => rw [ha]
        simp only [MulOpposite.op_add, add_smul]
        have hc0 : MulOpposite.op (a.c0 • (1 : A3)) • n = a.c0 • n := by
          rw [Algebra.smul_def, mul_one]
          exact algebraMap_smul A3ᵐᵒᵖ a.c0 n
        have hc1 : MulOpposite.op (a.c1 • xA3) • n = a.c1 • mulR N n := by
          rw [Algebra.smul_def, MulOpposite.op_mul]
          change (MulOpposite.op xA3 * algebraMap k2 A3ᵐᵒᵖ a.c1) • n = _
          rw [mul_smul, algebraMap_smul A3ᵐᵒᵖ a.c1 n]
          change mulR N (a.c1 • n) = a.c1 • mulR N n
          rw [← algebraMap_smul A3 a.c1, map_smul, algebraMap_smul]
        have hc2 : MulOpposite.op (a.c2 • xA3sq) • n = a.c2 • mulR2 N n := by
          rw [Algebra.smul_def, MulOpposite.op_mul]
          change (MulOpposite.op xA3sq * algebraMap k2 A3ᵐᵒᵖ a.c2) • n = _
          rw [mul_smul, algebraMap_smul A3ᵐᵒᵖ a.c2 n]
          change mulR2 N (a.c2 • n) = a.c2 • mulR2 N n
          rw [← algebraMap_smul A3 a.c2, map_smul, algebraMap_smul]
        rw [hc0, hc1, hc2]
      rw [hd, add_sub_cancel_left]
      refine ⟨a.c2 • n, ?_⟩
      rw [← algebraMap_smul A3 a.c2, map_smul, algebraMap_smul]
    have h2 : qmk (mulR N (MulOpposite.op a • n)) = a.c0 • qmk (mulR N n) := by
      rw [← hq_k2]
      change (Submodule.Quotient.mk (mulR N (MulOpposite.op a • n)) :
        N.carrier ⧸ (mulR2 N).range) = Submodule.Quotient.mk (a.c0 • mulR N n)
      rw [Submodule.Quotient.eq]
      have hd : mulR N (MulOpposite.op a • n) =
          a.c0 • mulR N n + a.c1 • mulR2 N n := by
        have ha : a * xA3 = a.c0 • xA3 + a.c1 • xA3sq := by apply A3.ext <;> simp
        change MulOpposite.op xA3 • (MulOpposite.op a • n) = _
        rw [smul_smul, ← MulOpposite.op_mul, ha, MulOpposite.op_add, add_smul]
        have hc0 : MulOpposite.op (a.c0 • xA3) • n = a.c0 • mulR N n := by
          rw [Algebra.smul_def, MulOpposite.op_mul]
          change (MulOpposite.op xA3 * algebraMap k2 A3ᵐᵒᵖ a.c0) • n = _
          rw [mul_smul, algebraMap_smul A3ᵐᵒᵖ a.c0 n]
          change mulR N (a.c0 • n) = a.c0 • mulR N n
          rw [← algebraMap_smul A3 a.c0, map_smul, algebraMap_smul]
        have hc1 : MulOpposite.op (a.c1 • xA3sq) • n = a.c1 • mulR2 N n := by
          rw [Algebra.smul_def, MulOpposite.op_mul]
          change (MulOpposite.op xA3sq * algebraMap k2 A3ᵐᵒᵖ a.c1) • n = _
          rw [mul_smul, algebraMap_smul A3ᵐᵒᵖ a.c1 n]
          change mulR2 N (a.c1 • n) = a.c1 • mulR2 N n
          rw [← algebraMap_smul A3 a.c1, map_smul, algebraMap_smul]
        rw [hc0, hc1]
      rw [hd, add_sub_cancel_left]
      refine ⟨a.c1 • n, ?_⟩
      rw [← algebraMap_smul A3 a.c1, map_smul, algebraMap_smul]
    rw [h1, h2, smul_add, smul_smul, smul_smul, smul_smul, add_smul, mul_comm p.fst a.c0,
      mul_comm p.fst a.c1, mul_comm p.snd a.c0]
    abel
  let fwd : (bimodTensor N M2).carrier →ₗ[A3] N.carrier ⧸ (mulR2 N).range :=
    Submodule.liftQ (bimodTensorRel N M2) rawA hker
  let bwdRaw : N.carrier →ₗ[A3] (bimodTensor N M2).carrier :=
    { toFun := fun n => tmk (TensorProduct.tmul k2 n m2E1)
      map_add' := fun n₁ n₂ => by
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun _ _ => rfl }
  have hbwd_ker : (mulR2 N).range ≤ bwdRaw.ker := by
    rintro _ ⟨n, rfl⟩
    change (Submodule.Quotient.mk
      (TensorProduct.tmul k2 (MulOpposite.op xA3sq • n) m2E1) : (bimodTensor N M2).carrier) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hrel : TensorProduct.tmul k2 (MulOpposite.op xA3sq • n) m2E1 -
        TensorProduct.tmul k2 n (xA3sq • m2E1) ∈ bimodTensorRel N M2 :=
      Submodule.subset_span ⟨n, xA3sq, m2E1, rfl⟩
    have hx : xA3sq • m2E1 = (0 : M2.carrier) := by
      apply M2Carrier.ext <;> rfl
    rw [hx, TensorProduct.tmul_zero, sub_zero] at hrel
    exact hrel
  let bwd : N.carrier ⧸ (mulR2 N).range →ₗ[A3] (bimodTensor N M2).carrier :=
    Submodule.liftQ (mulR2 N).range bwdRaw hbwd_ker
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro q
    refine Submodule.Quotient.induction_on _ q fun n => ?_
    change fwd (bwd (qmk n)) = qmk n
    have hb : bwd (qmk n) = tmk (TensorProduct.tmul k2 n m2E1) := rfl
    rw [hb]
    change raw (TensorProduct.tmul k2 n m2E1) = qmk n
    rw [hraw_tmul]
    change (1 : k2) • qmk n + (0 : k2) • qmk (mulR N n) = qmk n
    simp
  · apply LinearMap.ext; intro z
    refine Submodule.Quotient.induction_on _ z fun t => ?_
    change bwd (fwd (tmk t)) = tmk t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · rw [map_zero, map_zero, map_zero]
    · intro n p
      have hf : fwd (tmk (TensorProduct.tmul k2 n p)) =
          p.fst • qmk n + p.snd • qmk (mulR N n) := rfl
      rw [hf, map_add, ← algebraMap_smul A3 p.fst, ← algebraMap_smul A3 p.snd,
        map_smul, map_smul, algebraMap_smul, algebraMap_smul]
      have hb1 : bwd (qmk n) = tmk (TensorProduct.tmul k2 n m2E1) := rfl
      have hb2 : bwd (qmk (mulR N n)) =
          tmk (TensorProduct.tmul k2 (MulOpposite.op xA3 • n) m2E1) := rfl
      rw [hb1, hb2]
      have hbal : tmk (TensorProduct.tmul k2 (MulOpposite.op xA3 • n) m2E1) =
          tmk (TensorProduct.tmul k2 n m2E2) := by
        change (Submodule.Quotient.mk (TensorProduct.tmul k2 (MulOpposite.op xA3 • n) m2E1) :
          (bimodTensor N M2).carrier) =
          Submodule.Quotient.mk (TensorProduct.tmul k2 n m2E2)
        rw [Submodule.Quotient.eq]
        have hx : xA3 • m2E1 = m2E2 := by apply M2Carrier.ext <;> rfl
        rw [← hx]
        exact Submodule.subset_span ⟨n, xA3, m2E1, rfl⟩
      rw [hbal, ← algebraMap_smul A3 p.fst, ← algebraMap_smul A3 p.snd,
        ← map_smul, ← map_smul, algebraMap_smul, algebraMap_smul, ← map_add,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
      have hp : p.fst • m2E1 + p.snd • m2E2 = p := by
        apply M2Carrier.ext
        · change p.fst * 1 + p.snd * 0 = p.fst; simp
        · change p.fst * 0 + p.snd * 1 = p.snd; simp
      rw [hp]
    · intro u v hu hv
      rw [map_add, map_add, map_add, hu, hv]

/-- Core single-bimodule obstruction: for any `A3-A3`-bimodule `N` that is projective on both
sides, `a₁(N ⊗_{A3} M2) = a₂(N ⊗_{A3} M1)`. -/
lemma bimod_tensor_symmetry (N : FinBimod k2 A3 A3)
    [hL : Module.Projective A3 N.carrier] [hR : Module.Projective A3ᵐᵒᵖ N.carrier] :
    d0 (bimodTensor N M2) - 2 * d1 (bimodTensor N M2) + d2 (bimodTensor N M2) =
    d1 (bimodTensor N M1) - 2 * d2 (bimodTensor N M1) := by
  let NMod : FinMod k2 A3 := ⟨N.carrier, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩
  have ⟨hL1, hL2⟩ := projective_left_exact NMod
  have ⟨_, hR2⟩ := projective_right_exact N
  let W : Submodule A3 N.carrier := (mulR2 N).range
  have hWfin : FiniteDimensional k2 ↥W :=
    inferInstanceAs (FiniteDimensional k2 ↥(W.restrictScalars k2))
  let WMod : FinMod k2 A3 := ⟨W, inferInstance, inferInstance, inferInstance,
    inferInstance, hWfin⟩
  let QMod : FinMod k2 A3 := ⟨N.carrier ⧸ W, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩
  have eM1 : (bimodTensor N M1).carrier ≃ₗ[A3] WMod.carrier := by
    have e1 := bimodTensorM1Equiv N
    have e2 : (N.carrier ⧸ (mulR N).range) ≃ₗ[A3] WMod.carrier :=
      (Submodule.quotEquivOfEq (mulR N).range (mulR2 N).ker hR2.symm).trans
        (mulR2 N).quotKerEquivRange
    exact e1.trans e2
  have eM2 : (bimodTensor N M2).carrier ≃ₗ[A3] QMod.carrier :=
    bimodTensorM2Equiv N
  rw [d0_congr eM2, d1_congr eM2, d2_congr eM2, d1_congr eM1, d2_congr eM1]
  have hN1 : d1 NMod + d2 NMod = d0 NMod := by
    have h := LinearMap.finrank_range_add_finrank_ker ((mulX NMod).restrictScalars k2)
    have hk : ((mulX NMod).restrictScalars k2).ker = ((mulX2 NMod).restrictScalars k2).range := by
      ext v; exact SetLike.ext_iff.mp hL1 v
    rw [hk] at h
    unfold d0 d1 d2; omega
  have hN3 : d1 NMod = 2 * d2 NMod := by
    let f12 : ((mulX NMod).restrictScalars k2).range →ₗ[k2]
        ((mulX2 NMod).restrictScalars k2).range :=
      { toFun := fun v => ⟨xA3 • v.1, by
          rcases v.2 with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          change xA3sq • u = xA3 • v.1
          rw [← hu]; change xA3sq • u = xA3 • (xA3 • u)
          rw [smul_smul, xA3_mul_xA3]⟩
        map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
        map_smul' := fun c v => Subtype.ext (by
          change xA3 • (c • v.1) = c • (xA3 • v.1)
          rw [← algebraMap_smul A3 c v.1, ← algebraMap_smul A3 c (xA3 • v.1),
            smul_smul, smul_smul, mul_comm]) }
    have hsurj : f12.range = ⊤ := by
      ext v; refine ⟨fun _ => trivial, fun _ => ?_⟩
      rcases v.2 with ⟨u, hu⟩
      refine ⟨⟨xA3 • u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
      change xA3 • (xA3 • u) = v.1
      rw [smul_smul, xA3_mul_xA3]; exact hu
    have hker_eq : Module.finrank k2 f12.ker =
        Module.finrank k2 ((mulX2 NMod).restrictScalars k2).range := by
      have he : f12.ker ≃ₗ[k2] ((mulX2 NMod).restrictScalars k2).range :=
        { toFun := fun v => ⟨v.1.1, by
            have hv : xA3 • v.1.1 = 0 := congrArg Subtype.val v.2
            exact (SetLike.ext_iff.mp hL1 v.1.1).mp hv⟩
          invFun := fun u => ⟨⟨u.1, by
            rcases u.2 with ⟨w, hw⟩
            refine ⟨xA3 • w, ?_⟩
            change xA3 • (xA3 • w) = u.1
            rw [smul_smul, xA3_mul_xA3]; exact hw⟩,
            Subtype.ext (by
              rcases u.2 with ⟨w, hw⟩
              change xA3 • u.1 = 0
              rw [← hw]; change xA3 • (xA3sq • w) = 0
              rw [smul_smul, xA3_mul_xA3sq, zero_smul])⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact he.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker f12
    rw [hsurj, finrank_top, hker_eq] at hrn
    unfold d1 d2; omega
  have hQ0 : d0 QMod + d0 WMod = d0 NMod := by
    have h := Submodule.finrank_quotient_add_finrank (W.restrictScalars k2)
    unfold d0; exact_mod_cast h
  have hQ1 : d1 QMod + (d0 WMod - d2 WMod) = d1 NMod := by
    let p1 : ((mulX NMod).restrictScalars k2).range →ₗ[k2]
        ((mulX QMod).restrictScalars k2).range :=
      { toFun := fun v => ⟨Submodule.Quotient.mk v.1, by
          rcases v.2 with ⟨u, hu⟩
          refine ⟨Submodule.Quotient.mk u, ?_⟩
          change Submodule.Quotient.mk (xA3 • u) = Submodule.Quotient.mk v.1
          rw [← hu]; rfl⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun c v => Subtype.ext (quot_mk_smul_k2 W c v.1) }
    have hp1_surj : p1.range = ⊤ := by
      ext q; refine ⟨fun _ => trivial, fun _ => ?_⟩
      rcases q.2 with ⟨u, hu⟩
      revert hu
      refine Submodule.Quotient.induction_on _ u fun u0 hu0 => ?_
      refine ⟨⟨xA3 • u0, ⟨u0, rfl⟩⟩, Subtype.ext hu0⟩
    have hp1_ker : Module.finrank k2 p1.ker =
        Module.finrank k2 ((mulX2 WMod).restrictScalars k2).ker := by
      have he : p1.ker ≃ₗ[k2] ((mulX2 WMod).restrictScalars k2).ker :=
        { toFun := fun v =>
            have hW : v.1.1 ∈ W :=
              (Submodule.Quotient.mk_eq_zero W).mp (congrArg Subtype.val v.2)
            ⟨⟨v.1.1, hW⟩, Subtype.ext (by
              exact (SetLike.ext_iff.mp hL2 v.1.1).mpr v.1.2)⟩
          invFun := fun w =>
            ⟨⟨w.1.1, (SetLike.ext_iff.mp hL2 w.1.1).mp (congrArg Subtype.val w.2)⟩,
              Subtype.ext ((Submodule.Quotient.mk_eq_zero W).mpr w.1.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact he.finrank_eq
    have hrn1 := LinearMap.finrank_range_add_finrank_ker p1
    rw [hp1_surj, finrank_top, hp1_ker] at hrn1
    have hrnW := LinearMap.finrank_range_add_finrank_ker ((mulX2 WMod).restrictScalars k2)
    unfold d0 d1 d2 at *
    omega
  have hQ2 : d2 QMod + (d0 WMod - d1 WMod) = d2 NMod := by
    let p2 : ((mulX2 NMod).restrictScalars k2).range →ₗ[k2]
        ((mulX2 QMod).restrictScalars k2).range :=
      { toFun := fun v => ⟨Submodule.Quotient.mk v.1, by
          rcases v.2 with ⟨u, hu⟩
          refine ⟨Submodule.Quotient.mk u, ?_⟩
          change Submodule.Quotient.mk (xA3sq • u) = Submodule.Quotient.mk v.1
          rw [← hu]; rfl⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun c v => Subtype.ext (quot_mk_smul_k2 W c v.1) }
    have hp2_surj : p2.range = ⊤ := by
      ext q; refine ⟨fun _ => trivial, fun _ => ?_⟩
      rcases q.2 with ⟨u, hu⟩
      revert hu
      refine Submodule.Quotient.induction_on _ u fun u0 hu0 => ?_
      refine ⟨⟨xA3sq • u0, ⟨u0, rfl⟩⟩, Subtype.ext hu0⟩
    have hp2_ker : Module.finrank k2 p2.ker =
        Module.finrank k2 ((mulX WMod).restrictScalars k2).ker := by
      have he : p2.ker ≃ₗ[k2] ((mulX WMod).restrictScalars k2).ker :=
        { toFun := fun v =>
            have hW : v.1.1 ∈ W :=
              (Submodule.Quotient.mk_eq_zero W).mp (congrArg Subtype.val v.2)
            ⟨⟨v.1.1, hW⟩, Subtype.ext (by
              exact (SetLike.ext_iff.mp hL1 v.1.1).mpr v.1.2)⟩
          invFun := fun w =>
            ⟨⟨w.1.1, (SetLike.ext_iff.mp hL1 w.1.1).mp (congrArg Subtype.val w.2)⟩,
              Subtype.ext ((Submodule.Quotient.mk_eq_zero W).mpr w.1.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact he.finrank_eq
    have hrn2 := LinearMap.finrank_range_add_finrank_ker p2
    rw [hp2_surj, finrank_top, hp2_ker] at hrn2
    have hrnW := LinearMap.finrank_range_add_finrank_ker ((mulX WMod).restrictScalars k2)
    unfold d0 d1 d2 at *
    omega
  omega

/-- Linear equivalence induced by an equality of `FinMod` objects. -/
def finModEqEquiv {M N : FinMod k2 A3} (h : M = N) : M.carrier ≃ₗ[A3] N.carrier :=
  h ▸ LinearEquiv.refl A3 M.carrier

/-- For any bounded complex `T` of left- and right-projective `A3-A3`-bimodules and any
complexes `Z1 ≅ T ⊗ M1`, `Z2 ≅ T ⊗ M2`, we have `chiA1 Z2 = chiA2 Z1`. -/
lemma tensor_single_symmetry (T : BimodComplex k2 A3 A3)
    (hproj : ∀ p : ℤ, Module.Projective A3 (T.obj p).carrier ∧
      Module.Projective A3ᵐᵒᵖ (T.obj p).carrier)
    {Z1 Z2 : BComplex k2 A3}
    (hZ1 : IsTensorComplex T (singleComplex M1) Z1)
    (hZ2 : IsTensorComplex T (singleComplex M2) Z2) :
    chiA1 Z2 = chiA2 Z1 := by
  have hsingle_eval : ∀ (M : FinMod k2 A3) (Z : BComplex k2 A3),
      IsTensorComplex T (singleComplex M) Z →
      (∀ n : ℤ, n ∈ Finset.Icc T.lo T.hi →
        Nonempty ((Z.obj n).carrier ≃ₗ[A3] (bimodTensor (T.obj n) M).carrier)) ∧
      (∀ n : ℤ, n ∉ Finset.Icc T.lo T.hi → Subsingleton (Z.obj n).carrier) := by
    intro M Z ⟨e, _⟩
    have hsub_zero : ∀ (N : FinBimod k2 A3 A3), Subsingleton (bimodTensor N zeroMod).carrier := by
      intro N
      refine ⟨fun z₁ z₂ => ?_⟩
      refine Submodule.Quotient.induction_on _ z₁ fun t₁ => ?_
      refine Submodule.Quotient.induction_on _ z₂ fun t₂ => ?_
      have hz : ∀ t : TensorProduct k2 N.carrier zeroMod.carrier, t = 0 := fun t => by
        refine TensorProduct.induction_on t rfl ?_ ?_
        · intro x y; rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
        · intro u v hu hv; rw [hu, hv, add_zero]
      rw [hz t₁, hz t₂]
    constructor
    · intro n hn
      have h0 : bimodTensor (T.obj n) ((singleComplex M).obj (n - n)) =
          bimodTensor (T.obj n) M := by simp [singleComplex]
      let e0 : (bimodTensor (T.obj n) ((singleComplex M).obj (n - n))).carrier ≃ₗ[A3]
          (bimodTensor (T.obj n) M).carrier := finModEqEquiv h0
      let e2 : (tensorComplexObj T (singleComplex M) n).carrier ≃ₗ[A3]
          (bimodTensor (T.obj n) M).carrier :=
        { toFun := fun v => e0 (v ⟨n, hn⟩)
          invFun := fun z q =>
            if hq : q = ⟨n, hn⟩ then hq ▸ (e0.symm z) else 0
          left_inv := fun v => funext fun q => by
            by_cases hq : q = ⟨n, hn⟩
            · subst hq; simp
            · simp only [dif_neg hq]
              have hne : n - q.1 ≠ 0 := fun hsub => hq (Subtype.ext (by
                change q.1 = n; omega))
              have _ : Subsingleton (bimodTensor (T.obj q.1)
                  ((singleComplex M).obj (n - q.1))).carrier := by
                simp only [singleComplex, if_neg hne]
                exact hsub_zero (T.obj q.1)
              exact Subsingleton.elim _ _
          right_inv := fun z => by
            simp
          map_add' := fun v₁ v₂ => e0.map_add (v₁ ⟨n, hn⟩) (v₂ ⟨n, hn⟩)
          map_smul' := fun a v => e0.map_smul a (v ⟨n, hn⟩) }
      exact ⟨(e n).trans e2⟩
    · intro n hn
      have hs : Subsingleton (tensorComplexObj T (singleComplex M) n).carrier := by
        refine ⟨fun v₁ v₂ => funext fun q => ?_⟩
        have hne : n - q.1 ≠ 0 := fun h0 => hn (by
          have : n = q.1 := by omega
          rw [this]; exact q.2)
        have _ : Subsingleton (bimodTensor (T.obj q.1)
            ((singleComplex M).obj (n - q.1))).carrier := by
          simp only [singleComplex, if_neg hne]
          exact hsub_zero (T.obj q.1)
        exact Subsingleton.elim _ _
      exact (e n).toEquiv.subsingleton
  have hchi_eq : ∀ (M : FinMod k2 A3) (Z : BComplex k2 A3),
      IsTensorComplex T (singleComplex M) Z →
      chi0 Z = ∑ p ∈ Finset.Icc T.lo T.hi, zsign p * d0 (bimodTensor (T.obj p) M) ∧
      chi1 Z = ∑ p ∈ Finset.Icc T.lo T.hi, zsign p * d1 (bimodTensor (T.obj p) M) ∧
      chi2 Z = ∑ p ∈ Finset.Icc T.lo T.hi, zsign p * d2 (bimodTensor (T.obj p) M) := by
    intro M Z hZ
    obtain ⟨hmem, hnot⟩ := hsingle_eval M Z hZ
    let S := Finset.Icc (min T.lo Z.lo) (max T.hi Z.hi)
    have hred : ∀ (φ : FinMod k2 A3 → ℤ)
        (hφ0 : ∀ N : FinMod k2 A3, Subsingleton N.carrier → φ N = 0)
        (hφc : ∀ {N₁ N₂ : FinMod k2 A3}, (N₁.carrier ≃ₗ[A3] N₂.carrier) → φ N₁ = φ N₂),
        chi φ Z = ∑ p ∈ Finset.Icc T.lo T.hi, zsign p * φ (bimodTensor (T.obj p) M) := by
      intro φ hφ0 hφc
      have h1 : chi φ Z = ∑ p ∈ S, zsign p * φ (Z.obj p) := by
        refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp => ?_)
        · simp only [S, Finset.mem_Icc] at hp ⊢; omega
        · simp only [Finset.mem_Icc, not_and_or, not_le] at hp
          have hs : Subsingleton (Z.obj p).carrier := by
            rcases hp with hlt | hgt
            · exact Z.zero_lt p hlt
            · exact Z.zero_gt p hgt
          rw [hφ0 _ hs, mul_zero]
      have h2 : ∑ p ∈ Finset.Icc T.lo T.hi, zsign p * φ (Z.obj p) =
          ∑ p ∈ S, zsign p * φ (Z.obj p) := by
        refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp => ?_)
        · simp only [S, Finset.mem_Icc] at hp ⊢; omega
        · rw [hφ0 _ (hnot p hp), mul_zero]
      rw [h1, ← h2]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨e⟩ := hmem p hp
      rw [hφc e]
    exact ⟨hred d0 (fun N h => @d0_subsingleton N h) d0_congr,
           hred d1 (fun N h => @d1_subsingleton N h) d1_congr,
           hred d2 (fun N h => @d2_subsingleton N h) d2_congr⟩
  obtain ⟨h10, h11, h12⟩ := hchi_eq M1 Z1 hZ1
  obtain ⟨h20, h21, h22⟩ := hchi_eq M2 Z2 hZ2
  unfold chiA1 chiA2
  rw [h20, h21, h22, h11, h12]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have _ := (hproj p).1
  have _ := (hproj p).2
  have hsym := bimod_tensor_symmetry (T.obj p)
  have e : zsign p * d0 (bimodTensor (T.obj p) M2) -
      2 * (zsign p * d1 (bimodTensor (T.obj p) M2)) +
      zsign p * d2 (bimodTensor (T.obj p) M2) =
      zsign p * (d0 (bimodTensor (T.obj p) M2) - 2 * d1 (bimodTensor (T.obj p) M2) +
        d2 (bimodTensor (T.obj p) M2)) := by ring
  have e2 : zsign p * d1 (bimodTensor (T.obj p) M1) -
      2 * (zsign p * d2 (bimodTensor (T.obj p) M1)) =
      zsign p * (d1 (bimodTensor (T.obj p) M1) - 2 * d2 (bimodTensor (T.obj p) M1)) := by ring
  rw [e, e2, hsym]

/-! ### Part 3: Basic homotopy utilities and the spherical twist `F` around `E1` -/

lemma ChainMap.ext {X Y : BComplex k2 A3} {f g : ChainMap X Y}
    (h : ∀ n x, f.f n x = g.f n x) : f = g := by
  cases f; cases g
  congr
  funext n
  exact LinearMap.ext (h n)

def ChainMap.zero (X Y : BComplex k2 A3) : ChainMap X Y where
  f _ := 0
  comm _ _ := by simp

lemma chainHomotopic_refl {X Y : BComplex k2 A3} (f : ChainMap X Y) : ChainHomotopic f f :=
  ⟨fun _ => 0, fun n x => by simp⟩

lemma chainHomotopic_of_eq {X Y : BComplex k2 A3} {f g : ChainMap X Y} (h : f = g) :
    ChainHomotopic f g := by
  subst h; exact chainHomotopic_refl f

lemma chainHomotopic_symm {X Y : BComplex k2 A3} {f g : ChainMap X Y}
    (h : ChainHomotopic f g) : ChainHomotopic g f := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun n => -s n, fun n x => ?_⟩
  have h1 := hs n x
  calc g.f (n + 1) x - f.f (n + 1) x = -(f.f (n + 1) x - g.f (n + 1) x) := by abel
    _ = -(Y.d n (s n x) + s (n + 1) (X.d (n + 1) x)) := by rw [h1]
    _ = Y.d n ((-s n) x) + (-s (n + 1)) (X.d (n + 1) x) := by
        simp [map_neg]; abel

lemma chainHomotopic_trans {X Y : BComplex k2 A3} {f g k : ChainMap X Y}
    (h1 : ChainHomotopic f g) (h2 : ChainHomotopic g k) : ChainHomotopic f k := by
  rcases h1 with ⟨s1, hs1⟩
  rcases h2 with ⟨s2, hs2⟩
  refine ⟨fun n => s1 n + s2 n, fun n x => ?_⟩
  calc f.f (n + 1) x - k.f (n + 1) x
      = (f.f (n + 1) x - g.f (n + 1) x) + (g.f (n + 1) x - k.f (n + 1) x) := by abel
    _ = (Y.d n (s1 n x) + s1 (n + 1) (X.d (n + 1) x)) +
        (Y.d n (s2 n x) + s2 (n + 1) (X.d (n + 1) x)) := by rw [hs1, hs2]
    _ = Y.d n ((s1 n + s2 n) x) + (s1 (n + 1) + s2 (n + 1)) (X.d (n + 1) x) := by
        simp [map_add]; abel

lemma chainHomotopic_comp_left {X Y Z : BComplex k2 A3} (k : ChainMap Y Z)
    {f g : ChainMap X Y} (h : ChainHomotopic f g) :
    ChainHomotopic (k.comp f) (k.comp g) := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun n => (k.f n).comp (s n), fun n x => ?_⟩
  change k.f (n + 1) (f.f (n + 1) x) - k.f (n + 1) (g.f (n + 1) x) =
    Z.d n (k.f n (s n x)) + k.f (n + 1) (s (n + 1) (X.d (n + 1) x))
  rw [← map_sub, hs n x, map_add, k.comm n (s n x)]

lemma chainHomotopic_comp_right {X Y Z : BComplex k2 A3} {f g : ChainMap Y Z}
    (h : ChainHomotopic f g) (k : ChainMap X Y) :
    ChainHomotopic (f.comp k) (g.comp k) := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun n => (s n).comp (k.f (n + 1)), fun n x => ?_⟩
  change f.f (n + 1) (k.f (n + 1) x) - g.f (n + 1) (k.f (n + 1) x) =
    Z.d n (s n (k.f (n + 1) x)) + s (n + 1) (k.f (n + 1 + 1) (X.d (n + 1) x))
  rw [hs n (k.f (n + 1) x), ← k.comm (n + 1) x]

lemma chainHomotopic_comp {X Y Z : BComplex k2 A3} {f1 f2 : ChainMap X Y}
    {g1 g2 : ChainMap Y Z} (hg : ChainHomotopic g1 g2) (hf : ChainHomotopic f1 f2) :
    ChainHomotopic (g1.comp f1) (g2.comp f2) :=
  chainHomotopic_trans (chainHomotopic_comp_left g1 hf) (chainHomotopic_comp_right hg f2)

lemma chainHomotopic_add {X Y : BComplex k2 A3} {f1 f2 g1 g2 : ChainMap X Y}
    (hf : ChainHomotopic f1 f2) (hg : ChainHomotopic g1 g2) :
    ChainHomotopic (f1.add g1) (f2.add g2) := by
  rcases hf with ⟨s1, hs1⟩
  rcases hg with ⟨s2, hs2⟩
  refine ⟨fun n => s1 n + s2 n, fun n x => ?_⟩
  change (f1.f (n + 1) x + g1.f (n + 1) x) - (f2.f (n + 1) x + g2.f (n + 1) x) = _
  calc (f1.f (n + 1) x + g1.f (n + 1) x) - (f2.f (n + 1) x + g2.f (n + 1) x)
      = (f1.f (n + 1) x - f2.f (n + 1) x) + (g1.f (n + 1) x - g2.f (n + 1) x) := by abel
    _ = (Y.d n (s1 n x) + s1 (n + 1) (X.d (n + 1) x)) +
        (Y.d n (s2 n x) + s2 (n + 1) (X.d (n + 1) x)) := by rw [hs1, hs2]
    _ = Y.d n ((s1 n + s2 n) x) + (s1 (n + 1) + s2 (n + 1)) (X.d (n + 1) x) := by
        simp [map_add]; abel

lemma chainHomotopic_smul {X Y : BComplex k2 A3} (c : k2) {f g : ChainMap X Y}
    (h : ChainHomotopic f g) : ChainHomotopic (f.smul c) (g.smul c) := by
  rcases h with ⟨s, hs⟩
  refine ⟨fun n => c • s n, fun n x => ?_⟩
  change c • f.f (n + 1) x - c • g.f (n + 1) x =
    Y.d n (c • s n x) + c • s (n + 1) (X.d (n + 1) x)
  rw [← smul_sub, hs n x, smul_add]
  have hd : Y.d n (c • s n x) = c • Y.d n (s n x) := by
    rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
  rw [hd]

lemma chainMap_comp_assoc {W X Y Z : BComplex k2 A3}
    (h : ChainMap Y Z) (g : ChainMap X Y) (f : ChainMap W X) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ChainMap.ext fun _ _ => rfl

lemma chainMap_id_comp {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    (ChainMap.id Y).comp f = f :=
  ChainMap.ext fun _ _ => rfl

lemma chainMap_comp_id {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    f.comp (ChainMap.id X) = f :=
  ChainMap.ext fun _ _ => rfl

lemma homotopyEquiv_refl (X : BComplex k2 A3) : HomotopyEquiv X X :=
  ⟨ChainMap.id X, ChainMap.id X,
    chainHomotopic_of_eq (chainMap_id_comp _),
    chainHomotopic_of_eq (chainMap_id_comp _)⟩

lemma homotopyEquiv_symm {X Y : BComplex k2 A3} (H : HomotopyEquiv X Y) : HomotopyEquiv Y X := by
  rcases H with ⟨f, g, h1, h2⟩
  exact ⟨g, f, h2, h1⟩

lemma homotopyEquiv_trans {X Y Z : BComplex k2 A3}
    (H1 : HomotopyEquiv X Y) (H2 : HomotopyEquiv Y Z) : HomotopyEquiv X Z := by
  rcases H1 with ⟨f1, g1, h1l, h1r⟩
  rcases H2 with ⟨f2, g2, h2l, h2r⟩
  refine ⟨f2.comp f1, g1.comp g2, ?_, ?_⟩
  · have e1 : (g1.comp g2).comp (f2.comp f1) = g1.comp ((g2.comp f2).comp f1) :=
      ChainMap.ext fun _ _ => rfl
    rw [e1]
    exact chainHomotopic_trans
      (chainHomotopic_comp_left g1
        (chainHomotopic_trans (chainHomotopic_comp_right h2l f1)
          (chainHomotopic_of_eq (chainMap_id_comp f1))))
      h1l
  · have e2 : (f2.comp f1).comp (g1.comp g2) = f2.comp ((f1.comp g1).comp g2) :=
      ChainMap.ext fun _ _ => rfl
    rw [e2]
    exact chainHomotopic_trans
      (chainHomotopic_comp_left f2
        (chainHomotopic_trans (chainHomotopic_comp_right h1r g2)
          (chainHomotopic_of_eq (chainMap_id_comp g2))))
      h2r

lemma isAcyclic_of_homotopyEquiv {X Y : BComplex k2 A3} (H : HomotopyEquiv X Y) :
    IsAcyclic X ↔ IsAcyclic Y := by
  have dir : ∀ {U V : BComplex k2 A3}, HomotopyEquiv U V → IsAcyclic U → IsAcyclic V := by
    intro U V ⟨f, g, _, ⟨hV, hhV⟩⟩ hU n y hy
    have hgy : U.d (n + 1) (g.f (n + 1) y) = 0 := by
      rw [g.comm, hy, map_zero]
    obtain ⟨u, hu⟩ := hU n (g.f (n + 1) y) hgy
    refine ⟨f.f n u + hV n y, ?_⟩
    have h0 := hhV n y
    rw [hy, map_zero, add_zero] at h0
    have hsub : f.f (n + 1) (g.f (n + 1) y) - y = V.d n (hV n y) := h0
    rw [map_add, f.comm, hu]
    calc f.f (n + 1) (g.f (n + 1) y) + V.d n (hV n y)
        = f.f (n + 1) (g.f (n + 1) y) + (f.f (n + 1) (g.f (n + 1) y) - y) := by rw [← hsub]
      _ = (f.f (n + 1) (g.f (n + 1) y) + f.f (n + 1) (g.f (n + 1) y)) - y := by abel
      _ = 0 - y := by rw [modA3_add_self]
      _ = y := by rw [zero_sub, modA3_neg_eq]
  exact ⟨dir H, dir (homotopyEquiv_symm H)⟩

lemma isAcyclic_cone_iff_of_acyclic_src {U V : BComplex k2 A3} (f : ChainMap U V)
    (hU : IsAcyclic U) : IsAcyclic V ↔ IsAcyclic (mappingCone f) := by
  constructor
  · intro hV n p hp
    rcases p with ⟨u, v⟩
    have hp1 : U.d (n + 1 + 1) u = 0 := by
      have h := congrArg Prod.fst hp
      change -U.d (n + 1 + 1) u = 0 at h
      rwa [modA3_neg_eq] at h
    have hp2 : f.f (n + 1 + 1) u + V.d (n + 1) v = 0 := congrArg Prod.snd hp
    obtain ⟨u0, hu0⟩ := hU (n + 1) u hp1
    have hv : V.d (n + 1) (v + f.f (n + 1) u0) = 0 := by
      rw [map_add, f.comm, hu0, add_comm (V.d (n + 1) v), hp2]
    obtain ⟨v0, hv0⟩ := hV n (v + f.f (n + 1) u0) hv
    refine ⟨(u0, v0), Prod.ext ?_ ?_⟩
    · change -U.d (n + 1) u0 = u
      rw [modA3_neg_eq, hu0]
    · change f.f (n + 1) u0 + V.d n v0 = v
      rw [hv0, ← add_assoc, add_comm (f.f (n + 1) u0) v, add_assoc, modA3_add_self, add_zero]
  · intro hC n v hv
    have hp : (mappingCone f).d (n + 1) ((0 : (U.obj (n + 1 + 1)).carrier), v) = 0 := by
      apply Prod.ext
      · change -U.d (n + 1 + 1) 0 = 0; simp
      · change f.f (n + 1 + 1) 0 + V.d (n + 1) v = 0; simp [hv]
    obtain ⟨⟨u0, v0⟩, h0⟩ := hC n (0, v) hp
    have hu0 : U.d (n + 1) u0 = 0 := by
      have h := congrArg Prod.fst h0
      change -U.d (n + 1) u0 = 0 at h
      rwa [modA3_neg_eq] at h
    have hv0 : f.f (n + 1) u0 + V.d n v0 = v := congrArg Prod.snd h0
    obtain ⟨u1, hu1⟩ := hU n u0 hu0
    refine ⟨v0 + f.f n u1, ?_⟩
    rw [map_add, f.comm, hu1, add_comm (V.d n v0), hv0]

/-- If `X` is contractible, `coneIn f : Y → mappingCone f` is a homotopy equivalence. -/
lemma coneIn_homotopyEquiv_of_contractible {X Y : BComplex k2 A3} (f : ChainMap X Y)
    (hX : ChainHomotopic (ChainMap.id X) (ChainMap.zero X X)) :
    ∃ g : ChainMap (mappingCone f) Y,
      g.comp (coneIn f) = ChainMap.id Y ∧
      ChainHomotopic ((coneIn f).comp g) (ChainMap.id (mappingCone f)) := by
  rcases hX with ⟨h, hh⟩
  have hh' : ∀ n x, x = X.d n (h n x) + h (n + 1) (X.d (n + 1) x) := fun n x => by
    have h0 := hh n x
    change x - 0 = X.d n (h n x) + h (n + 1) (X.d (n + 1) x) at h0
    rwa [sub_zero] at h0
  let gLin : ∀ n, (X.obj (n + 1)).carrier × (Y.obj n).carrier →ₗ[A3] (Y.obj n).carrier :=
    fun n =>
      { toFun := fun p => p.2 + f.f n (h n p.1)
        map_add' := fun p q => by
          rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          simp only [Prod.mk_add_mk, map_add]; abel
        map_smul' := fun a p => by
          rcases p with ⟨p1, p2⟩
          simp only [Prod.smul_mk, map_smul, smul_add]; rfl }
  let g : ChainMap (mappingCone f) Y :=
    { f := gLin
      comm := fun n p => by
        change Y.d n (p.2 + f.f n (h n p.1)) =
          (f.f (n + 1) p.1 + Y.d n p.2) + f.f (n + 1) (h (n + 1) (-X.d (n + 1) p.1))
        rw [modA3_neg_eq, map_add, f.comm]
        have hx := congrArg (f.f (n + 1)) (hh' n p.1)
        rw [map_add] at hx
        rw [hx]
        calc Y.d n p.2 + f.f (n + 1) (X.d n (h n p.1))
            = Y.d n p.2 + f.f (n + 1) (X.d n (h n p.1)) + 0 := (add_zero _).symm
          _ = Y.d n p.2 + f.f (n + 1) (X.d n (h n p.1)) +
              (f.f (n + 1) (h (n + 1) (X.d (n + 1) p.1)) +
               f.f (n + 1) (h (n + 1) (X.d (n + 1) p.1))) := by rw [modA3_add_self]
          _ = f.f (n + 1) (X.d n (h n p.1)) + f.f (n + 1) (h (n + 1) (X.d (n + 1) p.1)) +
              Y.d n p.2 + f.f (n + 1) (h (n + 1) (X.d (n + 1) p.1)) := by abel }
  let kLin : ∀ n, (X.obj (n + 1 + 1)).carrier × (Y.obj (n + 1)).carrier →ₗ[A3]
      (X.obj (n + 1)).carrier × (Y.obj n).carrier := fun n =>
    { toFun := fun p => (h (n + 1) p.1, 0)
      map_add' := fun p q => by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        exact Prod.ext (map_add _ p1 q1) (add_zero 0).symm
      map_smul' := fun a p => by
        rcases p with ⟨p1, p2⟩
        exact Prod.ext (map_smul _ a p1) (smul_zero a).symm }
  refine ⟨g, ChainMap.ext fun n y => ?_, ⟨kLin, fun n p => ?_⟩⟩
  · change y + f.f n (h n 0) = y; simp
  · apply Prod.ext
    · change (0 : (X.obj (n + 1 + 1)).carrier) - p.1 =
        -X.d (n + 1) (h (n + 1) p.1) + h (n + 1 + 1) (-X.d (n + 1 + 1) p.1)
      rw [zero_sub, modA3_neg_eq, modA3_neg_eq, modA3_neg_eq]
      exact hh' (n + 1) p.1
    · change (p.2 + f.f (n + 1) (h (n + 1) p.1)) - p.2 =
        (f.f (n + 1) (h (n + 1) p.1) + Y.d n 0) + 0
      simp

/-- Strict deformation retraction on the source of a mapping cone induces a homotopy
equivalence on mapping cones. -/
lemma mappingCone_retract_src {U U' V : BComplex k2 A3} (f : ChainMap U V)
    (i : ChainMap U' U) (p : ChainMap U U')
    (hpi : p.comp i = ChainMap.id U')
    (hU : ∀ n, (U.obj (n + 1)).carrier →ₗ[A3] (U.obj n).carrier)
    (hhU : ∀ n u, i.f (n + 1) (p.f (n + 1) u) - u = U.d n (hU n u) + hU (n + 1) (U.d (n + 1) u))
    (hhi : ∀ n u', hU n (i.f (n + 1) u') = 0) :
    ∃ (φ : ChainMap (mappingCone (f.comp i)) (mappingCone f))
      (ψ : ChainMap (mappingCone f) (mappingCone (f.comp i))),
      ψ.comp φ = ChainMap.id (mappingCone (f.comp i)) ∧
      ChainHomotopic (φ.comp ψ) (ChainMap.id (mappingCone f)) := by
  let φLin : ∀ n, (U'.obj (n + 1)).carrier × (V.obj n).carrier →ₗ[A3]
      (U.obj (n + 1)).carrier × (V.obj n).carrier := fun n =>
    { toFun := fun q => (i.f (n + 1) q.1, q.2)
      map_add' := fun q r => by
        rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
        exact Prod.ext (map_add _ q1 r1) rfl
      map_smul' := fun a q => by
        rcases q with ⟨q1, q2⟩
        exact Prod.ext (map_smul _ a q1) rfl }
  let φ : ChainMap (mappingCone (f.comp i)) (mappingCone f) :=
    { f := φLin
      comm := fun n q => Prod.ext (by
        change -U.d (n + 1) (i.f (n + 1) q.1) = i.f (n + 1 + 1) (-U'.d (n + 1) q.1)
        rw [modA3_neg_eq, modA3_neg_eq, i.comm]) rfl }
  let ψLin : ∀ n, (U.obj (n + 1)).carrier × (V.obj n).carrier →ₗ[A3]
      (U'.obj (n + 1)).carrier × (V.obj n).carrier := fun n =>
    { toFun := fun q => (p.f (n + 1) q.1, q.2 + f.f n (hU n q.1))
      map_add' := fun q r => by
        rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
        refine Prod.ext (map_add _ q1 r1) ?_
        simp only [Prod.mk_add_mk, map_add]; abel
      map_smul' := fun a q => by
        rcases q with ⟨q1, q2⟩
        refine Prod.ext (map_smul _ a q1) ?_
        simp only [Prod.smul_mk, map_smul, smul_add]; rfl }
  let ψ : ChainMap (mappingCone f) (mappingCone (f.comp i)) :=
    { f := ψLin
      comm := fun n q => by
        apply Prod.ext
        · change -U'.d (n + 1) (p.f (n + 1) q.1) = p.f (n + 1 + 1) (-U.d (n + 1) q.1)
          rw [modA3_neg_eq, modA3_neg_eq, p.comm]
        · change f.f (n + 1) (i.f (n + 1) (p.f (n + 1) q.1)) +
              V.d n (q.2 + f.f n (hU n q.1)) =
            (f.f (n + 1) q.1 + V.d n q.2) + f.f (n + 1) (hU (n + 1) (-U.d (n + 1) q.1))
          rw [map_add, f.comm, modA3_neg_eq]
          have hu := hhU n q.1
          rw [sub_eq_add_neg, modA3_neg_eq] at hu
          have hip : i.f (n + 1) (p.f (n + 1) q.1) =
              q.1 + U.d n (hU n q.1) + hU (n + 1) (U.d (n + 1) q.1) := by
            calc i.f (n + 1) (p.f (n + 1) q.1)
                = (i.f (n + 1) (p.f (n + 1) q.1) + q.1) + q.1 := by
                  rw [add_assoc, modA3_add_self, add_zero]
              _ = (U.d n (hU n q.1) + hU (n + 1) (U.d (n + 1) q.1)) + q.1 := by rw [hu]
              _ = q.1 + U.d n (hU n q.1) + hU (n + 1) (U.d (n + 1) q.1) := by abel
          rw [hip, map_add, map_add]
          calc f.f (n + 1) q.1 + f.f (n + 1) (U.d n (hU n q.1)) +
                f.f (n + 1) (hU (n + 1) (U.d (n + 1) q.1)) +
                (V.d n q.2 + f.f (n + 1) (U.d n (hU n q.1)))
              = f.f (n + 1) q.1 + V.d n q.2 + f.f (n + 1) (hU (n + 1) (U.d (n + 1) q.1)) +
                (f.f (n + 1) (U.d n (hU n q.1)) + f.f (n + 1) (U.d n (hU n q.1))) := by abel
            _ = f.f (n + 1) q.1 + V.d n q.2 + f.f (n + 1) (hU (n + 1) (U.d (n + 1) q.1)) := by
                rw [modA3_add_self, add_zero] }
  let kLin : ∀ n, (U.obj (n + 1 + 1)).carrier × (V.obj (n + 1)).carrier →ₗ[A3]
      (U.obj (n + 1)).carrier × (V.obj n).carrier := fun n =>
    { toFun := fun q => (hU (n + 1) q.1, 0)
      map_add' := fun q r => by
        rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
        exact Prod.ext (map_add _ q1 r1) (add_zero 0).symm
      map_smul' := fun a q => by
        rcases q with ⟨q1, q2⟩
        exact Prod.ext (map_smul _ a q1) (smul_zero a).symm }
  refine ⟨φ, ψ, ChainMap.ext fun n q => ?_, ⟨kLin, fun n q => ?_⟩⟩
  · apply Prod.ext
    · exact congrArg (fun (m : ChainMap U' U') => m.f (n + 1) q.1) hpi
    · change q.2 + f.f n (hU n (i.f (n + 1) q.1)) = q.2
      rw [hhi n q.1, map_zero, add_zero]
  · apply Prod.ext
    · change i.f (n + 1 + 1) (p.f (n + 1 + 1) q.1) - q.1 =
        -U.d (n + 1) (hU (n + 1) q.1) + hU (n + 1 + 1) (-U.d (n + 1 + 1) q.1)
      rw [modA3_neg_eq, modA3_neg_eq]
      exact hhU (n + 1) q.1
    · change (q.2 + f.f (n + 1) (hU (n + 1) q.1)) - q.2 =
        (f.f (n + 1) (hU (n + 1) q.1) + V.d n 0) + 0
      simp

/-! ### Index-cast helpers, `HomE`, `ME`, `ev`, and the spherical twist `F` -/

def xCast (X : BComplex k2 A3) {m n : ℤ} (h : m = n) :
    (X.obj m).carrier →ₗ[A3] (X.obj n).carrier :=
  h ▸ LinearMap.id

@[simp] lemma xCast_rfl (X : BComplex k2 A3) (n : ℤ) (v : (X.obj n).carrier) :
    xCast X rfl v = v := rfl

lemma xCast_comp (X : BComplex k2 A3) {l m n : ℤ} (h1 : l = m) (h2 : m = n)
    (v : (X.obj l).carrier) :
    xCast X h2 (xCast X h1 v) = xCast X (h1.trans h2) v := by
  subst h1; subst h2; rfl

lemma xCast_d (X : BComplex k2 A3) {m n : ℤ} (h : m = n) (v : (X.obj m).carrier) :
    X.d n (xCast X h v) = xCast X (congrArg (· + 1) h) (X.d m v) := by
  subst h; rfl

lemma xCast_map {X Y : BComplex k2 A3} (f : ∀ n, (X.obj n).carrier →ₗ[A3] (Y.obj n).carrier)
    {m n : ℤ} (h : m = n) (v : (X.obj m).carrier) :
    f n (xCast X h v) = xCast Y h (f m v) := by
  subst h; rfl

lemma xCast_smul_k2 (X : BComplex k2 A3) {m n : ℤ} (h : m = n) (c : k2)
    (v : (X.obj m).carrier) :
    xCast X h (c • v) = c • xCast X h v := by
  subst h; rfl

def singleObj0 (M : FinMod k2 A3) : ((singleComplex M).obj 0).carrier ≃ₗ[A3] M.carrier :=
  finModEqEquiv (by simp [singleComplex])

abbrev kerX (M : FinMod k2 A3) : Submodule k2 M.carrier := ((mulX M).restrictScalars k2).ker
abbrev kerX2 (M : FinMod k2 A3) : Submodule k2 M.carrier := ((mulX2 M).restrictScalars k2).ker

lemma kerX_mem {M : FinMod k2 A3} (w : kerX M) : xA3 • w.1 = 0 := w.2
lemma kerX2_mem {M : FinMod k2 A3} (w : kerX2 M) : xA3sq • w.1 = 0 := w.2

lemma smul_of_kerX {M : FinMod k2 A3} (a : A3) (w : kerX M) : a • w.1 = a.c0 • w.1 := by
  conv_lhs => rw [a3_decomp a]
  simp only [add_smul, smul_assoc, one_smul, kerX_mem w, smul_zero, add_zero]
  have hx2 : xA3sq • w.1 = 0 := by rw [← xA3_mul_xA3, mul_smul, kerX_mem w, smul_zero]
  rw [hx2, smul_zero, add_zero]

lemma smul_of_kerX2 {M : FinMod k2 A3} (a : A3) (w : kerX2 M) :
    a • w.1 = a.c0 • w.1 + a.c1 • (xA3 • w.1) := by
  conv_lhs => rw [a3_decomp a]
  simp only [add_smul, smul_assoc, one_smul, kerX2_mem w, smul_zero, add_zero]

/-- Degree-`n` `k2`-vector space of `Hom_{A3}(E1, X)`. Using `n + 1 + 1` makes differentials,
shifts, and mapping cones definitionally index-aligned! -/
abbrev HomE (X : BComplex k2 A3) (n : ℤ) : Type :=
  kerX (X.obj n) × kerX2 (X.obj (n + 1)) × kerX (X.obj (n + 1 + 1))

def homE_eq (X : BComplex k2 A3) {m n : ℤ} (h : m = n) : HomE X m →ₗ[k2] HomE X n :=
  h ▸ LinearMap.id

@[simp] lemma homE_eq_rfl (X : BComplex k2 A3) (n : ℤ) (w : HomE X n) :
    homE_eq X rfl w = w := rfl

lemma homE_eq_comp (X : BComplex k2 A3) {l m n : ℤ} (h1 : l = m) (h2 : m = n) (w : HomE X l) :
    homE_eq X h2 (homE_eq X h1 w) = homE_eq X (h1.trans h2) w := by
  subst h1; subst h2; rfl

lemma homE_eq_fst (X : BComplex k2 A3) {m n : ℤ} (h : m = n) (w : HomE X m) :
    (homE_eq X h w).1.1 = xCast X h w.1.1 := by subst h; rfl

lemma homE_eq_snd1 (X : BComplex k2 A3) {m n : ℤ} (h : m = n) (w : HomE X m) :
    (homE_eq X h w).2.1.1 = xCast X (congrArg (· + 1) h) w.2.1.1 := by subst h; rfl

lemma homE_eq_snd2 (X : BComplex k2 A3) {m n : ℤ} (h : m = n) (w : HomE X m) :
    (homE_eq X h w).2.2.1 =
      xCast X (congrArg (fun z => z + 1 + 1) h) w.2.2.1 := by subst h; rfl

/-- Differential `d : HomE X n →ₗ[k2] HomE X (n + 1)`. -/
def dHomE (X : BComplex k2 A3) (n : ℤ) : HomE X n →ₗ[k2] HomE X (n + 1) where
  toFun w :=
    (⟨X.d n w.1.1 + xA3 • w.2.1.1, by
        change xA3 • (X.d n w.1.1 + xA3 • w.2.1.1) = 0
        rw [smul_add, ← map_smul, kerX_mem w.1, map_zero, zero_add,
          smul_smul, xA3_mul_xA3, kerX2_mem w.2.1]⟩,
     ⟨X.d (n + 1) w.2.1.1 + w.2.2.1, by
        change xA3sq • (X.d (n + 1) w.2.1.1 + w.2.2.1) = 0
        rw [smul_add, ← map_smul, kerX2_mem w.2.1, map_zero, zero_add,
          ← xA3_mul_xA3, mul_smul, kerX_mem w.2.2, smul_zero]⟩,
     ⟨X.d (n + 1 + 1) w.2.2.1, by
        change xA3 • X.d (n + 1 + 1) w.2.2.1 = 0
        rw [← map_smul, kerX_mem w.2.2, map_zero]⟩)
  map_add' u v := by
    apply Prod.ext
    · apply Subtype.ext
      change X.d n (u.1.1 + v.1.1) + xA3 • (u.2.1.1 + v.2.1.1) =
        (X.d n u.1.1 + xA3 • u.2.1.1) + (X.d n v.1.1 + xA3 • v.2.1.1)
      rw [map_add, smul_add]; abel
    · apply Prod.ext
      · apply Subtype.ext
        change X.d (n + 1) (u.2.1.1 + v.2.1.1) + (u.2.2.1 + v.2.2.1) =
          (X.d (n + 1) u.2.1.1 + u.2.2.1) + (X.d (n + 1) v.2.1.1 + v.2.2.1)
        rw [map_add]; abel
      · apply Subtype.ext
        change X.d (n + 1 + 1) (u.2.2.1 + v.2.2.1) =
          X.d (n + 1 + 1) u.2.2.1 + X.d (n + 1 + 1) v.2.2.1
        exact map_add _ _ _
  map_smul' c w := by
    apply Prod.ext
    · apply Subtype.ext
      change X.d n (c • w.1.1) + xA3 • (c • w.2.1.1) = c • (X.d n w.1.1 + xA3 • w.2.1.1)
      rw [← algebraMap_smul A3 c w.1.1, map_smul, algebraMap_smul,
        ← algebraMap_smul A3 c w.2.1.1, smul_smul, mul_comm, ← smul_smul,
        algebraMap_smul, ← smul_add]
    · apply Prod.ext
      · apply Subtype.ext
        change X.d (n + 1) (c • w.2.1.1) + c • w.2.2.1 = c • (X.d (n + 1) w.2.1.1 + w.2.2.1)
        rw [← algebraMap_smul A3 c w.2.1.1, map_smul, algebraMap_smul, smul_add]
      · apply Subtype.ext
        change X.d (n + 1 + 1) (c • w.2.2.1) = c • X.d (n + 1 + 1) w.2.2.1
        rw [← algebraMap_smul A3 c w.2.2.1, map_smul, algebraMap_smul]

lemma dHomE_comp_dHomE (X : BComplex k2 A3) (n : ℤ) (w : HomE X n) :
    dHomE X (n + 1) (dHomE X n w) = 0 := by
  apply Prod.ext
  · apply Subtype.ext
    change X.d (n + 1) (X.d n w.1.1 + xA3 • w.2.1.1) +
        xA3 • (X.d (n + 1) w.2.1.1 + w.2.2.1) = 0
    rw [map_add, X.d_comp_d, zero_add, map_smul, smul_add, kerX_mem w.2.2, add_zero,
      modA3_add_self]
  · apply Prod.ext
    · apply Subtype.ext
      change X.d (n + 1 + 1) (X.d (n + 1) w.2.1.1 + w.2.2.1) + X.d (n + 1 + 1) w.2.2.1 = 0
      rw [map_add, X.d_comp_d, zero_add, modA3_add_self]
    · apply Subtype.ext
      change X.d (n + 1 + 1 + 1) (X.d (n + 1 + 1) w.2.2.1) = 0
      exact X.d_comp_d (n + 1 + 1) w.2.2.1

lemma dHomE_homE_eq (X : BComplex k2 A3) {m n : ℤ} (h : m = n) (w : HomE X m) :
    dHomE X n (homE_eq X h w) = homE_eq X (congrArg (· + 1) h) (dHomE X m w) := by
  subst h; rfl

/-- Functorial action of a chain map `f : X → Y` on `HomE`. -/
def homEMap {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ) :
    HomE X n →ₗ[k2] HomE Y n where
  toFun w :=
    (⟨f.f n w.1.1, by
        change xA3 • f.f n w.1.1 = 0
        rw [← map_smul, kerX_mem w.1, map_zero]⟩,
     ⟨f.f (n + 1) w.2.1.1, by
        change xA3sq • f.f (n + 1) w.2.1.1 = 0
        rw [← map_smul, kerX2_mem w.2.1, map_zero]⟩,
     ⟨f.f (n + 1 + 1) w.2.2.1, by
        change xA3 • f.f (n + 1 + 1) w.2.2.1 = 0
        rw [← map_smul, kerX_mem w.2.2, map_zero]⟩)
  map_add' _ _ := by
    apply Prod.ext
    · exact Subtype.ext (map_add _ _ _)
    · exact Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _))
  map_smul' c w := by
    have hk : ∀ (m : ℤ) (v : (X.obj m).carrier), f.f m (c • v) = c • f.f m v := fun m v => by
      rw [← algebraMap_smul A3 c v, map_smul, algebraMap_smul]
    apply Prod.ext
    · exact Subtype.ext (hk n w.1.1)
    · exact Prod.ext (Subtype.ext (hk (n + 1) w.2.1.1))
        (Subtype.ext (hk (n + 1 + 1) w.2.2.1))

lemma homEMap_comm {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ) (w : HomE X n) :
    dHomE Y n (homEMap f n w) = homEMap f (n + 1) (dHomE X n w) := by
  apply Prod.ext
  · apply Subtype.ext
    change Y.d n (f.f n w.1.1) + xA3 • f.f (n + 1) w.2.1.1 =
      f.f (n + 1) (X.d n w.1.1 + xA3 • w.2.1.1)
    rw [f.comm, map_add, map_smul]
  · apply Prod.ext
    · apply Subtype.ext
      change Y.d (n + 1) (f.f (n + 1) w.2.1.1) + f.f (n + 1 + 1) w.2.2.1 =
        f.f (n + 1 + 1) (X.d (n + 1) w.2.1.1 + w.2.2.1)
      rw [f.comm, map_add]
    · apply Subtype.ext
      change Y.d (n + 1 + 1) (f.f (n + 1 + 1) w.2.2.1) =
        f.f (n + 1 + 1 + 1) (X.d (n + 1 + 1) w.2.2.1)
      exact f.comm (n + 1 + 1) w.2.2.1

lemma homEMap_eq {X Y : BComplex k2 A3} (f : ChainMap X Y) {m n : ℤ} (h : m = n)
    (w : HomE X m) :
    homEMap f n (homE_eq X h w) = homE_eq Y h (homEMap f m w) := by
  subst h; rfl

/-- Degree-`n` carrier of `ME X = HomE X ⊗_{k2} E1`. -/
structure MECarrier (X : BComplex k2 A3) (n : ℤ) where
  p : HomE X n
  q1 : HomE X (n - 1)
  q2 : HomE X (n - 1)
  r : HomE X (n - 2)

lemma MECarrier.ext {X : BComplex k2 A3} {n : ℤ} {u v : MECarrier X n}
    (hp : u.p = v.p) (hq1 : u.q1 = v.q1) (hq2 : u.q2 = v.q2) (hr : u.r = v.r) : u = v := by
  cases u; cases v; simp only at hp hq1 hq2 hr; subst hp; subst hq1; subst hq2; subst hr; rfl

instance (X : BComplex k2 A3) (n : ℤ) : Zero (MECarrier X n) := ⟨⟨0, 0, 0, 0⟩⟩
instance (X : BComplex k2 A3) (n : ℤ) : Add (MECarrier X n) :=
  ⟨fun u v => ⟨u.p + v.p, u.q1 + v.q1, u.q2 + v.q2, u.r + v.r⟩⟩
instance (X : BComplex k2 A3) (n : ℤ) : Neg (MECarrier X n) := ⟨fun u => u⟩
instance (X : BComplex k2 A3) (n : ℤ) : Sub (MECarrier X n) := ⟨fun u v => u + v⟩
instance (X : BComplex k2 A3) (n : ℤ) : SMul k2 (MECarrier X n) :=
  ⟨fun c u => ⟨c • u.p, c • u.q1, c • u.q2, c • u.r⟩⟩
instance (X : BComplex k2 A3) (n : ℤ) : SMul A3 (MECarrier X n) :=
  ⟨fun a u => ⟨a.c0 • u.p, a.c0 • u.q1, a.c0 • u.q2 + a.c1 • u.q1, a.c0 • u.r⟩⟩

@[simp] lemma MECarrier.zero_p {X : BComplex k2 A3} {n : ℤ} : (0 : MECarrier X n).p = 0 := rfl
@[simp] lemma MECarrier.zero_q1 {X : BComplex k2 A3} {n : ℤ} : (0 : MECarrier X n).q1 = 0 := rfl
@[simp] lemma MECarrier.zero_q2 {X : BComplex k2 A3} {n : ℤ} : (0 : MECarrier X n).q2 = 0 := rfl
@[simp] lemma MECarrier.zero_r {X : BComplex k2 A3} {n : ℤ} : (0 : MECarrier X n).r = 0 := rfl
@[simp] lemma MECarrier.add_p {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u + v).p = u.p + v.p := rfl
@[simp] lemma MECarrier.add_q1 {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u + v).q1 = u.q1 + v.q1 := rfl
@[simp] lemma MECarrier.add_q2 {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u + v).q2 = u.q2 + v.q2 := rfl
@[simp] lemma MECarrier.add_r {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u + v).r = u.r + v.r := rfl
@[simp] lemma MECarrier.neg_p {X : BComplex k2 A3} {n : ℤ} (u : MECarrier X n) :
    (-u).p = u.p := rfl
@[simp] lemma MECarrier.neg_q1 {X : BComplex k2 A3} {n : ℤ} (u : MECarrier X n) :
    (-u).q1 = u.q1 := rfl
@[simp] lemma MECarrier.neg_q2 {X : BComplex k2 A3} {n : ℤ} (u : MECarrier X n) :
    (-u).q2 = u.q2 := rfl
@[simp] lemma MECarrier.neg_r {X : BComplex k2 A3} {n : ℤ} (u : MECarrier X n) :
    (-u).r = u.r := rfl
@[simp] lemma MECarrier.sub_p {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u - v).p = u.p + v.p := rfl
@[simp] lemma MECarrier.sub_q1 {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u - v).q1 = u.q1 + v.q1 := rfl
@[simp] lemma MECarrier.sub_q2 {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u - v).q2 = u.q2 + v.q2 := rfl
@[simp] lemma MECarrier.sub_r {X : BComplex k2 A3} {n : ℤ} (u v : MECarrier X n) :
    (u - v).r = u.r + v.r := rfl
@[simp] lemma MECarrier.smul_k2_p {X : BComplex k2 A3} {n : ℤ} (c : k2) (u : MECarrier X n) :
    (c • u).p = c • u.p := rfl
@[simp] lemma MECarrier.smul_k2_q1 {X : BComplex k2 A3} {n : ℤ} (c : k2) (u : MECarrier X n) :
    (c • u).q1 = c • u.q1 := rfl
@[simp] lemma MECarrier.smul_k2_q2 {X : BComplex k2 A3} {n : ℤ} (c : k2) (u : MECarrier X n) :
    (c • u).q2 = c • u.q2 := rfl
@[simp] lemma MECarrier.smul_k2_r {X : BComplex k2 A3} {n : ℤ} (c : k2) (u : MECarrier X n) :
    (c • u).r = c • u.r := rfl
@[simp] lemma MECarrier.smul_A3_p {X : BComplex k2 A3} {n : ℤ} (a : A3) (u : MECarrier X n) :
    (a • u).p = a.c0 • u.p := rfl
@[simp] lemma MECarrier.smul_A3_q1 {X : BComplex k2 A3} {n : ℤ} (a : A3) (u : MECarrier X n) :
    (a • u).q1 = a.c0 • u.q1 := rfl
@[simp] lemma MECarrier.smul_A3_q2 {X : BComplex k2 A3} {n : ℤ} (a : A3) (u : MECarrier X n) :
    (a • u).q2 = a.c0 • u.q2 + a.c1 • u.q1 := rfl
@[simp] lemma MECarrier.smul_A3_r {X : BComplex k2 A3} {n : ℤ} (a : A3) (u : MECarrier X n) :
    (a • u).r = a.c0 • u.r := rfl

instance (X : BComplex k2 A3) (n : ℤ) : AddCommGroup (MECarrier X n) where
  add := (· + ·)
  add_assoc u v w := by apply MECarrier.ext <;> simp [add_assoc]
  zero := 0
  zero_add u := by apply MECarrier.ext <;> simp
  add_zero u := by apply MECarrier.ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  neg_add_cancel u := by apply MECarrier.ext <;> exact modK2_add_self _
  add_comm u v := by apply MECarrier.ext <;> simp [add_comm]

instance (X : BComplex k2 A3) (n : ℤ) : Module k2 (MECarrier X n) where
  one_smul u := by apply MECarrier.ext <;> simp
  mul_smul c d u := by apply MECarrier.ext <;> simp [mul_smul]
  smul_zero c := by apply MECarrier.ext <;> simp
  smul_add c u v := by apply MECarrier.ext <;> simp [smul_add]
  add_smul c d u := by apply MECarrier.ext <;> simp [add_smul]
  zero_smul u := by apply MECarrier.ext <;> simp

instance (X : BComplex k2 A3) (n : ℤ) : Module A3 (MECarrier X n) where
  one_smul u := by apply MECarrier.ext <;> simp
  mul_smul a b u := by
    apply MECarrier.ext
    · simp [mul_smul]
    · simp [mul_smul]
    · simp only [MECarrier.smul_A3_q2, MECarrier.smul_A3_q1, A3.mul_c0, A3.mul_c1,
        smul_add, add_smul, mul_smul]
      abel
    · simp [mul_smul]
  smul_zero a := by apply MECarrier.ext <;> simp
  smul_add a u v := by
    apply MECarrier.ext
    · simp [smul_add]
    · simp [smul_add]
    · simp only [MECarrier.smul_A3_q2, MECarrier.add_q2, MECarrier.add_q1, smul_add]
      abel
    · simp [smul_add]
  add_smul a b u := by
    apply MECarrier.ext
    · simp [add_smul]
    · simp [add_smul]
    · simp only [MECarrier.smul_A3_q2, MECarrier.add_q2, A3.add_c0, A3.add_c1, add_smul]
      abel
    · simp [add_smul]
  zero_smul u := by apply MECarrier.ext <;> simp

instance (X : BComplex k2 A3) (n : ℤ) : IsScalarTower k2 A3 (MECarrier X n) :=
  IsScalarTower.of_algebraMap_smul fun c u => by apply MECarrier.ext <;> simp

def meCarrierEquiv (X : BComplex k2 A3) (n : ℤ) :
    MECarrier X n ≃ₗ[k2] HomE X n × HomE X (n - 1) × HomE X (n - 1) × HomE X (n - 2) where
  toFun u := (u.p, u.q1, u.q2, u.r)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv u := by cases u; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (X : BComplex k2 A3) (n : ℤ) : FiniteDimensional k2 (MECarrier X n) :=
  (meCarrierEquiv X n).symm.finiteDimensional

def MEMod (X : BComplex k2 A3) (n : ℤ) : FinMod k2 A3 where
  carrier := MECarrier X n
  addCommGroup := inferInstance
  modK := inferInstance
  modA := inferInstance
  isScalarTower := inferInstance
  finDim := inferInstance

/-- Differential on `ME X`. -/
def dME (X : BComplex k2 A3) (n : ℤ) : MECarrier X n →ₗ[A3] MECarrier X (n + 1) where
  toFun u :=
    ⟨dHomE X n u.p,
     homE_eq X (by omega : n - 1 + 1 = n + 1 - 1) (dHomE X (n - 1) u.q1),
     homE_eq X (by omega : n - 1 + 1 = n + 1 - 1) (dHomE X (n - 1) u.q2) +
       homE_eq X (by omega : n = n + 1 - 1) u.p,
     homE_eq X (by omega : n - 2 + 1 = n + 1 - 2) (dHomE X (n - 2) u.r) +
       homE_eq X (by omega : n - 1 = n + 1 - 2) u.q1⟩
  map_add' u v := by
    apply MECarrier.ext <;> simp [map_add] <;> abel
  map_smul' a u := by
    apply MECarrier.ext
    · simp [map_smul]
    · simp [map_smul]
    · change homE_eq X _ (dHomE X (n - 1) (a.c0 • u.q2 + a.c1 • u.q1)) +
          homE_eq X _ (a.c0 • u.p) =
        a.c0 • (homE_eq X _ (dHomE X (n - 1) u.q2) + homE_eq X _ u.p) +
          a.c1 • homE_eq X _ (dHomE X (n - 1) u.q1)
      simp only [map_add, map_smul, smul_add]; abel
    · simp [map_smul, smul_add]

lemma dME_comp_dME (X : BComplex k2 A3) (n : ℤ) (u : MECarrier X n) :
    dME X (n + 1) (dME X n u) = 0 := by
  apply MECarrier.ext
  · exact dHomE_comp_dHomE X n u.p
  · change homE_eq X _ (dHomE X (n + 1 - 1) (homE_eq X _ (dHomE X (n - 1) u.q1))) = 0
    rw [dHomE_homE_eq, dHomE_comp_dHomE, map_zero, map_zero]
  · change homE_eq X _ (dHomE X (n + 1 - 1)
        (homE_eq X _ (dHomE X (n - 1) u.q2) + homE_eq X _ u.p)) +
      homE_eq X _ (dHomE X n u.p) = 0
    rw [map_add, dHomE_homE_eq, dHomE_comp_dHomE, map_zero, zero_add,
      dHomE_homE_eq, homE_eq_comp, modK2_add_self]
  · change homE_eq X _ (dHomE X (n + 1 - 2)
        (homE_eq X _ (dHomE X (n - 2) u.r) + homE_eq X _ u.q1)) +
      homE_eq X _ (homE_eq X _ (dHomE X (n - 1) u.q1)) = 0
    rw [map_add, dHomE_homE_eq, dHomE_comp_dHomE, map_zero, zero_add,
      dHomE_homE_eq, homE_eq_comp, homE_eq_comp, modK2_add_self]

lemma homE_subsingleton_lt (X : BComplex k2 A3) (m : ℤ) (hm : m < X.lo - 2) :
    Subsingleton (HomE X m) := by
  have _ := X.zero_lt m (by omega)
  have _ := X.zero_lt (m + 1) (by omega)
  have _ := X.zero_lt (m + 1 + 1) (by omega)
  refine ⟨fun u v => Prod.ext (Subtype.ext (Subsingleton.elim _ _))
    (Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _)))⟩

lemma homE_subsingleton_gt (X : BComplex k2 A3) (m : ℤ) (hm : X.hi < m) :
    Subsingleton (HomE X m) := by
  have _ := X.zero_gt m (by omega)
  have _ := X.zero_gt (m + 1) (by omega)
  have _ := X.zero_gt (m + 1 + 1) (by omega)
  refine ⟨fun u v => Prod.ext (Subtype.ext (Subsingleton.elim _ _))
    (Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _)))⟩

/-- The bounded complex `ME X = HomE X ⊗_{k2} E1`. -/
def ME (X : BComplex k2 A3) : BComplex k2 A3 where
  obj := MEMod X
  d := dME X
  d_comp_d := dME_comp_dME X
  lo := X.lo - 2
  hi := X.hi + 2
  zero_lt n hn := by
    have _ := homE_subsingleton_lt X n (by omega)
    have _ := homE_subsingleton_lt X (n - 1) (by omega)
    have _ := homE_subsingleton_lt X (n - 2) (by omega)
    exact ⟨fun u v => MECarrier.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  zero_gt n hn := by
    have _ := homE_subsingleton_gt X n (by omega)
    have _ := homE_subsingleton_gt X (n - 1) (by omega)
    have _ := homE_subsingleton_gt X (n - 2) (by omega)
    exact ⟨fun u v => MECarrier.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- `ME X` is ALWAYS acyclic via the explicit 3-line `k2`-linear contracting homotopy! -/
lemma ME_isAcyclic (X : BComplex k2 A3) : IsAcyclic (ME X) := by
  intro n u0 hu0
  let u : MECarrier X (n + 1) := u0
  have hu : dME X (n + 1) u = 0 := hu0
  let h : MECarrier X n :=
    ⟨homE_eq X (by omega : n + 1 - 1 = n) u.q2,
     homE_eq X (by omega : n + 1 - 2 = n - 1) u.r, 0, 0⟩
  refine ⟨h, ?_⟩
  have hq2 : homE_eq X (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1) (dHomE X (n + 1 - 1) u.q2) +
      homE_eq X (by omega : n + 1 = n + 1 + 1 - 1) u.p = 0 := congrArg MECarrier.q2 hu
  have hr : homE_eq X (by omega : n + 1 - 2 + 1 = n + 1 + 1 - 2) (dHomE X (n + 1 - 2) u.r) +
      homE_eq X (by omega : n + 1 - 1 = n + 1 + 1 - 2) u.q1 = 0 := congrArg MECarrier.r hu
  apply MECarrier.ext
  · change dHomE X n (homE_eq X (by omega : n + 1 - 1 = n) u.q2) = u.p
    have hq2' := congrArg (homE_eq X (by omega : n + 1 + 1 - 1 = n + 1)) hq2
    rw [map_add, map_zero, homE_eq_comp, homE_eq_comp, homE_eq_rfl] at hq2'
    rw [dHomE_homE_eq]
    calc homE_eq X (by omega : n + 1 - 1 + 1 = n + 1) (dHomE X (n + 1 - 1) u.q2)
        = (homE_eq X (by omega : n + 1 - 1 + 1 = n + 1) (dHomE X (n + 1 - 1) u.q2) + u.p) +
            u.p := by rw [add_assoc _ u.p u.p, modK2_add_self, add_zero]
      _ = 0 + u.p := by rw [hq2']
      _ = u.p := zero_add _
  · change homE_eq X (by omega : n - 1 + 1 = n + 1 - 1)
        (dHomE X (n - 1) (homE_eq X (by omega : n + 1 - 2 = n - 1) u.r)) = u.q1
    have hr' := congrArg (homE_eq X (by omega : n + 1 + 1 - 2 = n + 1 - 1)) hr
    rw [map_add, map_zero, homE_eq_comp, homE_eq_comp, homE_eq_rfl] at hr'
    rw [dHomE_homE_eq, homE_eq_comp]
    calc homE_eq X (by omega : n + 1 - 2 + 1 = n + 1 - 1) (dHomE X (n + 1 - 2) u.r)
        = (homE_eq X (by omega : n + 1 - 2 + 1 = n + 1 - 1) (dHomE X (n + 1 - 2) u.r) + u.q1) +
            u.q1 := by rw [add_assoc _ u.q1 u.q1, modK2_add_self, add_zero]
      _ = 0 + u.q1 := by rw [hr']
      _ = u.q1 := zero_add _
  · change homE_eq X (by omega : n - 1 + 1 = n + 1 - 1) (dHomE X (n - 1) 0) +
      homE_eq X (by omega : n = n + 1 - 1) (homE_eq X (by omega : n + 1 - 1 = n) u.q2) = u.q2
    rw [map_zero, map_zero, zero_add, homE_eq_comp, homE_eq_rfl]
  · change homE_eq X (by omega : n - 2 + 1 = n + 1 - 2) (dHomE X (n - 2) 0) +
      homE_eq X (by omega : n - 1 = n + 1 - 2)
        (homE_eq X (by omega : n + 1 - 2 = n - 1) u.r) = u.r
    rw [map_zero, map_zero, zero_add, homE_eq_comp, homE_eq_rfl]

/-- Linear map on `MECarrier` induced by `f : ChainMap X Y`. -/
def meMapLin {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ) :
    MECarrier X n →ₗ[A3] MECarrier Y n where
  toFun u :=
    ⟨homEMap f n u.p, homEMap f (n - 1) u.q1, homEMap f (n - 1) u.q2,
     homEMap f (n - 2) u.r⟩
  map_add' u v := by apply MECarrier.ext <;> simp [map_add]
  map_smul' a u := by apply MECarrier.ext <;> simp [map_add, map_smul]

/-- Functorial action of `f : ChainMap X Y` on `ME`. -/
def MEMap {X Y : BComplex k2 A3} (f : ChainMap X Y) : ChainMap (ME X) (ME Y) where
  f := meMapLin f
  comm n u0 := by
    let u : MECarrier X n := u0
    apply MECarrier.ext
    · exact homEMap_comm f n u.p
    · change homE_eq Y _ (dHomE Y (n - 1) (homEMap f (n - 1) u.q1)) =
        homEMap f (n + 1 - 1) (homE_eq X _ (dHomE X (n - 1) u.q1))
      rw [homEMap_comm, homEMap_eq]
    · change homE_eq Y _ (dHomE Y (n - 1) (homEMap f (n - 1) u.q2)) +
          homE_eq Y _ (homEMap f n u.p) =
        homEMap f (n + 1 - 1)
          (homE_eq X _ (dHomE X (n - 1) u.q2) + homE_eq X _ u.p)
      rw [map_add, homEMap_comm, homEMap_eq, homEMap_eq]
    · change homE_eq Y _ (dHomE Y (n - 2) (homEMap f (n - 2) u.r)) +
          homE_eq Y _ (homEMap f (n - 1) u.q1) =
        homEMap f (n + 1 - 2)
          (homE_eq X _ (dHomE X (n - 2) u.r) + homE_eq X _ u.q1)
      rw [map_add, homEMap_comm, homEMap_eq, homEMap_eq]

/-- Lift a `k2`-linear homotopy on `HomE` to an `A3`-linear homotopy on `MECarrier`. -/
def liftHomEHomotopy {X Y : BComplex k2 A3}
    (hV : ∀ n : ℤ, HomE X (n + 1) →ₗ[k2] HomE Y n) (n : ℤ) :
    MECarrier X (n + 1) →ₗ[A3] MECarrier Y n where
  toFun u :=
    ⟨hV n u.p,
     hV (n - 1) (homE_eq X (by omega : n + 1 - 1 = n - 1 + 1) u.q1),
     hV (n - 1) (homE_eq X (by omega : n + 1 - 1 = n - 1 + 1) u.q2),
     hV (n - 2) (homE_eq X (by omega : n + 1 - 2 = n - 2 + 1) u.r)⟩
  map_add' u v := by apply MECarrier.ext <;> simp [map_add]
  map_smul' a u := by apply MECarrier.ext <;> simp [map_add, map_smul]

/-- Ultra-fast homotopy formula for `liftHomEHomotopy`: any family `Φ` satisfying the `HomE`-level
homotopy equation lifts to `MECarrier` with zero `homE_eq` overhead at call sites. -/
lemma dME_liftHomEHomotopy_eq {X Y : BComplex k2 A3}
    (Φ : ∀ m : ℤ, HomE X m →ₗ[k2] HomE Y m)
    (hV : ∀ m : ℤ, HomE X (m + 1) →ₗ[k2] HomE Y m)
    (hΦ : ∀ m w, Φ (m + 1) w = dHomE Y m (hV m w) + hV (m + 1) (dHomE X (m + 1) w))
    (n : ℤ) (u : MECarrier X (n + 1)) :
    (⟨Φ (n + 1) u.p, Φ (n + 1 - 1) u.q1, Φ (n + 1 - 1) u.q2,
      Φ (n + 1 - 2) u.r⟩ : MECarrier Y (n + 1)) =
      dME Y n (liftHomEHomotopy hV n u) + liftHomEHomotopy hV (n + 1) (dME X (n + 1) u) := by
  have hcancel : ∀ {m : ℤ} (A B C : HomE Y m), (A + B) + (C + B) = A + C := by
    intro m A B C
    rw [add_assoc A B (C + B), ← add_assoc B C B, add_comm B C, add_assoc C B B,
      ← add_assoc A C (B + B), modK2_add_self, add_zero]
  have hstep1 : ∀ {a b d : ℤ} (hab : a + 1 = b) (hba : b = a + 1) (hd1 : b + 1 = d)
      (hdb : d = b + 1) (w : HomE X b),
      Φ b w = homE_eq Y hab (dHomE Y a (hV a (homE_eq X hba w))) +
        hV b (homE_eq X hdb (homE_eq X hd1 (dHomE X b w))) := by
    intro a b d hab hba hd1 hdb w
    subst hab; subst hd1
    exact hΦ a w
  have hstep2 : ∀ {a b c d e : ℤ} (hab : a + 1 = b) (hba : b = a + 1) (hcb : c = b)
      (hd1 : b + 1 = d) (hdb : d = b + 1) (hec : e = c + 1) (hed : e = d)
      (w : HomE X b) (z : HomE X e),
      Φ b w = (homE_eq Y hab (dHomE Y a (hV a (homE_eq X hba w))) +
          homE_eq Y hcb (hV c (homE_eq X hec z))) +
        hV b (homE_eq X hdb (homE_eq X hd1 (dHomE X b w) + homE_eq X hed z)) := by
    intro a b c d e hab hba hcb hd1 hdb hec hed w z
    subst hab; subst hcb; subst hd1; subst hec
    change Φ (a + 1) w = (dHomE Y a (hV a w) + hV (a + 1) z) +
      hV (a + 1) (dHomE X (a + 1) w + z)
    rw [map_add, hΦ a w, hcancel]
  apply MECarrier.ext
  · exact hΦ n u.p
  · exact hstep1 (by omega : n - 1 + 1 = n + 1 - 1) (by omega) (by omega) (by omega) u.q1
  · exact hstep2 (by omega : n - 1 + 1 = n + 1 - 1) (by omega) (by omega : n = n + 1 - 1)
      (by omega) (by omega) rfl (by omega) u.q2 u.p
  · exact hstep2 (by omega : n - 2 + 1 = n + 1 - 2) (by omega) (by omega : n - 1 = n + 1 - 2)
      (by omega) (by omega) (by omega : n + 1 - 1 = n - 1 + 1) (by omega) u.r u.q1

lemma liftHomEHomotopy_contract {X : BComplex k2 A3}
    (hV : ∀ n : ℤ, HomE X (n + 1) →ₗ[k2] HomE X n)
    (hhV : ∀ n w, w = dHomE X n (hV n w) + hV (n + 1) (dHomE X (n + 1) w)) :
    ChainHomotopic (ChainMap.id (ME X)) (ChainMap.zero (ME X) (ME X)) := by
  refine ⟨liftHomEHomotopy hV, fun n u0 => ?_⟩
  let u : MECarrier X (n + 1) := u0
  change u - 0 = dME X n (liftHomEHomotopy hV n u) + liftHomEHomotopy hV (n + 1) (dME X (n + 1) u)
  rw [sub_zero]
  exact dME_liftHomEHomotopy_eq (fun _ => LinearMap.id) hV hhV n u

/-- Linear evaluation map `evLin X n : MECarrier X n →ₗ[A3] (X.obj n).carrier`. -/
def evLin (X : BComplex k2 A3) (n : ℤ) : MECarrier X n →ₗ[A3] (X.obj n).carrier where
  toFun u :=
    u.p.1.1 +
    xCast X (sub_add_cancel n 1) u.q1.2.1.1 +
    xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1 +
    xCast X (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1
  map_add' u v := by
    simp only [MECarrier.add_p, MECarrier.add_q1, MECarrier.add_q2, MECarrier.add_r,
      Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, smul_add]
    abel
  map_smul' a u := by
    have hp : a • u.p.1.1 = a.c0 • u.p.1.1 := smul_of_kerX a u.p.1
    have hq1 : a • xCast X (sub_add_cancel n 1) u.q1.2.1.1 =
        a.c0 • xCast X (sub_add_cancel n 1) u.q1.2.1.1 +
        a.c1 • (xA3 • xCast X (sub_add_cancel n 1) u.q1.2.1.1) := by
      rw [← map_smul, smul_of_kerX2 a u.q1.2.1, map_add, xCast_smul_k2, xCast_smul_k2, map_smul]
    have hq2 : a • (xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1) =
        a.c0 • (xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1) := by
      have hk : xA3 • (xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1) = 0 := by
        rw [smul_smul, xA3_mul_xA3, ← map_smul, kerX2_mem u.q2.2.1, map_zero]
      exact smul_of_kerX a ⟨xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1, hk⟩
    have hr : a • xCast X (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1 =
        a.c0 • xCast X (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1 := by
      rw [← map_smul, smul_of_kerX a u.r.2.2, xCast_smul_k2]
    have hsmul_comm : ∀ (c : k2) (v : (X.obj n).carrier),
        xA3 • (c • v) = c • (xA3 • v) := fun c v => by
      rw [← algebraMap_smul A3 c v, ← algebraMap_smul A3 c (xA3 • v),
        smul_smul, smul_smul, mul_comm]
    change a.c0 • u.p.1.1 +
        xCast X (sub_add_cancel n 1) (a.c0 • u.q1.2.1.1) +
        xA3 • xCast X (sub_add_cancel n 1) (a.c0 • u.q2.2.1.1 + a.c1 • u.q1.2.1.1) +
        xCast X (by omega : n - 2 + 1 + 1 = n) (a.c0 • u.r.2.2.1) =
      a • (u.p.1.1 + xCast X (sub_add_cancel n 1) u.q1.2.1.1 +
        xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1 +
        xCast X (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1)
    simp only [smul_add, hp, hq1, hq2, hr, map_add, xCast_smul_k2, hsmul_comm]
    abel

/-- Evaluation chain map `ev X : ME X → X`. -/
def ev (X : BComplex k2 A3) : ChainMap (ME X) X where
  f := evLin X
  comm n u0 := by
    let u : MECarrier X n := u0
    change X.d n (u.p.1.1 + xCast X (sub_add_cancel n 1) u.q1.2.1.1 +
        xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1 +
        xCast X (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1) =
      (dHomE X n u.p).1.1 +
      xCast X (sub_add_cancel (n + 1) 1) (homE_eq X _ (dHomE X (n - 1) u.q1)).2.1.1 +
      xA3 • xCast X (sub_add_cancel (n + 1) 1)
        (homE_eq X _ (dHomE X (n - 1) u.q2) + homE_eq X _ u.p).2.1.1 +
      xCast X (by omega : n + 1 - 2 + 1 + 1 = n + 1)
        (homE_eq X _ (dHomE X (n - 2) u.r) + homE_eq X _ u.q1).2.2.1
    simp only [map_add, map_smul, xCast_d, Prod.snd_add, Prod.fst_add, Submodule.coe_add,
      homE_eq_snd1, homE_eq_snd2, xCast_comp, xCast_rfl, smul_add]
    have hdp : (dHomE X n u.p).1.1 = X.d n u.p.1.1 + xA3 • u.p.2.1.1 := rfl
    have hdq1 : (dHomE X (n - 1) u.q1).2.1.1 =
        X.d (n - 1 + 1) u.q1.2.1.1 + u.q1.2.2.1 := rfl
    have hdq2 : (dHomE X (n - 1) u.q2).2.1.1 =
        X.d (n - 1 + 1) u.q2.2.1.1 + u.q2.2.2.1 := rfl
    have hdr : (dHomE X (n - 2) u.r).2.2.1 = X.d (n - 2 + 1 + 1) u.r.2.2.1 := rfl
    rw [hdp, hdq1, hdq2, hdr]
    simp only [map_add, smul_add]
    have hq2_kill : xA3 • xCast X (by omega : n - 1 + 1 + 1 = n + 1) u.q2.2.2.1 = 0 := by
      rw [← map_smul, kerX_mem u.q2.2.2, map_zero]
    rw [hq2_kill, add_zero]
    calc X.d n u.p.1.1 +
          xCast X (by omega) (X.d (n - 1 + 1) u.q1.2.1.1) +
          xA3 • xCast X (by omega) (X.d (n - 1 + 1) u.q2.2.1.1) +
          xCast X (by omega) (X.d (n - 2 + 1 + 1) u.r.2.2.1)
        = X.d n u.p.1.1 +
          xCast X (by omega) (X.d (n - 1 + 1) u.q1.2.1.1) +
          xA3 • xCast X (by omega) (X.d (n - 1 + 1) u.q2.2.1.1) +
          xCast X (by omega) (X.d (n - 2 + 1 + 1) u.r.2.2.1) +
          (xA3 • u.p.2.1.1 + xA3 • u.p.2.1.1) +
          (xCast X (by omega : n - 1 + 1 + 1 = n + 1) u.q1.2.2.1 +
           xCast X (by omega : n - 1 + 1 + 1 = n + 1) u.q1.2.2.1) := by
            rw [modA3_add_self, modA3_add_self, add_zero, add_zero]
      _ = _ := by abel

lemma ev_nat {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    (ev Y).comp (MEMap f) = f.comp (ev X) := by
  refine ChainMap.ext fun n u0 => ?_
  let u : MECarrier X n := u0
  change f.f n u.p.1.1 +
      xCast Y (sub_add_cancel n 1) (f.f (n - 1 + 1) u.q1.2.1.1) +
      xA3 • xCast Y (sub_add_cancel n 1) (f.f (n - 1 + 1) u.q2.2.1.1) +
      xCast Y (by omega : n - 2 + 1 + 1 = n) (f.f (n - 2 + 1 + 1) u.r.2.2.1) =
    f.f n (u.p.1.1 + xCast X (sub_add_cancel n 1) u.q1.2.1.1 +
      xA3 • xCast X (sub_add_cancel n 1) u.q2.2.1.1 +
      xCast X (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1)
  simp only [map_add, map_smul, xCast_map f.f]

/-- The spherical twist functor on objects: `F_obj X = mappingCone (ev X)`. -/
abbrev F_obj (X : BComplex k2 A3) : BComplex k2 A3 := mappingCone (ev X)

/-- The spherical twist functor on chain maps. -/
def F_map {X Y : BComplex k2 A3} (f : ChainMap X Y) : ChainMap (F_obj X) (F_obj Y) where
  f n :=
    { toFun := fun (p : MECarrier X (n + 1) × (X.obj n).carrier) =>
        (meMapLin f (n + 1) p.1, f.f n p.2)
      map_add' := fun (p q : MECarrier X (n + 1) × (X.obj n).carrier) =>
        Prod.ext (map_add _ p.1 q.1) (map_add _ p.2 q.2)
      map_smul' := fun a (p : MECarrier X (n + 1) × (X.obj n).carrier) =>
        Prod.ext (map_smul _ a p.1) (map_smul _ a p.2) }
  comm n p0 := by
    let p : MECarrier X (n + 1) × (X.obj n).carrier := p0
    apply Prod.ext
    · change -dME Y (n + 1) (meMapLin f (n + 1) p.1) =
        meMapLin f (n + 1 + 1) (-dME X (n + 1) p.1)
      rw [modA3_neg_eq, modA3_neg_eq]
      exact (MEMap f).comm (n + 1) p.1
    · change evLin Y (n + 1) (meMapLin f (n + 1) p.1) + Y.d n (f.f n p.2) =
        f.f (n + 1) (evLin X (n + 1) p.1 + X.d n p.2)
      have hnat := congrArg (fun (m : ChainMap (ME X) Y) => m.f (n + 1) p.1) (ev_nat f)
      rw [map_add, f.comm]
      exact congrArg (· + f.f (n + 1) (X.d n p.2)) hnat

lemma F_map_id (X : BComplex k2 A3) : F_map (ChainMap.id X) = ChainMap.id (F_obj X) :=
  ChainMap.ext fun _ _ => rfl

lemma F_map_comp {X Y Z : BComplex k2 A3} (f : ChainMap X Y) (g : ChainMap Y Z) :
    F_map (g.comp f) = (F_map g).comp (F_map f) :=
  ChainMap.ext fun _ _ => rfl

lemma F_map_add {X Y : BComplex k2 A3} (f g : ChainMap X Y) :
    F_map (f.add g) = (F_map f).add (F_map g) :=
  ChainMap.ext fun _ _ => rfl

lemma F_map_smul {X Y : BComplex k2 A3} (c : k2) (f : ChainMap X Y) :
    F_map (f.smul c) = (F_map f).smul c :=
  ChainMap.ext fun _ _ => rfl

lemma F_map_homotopic {X Y : BComplex k2 A3} {f g : ChainMap X Y}
    (h : ChainHomotopic f g) : ChainHomotopic (F_map f) (F_map g) := by
  rcases h with ⟨s, hs⟩
  let hE : ∀ n : ℤ, HomE X (n + 1) →ₗ[k2] HomE Y n := fun n =>
    { toFun := fun w =>
        (⟨s n w.1.1, by
            change xA3 • s n w.1.1 = 0
            rw [← map_smul, kerX_mem w.1, map_zero]⟩,
         ⟨s (n + 1) w.2.1.1, by
            change xA3sq • s (n + 1) w.2.1.1 = 0
            rw [← map_smul, kerX2_mem w.2.1, map_zero]⟩,
         ⟨s (n + 1 + 1) w.2.2.1, by
            change xA3 • s (n + 1 + 1) w.2.2.1 = 0
            rw [← map_smul, kerX_mem w.2.2, map_zero]⟩)
      map_add' := fun _ _ => Prod.ext (Subtype.ext (map_add _ _ _))
        (Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext (map_add _ _ _)))
      map_smul' := fun c w => by
        have hk : ∀ (m : ℤ) (v : (X.obj (m + 1)).carrier), s m (c • v) = c • s m v := fun m v => by
          rw [← algebraMap_smul A3 c v, map_smul, algebraMap_smul]
        exact Prod.ext (Subtype.ext (hk n w.1.1))
          (Prod.ext (Subtype.ext (hk (n + 1) w.2.1.1))
            (Subtype.ext (hk (n + 1 + 1) w.2.2.1))) }
  have hhE : ∀ n w, homEMap f (n + 1) w - homEMap g (n + 1) w =
      dHomE Y n (hE n w) + hE (n + 1) (dHomE X (n + 1) w) := fun n w => by
    apply Prod.ext
    · apply Subtype.ext
      change f.f (n + 1) w.1.1 - g.f (n + 1) w.1.1 =
        (Y.d n (s n w.1.1) + xA3 • s (n + 1) w.2.1.1) +
        s (n + 1) (X.d (n + 1) w.1.1 + xA3 • w.2.1.1)
      rw [map_add, map_smul, hs n w.1.1]
      calc Y.d n (s n w.1.1) + s (n + 1) (X.d (n + 1) w.1.1)
          = Y.d n (s n w.1.1) + s (n + 1) (X.d (n + 1) w.1.1) +
            (xA3 • s (n + 1) w.2.1.1 + xA3 • s (n + 1) w.2.1.1) := by
              rw [modA3_add_self, add_zero]
        _ = _ := by abel
    · apply Prod.ext
      · apply Subtype.ext
        change f.f (n + 1 + 1) w.2.1.1 - g.f (n + 1 + 1) w.2.1.1 =
          (Y.d (n + 1) (s (n + 1) w.2.1.1) + s (n + 1 + 1) w.2.2.1) +
          s (n + 1 + 1) (X.d (n + 1 + 1) w.2.1.1 + w.2.2.1)
        rw [map_add, hs (n + 1) w.2.1.1]
        calc Y.d (n + 1) (s (n + 1) w.2.1.1) + s (n + 1 + 1) (X.d (n + 1 + 1) w.2.1.1)
            = Y.d (n + 1) (s (n + 1) w.2.1.1) + s (n + 1 + 1) (X.d (n + 1 + 1) w.2.1.1) +
              (s (n + 1 + 1) w.2.2.1 + s (n + 1 + 1) w.2.2.1) := by rw [modA3_add_self, add_zero]
          _ = _ := by abel
      · apply Subtype.ext
        change f.f (n + 1 + 1 + 1) w.2.2.1 - g.f (n + 1 + 1 + 1) w.2.2.1 =
          Y.d (n + 1 + 1) (s (n + 1 + 1) w.2.2.1) +
          s (n + 1 + 1 + 1) (X.d (n + 1 + 1 + 1) w.2.2.1)
        exact hs (n + 1 + 1) w.2.2.1
  let hM : ∀ n : ℤ, MECarrier X (n + 1) →ₗ[A3] MECarrier Y n := liftHomEHomotopy hE
  have hhM : ∀ n (u : MECarrier X (n + 1)),
      meMapLin f (n + 1) u - meMapLin g (n + 1) u =
        dME Y n (hM n u) + hM (n + 1) (dME X (n + 1) u) := fun n u => by
    have hsub : meMapLin f (n + 1) u - meMapLin g (n + 1) u =
        ⟨(homEMap f (n + 1) - homEMap g (n + 1)) u.p,
         (homEMap f (n + 1 - 1) - homEMap g (n + 1 - 1)) u.q1,
         (homEMap f (n + 1 - 1) - homEMap g (n + 1 - 1)) u.q2,
         (homEMap f (n + 1 - 2) - homEMap g (n + 1 - 2)) u.r⟩ := by
      apply MECarrier.ext <;>
        (change homEMap f _ _ + homEMap g _ _ = homEMap f _ _ - homEMap g _ _;
         rw [sub_eq_add_neg (homEMap f _ _) (homEMap g _ _), modK2_neg_eq])
    rw [hsub]
    exact dME_liftHomEHomotopy_eq (fun m => homEMap f m - homEMap g m) hE hhE n u
  have hev_hM : ∀ n (u : MECarrier X (n + 1)),
      evLin Y n (hM n u) = s n (evLin X (n + 1) u) := fun n u => by
    have hxs : ∀ {m1 m2 m3 : ℤ} (hm : m1 = m2) (h31 : m3 = m1 + 1) (h32 : m3 = m2 + 1)
        (v : (X.obj m3).carrier),
        xCast Y hm (s m1 (xCast X h31 v)) = s m2 (xCast X h32 v) := by
      intro m1 m2 m3 hm h31 h32 v; subst hm; rfl
    change s n u.p.1.1 +
        xCast Y (sub_add_cancel n 1) (s (n - 1 + 1) (homE_eq X _ u.q1).2.1.1) +
        xA3 • xCast Y (sub_add_cancel n 1) (s (n - 1 + 1) (homE_eq X _ u.q2).2.1.1) +
        xCast Y (by omega : n - 2 + 1 + 1 = n) (s (n - 2 + 1 + 1) (homE_eq X _ u.r).2.2.1) =
      s n (u.p.1.1 + xCast X (sub_add_cancel (n + 1) 1) u.q1.2.1.1 +
        xA3 • xCast X (sub_add_cancel (n + 1) 1) u.q2.2.1.1 +
        xCast X (by omega : n + 1 - 2 + 1 + 1 = n + 1) u.r.2.2.1)
    simp only [map_add, map_smul, homE_eq_snd1, homE_eq_snd2]
    rw [hxs (sub_add_cancel n 1) _ (sub_add_cancel (n + 1) 1) u.q1.2.1.1,
      hxs (sub_add_cancel n 1) _ (sub_add_cancel (n + 1) 1) u.q2.2.1.1,
      hxs (by omega : n - 2 + 1 + 1 = n) _ (by omega : n + 1 - 2 + 1 + 1 = n + 1) u.r.2.2.1]
  let kLin : ∀ n, MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier →ₗ[A3]
      MECarrier Y (n + 1) × (Y.obj n).carrier := fun n =>
    { toFun := fun p => (hM (n + 1) p.1, s n p.2)
      map_add' := fun p q => Prod.ext (map_add _ p.1 q.1) (map_add _ p.2 q.2)
      map_smul' := fun a p => Prod.ext (map_smul _ a p.1) (map_smul _ a p.2) }
  refine ⟨kLin, fun n p0 => ?_⟩
  let p : MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier := p0
  apply Prod.ext
  · change meMapLin f (n + 1 + 1) p.1 - meMapLin g (n + 1 + 1) p.1 =
      -dME Y (n + 1) (hM (n + 1) p.1) + hM (n + 1 + 1) (-dME X (n + 1 + 1) p.1)
    rw [modA3_neg_eq, modA3_neg_eq]
    exact hhM (n + 1) p.1
  · change f.f (n + 1) p.2 - g.f (n + 1) p.2 =
      (evLin Y (n + 1) (hM (n + 1) p.1) + Y.d n (s n p.2)) +
      s (n + 1) (evLin X (n + 1 + 1) p.1 + X.d (n + 1) p.2)
    rw [map_add, hev_hM (n + 1) p.1, hs n p.2]
    calc Y.d n (s n p.2) + s (n + 1) (X.d (n + 1) p.2)
        = Y.d n (s n p.2) + s (n + 1) (X.d (n + 1) p.2) +
          (s (n + 1) (evLin X (n + 1 + 1) p.1) + s (n + 1) (evLin X (n + 1 + 1) p.1)) := by
            rw [modA3_add_self, add_zero]
      _ = _ := by abel

/-! ### Shift isomorphism `F_obj (shiftObj X) ≃ shiftObj (F_obj X)` (0 `xCast`!) -/

def shiftObjEquiv (X : BComplex k2 A3) (n : ℤ) :
    ((shiftObj X).obj n).carrier ≃ₗ[A3] (X.obj (n + 1)).carrier where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homEShift (X : BComplex k2 A3) (n : ℤ) : HomE (shiftObj X) n ≃ₗ[k2] HomE X (n + 1) where
  toFun w := w
  invFun w := w
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dHomE_shiftObj (X : BComplex k2 A3) (n : ℤ) (w : HomE (shiftObj X) n) :
    homEShift X (n + 1) (dHomE (shiftObj X) n w) = dHomE X (n + 1) (homEShift X n w) := by
  let w' : HomE X (n + 1) := homEShift X n w
  apply Prod.ext
  · apply Subtype.ext
    change -X.d (n + 1) w'.1.1 + xA3 • w'.2.1.1 = X.d (n + 1) w'.1.1 + xA3 • w'.2.1.1
    rw [modA3_neg_eq]
  · apply Prod.ext
    · apply Subtype.ext
      change -X.d (n + 1 + 1) w'.2.1.1 + w'.2.2.1 = X.d (n + 1 + 1) w'.2.1.1 + w'.2.2.1
      rw [modA3_neg_eq]
    · apply Subtype.ext
      change -X.d (n + 1 + 1 + 1) w'.2.2.1 = X.d (n + 1 + 1 + 1) w'.2.2.1
      rw [modA3_neg_eq]

lemma homE_eq_shiftObj (X : BComplex k2 A3) {m n : ℤ} (h : m = n) (w : HomE (shiftObj X) m) :
    homEShift X n (homE_eq (shiftObj X) h w) =
      homE_eq X (congrArg (· + 1) h) (homEShift X m w) := by
  subst h; rfl

def meShiftEquiv (X : BComplex k2 A3) (n : ℤ) :
    MECarrier (shiftObj X) n ≃ₗ[A3] MECarrier X (n + 1) where
  toFun u :=
    ⟨homEShift X n u.p,
     homE_eq X (by omega : n - 1 + 1 = n + 1 - 1) (homEShift X (n - 1) u.q1),
     homE_eq X (by omega : n - 1 + 1 = n + 1 - 1) (homEShift X (n - 1) u.q2),
     homE_eq X (by omega : n - 2 + 1 = n + 1 - 2) (homEShift X (n - 2) u.r)⟩
  invFun u :=
    ⟨(homEShift X n).symm u.p,
     (homEShift X (n - 1)).symm (homE_eq X (by omega : n + 1 - 1 = n - 1 + 1) u.q1),
     (homEShift X (n - 1)).symm (homE_eq X (by omega : n + 1 - 1 = n - 1 + 1) u.q2),
     (homEShift X (n - 2)).symm (homE_eq X (by omega : n + 1 - 2 = n - 2 + 1) u.r)⟩
  left_inv u := by
    apply MECarrier.ext
    · exact (homEShift X n).symm_apply_apply u.p
    · change (homEShift X (n - 1)).symm
          (homE_eq X _ (homE_eq X _ (homEShift X (n - 1) u.q1))) = u.q1
      rw [homE_eq_comp, homE_eq_rfl, (homEShift X (n - 1)).symm_apply_apply]
    · change (homEShift X (n - 1)).symm
          (homE_eq X _ (homE_eq X _ (homEShift X (n - 1) u.q2))) = u.q2
      rw [homE_eq_comp, homE_eq_rfl, (homEShift X (n - 1)).symm_apply_apply]
    · change (homEShift X (n - 2)).symm
          (homE_eq X _ (homE_eq X _ (homEShift X (n - 2) u.r))) = u.r
      rw [homE_eq_comp, homE_eq_rfl, (homEShift X (n - 2)).symm_apply_apply]
  right_inv u := by
    apply MECarrier.ext
    · exact (homEShift X n).apply_symm_apply u.p
    · change homE_eq X _
          (homEShift X (n - 1) ((homEShift X (n - 1)).symm (homE_eq X _ u.q1))) = u.q1
      rw [(homEShift X (n - 1)).apply_symm_apply, homE_eq_comp, homE_eq_rfl]
    · change homE_eq X _
          (homEShift X (n - 1) ((homEShift X (n - 1)).symm (homE_eq X _ u.q2))) = u.q2
      rw [(homEShift X (n - 1)).apply_symm_apply, homE_eq_comp, homE_eq_rfl]
    · change homE_eq X _
          (homEShift X (n - 2) ((homEShift X (n - 2)).symm (homE_eq X _ u.r))) = u.r
      rw [(homEShift X (n - 2)).apply_symm_apply, homE_eq_comp, homE_eq_rfl]
  map_add' u v := by apply MECarrier.ext <;> simp [map_add]
  map_smul' a u := by apply MECarrier.ext <;> simp [map_add, map_smul]

lemma meShiftEquiv_d (X : BComplex k2 A3) (n : ℤ) (u : MECarrier (shiftObj X) n) :
    dME X (n + 1) (meShiftEquiv X n u) =
      meShiftEquiv X (n + 1) (dME (shiftObj X) n u) := by
  have hd1 : ∀ {a b c d : ℤ} (hab : a + 1 = b) (hbd : b + 1 = d) (had : a + 1 = c)
      (hcd : c + 1 = d) (w : HomE (shiftObj X) a),
      homE_eq X hbd (dHomE X b (homE_eq X hab (homEShift X a w))) =
        homE_eq X hcd (homEShift X c (homE_eq (shiftObj X) had (dHomE (shiftObj X) a w))) := by
    intro a b c d hab hbd had hcd w
    subst hab; subst had; subst hcd
    exact (dHomE_shiftObj X a w).symm
  have hq : ∀ {a b c : ℤ} (hab : a = b) (hbc : b + 1 = c) (hac : a + 1 = c)
      (w : HomE (shiftObj X) a),
      homE_eq X hac (homEShift X a w) =
        homE_eq X hbc (homEShift X b (homE_eq (shiftObj X) hab w)) := by
    intro a b c hab hbc hac w
    subst hab; rfl
  have hq2 : ∀ {a b c d : ℤ} (hab : a + 1 = b) (hbd : b = d) (hac : a = c) (hcd : c + 1 = d)
      (w : HomE (shiftObj X) a),
      homE_eq X hbd (homE_eq X hab (homEShift X a w)) =
        homE_eq X hcd (homEShift X c (homE_eq (shiftObj X) hac w)) := by
    intro a b c d hab hbd hac hcd w
    subst hab; subst hac; subst hbd; rfl
  apply MECarrier.ext
  · exact (dHomE_shiftObj X n u.p).symm
  · exact hd1 (by omega : n - 1 + 1 = n + 1 - 1) (by omega)
      (by omega : n - 1 + 1 = n + 1 - 1) (by omega) u.q1
  · change homE_eq X _ (dHomE X (n + 1 - 1) (homE_eq X _ (homEShift X (n - 1) u.q2))) +
        homE_eq X _ (homEShift X n u.p) =
      homE_eq X _ (homEShift X (n + 1 - 1)
        (homE_eq (shiftObj X) _ (dHomE (shiftObj X) (n - 1) u.q2) +
          homE_eq (shiftObj X) _ u.p))
    rw [map_add, map_add,
      hd1 (by omega : n - 1 + 1 = n + 1 - 1) (by omega)
        (by omega : n - 1 + 1 = n + 1 - 1) (by omega) u.q2,
      hq (by omega : n = n + 1 - 1) (by omega) (by omega) u.p]
  · change homE_eq X _ (dHomE X (n + 1 - 2) (homE_eq X _ (homEShift X (n - 2) u.r))) +
        homE_eq X _ (homE_eq X _ (homEShift X (n - 1) u.q1)) =
      homE_eq X _ (homEShift X (n + 1 - 2)
        (homE_eq (shiftObj X) _ (dHomE (shiftObj X) (n - 2) u.r) +
          homE_eq (shiftObj X) _ u.q1))
    rw [map_add, map_add,
      hd1 (by omega : n - 2 + 1 = n + 1 - 2) (by omega)
        (by omega : n - 2 + 1 = n + 1 - 2) (by omega) u.r,
      hq2 (by omega : n - 1 + 1 = n + 1 - 1) (by omega)
        (by omega : n - 1 = n + 1 - 2) (by omega) u.q1]

lemma meShiftEquiv_ev (X : BComplex k2 A3) (n : ℤ) (u : MECarrier (shiftObj X) n) :
    evLin X (n + 1) (meShiftEquiv X n u) = shiftObjEquiv X n (evLin (shiftObj X) n u) := by
  have hx : ∀ {m1 m2 : ℤ} (h : m1 = m2) (v : ((shiftObj X).obj m1).carrier),
      shiftObjEquiv X m2 (xCast (shiftObj X) h v) =
        xCast X (congrArg (· + 1) h) (shiftObjEquiv X m1 v) := by
    intro m1 m2 h v; subst h; rfl
  have h1 : ∀ {m1 m2 : ℤ} (h : m1 = m2) (w : HomE (shiftObj X) m1),
      xCast X (congrArg (· + 1) h) (homEShift X m1 w).1.1 =
        shiftObjEquiv X m2 (xCast (shiftObj X) h w.1.1) := by
    intro m1 m2 h w; subst h; rfl
  have h2 : ∀ {a b c : ℤ} (hab : a + 1 = b) (hbc : b + 1 = c + 1) (hac : a + 1 = c)
      (w : HomE (shiftObj X) a),
      xCast X hbc (homE_eq X hab (homEShift X a w)).2.1.1 =
        shiftObjEquiv X c (xCast (shiftObj X) hac w.2.1.1) := by
    intro a b c hab hbc hac w; subst hab; subst hac; rfl
  have h3 : ∀ {a b c : ℤ} (hab : a + 1 = b) (hbc : b + 1 + 1 = c + 1) (hac : a + 1 + 1 = c)
      (w : HomE (shiftObj X) a),
      xCast X hbc (homE_eq X hab (homEShift X a w)).2.2.1 =
        shiftObjEquiv X c (xCast (shiftObj X) hac w.2.2.1) := by
    intro a b c hab hbc hac w; subst hab; subst hac; rfl
  change (homEShift X n u.p).1.1 +
      xCast X (sub_add_cancel (n + 1) 1) (homE_eq X _ (homEShift X (n - 1) u.q1)).2.1.1 +
      xA3 • xCast X (sub_add_cancel (n + 1) 1) (homE_eq X _ (homEShift X (n - 1) u.q2)).2.1.1 +
      xCast X (by omega : n + 1 - 2 + 1 + 1 = n + 1)
        (homE_eq X _ (homEShift X (n - 2) u.r)).2.2.1 =
    shiftObjEquiv X n (u.p.1.1 +
      xCast (shiftObj X) (sub_add_cancel n 1) u.q1.2.1.1 +
      xA3 • xCast (shiftObj X) (sub_add_cancel n 1) u.q2.2.1.1 +
      xCast (shiftObj X) (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1)
  rw [map_add, map_add, map_add, map_smul,
    h2 (by omega : n - 1 + 1 = n + 1 - 1) (sub_add_cancel (n + 1) 1) (sub_add_cancel n 1) u.q1,
    h2 (by omega : n - 1 + 1 = n + 1 - 1) (sub_add_cancel (n + 1) 1) (sub_add_cancel n 1) u.q2,
    h3 (by omega : n - 2 + 1 = n + 1 - 2) (by omega) (by omega) u.r]
  rfl

def F_shiftIso (X : BComplex k2 A3) : ChainMap (F_obj (shiftObj X)) (shiftObj (F_obj X)) where
  f n :=
    { toFun := fun (p : MECarrier (shiftObj X) (n + 1) × ((shiftObj X).obj n).carrier) =>
        (meShiftEquiv X (n + 1) p.1, shiftObjEquiv X n p.2)
      map_add' := fun (p q : MECarrier (shiftObj X) (n + 1) × ((shiftObj X).obj n).carrier) =>
        Prod.ext (map_add _ p.1 q.1) (map_add _ p.2 q.2)
      map_smul' := fun a (p : MECarrier (shiftObj X) (n + 1) × ((shiftObj X).obj n).carrier) =>
        Prod.ext (map_smul _ a p.1) (map_smul _ a p.2) }
  comm n p0 := by
    let p : MECarrier (shiftObj X) (n + 1) × ((shiftObj X).obj n).carrier := p0
    apply Prod.ext
    · change -(-dME X (n + 1 + 1) (meShiftEquiv X (n + 1) p.1)) =
        meShiftEquiv X (n + 1 + 1) (-dME (shiftObj X) (n + 1) p.1)
      rw [modA3_neg_eq, modA3_neg_eq, modA3_neg_eq, meShiftEquiv_d]
    · change -(evLin X (n + 1 + 1) (meShiftEquiv X (n + 1) p.1) +
          X.d (n + 1) (shiftObjEquiv X n p.2)) =
        shiftObjEquiv X (n + 1) (evLin (shiftObj X) (n + 1) p.1 + (shiftObj X).d n p.2)
      rw [map_add, modA3_neg_eq, meShiftEquiv_ev]
      congr 1
      change X.d (n + 1) (shiftObjEquiv X n p.2) = -X.d (n + 1) (shiftObjEquiv X n p.2)
      rw [modA3_neg_eq]

def F_shiftIsoInv (X : BComplex k2 A3) : ChainMap (shiftObj (F_obj X)) (F_obj (shiftObj X)) where
  f n :=
    { toFun := fun (p : MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier) =>
        ((meShiftEquiv X (n + 1)).symm p.1, (shiftObjEquiv X n).symm p.2)
      map_add' := fun (p q : MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier) =>
        Prod.ext (map_add _ p.1 q.1) (map_add _ p.2 q.2)
      map_smul' := fun a (p : MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier) =>
        Prod.ext (map_smul _ a p.1) (map_smul _ a p.2) }
  comm n p0 := by
    let p : MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier := p0
    apply Prod.ext
    · apply (meShiftEquiv X (n + 1 + 1)).injective
      change meShiftEquiv X (n + 1 + 1)
          (-dME (shiftObj X) (n + 1) ((meShiftEquiv X (n + 1)).symm p.1)) =
        meShiftEquiv X (n + 1 + 1)
          ((meShiftEquiv X (n + 1 + 1)).symm (-(-dME X (n + 1 + 1) p.1)))
      rw [modA3_neg_eq, modA3_neg_eq, modA3_neg_eq, LinearEquiv.apply_symm_apply,
        ← meShiftEquiv_d, LinearEquiv.apply_symm_apply]
    · apply (shiftObjEquiv X (n + 1)).injective
      change shiftObjEquiv X (n + 1) (evLin (shiftObj X) (n + 1) ((meShiftEquiv X (n + 1)).symm p.1)
          + (shiftObj X).d n ((shiftObjEquiv X n).symm p.2)) =
        shiftObjEquiv X (n + 1) ((shiftObjEquiv X (n + 1)).symm
          (-(evLin X (n + 1 + 1) p.1 + X.d (n + 1) p.2)))
      rw [map_add, ← meShiftEquiv_ev, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, modA3_neg_eq]
      congr 1
      change -X.d (n + 1) p.2 = X.d (n + 1) p.2
      rw [modA3_neg_eq]

lemma F_shiftIso_left (X : BComplex k2 A3) :
    (F_shiftIsoInv X).comp (F_shiftIso X) = ChainMap.id (F_obj (shiftObj X)) :=
  ChainMap.ext fun n p0 => by
    let p : MECarrier (shiftObj X) (n + 1) × ((shiftObj X).obj n).carrier := p0
    exact Prod.ext ((meShiftEquiv X (n + 1)).symm_apply_apply p.1)
      ((shiftObjEquiv X n).symm_apply_apply p.2)

lemma F_shiftIso_right (X : BComplex k2 A3) :
    (F_shiftIso X).comp (F_shiftIsoInv X) = ChainMap.id (shiftObj (F_obj X)) :=
  ChainMap.ext fun n p0 => by
    let p : MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier := p0
    exact Prod.ext ((meShiftEquiv X (n + 1)).apply_symm_apply p.1)
      ((shiftObjEquiv X n).apply_symm_apply p.2)

lemma F_shiftIso_nat {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    (shiftMap (F_map f)).comp (F_shiftIso X) = (F_shiftIso Y).comp (F_map (shiftMap f)) := by
  refine ChainMap.ext fun n p0 => ?_
  let p : MECarrier (shiftObj X) (n + 1) × ((shiftObj X).obj n).carrier := p0
  refine Prod.ext ?_ rfl
  apply MECarrier.ext
  · rfl
  · exact (homEMap_eq f _ (homEShift X (n + 1 - 1) p.1.q1))
  · exact (homEMap_eq f _ (homEShift X (n + 1 - 1) p.1.q2))
  · exact (homEMap_eq f _ (homEShift X (n + 1 - 2) p.1.r))

/-! ### Cone preservation `F_obj (mappingCone f) ≃ mappingCone (F_map f)` (0 `xCast`!) -/

def homEConeEquiv {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ) :
    HomE (mappingCone f) n ≃ₗ[k2] HomE X (n + 1) × HomE Y n where
  toFun w :=
    ((⟨w.1.1.1, congrArg Prod.fst (kerX_mem w.1)⟩,
      ⟨w.2.1.1.1, congrArg Prod.fst (kerX2_mem w.2.1)⟩,
      ⟨w.2.2.1.1, congrArg Prod.fst (kerX_mem w.2.2)⟩),
     (⟨w.1.1.2, congrArg Prod.snd (kerX_mem w.1)⟩,
      ⟨w.2.1.1.2, congrArg Prod.snd (kerX2_mem w.2.1)⟩,
      ⟨w.2.2.1.2, congrArg Prod.snd (kerX_mem w.2.2)⟩))
  invFun t :=
    (⟨(t.1.1.1, t.2.1.1), Prod.ext (kerX_mem t.1.1) (kerX_mem t.2.1)⟩,
     ⟨(t.1.2.1.1, t.2.2.1.1), Prod.ext (kerX2_mem t.1.2.1) (kerX2_mem t.2.2.1)⟩,
     ⟨(t.1.2.2.1, t.2.2.2.1), Prod.ext (kerX_mem t.1.2.2) (kerX_mem t.2.2.2)⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma homEConeEquiv_d {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ)
    (w : HomE (mappingCone f) n) :
    homEConeEquiv f (n + 1) (dHomE (mappingCone f) n w) =
      (dHomE X (n + 1) (homEConeEquiv f n w).1,
       homEMap f (n + 1) (homEConeEquiv f n w).1 + dHomE Y n (homEConeEquiv f n w).2) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      change -X.d (n + 1) w.1.1.1 + xA3 • w.2.1.1.1 = X.d (n + 1) w.1.1.1 + xA3 • w.2.1.1.1
      rw [modA3_neg_eq]
    · apply Prod.ext
      · apply Subtype.ext
        change -X.d (n + 1 + 1) w.2.1.1.1 + w.2.2.1.1 =
          X.d (n + 1 + 1) w.2.1.1.1 + w.2.2.1.1
        rw [modA3_neg_eq]
      · apply Subtype.ext
        change -X.d (n + 1 + 1 + 1) w.2.2.1.1 = X.d (n + 1 + 1 + 1) w.2.2.1.1
        rw [modA3_neg_eq]
  · apply Prod.ext
    · apply Subtype.ext
      change (f.f (n + 1) w.1.1.1 + Y.d n w.1.1.2) + xA3 • w.2.1.1.2 =
        f.f (n + 1) w.1.1.1 + (Y.d n w.1.1.2 + xA3 • w.2.1.1.2)
      abel
    · apply Prod.ext
      · apply Subtype.ext
        change (f.f (n + 1 + 1) w.2.1.1.1 + Y.d (n + 1) w.2.1.1.2) + w.2.2.1.2 =
          f.f (n + 1 + 1) w.2.1.1.1 + (Y.d (n + 1) w.2.1.1.2 + w.2.2.1.2)
        abel
      · rfl

lemma homEConeEquiv_eq {X Y : BComplex k2 A3} (f : ChainMap X Y) {m n : ℤ} (h : m = n)
    (w : HomE (mappingCone f) m) :
    homEConeEquiv f n (homE_eq (mappingCone f) h w) =
      (homE_eq X (congrArg (· + 1) h) (homEConeEquiv f m w).1,
       homE_eq Y h (homEConeEquiv f m w).2) := by
  subst h; rfl

def meConeEquiv {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ) :
    MECarrier (mappingCone f) n ≃ₗ[A3] MECarrier X (n + 1) × MECarrier Y n where
  toFun u :=
    (⟨(homEConeEquiv f n u.p).1,
      homE_eq X (by omega : n - 1 + 1 = n + 1 - 1) (homEConeEquiv f (n - 1) u.q1).1,
      homE_eq X (by omega : n - 1 + 1 = n + 1 - 1) (homEConeEquiv f (n - 1) u.q2).1,
      homE_eq X (by omega : n - 2 + 1 = n + 1 - 2) (homEConeEquiv f (n - 2) u.r).1⟩,
     ⟨(homEConeEquiv f n u.p).2,
      (homEConeEquiv f (n - 1) u.q1).2,
      (homEConeEquiv f (n - 1) u.q2).2,
      (homEConeEquiv f (n - 2) u.r).2⟩)
  invFun t :=
    ⟨(homEConeEquiv f n).symm (t.1.p, t.2.p),
     (homEConeEquiv f (n - 1)).symm (homE_eq X (by omega) t.1.q1, t.2.q1),
     (homEConeEquiv f (n - 1)).symm (homE_eq X (by omega) t.1.q2, t.2.q2),
     (homEConeEquiv f (n - 2)).symm (homE_eq X (by omega) t.1.r, t.2.r)⟩
  left_inv u := by apply MECarrier.ext <;> simp [homE_eq_comp]
  right_inv t := by
    apply Prod.ext
    · apply MECarrier.ext <;> simp [homE_eq_comp]
    · apply MECarrier.ext <;> simp
  map_add' _ _ := by apply Prod.ext <;> apply MECarrier.ext <;> simp [map_add]
  map_smul' _ _ := by apply Prod.ext <;> apply MECarrier.ext <;> simp [map_add, map_smul]

lemma meConeEquiv_d {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ)
    (u : MECarrier (mappingCone f) n) :
    meConeEquiv f (n + 1) (dME (mappingCone f) n u) =
      (dME X (n + 1) (meConeEquiv f n u).1,
       meMapLin f (n + 1) (meConeEquiv f n u).1 + dME Y n (meConeEquiv f n u).2) := by
  have hd1 : ∀ m w, (homEConeEquiv f (m + 1) (dHomE (mappingCone f) m w)).1 =
      dHomE X (m + 1) (homEConeEquiv f m w).1 := fun m w =>
    congrArg Prod.fst (homEConeEquiv_d f m w)
  have hd2 : ∀ m w, (homEConeEquiv f (m + 1) (dHomE (mappingCone f) m w)).2 =
      homEMap f (m + 1) (homEConeEquiv f m w).1 + dHomE Y m (homEConeEquiv f m w).2 := fun m w =>
    congrArg Prod.snd (homEConeEquiv_d f m w)
  have heq1 : ∀ {m1 m2 : ℤ} (h : m1 = m2) w,
      (homEConeEquiv f m2 (homE_eq (mappingCone f) h w)).1 =
        homE_eq X (congrArg (· + 1) h) (homEConeEquiv f m1 w).1 := fun h w =>
    congrArg Prod.fst (homEConeEquiv_eq f h w)
  have heq2 : ∀ {m1 m2 : ℤ} (h : m1 = m2) w,
      (homEConeEquiv f m2 (homE_eq (mappingCone f) h w)).2 =
        homE_eq Y h (homEConeEquiv f m1 w).2 := fun h w =>
    congrArg Prod.snd (homEConeEquiv_eq f h w)
  have hdX : ∀ {a b c : ℤ} (hab : a = b) (hbc : b + 1 = c) (hac : a + 1 = c) (w : HomE X a),
      homE_eq X hbc (dHomE X b (homE_eq X hab w)) = homE_eq X hac (dHomE X a w) := by
    intro a b c hab hbc hac w; subst hab; rfl
  have hsnd1 : ∀ {a b : ℤ} (hab : a + 1 = b) (w : HomE (mappingCone f) a),
      (homEConeEquiv f b (homE_eq (mappingCone f) hab (dHomE (mappingCone f) a w))).2 =
      homEMap f b (homE_eq X hab (homEConeEquiv f a w).1) +
        homE_eq Y hab (dHomE Y a (homEConeEquiv f a w).2) := by
    intro a b hab w; subst hab; exact hd2 a w
  have hsnd2 : ∀ {a b c : ℤ} (hab : a + 1 = b) (hcb : c = b)
      (w : HomE (mappingCone f) a) (z : HomE (mappingCone f) c),
      (homEConeEquiv f b
        (homE_eq (mappingCone f) hab (dHomE (mappingCone f) a w) +
          homE_eq (mappingCone f) hcb z)).2 =
      homEMap f b (homE_eq X hab (homEConeEquiv f a w).1) +
        (homE_eq Y hab (dHomE Y a (homEConeEquiv f a w).2) +
          homE_eq Y hcb (homEConeEquiv f c z).2) := by
    intro a b c hab hcb w z
    subst hab; subst hcb
    change (homEConeEquiv f (a + 1) (dHomE (mappingCone f) a w + z)).2 =
      homEMap f (a + 1) (homEConeEquiv f a w).1 +
        (dHomE Y a (homEConeEquiv f a w).2 + (homEConeEquiv f (a + 1) z).2)
    rw [map_add, Prod.snd_add, hd2, add_assoc]
  have hfst1 : ∀ {a b d : ℤ} (hab : a + 1 = b) (hbd : b + 1 = d)
      (w : HomE (mappingCone f) a),
      homE_eq X hbd (homEConeEquiv f b (homE_eq (mappingCone f) hab
        (dHomE (mappingCone f) a w))).1 =
      homE_eq X hbd (dHomE X b (homE_eq X hab (homEConeEquiv f a w).1)) := by
    intro a b d hab hbd w; subst hab; subst hbd; exact hd1 a w
  have hfst2 : ∀ {a b c d : ℤ} (hab : a + 1 = b) (hcb : c = b) (hbd : b + 1 = d)
      (hcd : c + 1 = d) (w : HomE (mappingCone f) a) (z : HomE (mappingCone f) c),
      homE_eq X hbd (homEConeEquiv f b
        (homE_eq (mappingCone f) hab (dHomE (mappingCone f) a w) +
          homE_eq (mappingCone f) hcb z)).1 =
      homE_eq X hbd (dHomE X b (homE_eq X hab (homEConeEquiv f a w).1)) +
        homE_eq X hcd (homEConeEquiv f c z).1 := by
    intro a b c d hab hcb hbd hcd w z
    subst hab; subst hcb; subst hbd
    change (homEConeEquiv f (a + 1) (dHomE (mappingCone f) a w + z)).1 =
      dHomE X (a + 1) (homEConeEquiv f a w).1 + (homEConeEquiv f (a + 1) z).1
    rw [map_add, Prod.fst_add, hd1]
  have hfst3 : ∀ {a b c d e : ℤ} (hab : a + 1 = b) (hcb : c = b) (hbd : b + 1 = d)
      (hce : c + 1 = e) (hed : e = d) (w : HomE (mappingCone f) a) (z : HomE (mappingCone f) c),
      homE_eq X hbd (homEConeEquiv f b
        (homE_eq (mappingCone f) hab (dHomE (mappingCone f) a w) +
          homE_eq (mappingCone f) hcb z)).1 =
      homE_eq X hbd (dHomE X b (homE_eq X hab (homEConeEquiv f a w).1)) +
        homE_eq X hed (homE_eq X hce (homEConeEquiv f c z).1) := by
    intro a b c d e hab hcb hbd hce hed w z
    subst hab; subst hcb; subst hbd; subst hce
    change (homEConeEquiv f (a + 1) (dHomE (mappingCone f) a w + z)).1 =
      dHomE X (a + 1) (homEConeEquiv f a w).1 + (homEConeEquiv f (a + 1) z).1
    rw [map_add, Prod.fst_add, hd1]
  apply Prod.ext
  · apply MECarrier.ext
    · exact hd1 n u.p
    · exact hfst1 (by omega : n - 1 + 1 = n + 1 - 1) (by omega) u.q1
    · exact hfst2 (by omega : n - 1 + 1 = n + 1 - 1) (by omega : n = n + 1 - 1)
        (by omega) (by omega) u.q2 u.p
    · exact hfst3 (by omega : n - 2 + 1 = n + 1 - 2) (by omega : n - 1 = n + 1 - 2)
        (by omega) (by omega : n - 1 + 1 = n + 1 - 1) (by omega) u.r u.q1
  · apply MECarrier.ext
    · exact hd2 n u.p
    · exact hsnd1 (by omega : n - 1 + 1 = n + 1 - 1) u.q1
    · exact hsnd2 (by omega : n - 1 + 1 = n + 1 - 1) (by omega : n = n + 1 - 1) u.q2 u.p
    · exact hsnd2 (by omega : n - 2 + 1 = n + 1 - 2) (by omega : n - 1 = n + 1 - 2) u.r u.q1

lemma meConeEquiv_ev {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ)
    (u : MECarrier (mappingCone f) n) :
    evLin (mappingCone f) n u =
      (evLin X (n + 1) (meConeEquiv f n u).1, evLin Y n (meConeEquiv f n u).2) := by
  have hx1 : ∀ {m1 m2 : ℤ} (h : m1 = m2) (v : ((mappingCone f).obj m1).carrier),
      (xCast (mappingCone f) h v).1 = xCast X (congrArg (· + 1) h) v.1 := by
    intro m1 m2 h v; subst h; rfl
  have hx2 : ∀ {m1 m2 : ℤ} (h : m1 = m2) (v : ((mappingCone f).obj m1).carrier),
      (xCast (mappingCone f) h v).2 = xCast Y h v.2 := by
    intro m1 m2 h v; subst h; rfl
  apply Prod.ext
  · change u.p.1.1.1 +
        (xCast (mappingCone f) (sub_add_cancel n 1) u.q1.2.1.1).1 +
        xA3 • (xCast (mappingCone f) (sub_add_cancel n 1) u.q2.2.1.1).1 +
        (xCast (mappingCone f) (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1).1 =
      u.p.1.1.1 +
        xCast X (sub_add_cancel (n + 1) 1)
          (homE_eq X _ (homEConeEquiv f (n - 1) u.q1).1).2.1.1 +
        xA3 • xCast X (sub_add_cancel (n + 1) 1)
          (homE_eq X _ (homEConeEquiv f (n - 1) u.q2).1).2.1.1 +
        xCast X (by omega : n + 1 - 2 + 1 + 1 = n + 1)
          (homE_eq X _ (homEConeEquiv f (n - 2) u.r).1).2.2.1
    simp only [hx1, homE_eq_snd1, homE_eq_snd2, xCast_comp]
    rfl
  · change u.p.1.1.2 +
        (xCast (mappingCone f) (sub_add_cancel n 1) u.q1.2.1.1).2 +
        xA3 • (xCast (mappingCone f) (sub_add_cancel n 1) u.q2.2.1.1).2 +
        (xCast (mappingCone f) (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1).2 =
      u.p.1.1.2 +
        xCast Y (sub_add_cancel n 1) u.q1.2.1.1.2 +
        xA3 • xCast Y (sub_add_cancel n 1) u.q2.2.1.1.2 +
        xCast Y (by omega : n - 2 + 1 + 1 = n) u.r.2.2.1.2
    simp only [hx2]

def F_coneIsoLin {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ) :
    (MECarrier (mappingCone f) (n + 1) × ((X.obj (n + 1)).carrier × (Y.obj n).carrier)) →ₗ[A3]
    ((MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier) ×
     (MECarrier Y (n + 1) × (Y.obj n).carrier)) where
  toFun p := (((meConeEquiv f (n + 1) p.1).1, p.2.1), ((meConeEquiv f (n + 1) p.1).2, p.2.2))
  map_add' p q := by
    rcases p with ⟨p1, p21, p22⟩; rcases q with ⟨q1, q21, q22⟩
    simp only [Prod.mk_add_mk, map_add]; rfl
  map_smul' a p := by
    rcases p with ⟨p1, p21, p22⟩
    simp only [Prod.smul_mk, map_smul]; rfl

def F_coneIsoInvLin {X Y : BComplex k2 A3} (f : ChainMap X Y) (n : ℤ) :
    ((MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier) ×
     (MECarrier Y (n + 1) × (Y.obj n).carrier)) →ₗ[A3]
    (MECarrier (mappingCone f) (n + 1) × ((X.obj (n + 1)).carrier × (Y.obj n).carrier)) where
  toFun q := ((meConeEquiv f (n + 1)).symm (q.1.1, q.2.1), (q.1.2, q.2.2))
  map_add' p q := by
    rcases p with ⟨⟨p11, p12⟩, ⟨p21, p22⟩⟩; rcases q with ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩
    change ((meConeEquiv f (n + 1)).symm ((p11, p21) + (q11, q21)), (p12 + q12, p22 + q22)) = _
    rw [map_add]; rfl
  map_smul' a p := by
    rcases p with ⟨⟨p11, p12⟩, ⟨p21, p22⟩⟩
    change ((meConeEquiv f (n + 1)).symm (a • (p11, p21)), (a • p12, a • p22)) = _
    rw [map_smul]; rfl

def F_coneIso {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    ChainMap (F_obj (mappingCone f)) (mappingCone (F_map f)) where
  f := F_coneIsoLin f
  comm n p0 := by
    let p : MECarrier (mappingCone f) (n + 1) ×
        ((X.obj (n + 1)).carrier × (Y.obj n).carrier) := p0
    have hd := meConeEquiv_d f (n + 1) p.1
    have hev := meConeEquiv_ev f (n + 1) p.1
    apply Prod.ext
    · apply Prod.ext
      · change -(-dME X (n + 1 + 1) (meConeEquiv f (n + 1) p.1).1) =
          (meConeEquiv f (n + 1 + 1) (-dME (mappingCone f) (n + 1) p.1)).1
        rw [modA3_neg_eq, modA3_neg_eq, modA3_neg_eq, hd]
      · change -(evLin X (n + 1 + 1) (meConeEquiv f (n + 1) p.1).1 + X.d (n + 1) p.2.1) =
          (evLin (mappingCone f) (n + 1) p.1).1 + (-X.d (n + 1) p.2.1)
        rw [modA3_neg_eq, modA3_neg_eq, hev]
    · apply Prod.ext
      · change meMapLin f (n + 1 + 1) (meConeEquiv f (n + 1) p.1).1 +
            (-dME Y (n + 1) (meConeEquiv f (n + 1) p.1).2) =
          (meConeEquiv f (n + 1 + 1) (-dME (mappingCone f) (n + 1) p.1)).2
        rw [modA3_neg_eq, modA3_neg_eq, hd]
      · change f.f (n + 1) p.2.1 +
            (evLin Y (n + 1) (meConeEquiv f (n + 1) p.1).2 + Y.d n p.2.2) =
          (evLin (mappingCone f) (n + 1) p.1).2 + (f.f (n + 1) p.2.1 + Y.d n p.2.2)
        rw [hev]; abel

def F_coneIsoInv {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    ChainMap (mappingCone (F_map f)) (F_obj (mappingCone f)) where
  f := F_coneIsoInvLin f
  comm n q0 := by
    have hcomp : ∀ m (r : ((mappingCone (F_map f)).obj m).carrier),
        (F_coneIso f).f m (F_coneIsoInvLin f m r) = r := fun m r => by
      rcases r with ⟨⟨r11, r12⟩, ⟨r21, r22⟩⟩
      change (((meConeEquiv f (m + 1) ((meConeEquiv f (m + 1)).symm (r11, r21))).1, r12),
        ((meConeEquiv f (m + 1) ((meConeEquiv f (m + 1)).symm (r11, r21))).2, r22)) = _
      rw [(meConeEquiv f (m + 1)).apply_symm_apply]; rfl
    have hinj : ∀ m, Function.Injective ((F_coneIso f).f m) := by
      intro m a0 b0 hab
      let a : MECarrier (mappingCone f) (m + 1) ×
          ((X.obj (m + 1)).carrier × (Y.obj m).carrier) := a0
      let b : MECarrier (mappingCone f) (m + 1) ×
          ((X.obj (m + 1)).carrier × (Y.obj m).carrier) := b0
      have h1 : (meConeEquiv f (m + 1) a.1).1 = (meConeEquiv f (m + 1) b.1).1 :=
        congrArg (fun z => z.1.1) hab
      have h2 : (meConeEquiv f (m + 1) a.1).2 = (meConeEquiv f (m + 1) b.1).2 :=
        congrArg (fun z => z.2.1) hab
      have h3 : a.2.1 = b.2.1 := congrArg (fun z => z.1.2) hab
      have h4 : a.2.2 = b.2.2 := congrArg (fun z => z.2.2) hab
      exact Prod.ext ((meConeEquiv f (m + 1)).injective (Prod.ext h1 h2)) (Prod.ext h3 h4)
    apply hinj (n + 1)
    change (F_coneIso f).f (n + 1) ((F_obj (mappingCone f)).d n (F_coneIsoInvLin f n q0)) =
      (F_coneIso f).f (n + 1) (F_coneIsoInvLin f (n + 1) ((mappingCone (F_map f)).d n q0))
    rw [← (F_coneIso f).comm n (F_coneIsoInvLin f n q0), hcomp n q0, hcomp (n + 1)]

lemma F_preservesCone {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    ∃ (c : ChainMap (F_obj (mappingCone f)) (mappingCone (F_map f)))
      (cInv : ChainMap (mappingCone (F_map f)) (F_obj (mappingCone f))),
      ChainHomotopic (cInv.comp c) (ChainMap.id (F_obj (mappingCone f))) ∧
      ChainHomotopic (c.comp cInv) (ChainMap.id (mappingCone (F_map f))) ∧
      ChainHomotopic (c.comp (F_map (coneIn f))) (coneIn (F_map f)) ∧
      ChainHomotopic ((coneOut (F_map f)).comp c) ((F_shiftIso X).comp (F_map (coneOut f))) := by
  refine ⟨F_coneIso f, F_coneIsoInv f, ?_, ?_, ?_, ?_⟩
  · refine chainHomotopic_of_eq (ChainMap.ext fun n p0 => ?_)
    let p : MECarrier (mappingCone f) (n + 1) ×
        ((X.obj (n + 1)).carrier × (Y.obj n).carrier) := p0
    exact Prod.ext ((meConeEquiv f (n + 1)).symm_apply_apply p.1) rfl
  · refine chainHomotopic_of_eq (ChainMap.ext fun n q0 => ?_)
    rcases q0 with ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩
    change (((meConeEquiv f (n + 1) ((meConeEquiv f (n + 1)).symm (q11, q21))).1, q12),
      ((meConeEquiv f (n + 1) ((meConeEquiv f (n + 1)).symm (q11, q21))).2, q22)) = _
    rw [(meConeEquiv f (n + 1)).apply_symm_apply]; rfl
  · refine chainHomotopic_of_eq (ChainMap.ext fun n p0 => ?_)
    let p : MECarrier Y (n + 1) × (Y.obj n).carrier := p0
    apply Prod.ext
    · apply Prod.ext
      · apply MECarrier.ext
        · rfl
        · change homE_eq X _ 0 = 0; exact map_zero _
        · change homE_eq X _ 0 = 0; exact map_zero _
        · change homE_eq X _ 0 = 0; exact map_zero _
      · rfl
    · apply Prod.ext
      · apply MECarrier.ext <;> rfl
      · rfl
  · refine chainHomotopic_of_eq (ChainMap.ext fun n p0 => ?_)
    rfl

lemma F_preservesAcyclic (X : BComplex k2 A3) : IsAcyclic X ↔ IsAcyclic (F_obj X) :=
  isAcyclic_cone_iff_of_acyclic_src (ev X) (ME_isAcyclic X)

lemma F_preservesQuasiIso {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    IsQuasiIso f ↔ IsQuasiIso (F_map f) := by
  obtain ⟨c, cInv, h1, h2, _, _⟩ := F_preservesCone f
  have hhe : HomotopyEquiv (F_obj (mappingCone f)) (mappingCone (F_map f)) :=
    ⟨c, cInv, h1, h2⟩
  exact (F_preservesAcyclic (mappingCone f)).trans (isAcyclic_of_homotopyEquiv hhe)

/-! ### Evaluation of `F` on `singleComplex M3`, `singleComplex M2`, `singleComplex M1` -/

/-- Explicit homotopy inverse to `coneIn (ev X)` given a contracting homotopy `hM` on `ME X`. -/
lemma coneIn_ev_retract (X : BComplex k2 A3)
    (hM : ∀ n : ℤ, MECarrier X (n + 1) →ₗ[A3] MECarrier X n)
    (hhM : ∀ n (u : MECarrier X (n + 1)),
      u = dME X n (hM n u) + hM (n + 1) (dME X (n + 1) u)) :
    ∃ g : ChainMap (F_obj X) X,
      g.comp (coneIn (ev X)) = ChainMap.id X ∧
      ChainHomotopic ((coneIn (ev X)).comp g) (ChainMap.id (F_obj X)) ∧
      (∀ n (u : MECarrier X (n + 1)), g.f n (u, 0) = evLin X n (hM n u)) := by
  let gLin : ∀ n, MECarrier X (n + 1) × (X.obj n).carrier →ₗ[A3] (X.obj n).carrier := fun n =>
    { toFun := fun p => p.2 + evLin X n (hM n p.1)
      map_add' := fun p q => by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp only [Prod.mk_add_mk, map_add]; abel
      map_smul' := fun a p => by
        rcases p with ⟨p1, p2⟩
        simp only [Prod.smul_mk, map_smul, smul_add]; rfl }
  let g : ChainMap (F_obj X) X :=
    { f := gLin
      comm := fun n p0 => by
        let p : MECarrier X (n + 1) × (X.obj n).carrier := p0
        change X.d n (p.2 + evLin X n (hM n p.1)) =
          (evLin X (n + 1) p.1 + X.d n p.2) + evLin X (n + 1) (hM (n + 1) (-dME X (n + 1) p.1))
        have hev : X.d n (evLin X n (hM n p.1)) = evLin X (n + 1) (dME X n (hM n p.1)) :=
          (ev X).comm n (hM n p.1)
        rw [modA3_neg_eq, map_add, hev]
        have hx := congrArg (evLin X (n + 1)) (hhM n p.1)
        rw [map_add] at hx
        rw [hx]
        calc X.d n p.2 + evLin X (n + 1) (dME X n (hM n p.1))
            = X.d n p.2 + evLin X (n + 1) (dME X n (hM n p.1)) +
              (evLin X (n + 1) (hM (n + 1) (dME X (n + 1) p.1)) +
               evLin X (n + 1) (hM (n + 1) (dME X (n + 1) p.1))) := by
                rw [modA3_add_self, add_zero]
          _ = _ := by abel }
  let kLin : ∀ n, MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier →ₗ[A3]
      MECarrier X (n + 1) × (X.obj n).carrier := fun n =>
    { toFun := fun p => (hM (n + 1) p.1, 0)
      map_add' := fun p q => by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        exact Prod.ext (map_add _ p1 q1) (add_zero 0).symm
      map_smul' := fun a p => by
        rcases p with ⟨p1, p2⟩
        exact Prod.ext (map_smul _ a p1) (smul_zero a).symm }
  refine ⟨g, ChainMap.ext fun n y => ?_, ⟨kLin, fun n p0 => ?_⟩, fun n u => ?_⟩
  · change y + evLin X n (hM n 0) = y; simp
  · let p : MECarrier X (n + 1 + 1) × (X.obj (n + 1)).carrier := p0
    apply Prod.ext
    · change (0 : MECarrier X (n + 1 + 1)) - p.1 =
        -dME X (n + 1) (hM (n + 1) p.1) + hM (n + 1 + 1) (-dME X (n + 1 + 1) p.1)
      rw [zero_sub, modA3_neg_eq, modA3_neg_eq, modA3_neg_eq]
      exact hhM (n + 1) p.1
    · change (p.2 + evLin X (n + 1) (hM (n + 1) p.1)) - p.2 =
        (evLin X (n + 1) (hM (n + 1) p.1) + X.d n 0) + 0
      simp
  · change (0 : (X.obj n).carrier) + evLin X n (hM n u) = evLin X n (hM n u)
    rw [zero_add]

/-- Explicit deformation retraction on `F_obj X` induced by a retraction `U ⇄ ME X`. -/
lemma cone_ME_retract (X U : BComplex k2 A3)
    (iE : ChainMap U (ME X)) (pE : ChainMap (ME X) U)
    (hp_i : pE.comp iE = ChainMap.id U)
    (hM : ∀ n : ℤ, ((ME X).obj (n + 1)).carrier →ₗ[A3] ((ME X).obj n).carrier)
    (hhM : ∀ n (u : ((ME X).obj (n + 1)).carrier),
      iE.f (n + 1) (pE.f (n + 1) u) - u =
        (ME X).d n (hM n u) + hM (n + 1) ((ME X).d (n + 1) u))
    (hhi : ∀ n v, hM n (iE.f (n + 1) v) = 0) :
    ∃ (φ : ChainMap (mappingCone ((ev X).comp iE)) (F_obj X))
      (ψ : ChainMap (F_obj X) (mappingCone ((ev X).comp iE))),
      ψ.comp φ = ChainMap.id (mappingCone ((ev X).comp iE)) ∧
      ChainHomotopic (φ.comp ψ) (ChainMap.id (F_obj X)) ∧
      (∀ n (q : (U.obj (n + 1)).carrier × (X.obj n).carrier),
        φ.f n q = (iE.f (n + 1) q.1, q.2)) ∧
      (∀ n (q : ((ME X).obj (n + 1)).carrier × (X.obj n).carrier),
        ψ.f n q = (pE.f (n + 1) q.1, q.2 + (ev X).f n (hM n q.1))) := by
  let φLin : ∀ n, (U.obj (n + 1)).carrier × (X.obj n).carrier →ₗ[A3]
      ((ME X).obj (n + 1)).carrier × (X.obj n).carrier := fun n =>
    { toFun := fun q => (iE.f (n + 1) q.1, q.2)
      map_add' := fun q r => by
        rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
        exact Prod.ext (map_add _ q1 r1) rfl
      map_smul' := fun a q => by
        rcases q with ⟨q1, q2⟩
        exact Prod.ext (map_smul _ a q1) rfl }
  let φ : ChainMap (mappingCone ((ev X).comp iE)) (F_obj X) :=
    { f := φLin
      comm := fun n q0 => by
        let q : (U.obj (n + 1)).carrier × (X.obj n).carrier := q0
        refine Prod.ext ?_ rfl
        change -(ME X).d (n + 1) (iE.f (n + 1) q.1) = iE.f (n + 1 + 1) (-U.d (n + 1) q.1)
        rw [modA3_neg_eq, modA3_neg_eq]
        exact iE.comm (n + 1) q.1 }
  let ψLin : ∀ n, ((ME X).obj (n + 1)).carrier × (X.obj n).carrier →ₗ[A3]
      (U.obj (n + 1)).carrier × (X.obj n).carrier := fun n =>
    { toFun := fun q => (pE.f (n + 1) q.1, q.2 + (ev X).f n (hM n q.1))
      map_add' := fun q r => by
        rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
        refine Prod.ext (map_add _ q1 r1) ?_
        simp only [Prod.mk_add_mk, map_add]; abel
      map_smul' := fun a q => by
        rcases q with ⟨q1, q2⟩
        refine Prod.ext (map_smul _ a q1) ?_
        simp only [Prod.smul_mk, map_smul, smul_add]; rfl }
  let ψ : ChainMap (F_obj X) (mappingCone ((ev X).comp iE)) :=
    { f := ψLin
      comm := fun n q0 => by
        let q : ((ME X).obj (n + 1)).carrier × (X.obj n).carrier := q0
        apply Prod.ext
        · change -U.d (n + 1) (pE.f (n + 1) q.1) = pE.f (n + 1 + 1) (-(ME X).d (n + 1) q.1)
          rw [modA3_neg_eq, modA3_neg_eq]
          exact pE.comm (n + 1) q.1
        · change (ev X).f (n + 1) (iE.f (n + 1) (pE.f (n + 1) q.1)) +
              X.d n (q.2 + (ev X).f n (hM n q.1)) =
            ((ev X).f (n + 1) q.1 + X.d n q.2) +
              (ev X).f (n + 1) (hM (n + 1) (-(ME X).d (n + 1) q.1))
          rw [map_add, (ev X).comm n (hM n q.1), modA3_neg_eq]
          have hu := hhM n q.1
          rw [sub_eq_add_neg, modA3_neg_eq] at hu
          have hip : iE.f (n + 1) (pE.f (n + 1) q.1) =
              q.1 + (ME X).d n (hM n q.1) + hM (n + 1) ((ME X).d (n + 1) q.1) := by
            calc iE.f (n + 1) (pE.f (n + 1) q.1)
                = (iE.f (n + 1) (pE.f (n + 1) q.1) + q.1) + q.1 := by
                  rw [add_assoc, modA3_add_self, add_zero]
              _ = ((ME X).d n (hM n q.1) + hM (n + 1) ((ME X).d (n + 1) q.1)) + q.1 := by rw [hu]
              _ = q.1 + (ME X).d n (hM n q.1) + hM (n + 1) ((ME X).d (n + 1) q.1) := by abel
          rw [hip, map_add, map_add]
          calc (ev X).f (n + 1) q.1 + (ev X).f (n + 1) ((ME X).d n (hM n q.1)) +
                (ev X).f (n + 1) (hM (n + 1) ((ME X).d (n + 1) q.1)) +
                (X.d n q.2 + (ev X).f (n + 1) ((ME X).d n (hM n q.1)))
              = (ev X).f (n + 1) q.1 + X.d n q.2 +
                (ev X).f (n + 1) (hM (n + 1) ((ME X).d (n + 1) q.1)) +
                ((ev X).f (n + 1) ((ME X).d n (hM n q.1)) +
                 (ev X).f (n + 1) ((ME X).d n (hM n q.1))) := by abel
            _ = _ := by rw [modA3_add_self, add_zero] }
  let kLin : ∀ n, ((ME X).obj (n + 1 + 1)).carrier × (X.obj (n + 1)).carrier →ₗ[A3]
      ((ME X).obj (n + 1)).carrier × (X.obj n).carrier := fun n =>
    { toFun := fun q => (hM (n + 1) q.1, 0)
      map_add' := fun q r => by
        rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
        exact Prod.ext (map_add _ q1 r1) (add_zero 0).symm
      map_smul' := fun a q => by
        rcases q with ⟨q1, q2⟩
        exact Prod.ext (map_smul _ a q1) (smul_zero a).symm }
  refine ⟨φ, ψ, ChainMap.ext fun n q0 => ?_, ⟨kLin, fun n q0 => ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · let q : (U.obj (n + 1)).carrier × (X.obj n).carrier := q0
    apply Prod.ext
    · exact congrArg (fun (m : ChainMap U U) => m.f (n + 1) q.1) hp_i
    · change q.2 + (ev X).f n (hM n (iE.f (n + 1) q.1)) = q.2
      rw [hhi n q.1, map_zero, add_zero]
  · let q : ((ME X).obj (n + 1 + 1)).carrier × (X.obj (n + 1)).carrier := q0
    apply Prod.ext
    · change iE.f (n + 1 + 1) (pE.f (n + 1 + 1) q.1) - q.1 =
        -(ME X).d (n + 1) (hM (n + 1) q.1) + hM (n + 1 + 1) (-(ME X).d (n + 1 + 1) q.1)
      rw [modA3_neg_eq, modA3_neg_eq]
      exact hhM (n + 1) q.1
    · change (q.2 + (ev X).f (n + 1) (hM (n + 1) q.1)) - q.2 =
        ((ev X).f (n + 1) (hM (n + 1) q.1) + X.d n 0) + 0
      simp

/-- `F_obj (singleComplex M3) ≃ singleComplex M3` via `coneIn (ev _)`, with explicit degree-0
action of the homotopy inverse `g`. -/
lemma F_singleM3_coneIn_he :
    ∃ g : ChainMap (F_obj (singleComplex M3)) (singleComplex M3),
      g.comp (coneIn (ev (singleComplex M3))) = ChainMap.id (singleComplex M3) ∧
      ChainHomotopic ((coneIn (ev (singleComplex M3))).comp g)
        (ChainMap.id (F_obj (singleComplex M3))) ∧
      (∀ (u : MECarrier (singleComplex M3) 1), u.p = 0 → u.r = 0 →
        singleObj0 M3 (g.f 0 (u, 0)) =
          ⟨0, (singleObj0 M3
                (homE_eq (singleComplex M3) (by omega : (1 : ℤ) - 1 = 0) u.q1).1.1).c2,
              (singleObj0 M3
                (homE_eq (singleComplex M3) (by omega : (1 : ℤ) - 1 = 0) u.q2).1.1).c2⟩) := by
  let X := singleComplex M3
  have _ : X.lo = 0 := rfl
  have _ : X.hi = 0 := rfl
  let e0 : (X.obj 0).carrier ≃ₗ[A3] A3 := singleObj0 M3
  let hV : ∀ n : ℤ, HomE X (n + 1) →ₗ[k2] HomE X n := fun n =>
    if h2 : n = -2 then
      { toFun := fun w =>
          let a : A3 := e0 (xCast X (by omega : n + 1 + 1 = 0) w.2.1.1)
          (0, 0, ⟨xCast X (by omega : 0 = n + 1 + 1) (e0.symm ⟨0, 0, a.c2⟩), by
            change xA3 • xCast X _ (e0.symm ⟨0, 0, a.c2⟩) = 0
            rw [← map_smul, ← map_smul]
            have hz : xA3 * (⟨0, 0, a.c2⟩ : A3) = 0 := by apply A3.ext <;> simp
            change xCast X _ (e0.symm (xA3 * ⟨0, 0, a.c2⟩)) = 0
            rw [hz, map_zero, map_zero]⟩)
        map_add' := fun u v => by
          apply Prod.ext (add_zero 0).symm
          apply Prod.ext (add_zero 0).symm
          apply Subtype.ext
          have hadd : (⟨0, 0, (e0 (xCast X (by omega) u.2.1.1)).c2 +
                (e0 (xCast X (by omega) v.2.1.1)).c2⟩ : A3) =
              ⟨0, 0, (e0 (xCast X (by omega) u.2.1.1)).c2⟩ +
              ⟨0, 0, (e0 (xCast X (by omega) v.2.1.1)).c2⟩ := by apply A3.ext <;> simp
          change xCast X _ (e0.symm ⟨0, 0, (e0 (xCast X _ (u.2.1.1 + v.2.1.1))).c2⟩) =
            xCast X _ (e0.symm ⟨0, 0, (e0 (xCast X _ u.2.1.1)).c2⟩) +
            xCast X _ (e0.symm ⟨0, 0, (e0 (xCast X _ v.2.1.1)).c2⟩)
          simp only [map_add, A3.add_c2, hadd]
        map_smul' := fun c w => by
          apply Prod.ext (smul_zero c).symm
          apply Prod.ext (smul_zero c).symm
          apply Subtype.ext
          have hsm : (⟨0, 0, c * (e0 (xCast X (by omega) w.2.1.1)).c2⟩ : A3) =
              c • ⟨0, 0, (e0 (xCast X (by omega) w.2.1.1)).c2⟩ := by apply A3.ext <;> simp
          have hk0 : ∀ z, e0 (c • z) = c • e0 z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          have hk1 : ∀ z, e0.symm (c • z) = c • e0.symm z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          change xCast X _ (e0.symm ⟨0, 0, (e0 (xCast X _ (c • w.2.1.1))).c2⟩) =
            c • xCast X _ (e0.symm ⟨0, 0, (e0 (xCast X _ w.2.1.1)).c2⟩)
          rw [xCast_smul_k2, hk0, A3.smul_c2, hsm, hk1, xCast_smul_k2] }
    else if h1 : n = -1 then
      { toFun := fun w =>
          let a : A3 := e0 (xCast X (by omega : n + 1 = 0) w.1.1)
          (0, ⟨xCast X (by omega : 0 = n + 1) (e0.symm ⟨0, a.c2, 0⟩), by
            change xA3sq • xCast X _ (e0.symm ⟨0, a.c2, 0⟩) = 0
            rw [← map_smul, ← map_smul]
            have hz : xA3sq * (⟨0, a.c2, 0⟩ : A3) = 0 := by apply A3.ext <;> simp
            change xCast X _ (e0.symm (xA3sq * ⟨0, a.c2, 0⟩)) = 0
            rw [hz, map_zero, map_zero]⟩, 0)
        map_add' := fun u v => by
          apply Prod.ext (add_zero 0).symm
          apply Prod.ext _ (add_zero 0).symm
          apply Subtype.ext
          have hadd : (⟨0, (e0 (xCast X (by omega) u.1.1)).c2 +
                (e0 (xCast X (by omega) v.1.1)).c2, 0⟩ : A3) =
              ⟨0, (e0 (xCast X (by omega) u.1.1)).c2, 0⟩ +
              ⟨0, (e0 (xCast X (by omega) v.1.1)).c2, 0⟩ := by apply A3.ext <;> simp
          change xCast X _ (e0.symm ⟨0, (e0 (xCast X _ (u.1.1 + v.1.1))).c2, 0⟩) =
            xCast X _ (e0.symm ⟨0, (e0 (xCast X _ u.1.1)).c2, 0⟩) +
            xCast X _ (e0.symm ⟨0, (e0 (xCast X _ v.1.1)).c2, 0⟩)
          simp only [map_add, A3.add_c2, hadd]
        map_smul' := fun c w => by
          apply Prod.ext (smul_zero c).symm
          apply Prod.ext _ (smul_zero c).symm
          apply Subtype.ext
          have hsm : (⟨0, c * (e0 (xCast X (by omega) w.1.1)).c2, 0⟩ : A3) =
              c • ⟨0, (e0 (xCast X (by omega) w.1.1)).c2, 0⟩ := by apply A3.ext <;> simp
          have hk0 : ∀ z, e0 (c • z) = c • e0 z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          have hk1 : ∀ z, e0.symm (c • z) = c • e0.symm z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          change xCast X _ (e0.symm ⟨0, (e0 (xCast X _ (c • w.1.1))).c2, 0⟩) =
            c • xCast X _ (e0.symm ⟨0, (e0 (xCast X _ w.1.1)).c2, 0⟩)
          rw [xCast_smul_k2, hk0, A3.smul_c2, hsm, hk1, xCast_smul_k2] }
    else 0
  have hVm2_22 : ∀ w, (hV (-2) w).2.2.1 =
      xCast X (by omega : 0 = -2 + 1 + 1) (e0.symm ⟨0, 0, (e0 (xCast X (by omega) w.2.1.1)).c2⟩) :=
    fun w => by dsimp only [hV]; rw [dif_pos rfl]; rfl
  have hVm2_21 : ∀ w, (hV (-2) w).2.1.1 = 0 := fun w => by dsimp only [hV]; rw [dif_pos rfl]; rfl
  have hVm1_21 : ∀ w, (hV (-1) w).2.1.1 =
      xCast X (by omega : 0 = -1 + 1) (e0.symm ⟨0, (e0 (xCast X (by omega) w.1.1)).c2, 0⟩) :=
    fun w => by dsimp only [hV]; rw [dif_neg (by omega), dif_pos rfl]; rfl
  have hVm1_1 : ∀ w, (hV (-1) w).1.1 = 0 := fun w => by
    dsimp only [hV]; rw [dif_neg (by omega), dif_pos rfl]; rfl
  have hV_other : ∀ {m : ℤ} (hm2 : m ≠ -2) (hm1 : m ≠ -1) w, hV m w = 0 := fun hm2 hm1 w => by
    dsimp only [hV]; rw [dif_neg hm2, dif_neg hm1]; rfl
  have hhV : ∀ n w, w = dHomE X n (hV n w) + hV (n + 1) (dHomE X (n + 1) w) := by
    intro n w
    by_cases hn3 : n = -3
    · subst hn3
      have _ : Subsingleton (X.obj (-3 + 1)).carrier := X.zero_lt _ (by omega)
      have _ : Subsingleton (X.obj (-3 + 1 + 1)).carrier := X.zero_lt _ (by omega)
      apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
      apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
      apply Subtype.ext
      rw [hV_other (by omega) (by omega), map_zero, zero_add]
      have hd : (dHomE X (-3 + 1) w).2.1.1 = w.2.2.1 := by
        change (0 : (X.obj _).carrier) + w.2.2.1 = w.2.2.1; rw [zero_add]
      change w.2.2.1 = (hV (-2) (dHomE X (-3 + 1) w)).2.2.1
      rw [hVm2_22, hd]
      have hx : xA3 * e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1) = 0 := by
        change xA3 • e0 (xCast X _ w.2.2.1) = 0
        rw [← map_smul, ← map_smul, kerX_mem w.2.2, map_zero, map_zero]
      have hc0 : (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1)).c0 = 0 := by
        have := congrArg A3.c1 hx; simpa using this
      have hc1 : (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1)).c1 = 0 := by
        have := congrArg A3.c2 hx; simpa using this
      have ha : (⟨0, 0, (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1)).c2⟩ : A3) =
          e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1) := by
        apply A3.ext
        · exact hc0.symm
        · exact hc1.symm
        · rfl
      rw [ha, e0.symm_apply_apply, xCast_comp, xCast_rfl]
    · by_cases hn2 : n = -2
      · subst hn2
        have _ : Subsingleton (X.obj (-2 + 1)).carrier := X.zero_lt _ (by omega)
        have _ : Subsingleton (X.obj (-2 + 1 + 1 + 1)).carrier := X.zero_gt _ (by omega)
        apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
        apply Prod.ext _ (Subtype.ext (Subsingleton.elim _ _))
        apply Subtype.ext
        have hd1 : (dHomE X (-2 + 1) w).1.1 = xA3 • w.2.1.1 := by
          change (0 : (X.obj _).carrier) + xA3 • w.2.1.1 = xA3 • w.2.1.1; rw [zero_add]
        change w.2.1.1 =
          (X.d (-2 + 1) (hV (-2) w).2.1.1 + (hV (-2) w).2.2.1) +
          (hV (-2 + 1) (dHomE X (-2 + 1) w)).2.1.1
        rw [hVm2_21, map_zero, zero_add, hVm2_22]
        have hm1 : (hV (-2 + 1) (dHomE X (-2 + 1) w)).2.1.1 =
            xCast X (by omega : 0 = -2 + 1 + 1)
              (e0.symm ⟨0, (e0 (xCast X (by omega) (dHomE X (-2 + 1) w).1.1)).c2, 0⟩) :=
          hVm1_21 (dHomE X (-2 + 1) w)
        rw [hm1, hd1]
        have hx2 : xA3sq * e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.1.1) = 0 := by
          change xA3sq • e0 (xCast X _ w.2.1.1) = 0
          rw [← map_smul, ← map_smul, kerX2_mem w.2.1, map_zero, map_zero]
        have hc0 : (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.1.1)).c0 = 0 := by
          have := congrArg A3.c2 hx2; simpa using this
        have hmul : e0 (xCast X (by omega : -2 + 1 + 1 = 0) (xA3 • w.2.1.1)) =
            xA3 * e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.1.1) := by
          rw [map_smul, map_smul]; rfl
        rw [hmul, A3.mul_c2, xA3_c0, xA3_c1, xA3_c2, zero_mul, one_mul, zero_mul, zero_add,
          add_zero, ← map_add, ← map_add]
        have ha : (⟨0, 0, (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.1.1)).c2⟩ : A3) +
            ⟨0, (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.1.1)).c1, 0⟩ =
            e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.1.1) := by
          apply A3.ext
          · change (0 : k2) + 0 = _; rw [zero_add, hc0]
          · change (0 : k2) + _ = _; rw [zero_add]
          · change _ + (0 : k2) = _; rw [add_zero]
        rw [ha, e0.symm_apply_apply, xCast_comp, xCast_rfl]
      · by_cases hn1 : n = -1
        · subst hn1
          have _ : Subsingleton (X.obj (-1 + 1 + 1)).carrier := X.zero_gt _ (by omega)
          have _ : Subsingleton (X.obj (-1 + 1 + 1 + 1)).carrier := X.zero_gt _ (by omega)
          apply Prod.ext _ (Prod.ext (Subtype.ext (Subsingleton.elim _ _))
            (Subtype.ext (Subsingleton.elim _ _)))
          apply Subtype.ext
          have hV1 : hV (-1 + 1) (dHomE X (-1 + 1) w) = 0 := hV_other (by omega) (by omega) _
          rw [hV1, add_zero]
          change w.1.1 = X.d (-1) (hV (-1) w).1.1 + xA3 • (hV (-1) w).2.1.1
          rw [hVm1_1, map_zero, zero_add, hVm1_21, ← map_smul, ← map_smul]
          have hx : xA3 * e0 (xCast X (by omega : -1 + 1 = 0) w.1.1) = 0 := by
            change xA3 • e0 (xCast X _ w.1.1) = 0
            rw [← map_smul, ← map_smul, kerX_mem w.1, map_zero, map_zero]
          have hc0 : (e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).c0 = 0 := by
            have := congrArg A3.c1 hx; simpa using this
          have hc1 : (e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).c1 = 0 := by
            have := congrArg A3.c2 hx; simpa using this
          have ha : xA3 • (⟨0, (e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).c2, 0⟩ : A3) =
              e0 (xCast X (by omega : -1 + 1 = 0) w.1.1) := by
            have hs : xA3 • (⟨0, (e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).c2, 0⟩ : A3) =
                ⟨0, 0, (e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).c2⟩ := by
              apply A3.ext <;> simp
            rw [hs]
            apply A3.ext
            · exact hc0.symm
            · exact hc1.symm
            · rfl
          rw [ha, e0.symm_apply_apply, xCast_comp, xCast_rfl]
        · have _ : Subsingleton (HomE X (n + 1)) := by
            by_cases hlt : n + 1 < -2
            · exact homE_subsingleton_lt X (n + 1) (by omega)
            · exact homE_subsingleton_gt X (n + 1) (by omega)
          exact Subsingleton.elim _ _
  let hM := liftHomEHomotopy hV
  have hhM : ∀ n (u : MECarrier X (n + 1)),
      u = dME X n (hM n u) + hM (n + 1) (dME X (n + 1) u) :=
    dME_liftHomEHomotopy_eq (fun _ => LinearMap.id) hV hhV
  obtain ⟨gExp, hg1, hg2, hg_zero⟩ := coneIn_ev_retract X hM hhM
  refine ⟨gExp, hg1, hg2, fun u hup hur => ?_⟩
  · rw [hg_zero 0 u]
    have hV0 : hV 0 u.p = 0 := by rw [hup, map_zero]
    have hVm2 : hV (0 - 2) (homE_eq X (by omega : (0 : ℤ) + 1 - 2 = 0 - 2 + 1) u.r) = 0 := by
      rw [hur, map_zero, map_zero]
    change e0 ((hV 0 u.p).1.1 +
        xCast X (sub_add_cancel 0 1) (hV (0 - 1) (homE_eq X _ u.q1)).2.1.1 +
        xA3 • xCast X (sub_add_cancel 0 1) (hV (0 - 1) (homE_eq X _ u.q2)).2.1.1 +
        xCast X (by omega) (hV (0 - 2) (homE_eq X _ u.r)).2.2.1) = _
    rw [hV0, hVm2]
    simp only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, map_zero, zero_add, add_zero]
    change e0 (xCast X (sub_add_cancel 0 1) (hV (-1) (homE_eq X _ u.q1)).2.1.1 +
        xA3 • xCast X (sub_add_cancel 0 1) (hV (-1) (homE_eq X _ u.q2)).2.1.1) = _
    have hqeq : ∀ (w : HomE X ((1 : ℤ) - 1)),
        xCast X (by omega : -1 + 1 = 0)
          (homE_eq X (by omega : (1 : ℤ) - 1 = -1 + 1) w).1.1 =
        (homE_eq X (by omega : (1 : ℤ) - 1 = 0) w).1.1 := fun w => by
      rw [homE_eq_fst, xCast_comp]
    simp only [hVm1_21, xCast_rfl, map_add, map_smul, e0.apply_symm_apply, hqeq]
    have hmul : ∀ c : k2, xA3 • ({ c0 := 0, c1 := c, c2 := 0 } : A3) = ⟨0, 0, c⟩ := fun c => by
      apply A3.ext <;> simp
    rw [hmul]
    dsimp only [e0, X]
    apply A3.ext
    · simp
    · simp only [A3.add_c1, add_zero]; rfl
    · simp only [A3.add_c2, zero_add]; rfl

def m1Equiv : M1.carrier ≃ₗ[A3] M1Carrier where
  toFun u := u
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def m2Equiv : M2.carrier ≃ₗ[A3] M2Carrier where
  toFun u := u
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `F_obj (singleComplex M2) ≃ singleComplex M2` via `coneIn (ev _)`, with explicit degree-0
action of the homotopy inverse `g`. -/
lemma F_singleM2_coneIn_he :
    ∃ g : ChainMap (F_obj (singleComplex M2)) (singleComplex M2),
      g.comp (coneIn (ev (singleComplex M2))) = ChainMap.id (singleComplex M2) ∧
      ChainHomotopic ((coneIn (ev (singleComplex M2))).comp g)
        (ChainMap.id (F_obj (singleComplex M2))) ∧
      (∀ (u : MECarrier (singleComplex M2) 1), u.p = 0 → u.r = 0 →
        m2Equiv (singleObj0 M2 (g.f 0 (u, 0))) =
          ⟨(m2Equiv (singleObj0 M2
             (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0) u.q1).1.1)).snd,
           (m2Equiv (singleObj0 M2
             (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0) u.q2).1.1)).snd⟩) := by
  let X := singleComplex M2
  have _ : X.lo = 0 := rfl
  have _ : X.hi = 0 := rfl
  let e0 : (X.obj 0).carrier ≃ₗ[A3] M2Carrier := (singleObj0 M2).trans m2Equiv
  let hV : ∀ n : ℤ, HomE X (n + 1) →ₗ[k2] HomE X n := fun n =>
    if h2 : n = -2 then
      { toFun := fun w =>
          let v : M2Carrier := e0 (xCast X (by omega : n + 1 + 1 = 0) w.2.1.1)
          (0, 0, ⟨xCast X (by omega : 0 = n + 1 + 1) (e0.symm (⟨0, v.snd⟩ : M2Carrier)), by
            change xA3 • xCast X _ (e0.symm (⟨0, v.snd⟩ : M2Carrier)) = 0
            rw [← map_smul, ← map_smul]
            have hz : xA3 • (⟨0, v.snd⟩ : M2Carrier) = 0 := by apply M2Carrier.ext <;> simp
            rw [hz, map_zero, map_zero]⟩)
        map_add' := fun u v => by
          apply Prod.ext (add_zero 0).symm
          apply Prod.ext (add_zero 0).symm
          apply Subtype.ext
          have hadd : (⟨0, (e0 (xCast X (by omega) u.2.1.1)).snd +
                (e0 (xCast X (by omega) v.2.1.1)).snd⟩ : M2Carrier) =
              ⟨0, (e0 (xCast X (by omega) u.2.1.1)).snd⟩ +
              ⟨0, (e0 (xCast X (by omega) v.2.1.1)).snd⟩ := by apply M2Carrier.ext <;> simp
          change xCast X _ (e0.symm (⟨0, (e0 (xCast X _ (u.2.1.1 + v.2.1.1))).snd⟩ : M2Carrier)) =
            xCast X _ (e0.symm (⟨0, (e0 (xCast X _ u.2.1.1)).snd⟩ : M2Carrier)) +
            xCast X _ (e0.symm (⟨0, (e0 (xCast X _ v.2.1.1)).snd⟩ : M2Carrier))
          simp only [map_add, M2Carrier.add_snd, hadd]
        map_smul' := fun c w => by
          apply Prod.ext (smul_zero c).symm
          apply Prod.ext (smul_zero c).symm
          apply Subtype.ext
          have hsm : (⟨0, c * (e0 (xCast X (by omega) w.2.1.1)).snd⟩ : M2Carrier) =
              c • ⟨0, (e0 (xCast X (by omega) w.2.1.1)).snd⟩ := by apply M2Carrier.ext <;> simp
          have hk0 : ∀ z, e0 (c • z) = c • e0 z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          have hk1 : ∀ z, e0.symm (c • z) = c • e0.symm z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          change xCast X _ (e0.symm (⟨0, (e0 (xCast X _ (c • w.2.1.1))).snd⟩ : M2Carrier)) =
            c • xCast X _ (e0.symm (⟨0, (e0 (xCast X _ w.2.1.1)).snd⟩ : M2Carrier))
          rw [xCast_smul_k2, hk0, M2Carrier.smul_k2_snd, hsm, hk1, xCast_smul_k2] }
    else if h1 : n = -1 then
      { toFun := fun w =>
          let v : M2Carrier := e0 (xCast X (by omega : n + 1 = 0) w.1.1)
          (0, ⟨xCast X (by omega : 0 = n + 1) (e0.symm (⟨v.snd, 0⟩ : M2Carrier)), by
            change xA3sq • xCast X _ (e0.symm (⟨v.snd, 0⟩ : M2Carrier)) = 0
            rw [← map_smul, ← map_smul]
            have hz : xA3sq • (⟨v.snd, 0⟩ : M2Carrier) = 0 := by apply M2Carrier.ext <;> simp
            rw [hz, map_zero, map_zero]⟩, 0)
        map_add' := fun u v => by
          apply Prod.ext (add_zero 0).symm
          apply Prod.ext _ (add_zero 0).symm
          apply Subtype.ext
          have hadd : (⟨(e0 (xCast X (by omega) u.1.1)).snd +
                (e0 (xCast X (by omega) v.1.1)).snd, 0⟩ : M2Carrier) =
              ⟨(e0 (xCast X (by omega) u.1.1)).snd, 0⟩ +
              ⟨(e0 (xCast X (by omega) v.1.1)).snd, 0⟩ := by apply M2Carrier.ext <;> simp
          change xCast X _ (e0.symm (⟨(e0 (xCast X _ (u.1.1 + v.1.1))).snd, 0⟩ : M2Carrier)) =
            xCast X _ (e0.symm (⟨(e0 (xCast X _ u.1.1)).snd, 0⟩ : M2Carrier)) +
            xCast X _ (e0.symm (⟨(e0 (xCast X _ v.1.1)).snd, 0⟩ : M2Carrier))
          simp only [map_add, M2Carrier.add_snd, hadd]
        map_smul' := fun c w => by
          apply Prod.ext (smul_zero c).symm
          apply Prod.ext _ (smul_zero c).symm
          apply Subtype.ext
          have hsm : (⟨c * (e0 (xCast X (by omega) w.1.1)).snd, 0⟩ : M2Carrier) =
              c • ⟨(e0 (xCast X (by omega) w.1.1)).snd, 0⟩ := by apply M2Carrier.ext <;> simp
          have hk0 : ∀ z, e0 (c • z) = c • e0 z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          have hk1 : ∀ z, e0.symm (c • z) = c • e0.symm z := fun z => by
            rw [← algebraMap_smul A3 c z, map_smul, algebraMap_smul]
          change xCast X _ (e0.symm (⟨(e0 (xCast X _ (c • w.1.1))).snd, 0⟩ : M2Carrier)) =
            c • xCast X _ (e0.symm (⟨(e0 (xCast X _ w.1.1)).snd, 0⟩ : M2Carrier))
          rw [xCast_smul_k2, hk0, M2Carrier.smul_k2_snd, hsm, hk1, xCast_smul_k2] }
    else 0
  have hVm2_22 : ∀ w, (hV (-2) w).2.2.1 =
      xCast X (by omega : 0 = -2 + 1 + 1) (e0.symm ⟨0, (e0 (xCast X (by omega) w.2.1.1)).snd⟩) :=
    fun w => by dsimp only [hV]; rw [dif_pos rfl]; rfl
  have hVm2_21 : ∀ w, (hV (-2) w).2.1.1 = 0 := fun w => by dsimp only [hV]; rw [dif_pos rfl]; rfl
  have hVm1_21 : ∀ w, (hV (-1) w).2.1.1 =
      xCast X (by omega : 0 = -1 + 1) (e0.symm ⟨(e0 (xCast X (by omega) w.1.1)).snd, 0⟩) :=
    fun w => by dsimp only [hV]; rw [dif_neg (by omega), dif_pos rfl]; rfl
  have hVm1_1 : ∀ w, (hV (-1) w).1.1 = 0 := fun w => by
    dsimp only [hV]; rw [dif_neg (by omega), dif_pos rfl]; rfl
  have hV_other : ∀ {m : ℤ} (hm2 : m ≠ -2) (hm1 : m ≠ -1) w, hV m w = 0 := fun hm2 hm1 w => by
    dsimp only [hV]; rw [dif_neg hm2, dif_neg hm1]; rfl
  have hhV : ∀ n w, w = dHomE X n (hV n w) + hV (n + 1) (dHomE X (n + 1) w) := by
    intro n w
    by_cases hn3 : n = -3
    · subst hn3
      have _ : Subsingleton (X.obj (-3 + 1)).carrier := X.zero_lt _ (by omega)
      have _ : Subsingleton (X.obj (-3 + 1 + 1)).carrier := X.zero_lt _ (by omega)
      apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
      apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
      apply Subtype.ext
      rw [hV_other (by omega) (by omega), map_zero, zero_add]
      have hd : (dHomE X (-3 + 1) w).2.1.1 = w.2.2.1 := by
        change (0 : (X.obj _).carrier) + w.2.2.1 = w.2.2.1; rw [zero_add]
      change w.2.2.1 = (hV (-2) (dHomE X (-3 + 1) w)).2.2.1
      rw [hVm2_22, hd]
      have hx : xA3 • e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1) = 0 := by
        rw [← map_smul, ← map_smul, kerX_mem w.2.2, map_zero, map_zero]
      have hfst : (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1)).fst = 0 := by
        have := congrArg M2Carrier.snd hx; simpa using this
      have ha : (⟨0, (e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1)).snd⟩ : M2Carrier) =
          e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.2.1) := by
        apply M2Carrier.ext
        · exact hfst.symm
        · rfl
      rw [ha, e0.symm_apply_apply, xCast_comp, xCast_rfl]
    · by_cases hn2 : n = -2
      · subst hn2
        have _ : Subsingleton (X.obj (-2 + 1)).carrier := X.zero_lt _ (by omega)
        have _ : Subsingleton (X.obj (-2 + 1 + 1 + 1)).carrier := X.zero_gt _ (by omega)
        apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
        apply Prod.ext _ (Subtype.ext (Subsingleton.elim _ _))
        apply Subtype.ext
        have hd1 : (dHomE X (-2 + 1) w).1.1 = xA3 • w.2.1.1 := by
          change (0 : (X.obj _).carrier) + xA3 • w.2.1.1 = xA3 • w.2.1.1; rw [zero_add]
        change w.2.1.1 =
          (X.d (-2 + 1) (hV (-2) w).2.1.1 + (hV (-2) w).2.2.1) +
          (hV (-2 + 1) (dHomE X (-2 + 1) w)).2.1.1
        rw [hVm2_21, map_zero, zero_add, hVm2_22]
        have hm1 : (hV (-2 + 1) (dHomE X (-2 + 1) w)).2.1.1 =
            xCast X (by omega : 0 = -2 + 1 + 1)
              (e0.symm ⟨(e0 (xCast X (by omega) (dHomE X (-2 + 1) w).1.1)).snd, 0⟩) :=
          hVm1_21 (dHomE X (-2 + 1) w)
        rw [hm1, hd1]
        have hmul : e0 (xCast X (by omega : -2 + 1 + 1 = 0) (xA3 • w.2.1.1)) =
            xA3 • e0 (xCast X (by omega : -2 + 1 + 1 = 0) w.2.1.1) := by
          rw [map_smul, map_smul]
        rw [hmul, M2Carrier.smul_A3_snd, xA3_c0, xA3_c1, zero_mul, one_mul, zero_add,
          ← map_add, ← map_add]
        have ha : (⟨0, (e0 (xCast X (by omega) w.2.1.1)).snd⟩ : M2Carrier) +
            ⟨(e0 (xCast X (by omega) w.2.1.1)).fst, 0⟩ =
            e0 (xCast X (by omega) w.2.1.1) := by apply M2Carrier.ext <;> simp
        rw [ha, e0.symm_apply_apply, xCast_comp, xCast_rfl]
      · by_cases hn1 : n = -1
        · subst hn1
          have _ : Subsingleton (X.obj (-1 + 1 + 1)).carrier := X.zero_gt _ (by omega)
          have _ : Subsingleton (X.obj (-1 + 1 + 1 + 1)).carrier := X.zero_gt _ (by omega)
          apply Prod.ext _ (Prod.ext (Subtype.ext (Subsingleton.elim _ _))
            (Subtype.ext (Subsingleton.elim _ _)))
          apply Subtype.ext
          have hV1 : hV (-1 + 1) (dHomE X (-1 + 1) w) = 0 := hV_other (by omega) (by omega) _
          rw [hV1, add_zero]
          change w.1.1 = X.d (-1) (hV (-1) w).1.1 + xA3 • (hV (-1) w).2.1.1
          rw [hVm1_1, map_zero, zero_add, hVm1_21, ← map_smul, ← map_smul]
          have hx : xA3 • e0 (xCast X (by omega : -1 + 1 = 0) w.1.1) = 0 := by
            rw [← map_smul, ← map_smul, kerX_mem w.1, map_zero, map_zero]
          have hfst : (e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).fst = 0 := by
            have := congrArg M2Carrier.snd hx; simpa using this
          have ha : xA3 • (⟨(e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).snd, 0⟩ : M2Carrier) =
              e0 (xCast X (by omega : -1 + 1 = 0) w.1.1) := by
            have hs : xA3 • (⟨(e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).snd, 0⟩ : M2Carrier) =
                ⟨0, (e0 (xCast X (by omega : -1 + 1 = 0) w.1.1)).snd⟩ := by
              apply M2Carrier.ext <;> simp
            rw [hs]
            apply M2Carrier.ext
            · exact hfst.symm
            · rfl
          rw [ha, e0.symm_apply_apply, xCast_comp, xCast_rfl]
        · have _ : Subsingleton (HomE X (n + 1)) := by
            by_cases hlt : n + 1 < -2
            · exact homE_subsingleton_lt X (n + 1) (by omega)
            · exact homE_subsingleton_gt X (n + 1) (by omega)
          exact Subsingleton.elim _ _
  let hM := liftHomEHomotopy hV
  have hhM : ∀ n (u : MECarrier X (n + 1)),
      u = dME X n (hM n u) + hM (n + 1) (dME X (n + 1) u) :=
    dME_liftHomEHomotopy_eq (fun _ => LinearMap.id) hV hhV
  obtain ⟨gExp, hg1, hg2, hg_zero⟩ := coneIn_ev_retract X hM hhM
  refine ⟨gExp, hg1, hg2, fun u hup hur => ?_⟩
  · rw [hg_zero 0 u]
    have hV0 : hV 0 u.p = 0 := by rw [hup, map_zero]
    have hVm2 : hV (0 - 2) (homE_eq X (by omega : (0 : ℤ) + 1 - 2 = 0 - 2 + 1) u.r) = 0 := by
      rw [hur, map_zero, map_zero]
    change e0 ((hV 0 u.p).1.1 +
        xCast X (sub_add_cancel 0 1) (hV (0 - 1) (homE_eq X _ u.q1)).2.1.1 +
        xA3 • xCast X (sub_add_cancel 0 1) (hV (0 - 1) (homE_eq X _ u.q2)).2.1.1 +
        xCast X (by omega) (hV (0 - 2) (homE_eq X _ u.r)).2.2.1) = _
    rw [hV0, hVm2]
    simp only [Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, map_zero, zero_add, add_zero]
    change e0 (xCast X (sub_add_cancel 0 1) (hV (-1) (homE_eq X _ u.q1)).2.1.1 +
        xA3 • xCast X (sub_add_cancel 0 1) (hV (-1) (homE_eq X _ u.q2)).2.1.1) = _
    have hqeq : ∀ (w : HomE X ((1 : ℤ) - 1)),
        xCast X (by omega : -1 + 1 = 0)
          (homE_eq X (by omega : (1 : ℤ) - 1 = -1 + 1) w).1.1 =
        (homE_eq X (by omega : (1 : ℤ) - 1 = 0) w).1.1 := fun w => by
      rw [homE_eq_fst, xCast_comp]
    simp only [hVm1_21, xCast_rfl, map_add, map_smul, e0.apply_symm_apply, hqeq]
    have hmul : ∀ c : k2, xA3 • ({ fst := c, snd := 0 } : M2Carrier) = ⟨0, c⟩ := fun c => by
      apply M2Carrier.ext <;> simp
    rw [hmul]
    dsimp only [e0, X]
    apply M2Carrier.ext <;> simp

lemma finModEqEquiv_apply_symm {M N : FinMod k2 A3} (h1 h2 : M = N) (x : N.carrier) :
    finModEqEquiv h1 ((finModEqEquiv h2).symm x) = x := by subst h1; rfl

lemma finModEqEquiv_symm_apply {M N : FinMod k2 A3} (h1 h2 : M = N) (x : M.carrier) :
    (finModEqEquiv h1).symm (finModEqEquiv h2 x) = x := by subst h1; rfl

/-- The canonical injection `ι : M1 → M2` (`⟨c⟩ ↦ ⟨0, c⟩`). -/
def iotaM12 : M1Carrier →ₗ[A3] M2Carrier where
  toFun u := ⟨0, u.val⟩
  map_add' _ _ := by apply M2Carrier.ext <;> simp
  map_smul' _ _ := by apply M2Carrier.ext <;> simp

/-- The canonical projection `π : M2 → M1` (`⟨a, b⟩ ↦ ⟨a⟩`). -/
def piM21 : M2Carrier →ₗ[A3] M1Carrier where
  toFun v := ⟨v.fst⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def e1Obj (n : ℤ) : FinMod k2 A3 :=
  if n = 0 then M1 else if n = 1 then M2 else if n = 2 then M1 else zeroMod

def e1D (n : ℤ) : (e1Obj n).carrier →ₗ[A3] (e1Obj (n + 1)).carrier :=
  if h0 : n = 0 then
    ((finModEqEquiv (by subst h0; simp [e1Obj])).trans m2Equiv).symm.toLinearMap.comp
      (iotaM12.comp ((finModEqEquiv (by subst h0; simp [e1Obj])).trans m1Equiv).toLinearMap)
  else if h1 : n = 1 then
    ((finModEqEquiv (by subst h1; simp [e1Obj])).trans m1Equiv).symm.toLinearMap.comp
      (piM21.comp ((finModEqEquiv (by subst h1; simp [e1Obj])).trans m2Equiv).toLinearMap)
  else 0

/-- The 2-spherical acyclic complex `E1 = (0 → M1 —ι→ M2 —π→ M1 → 0)` in degrees `0, 1, 2`. -/
def E1Complex : BComplex k2 A3 where
  obj := e1Obj
  d := e1D
  d_comp_d n x := by
    by_cases h0 : n = 0
    · subst h0
      dsimp only [e1D]
      rw [dif_pos rfl, dif_neg (by omega : (0 + 1 : ℤ) ≠ 0),
        dif_pos (by omega : (0 + 1 : ℤ) = 1)]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.symm_trans_apply, finModEqEquiv_apply_symm, m2Equiv.apply_symm_apply]
      have hz : ∀ u : M1Carrier, piM21 (iotaM12 u) = 0 := fun _ => by apply M1Carrier.ext; rfl
      rw [hz, map_zero, map_zero]
    · by_cases h1 : n = 1
      · subst h1
        dsimp only [e1D]
        rw [dif_neg (by omega : (1 + 1 : ℤ) ≠ 0), dif_neg (by omega : (1 + 1 : ℤ) ≠ 1)]
        rfl
      · dsimp only [e1D]
        rw [dif_neg h0, dif_neg h1, LinearMap.zero_apply, map_zero]
  lo := 0
  hi := 2
  zero_lt n hn := by
    dsimp only [e1Obj]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, ite_false]
    infer_instance
  zero_gt n hn := by
    dsimp only [e1Obj]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, ite_false]
    infer_instance

def e1Obj0 : (E1Complex.obj 0).carrier ≃ₗ[A3] M1Carrier :=
  (finModEqEquiv (by simp [E1Complex, e1Obj])).trans m1Equiv
def e1Obj1 : (E1Complex.obj 1).carrier ≃ₗ[A3] M2Carrier :=
  (finModEqEquiv (by simp [E1Complex, e1Obj])).trans m2Equiv
def e1Obj2 : (E1Complex.obj 2).carrier ≃ₗ[A3] M1Carrier :=
  (finModEqEquiv (by simp [E1Complex, e1Obj])).trans m1Equiv

lemma E1Complex_d0 (x : (E1Complex.obj 0).carrier) :
    E1Complex.d 0 x = e1Obj1.symm (iotaM12 (e1Obj0 x)) := by
  change e1D 0 x = _
  dsimp only [e1D]; rw [dif_pos rfl]; rfl

lemma E1Complex_d1 (x : (E1Complex.obj 1).carrier) :
    E1Complex.d 1 x = e1Obj2.symm (piM21 (e1Obj1 x)) := by
  change e1D 1 x = _
  dsimp only [e1D]; rw [dif_neg (by omega), dif_pos rfl]; rfl

def singleObj0M1 : ((singleComplex M1).obj 0).carrier ≃ₗ[A3] M1Carrier :=
  (singleObj0 M1).trans m1Equiv

def evE1F (n : ℤ) : (E1Complex.obj n).carrier →ₗ[A3] ((singleComplex M1).obj n).carrier :=
  if h0 : n = 0 then
    (xCast (singleComplex M1) h0.symm).comp
      (singleObj0M1.symm.toLinearMap.comp (e1Obj0.toLinearMap.comp (xCast E1Complex h0)))
  else 0

/-- Evaluation `E1Complex → singleComplex M1` (identity in degree `0`, zero elsewhere). -/
def evE1 : ChainMap E1Complex (singleComplex M1) where
  f := evE1F
  comm n x := by
    have _ : (singleComplex M1).hi = 0 := rfl
    have _ : E1Complex.lo = 0 := rfl
    by_cases h0 : n = 0
    · subst h0
      have _ : Subsingleton ((singleComplex M1).obj (0 + 1)).carrier :=
        (singleComplex M1).zero_gt (0 + 1) (by omega)
      exact Subsingleton.elim _ _
    · by_cases hm1 : n = -1
      · subst hm1
        have _ : Subsingleton (E1Complex.obj (-1)).carrier := E1Complex.zero_lt (-1) (by omega)
        rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
      · have h1 : evE1F n x = 0 := by dsimp only [evE1F]; rw [dif_neg h0]; rfl
        have h2 : evE1F (n + 1) (E1Complex.d n x) = 0 := by
          dsimp only [evE1F]; rw [dif_neg (by omega)]; rfl
        rw [h1, h2, map_zero]

lemma evE1_f0 (x : (E1Complex.obj 0).carrier) :
    evE1.f 0 x = singleObj0M1.symm (e1Obj0 x) := by
  change evE1F 0 x = _
  dsimp only [evE1F]; rw [dif_pos rfl]; rfl

def cm1Obj (n : ℤ) : FinMod k2 A3 :=
  if n = 0 then M2 else if n = 1 then M1 else zeroMod

def cm1D (n : ℤ) : (cm1Obj n).carrier →ₗ[A3] (cm1Obj (n + 1)).carrier :=
  if h0 : n = 0 then
    ((finModEqEquiv (by subst h0; simp [cm1Obj])).trans m1Equiv).symm.toLinearMap.comp
      (piM21.comp ((finModEqEquiv (by subst h0; simp [cm1Obj])).trans m2Equiv).toLinearMap)
  else 0

/-- The 2-term complex `C_M1 = (0 → M2 —π→ M1 → 0)` in degrees `0, 1` (`F(M1) ≃ C_M1`). -/
def C_M1 : BComplex k2 A3 where
  obj := cm1Obj
  d := cm1D
  d_comp_d n x := by
    by_cases h0 : n = 0
    · subst h0
      dsimp only [cm1D]; rw [dif_neg (by omega : (0 + 1 : ℤ) ≠ 0)]; rfl
    · dsimp only [cm1D]; rw [dif_neg h0, LinearMap.zero_apply, map_zero]
  lo := 0
  hi := 1
  zero_lt n hn := by
    dsimp only [cm1Obj]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false]
    infer_instance
  zero_gt n hn := by
    dsimp only [cm1Obj]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, ite_false]
    infer_instance

def cm1Obj0 : (C_M1.obj 0).carrier ≃ₗ[A3] M2Carrier :=
  (finModEqEquiv (by simp [C_M1, cm1Obj])).trans m2Equiv
def cm1Obj1 : (C_M1.obj 1).carrier ≃ₗ[A3] M1Carrier :=
  (finModEqEquiv (by simp [C_M1, cm1Obj])).trans m1Equiv

lemma C_M1_d0 (x : (C_M1.obj 0).carrier) :
    C_M1.d 0 x = cm1Obj1.symm (piM21 (cm1Obj0 x)) := by
  change cm1D 0 x = _
  dsimp only [cm1D]; rw [dif_pos rfl]; rfl

/-- `C_M1 ≃ mappingCone evE1` by cancelling the contractible `M1 —id→ M1` summand in deg `-1, 0`. -/
lemma C_M1_he_coneEvE1 :
    ∃ (f : ChainMap C_M1 (mappingCone evE1)) (g : ChainMap (mappingCone evE1) C_M1),
      g.comp f = ChainMap.id C_M1 ∧
      ChainHomotopic (f.comp g) (ChainMap.id (mappingCone evE1)) ∧
      (∀ (y : ((singleComplex M1).obj 0).carrier),
        cm1Obj0 (g.f 0 (0, y)) = iotaM12 (singleObj0M1 y)) ∧
      (∀ (v : (C_M1.obj 0).carrier),
        f.f 0 v = (e1Obj1.symm (cm1Obj0 v), 0)) := by
  have _ : (singleComplex M1).lo = 0 := rfl
  have _ : (singleComplex M1).hi = 0 := rfl
  have _ : E1Complex.lo = 0 := rfl
  have _ : E1Complex.hi = 2 := rfl
  have _ : C_M1.lo = 0 := rfl
  have _ : C_M1.hi = 1 := rfl
  have _ : (mappingCone evE1).lo = -1 := by change min (0 - 1 : ℤ) 0 = -1; omega
  have _ : (mappingCone evE1).hi = 1 := by change max (2 - 1 : ℤ) 0 = 1; omega
  let e0 := singleObj0M1
  let fLin : ∀ n, (C_M1.obj n).carrier →ₗ[A3]
      (E1Complex.obj (n + 1)).carrier × ((singleComplex M1).obj n).carrier := fun n =>
    if h0 : n = 0 then
      { toFun := fun v =>
          (xCast E1Complex (by omega : 1 = n + 1)
            (e1Obj1.symm (cm1Obj0 (xCast C_M1 h0 v))), 0)
        map_add' := fun _ _ => by
          apply Prod.ext
          · simp [map_add]
          · exact (add_zero 0).symm
        map_smul' := fun a _ => by
          apply Prod.ext
          · simp [map_smul]
          · exact (smul_zero a).symm }
    else if h1 : n = 1 then
      { toFun := fun v =>
          (xCast E1Complex (by omega : 2 = n + 1)
            (e1Obj2.symm (cm1Obj1 (xCast C_M1 h1 v))), 0)
        map_add' := fun _ _ => by
          apply Prod.ext
          · simp [map_add]
          · exact (add_zero 0).symm
        map_smul' := fun a _ => by
          apply Prod.ext
          · simp [map_smul]
          · exact (smul_zero a).symm }
    else 0
  have hf0 : ∀ v, fLin 0 v = (e1Obj1.symm (cm1Obj0 v), 0) := fun v => by
    dsimp only [fLin]; rw [dif_pos rfl]; rfl
  have hf1 : ∀ v, fLin 1 v = (e1Obj2.symm (cm1Obj1 v), 0) := fun v => by
    dsimp only [fLin]; rw [dif_neg (by omega), dif_pos rfl]; rfl
  have hf0' : ∀ v, fLin (-1 + 1) v = (e1Obj1.symm (cm1Obj0 v), 0) := hf0
  have hf1' : ∀ v, fLin (0 + 1) v = (e1Obj2.symm (cm1Obj1 v), 0) := hf1
  have hd0' : ∀ x, E1Complex.d (-1 + 1) x = e1Obj1.symm (iotaM12 (e1Obj0 x)) := E1Complex_d0
  have hd1' : ∀ x, E1Complex.d (0 + 1) x = e1Obj2.symm (piM21 (e1Obj1 x)) := E1Complex_d1
  have hev0' : ∀ x, evE1.f (-1 + 1) x = singleObj0M1.symm (e1Obj0 x) := evE1_f0
  have hev0'' : ∀ x, evE1.f (-2 + 1 + 1) x = singleObj0M1.symm (e1Obj0 x) := evE1_f0
  let f : ChainMap C_M1 (mappingCone evE1) :=
    { f := fLin
      comm := fun n v => by
        by_cases h0 : n = 0
        · subst h0
          change (mappingCone evE1).d 0 (fLin 0 v) = fLin (0 + 1) (C_M1.d 0 v)
          rw [hf0, hf1']
          apply Prod.ext
          · change -E1Complex.d (0 + 1) (e1Obj1.symm (cm1Obj0 v)) =
              e1Obj2.symm (cm1Obj1 (C_M1.d 0 v))
            rw [modA3_neg_eq, hd1', C_M1_d0, e1Obj1.apply_symm_apply, cm1Obj1.apply_symm_apply]
          · have _ : Subsingleton ((singleComplex M1).obj (0 + 1)).carrier :=
              (singleComplex M1).zero_gt (0 + 1) (by omega)
            exact Subsingleton.elim _ _
        · by_cases h1 : n = 1
          · subst h1
            have _ : Subsingleton (E1Complex.obj (1 + 1 + 1)).carrier :=
              E1Complex.zero_gt (1 + 1 + 1) (by omega)
            have _ : Subsingleton ((singleComplex M1).obj (1 + 1)).carrier :=
              (singleComplex M1).zero_gt (1 + 1) (by omega)
            exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          · have _ : Subsingleton (C_M1.obj n).carrier := by
              by_cases hlt : n < 0
              · exact C_M1.zero_lt n hlt
              · exact C_M1.zero_gt n (by omega)
            have h1 : fLin n v = 0 := by rw [Subsingleton.elim v 0]; exact map_zero _
            have h2 : C_M1.d n v = 0 := by rw [Subsingleton.elim v 0]; exact map_zero _
            change (mappingCone evE1).d n (fLin n v) = fLin (n + 1) (C_M1.d n v)
            rw [h1, h2]
            exact (map_zero ((mappingCone evE1).d n)).trans (map_zero (fLin (n + 1))).symm }
  let gLin : ∀ n, (E1Complex.obj (n + 1)).carrier × ((singleComplex M1).obj n).carrier →ₗ[A3]
      (C_M1.obj n).carrier := fun n =>
    if h0 : n = 0 then
      { toFun := fun q =>
          xCast C_M1 h0.symm (cm1Obj0.symm
            (e1Obj1 (xCast E1Complex (by omega : n + 1 = 1) q.1) +
              iotaM12 (e0 (xCast (singleComplex M1) h0 q.2))))
        map_add' := fun q r => by
          rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
          simp only [Prod.mk_add_mk, map_add]; abel
        map_smul' := fun a q => by
          rcases q with ⟨q1, q2⟩
          change xCast C_M1 h0.symm (cm1Obj0.symm
            (e1Obj1 (xCast E1Complex _ (a • q1)) +
              iotaM12 (e0 (xCast (singleComplex M1) h0 (a • q2))))) = _
          simp only [map_smul, ← smul_add]; rfl }
    else if h1 : n = 1 then
      { toFun := fun q =>
          xCast C_M1 h1.symm (cm1Obj1.symm
            (e1Obj2 (xCast E1Complex (by omega : n + 1 = 2) q.1)))
        map_add' := fun q r => by
          rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
          simp only [Prod.mk_add_mk, map_add]
        map_smul' := fun a q => by
          rcases q with ⟨q1, q2⟩
          change xCast C_M1 h1.symm (cm1Obj1.symm (e1Obj2 (xCast E1Complex _ (a • q1)))) = _
          simp only [map_smul]; rfl }
    else 0
  have hg0 : ∀ q, gLin 0 q = cm1Obj0.symm (e1Obj1 q.1 + iotaM12 (e0 q.2)) := fun q => by
    dsimp only [gLin]; rw [dif_pos rfl]; rfl
  have hg1 : ∀ q, gLin 1 q = cm1Obj1.symm (e1Obj2 q.1) := fun q => by
    dsimp only [gLin]; rw [dif_neg (by omega), dif_pos rfl]; rfl
  have hgm1 : ∀ q, gLin (-1) q = 0 := fun q => by
    dsimp only [gLin]; rw [dif_neg (by omega), dif_neg (by omega)]; rfl
  have hg0' : ∀ q, gLin (-1 + 1) q = cm1Obj0.symm (e1Obj1 q.1 + iotaM12 (e0 q.2)) := hg0
  have hg1' : ∀ q, gLin (0 + 1) q = cm1Obj1.symm (e1Obj2 q.1) := hg1
  have hgm1' : ∀ q, gLin (-2 + 1) q = 0 := hgm1
  let dCone (m : ℤ)
      (r : (E1Complex.obj (m + 1)).carrier × ((singleComplex M1).obj m).carrier) :
      (E1Complex.obj (m + 1 + 1)).carrier × ((singleComplex M1).obj (m + 1)).carrier :=
    (mappingCone evE1).d m r
  let g : ChainMap (mappingCone evE1) C_M1 :=
    { f := gLin
      comm := fun n q0 => by
        let q : (E1Complex.obj (n + 1)).carrier × ((singleComplex M1).obj n).carrier := q0
        by_cases hm1 : n = -1
        · subst hm1
          have hq2 : q.2 = 0 := by
            have _ : Subsingleton ((singleComplex M1).obj (-1)).carrier :=
              (singleComplex M1).zero_lt (-1) (by omega)
            exact Subsingleton.elim _ _
          change C_M1.d (-1) (gLin (-1) q) = gLin (-1 + 1) (dCone (-1) q)
          rw [hgm1, map_zero, hg0']
          change (0 : (C_M1.obj (-1 + 1)).carrier) =
            cm1Obj0.symm (e1Obj1 (-E1Complex.d (-1 + 1) q.1) +
              iotaM12 (e0 (evE1.f (-1 + 1) q.1 + (singleComplex M1).d (-1) q.2)))
          rw [modA3_neg_eq (E1Complex.d (-1 + 1) q.1), hq2, map_zero, add_zero, hd0', hev0',
            e1Obj1.apply_symm_apply, e0.apply_symm_apply, modA3_add_self, map_zero]
        · by_cases h0 : n = 0
          · subst h0
            change C_M1.d 0 (gLin 0 q) = gLin (0 + 1) (dCone 0 q)
            rw [hg0, hg1']
            change C_M1.d 0 (cm1Obj0.symm (e1Obj1 q.1 + iotaM12 (e0 q.2))) =
              cm1Obj1.symm (e1Obj2 (-E1Complex.d (0 + 1) q.1))
            rw [modA3_neg_eq, C_M1_d0, hd1', cm1Obj0.apply_symm_apply,
              e1Obj2.apply_symm_apply, map_add]
            have hpi : piM21 (iotaM12 (e0 q.2)) = 0 := by apply M1Carrier.ext; rfl
            rw [hpi, add_zero]
          · have _ : Subsingleton (C_M1.obj (n + 1)).carrier := by
              by_cases hlt : n + 1 < 0
              · exact C_M1.zero_lt (n + 1) hlt
              · exact C_M1.zero_gt (n + 1) (by omega)
            exact Subsingleton.elim _ _ }
  let K : ∀ n : ℤ, (E1Complex.obj (n + 1 + 1)).carrier × ((singleComplex M1).obj (n + 1)).carrier
      →ₗ[A3] (E1Complex.obj (n + 1)).carrier × ((singleComplex M1).obj n).carrier := fun n =>
    if hm1 : n = -1 then
      { toFun := fun q =>
          (xCast E1Complex (by omega : 0 = n + 1)
            (e1Obj0.symm (e0 (xCast (singleComplex M1) (by omega : n + 1 = 0) q.2))), 0)
        map_add' := fun q r => by
          rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
          apply Prod.ext
          · simp [map_add]
          · exact (add_zero 0).symm
        map_smul' := fun a q => by
          rcases q with ⟨q1, q2⟩
          apply Prod.ext
          · simp [map_smul]
          · exact (smul_zero a).symm }
    else 0
  have hKm1 : ∀ q, K (-1) q = (e1Obj0.symm (e0 q.2), 0) := fun q => by
    dsimp only [K]; rw [dif_pos rfl]; rfl
  have hKm1' : ∀ q, K (-2 + 1) q = (e1Obj0.symm (e0 q.2), 0) := hKm1
  have hKne : ∀ {m : ℤ} (hm : m ≠ -1) q, K m q = 0 := fun {m} hm q => by
    dsimp only [K]; rw [dif_neg hm]; rfl
  have hdCone_zero : ∀ m, dCone m 0 = 0 := fun m => map_zero ((mappingCone evE1).d m)
  refine ⟨f, g, ChainMap.ext fun n v => ?_, ⟨K, fun n q0 => ?_⟩, fun y => ?_, fun v => ?_⟩
  · by_cases h0 : n = 0
    · subst h0
      change gLin 0 (fLin 0 v) = v
      rw [hf0, hg0, e1Obj1.apply_symm_apply, map_zero, map_zero, add_zero, cm1Obj0.symm_apply_apply]
    · by_cases h1 : n = 1
      · subst h1
        change gLin 1 (fLin 1 v) = v
        rw [hf1, hg1, e1Obj2.apply_symm_apply, cm1Obj1.symm_apply_apply]
      · have _ : Subsingleton (C_M1.obj n).carrier := by
          by_cases hlt : n < 0
          · exact C_M1.zero_lt n hlt
          · exact C_M1.zero_gt n (by omega)
        exact Subsingleton.elim _ _
  · let q : (E1Complex.obj (n + 1 + 1)).carrier × ((singleComplex M1).obj (n + 1)).carrier := q0
    by_cases hm2 : n = -2
    · subst hm2
      have hq2 : q.2 = 0 := by
        have _ : Subsingleton ((singleComplex M1).obj (-2 + 1)).carrier :=
          (singleComplex M1).zero_lt (-2 + 1) (by omega)
        exact Subsingleton.elim _ _
      change fLin (-2 + 1) (gLin (-2 + 1) q) - q =
        dCone (-2) (K (-2) q) + K (-2 + 1) (dCone (-2 + 1) q)
      rw [hgm1', map_zero, hKne (by omega : (-2 : ℤ) ≠ -1), hdCone_zero, zero_add, hKm1']
      apply Prod.ext
      · change (0 : (E1Complex.obj (-2 + 1 + 1)).carrier) - q.1 =
          e1Obj0.symm (e0 (evE1.f (-2 + 1 + 1) q.1 + (singleComplex M1).d (-2 + 1) q.2))
        rw [zero_sub, modA3_neg_eq q.1, hq2, map_zero, add_zero, hev0'',
          e0.apply_symm_apply, e1Obj0.symm_apply_apply]
      · have _ : Subsingleton ((singleComplex M1).obj (-2 + 1)).carrier :=
          (singleComplex M1).zero_lt (-2 + 1) (by omega)
        exact Subsingleton.elim _ _
    · by_cases hm1 : n = -1
      · subst hm1
        change fLin (-1 + 1) (gLin (-1 + 1) q) - q =
          dCone (-1) (K (-1) q) + K (-1 + 1) (dCone (-1 + 1) q)
        rw [hf0', hg0', hKm1, hKne (by omega : (-1 + 1 : ℤ) ≠ -1), add_zero,
          cm1Obj0.apply_symm_apply]
        apply Prod.ext
        · let u1 : (E1Complex.obj (-1 + 1 + 1)).carrier :=
            e1Obj1.symm (e1Obj1 q.1 + iotaM12 (e0 q.2))
          let u2 : (E1Complex.obj (-1 + 1 + 1)).carrier := e1Obj1.symm (iotaM12 (e0 q.2))
          change u1 - q.1 = -E1Complex.d (-1 + 1) (e1Obj0.symm (e0 q.2))
          have hu1 : u1 = q.1 + u2 := by
            dsimp only [u1, u2]; rw [map_add, e1Obj1.symm_apply_apply]
          rw [hu1, sub_eq_add_neg, modA3_neg_eq q.1, modA3_neg_eq (E1Complex.d (-1 + 1) _),
            add_comm q.1, add_assoc u2 q.1 q.1, modA3_add_self q.1, add_zero, hd0',
            e1Obj0.apply_symm_apply]
        · change (0 : ((singleComplex M1).obj (-1 + 1)).carrier) - q.2 =
            evE1.f (-1 + 1) (e1Obj0.symm (e0 q.2)) + (singleComplex M1).d (-1) 0
          rw [zero_sub, modA3_neg_eq q.2, map_zero, add_zero, hev0',
            e1Obj0.apply_symm_apply, e0.symm_apply_apply]
      · by_cases h0 : n = 0
        · subst h0
          change fLin (0 + 1) (gLin (0 + 1) q) - q =
            dCone 0 (K 0 q) + K (0 + 1) (dCone (0 + 1) q)
          rw [hf1', hg1', hKne (by omega : (0 : ℤ) ≠ -1),
            hKne (by omega : (0 + 1 : ℤ) ≠ -1), hdCone_zero, add_zero, cm1Obj1.apply_symm_apply]
          apply Prod.ext
          · let u2 : (E1Complex.obj (0 + 1 + 1)).carrier := e1Obj2.symm (e1Obj2 q.1)
            change u2 - q.1 = 0
            have hu2 : u2 = q.1 := e1Obj2.symm_apply_apply q.1
            rw [hu2, sub_self]
          · have _ : Subsingleton ((singleComplex M1).obj (0 + 1)).carrier :=
              (singleComplex M1).zero_gt (0 + 1) (by omega)
            exact Subsingleton.elim _ _
        · have _ : Subsingleton ((mappingCone evE1).obj (n + 1)).carrier := by
            by_cases hlt : n + 1 < -1
            · exact (mappingCone evE1).zero_lt (n + 1) (by omega)
            · exact (mappingCone evE1).zero_gt (n + 1) (by omega)
          exact Subsingleton.elim _ _
  · change cm1Obj0 (gLin 0 (0, y)) = iotaM12 (e0 y)
    rw [hg0, map_zero, zero_add, cm1Obj0.apply_symm_apply]
  · exact hf0 v

def ιH_M1 : k2 →ₗ[k2] HomE (singleComplex M1) 0 where
  toFun c := (⟨singleObj0M1.symm ⟨c⟩, by
    change xA3 • singleObj0M1.symm ⟨c⟩ = 0
    rw [← map_smul]
    have hz : xA3 • (⟨c⟩ : M1Carrier) = 0 := by apply M1Carrier.ext; simp
    rw [hz, map_zero]⟩, 0, 0)
  map_add' a b := by
    apply Prod.ext _ (Prod.ext (add_zero 0).symm (add_zero 0).symm)
    apply Subtype.ext
    have hadd : (⟨a + b⟩ : M1Carrier) = ⟨a⟩ + ⟨b⟩ := rfl
    change singleObj0M1.symm ⟨a + b⟩ = singleObj0M1.symm ⟨a⟩ + singleObj0M1.symm ⟨b⟩
    rw [hadd, map_add]
  map_smul' c a := by
    apply Prod.ext _ (Prod.ext (smul_zero c).symm (smul_zero c).symm)
    apply Subtype.ext
    have hsm : (⟨c * a⟩ : M1Carrier) = c • ⟨a⟩ := rfl
    change singleObj0M1.symm ⟨c * a⟩ = c • singleObj0M1.symm ⟨a⟩
    rw [hsm, ← algebraMap_smul A3 c, map_smul, algebraMap_smul]

def πH_M1 : HomE (singleComplex M1) 0 →ₗ[k2] k2 where
  toFun w := (singleObj0M1 w.1.1).val
  map_add' u v := by change (singleObj0M1 (u.1.1 + v.1.1)).val = _; rw [map_add]; rfl
  map_smul' c w := by
    change (singleObj0M1 (c • w.1.1)).val = c * (singleObj0M1 w.1.1).val
    rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]; rfl

lemma hπ_ι_M1 (c : k2) : πH_M1 (ιH_M1 c) = c := by
  change (singleObj0M1 (singleObj0M1.symm ⟨c⟩)).val = c
  rw [singleObj0M1.apply_symm_apply]

lemma hι_π_M1 (w : HomE (singleComplex M1) 0) : ιH_M1 (πH_M1 w) = w := by
  have _ : (singleComplex M1).hi = 0 := rfl
  have _ : Subsingleton ((singleComplex M1).obj (0 + 1)).carrier :=
    (singleComplex M1).zero_gt (0 + 1) (by omega)
  have _ : Subsingleton ((singleComplex M1).obj (0 + 1 + 1)).carrier :=
    (singleComplex M1).zero_gt (0 + 1 + 1) (by omega)
  apply Prod.ext
  · apply Subtype.ext
    change singleObj0M1.symm ⟨(singleObj0M1 w.1.1).val⟩ = w.1.1
    have hm : (⟨(singleObj0M1 w.1.1).val⟩ : M1Carrier) = singleObj0M1 w.1.1 := by
      cases singleObj0M1 w.1.1; rfl
    rw [hm, singleObj0M1.symm_apply_apply]
  · exact Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _))

def iELin_M1 (n : ℤ) : (E1Complex.obj n).carrier →ₗ[A3] MECarrier (singleComplex M1) n :=
  have hι_mul : ∀ (c d : k2), ιH_M1 (c * d) = c • ιH_M1 d := fun c d => ιH_M1.map_smul c d
  if h0 : n = 0 then
    { toFun := fun v =>
        ⟨homE_eq (singleComplex M1) h0.symm (ιH_M1 (e1Obj0 (xCast E1Complex h0 v)).val), 0, 0, 0⟩
      map_add' := fun _ _ => by apply MECarrier.ext <;> simp [map_add]
      map_smul' := fun a _ => by apply MECarrier.ext <;> simp [map_smul, hι_mul] }
  else if h1 : n = 1 then
    { toFun := fun v =>
        let m := e1Obj1 (xCast E1Complex h1 v)
        ⟨0, homE_eq (singleComplex M1) (by omega : 0 = n - 1) (ιH_M1 m.fst),
         homE_eq (singleComplex M1) (by omega : 0 = n - 1) (ιH_M1 m.snd), 0⟩
      map_add' := fun _ _ => by apply MECarrier.ext <;> simp [map_add]
      map_smul' := fun a v => by
        apply MECarrier.ext
        · simp
        · simp [map_smul, hι_mul]
        · simp only [MECarrier.smul_A3_q2, map_smul, M2Carrier.smul_A3_snd, map_add, hι_mul]; rfl
        · simp }
  else if h2 : n = 2 then
    { toFun := fun v =>
        ⟨0, 0, 0,
         homE_eq (singleComplex M1) (by omega : 0 = n - 2)
           (ιH_M1 (e1Obj2 (xCast E1Complex h2 v)).val)⟩
      map_add' := fun _ _ => by apply MECarrier.ext <;> simp [map_add]
      map_smul' := fun a _ => by apply MECarrier.ext <;> simp [map_smul, hι_mul] }
  else 0

lemma hiE_M1_0 (v : (E1Complex.obj 0).carrier) :
    iELin_M1 0 v = ⟨ιH_M1 (e1Obj0 v).val, 0, 0, 0⟩ := by
  dsimp only [iELin_M1]; rw [dif_pos rfl]; rfl

lemma hiE_M1_1 (v : (E1Complex.obj 1).carrier) :
    iELin_M1 1 v =
      ⟨0, homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 v).fst),
       homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 v).snd), 0⟩ := by
  dsimp only [iELin_M1]; rw [dif_neg (by omega), dif_pos rfl]; rfl

lemma hiE_M1_2 (v : (E1Complex.obj 2).carrier) :
    iELin_M1 2 v =
      ⟨0, 0, 0,
       homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 2 - 2) (ιH_M1 (e1Obj2 v).val)⟩ := by
  dsimp only [iELin_M1]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl

lemma hiE_M1_other {m : ℤ} (h0 : m ≠ 0) (h1 : m ≠ 1) (h2 : m ≠ 2) (v : (E1Complex.obj m).carrier) :
    iELin_M1 m v = 0 := by
  dsimp only [iELin_M1]; rw [dif_neg h0, dif_neg h1, dif_neg h2]; rfl

def iE_M1 : ChainMap E1Complex (ME (singleComplex M1)) where
  f := iELin_M1
  comm n v := by
    have _ : (singleComplex M1).hi = 0 := rfl
    have _ : E1Complex.lo = 0 := rfl
    have _ : E1Complex.hi = 2 := rfl
    have hiE1' : ∀ u, iELin_M1 (0 + 1) u =
        ⟨0, homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 u).fst),
         homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 u).snd), 0⟩ :=
      hiE_M1_1
    have hiE2' : ∀ u, iELin_M1 (1 + 1) u =
        ⟨0, 0, 0,
         homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 2 - 2) (ιH_M1 (e1Obj2 u).val)⟩ :=
      hiE_M1_2
    by_cases h0 : n = 0
    · subst h0
      have hd0 : dHomE (singleComplex M1) 0 (ιH_M1 (e1Obj0 v).val) = 0 := by
        have _ : Subsingleton (HomE (singleComplex M1) (0 + 1)) :=
          homE_subsingleton_gt (singleComplex M1) (0 + 1) (by omega)
        exact Subsingleton.elim _ _
      change dME (singleComplex M1) 0 (iELin_M1 0 v) = iELin_M1 (0 + 1) (E1Complex.d 0 v)
      rw [hiE_M1_0, hiE1', E1Complex_d0, e1Obj1.apply_symm_apply]
      apply MECarrier.ext
      · exact hd0
      · change homE_eq _ _ (dHomE _ _ 0) = homE_eq _ _ (ιH_M1 0); simp
      · change homE_eq _ _ (dHomE _ _ 0) + homE_eq _ _ (ιH_M1 (e1Obj0 v).val) =
          homE_eq _ _ (ιH_M1 (e1Obj0 v).val)
        simp
      · change homE_eq _ _ (dHomE _ _ 0) + homE_eq _ _ 0 = 0; simp
    · by_cases h1 : n = 1
      · subst h1
        have hd0 : dHomE (singleComplex M1) 0 (ιH_M1 (e1Obj1 v).fst) = 0 := by
          have _ : Subsingleton (HomE (singleComplex M1) (0 + 1)) :=
            homE_subsingleton_gt (singleComplex M1) (0 + 1) (by omega)
          exact Subsingleton.elim _ _
        have hd1 : dHomE (singleComplex M1) 0 (ιH_M1 (e1Obj1 v).snd) = 0 := by
          have _ : Subsingleton (HomE (singleComplex M1) (0 + 1)) :=
            homE_subsingleton_gt (singleComplex M1) (0 + 1) (by omega)
          exact Subsingleton.elim _ _
        change dME (singleComplex M1) 1 (iELin_M1 1 v) = iELin_M1 (1 + 1) (E1Complex.d 1 v)
        rw [hiE_M1_1, hiE2', E1Complex_d1, e1Obj2.apply_symm_apply]
        apply MECarrier.ext
        · change dHomE _ 1 0 = 0; exact map_zero _
        · change homE_eq _ _ (dHomE _ (1 - 1) (homE_eq _ _ (ιH_M1 (e1Obj1 v).fst))) = 0
          rw [dHomE_homE_eq, hd0, map_zero, map_zero]
        · change homE_eq _ _ (dHomE _ (1 - 1) (homE_eq _ _ (ιH_M1 (e1Obj1 v).snd))) +
              homE_eq _ _ 0 = 0
          rw [dHomE_homE_eq, hd1]; simp only [map_zero, add_zero]
        · change homE_eq _ _ (dHomE _ _ 0) +
              homE_eq _ _ (homE_eq _ _ (ιH_M1 (e1Obj1 v).fst)) =
            homE_eq _ _ (ιH_M1 (e1Obj1 v).fst)
          rw [map_zero, map_zero, zero_add, homE_eq_comp]
      · by_cases h2 : n = 2
        · subst h2
          have hd2 : dHomE (singleComplex M1) 0 (ιH_M1 (e1Obj2 v).val) = 0 := by
            have _ : Subsingleton (HomE (singleComplex M1) (0 + 1)) :=
              homE_subsingleton_gt (singleComplex M1) (0 + 1) (by omega)
            exact Subsingleton.elim _ _
          change dME (singleComplex M1) 2 (iELin_M1 2 v) = iELin_M1 (2 + 1) (E1Complex.d 2 v)
          rw [hiE_M1_2, hiE_M1_other (by omega) (by omega) (by omega)]
          apply MECarrier.ext
          · change dHomE _ 2 0 = 0; exact map_zero _
          · change homE_eq _ _ (dHomE _ _ 0) = 0; simp
          · change homE_eq _ _ (dHomE _ _ 0) + homE_eq _ _ 0 = 0; simp
          · change homE_eq _ _ (dHomE _ (2 - 2) (homE_eq _ _ (ιH_M1 (e1Obj2 v).val))) +
                homE_eq _ _ 0 = 0
            rw [dHomE_homE_eq, hd2]; simp only [map_zero, add_zero]
        · have _ : Subsingleton (E1Complex.obj n).carrier := by
            by_cases hlt : n < 0
            · exact E1Complex.zero_lt n hlt
            · exact E1Complex.zero_gt n (by omega)
          have h1 : iELin_M1 n v = 0 := by rw [Subsingleton.elim v 0]; exact map_zero _
          have h2 : E1Complex.d n v = 0 := by rw [Subsingleton.elim v 0]; exact map_zero _
          change (ME (singleComplex M1)).d n (iELin_M1 n v) = iELin_M1 (n + 1) (E1Complex.d n v)
          rw [h1, h2]
          exact (map_zero ((ME (singleComplex M1)).d n)).trans (map_zero (iELin_M1 (n + 1))).symm

def pELin_M1 (n : ℤ) : MECarrier (singleComplex M1) n →ₗ[A3] (E1Complex.obj n).carrier :=
  if h0 : n = 0 then
    { toFun := fun u => xCast E1Complex h0.symm (e1Obj0.symm ⟨πH_M1 (homE_eq _ h0 u.p)⟩)
      map_add' := fun _ _ => by
        simp only [MECarrier.add_p, map_add]
        have hadd : ∀ a b, (⟨a + b⟩ : M1Carrier) = ⟨a⟩ + ⟨b⟩ := fun _ _ => rfl
        rw [hadd, map_add, map_add]
      map_smul' := fun a u => by
        simp only [MECarrier.smul_A3_p, map_smul, smul_eq_mul, RingHom.id_apply]
        have hsm : ∀ x, (⟨a.c0 * x⟩ : M1Carrier) = a • ⟨x⟩ := fun _ => rfl
        rw [hsm, map_smul, map_smul] }
  else if h1 : n = 1 then
    { toFun := fun u =>
        xCast E1Complex h1.symm (e1Obj1.symm
          ⟨πH_M1 (homE_eq _ (by omega : n - 1 = 0) u.q1),
           πH_M1 (homE_eq _ (by omega : n - 1 = 0) u.q2)⟩)
      map_add' := fun _ _ => by
        simp only [MECarrier.add_q1, MECarrier.add_q2, map_add]
        have hadd : ∀ a1 a2 b1 b2, (⟨a1 + a2, b1 + b2⟩ : M2Carrier) =
            ⟨a1, b1⟩ + ⟨a2, b2⟩ := fun _ _ _ _ => rfl
        rw [hadd, map_add, map_add]
      map_smul' := fun a u => by
        simp only [MECarrier.smul_A3_q1, MECarrier.smul_A3_q2, map_add, map_smul, smul_eq_mul,
          RingHom.id_apply]
        have hsm : ∀ x y, (⟨a.c0 * x, a.c0 * y + a.c1 * x⟩ : M2Carrier) =
            a • ⟨x, y⟩ := fun _ _ => rfl
        rw [hsm, map_smul, map_smul] }
  else if h2 : n = 2 then
    { toFun := fun u =>
        xCast E1Complex h2.symm (e1Obj2.symm ⟨πH_M1 (homE_eq _ (by omega : n - 2 = 0) u.r)⟩)
      map_add' := fun _ _ => by
        simp only [MECarrier.add_r, map_add]
        have hadd : ∀ a b, (⟨a + b⟩ : M1Carrier) = ⟨a⟩ + ⟨b⟩ := fun _ _ => rfl
        rw [hadd, map_add, map_add]
      map_smul' := fun a u => by
        simp only [MECarrier.smul_A3_r, map_smul, smul_eq_mul, RingHom.id_apply]
        have hsm : ∀ x, (⟨a.c0 * x⟩ : M1Carrier) = a • ⟨x⟩ := fun _ => rfl
        rw [hsm, map_smul, map_smul] }
  else 0

lemma hpE_M1_0 (u : MECarrier (singleComplex M1) 0) :
    pELin_M1 0 u = e1Obj0.symm ⟨πH_M1 u.p⟩ := by
  dsimp only [pELin_M1]; rw [dif_pos rfl]; rfl

lemma hpE_M1_1 (u : MECarrier (singleComplex M1) 1) :
    pELin_M1 1 u =
      e1Obj1.symm ⟨πH_M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) u.q1),
                   πH_M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) u.q2)⟩ := by
  dsimp only [pELin_M1]; rw [dif_neg (by omega), dif_pos rfl]; rfl

lemma hpE_M1_2 (u : MECarrier (singleComplex M1) 2) :
    pELin_M1 2 u =
      e1Obj2.symm ⟨πH_M1 (homE_eq (singleComplex M1) (by omega : (2 : ℤ) - 2 = 0) u.r)⟩ := by
  dsimp only [pELin_M1]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl

lemma hpE_M1_other {m : ℤ} (h0 : m ≠ 0) (h1 : m ≠ 1) (h2 : m ≠ 2)
    (u : MECarrier (singleComplex M1) m) : pELin_M1 m u = 0 := by
  dsimp only [pELin_M1]; rw [dif_neg h0, dif_neg h1, dif_neg h2]; rfl

lemma dHomE_M1_neg1 (w : HomE (singleComplex M1) (-1)) :
    dHomE (singleComplex M1) (-1) w = 0 := by
  have _ : (singleComplex M1).hi = 0 := rfl
  have _ : Subsingleton ((singleComplex M1).obj (-1 + 1 + 1)).carrier :=
    (singleComplex M1).zero_gt _ (by omega)
  have _ : Subsingleton ((singleComplex M1).obj (-1 + 1 + 1 + 1)).carrier :=
    (singleComplex M1).zero_gt _ (by omega)
  apply Prod.ext
  · apply Subtype.ext
    change (0 : ((singleComplex M1).obj (-1 + 1)).carrier) + xA3 • w.2.1.1 = 0
    rw [zero_add]
    apply singleObj0M1.injective
    rw [map_smul, map_zero]
    apply M1Carrier.ext
    change (0 : k2) * (singleObj0M1 w.2.1.1).val = 0
    rw [zero_mul]
  · exact Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _))

def pE_M1 : ChainMap (ME (singleComplex M1)) E1Complex where
  f := pELin_M1
  comm n u0 := by
    have _ : E1Complex.lo = 0 := rfl
    have _ : E1Complex.hi = 2 := rfl
    let u : MECarrier (singleComplex M1) n := u0
    have hpE0' : ∀ v, pELin_M1 (-1 + 1) v = e1Obj0.symm ⟨πH_M1 v.p⟩ := hpE_M1_0
    have hpE1' : ∀ v, pELin_M1 (0 + 1) v =
        e1Obj1.symm ⟨πH_M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) v.q1),
                     πH_M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) v.q2)⟩ :=
      hpE_M1_1
    have hpE2' : ∀ v, pELin_M1 (1 + 1) v =
        e1Obj2.symm ⟨πH_M1 (homE_eq (singleComplex M1) (by omega : (2 : ℤ) - 2 = 0) v.r)⟩ :=
      hpE_M1_2
    by_cases hm1 : n = -1
    · subst hm1
      change E1Complex.d (-1) (pELin_M1 (-1) u) = pELin_M1 (-1 + 1) (dME (singleComplex M1) (-1) u)
      rw [hpE_M1_other (by omega) (by omega) (by omega), map_zero, hpE0']
      change (0 : (E1Complex.obj 0).carrier) =
        e1Obj0.symm ⟨πH_M1 (dHomE (singleComplex M1) (-1) u.p)⟩
      rw [dHomE_M1_neg1, map_zero]; exact (map_zero e1Obj0.symm).symm
    · by_cases h0 : n = 0
      · subst h0
        change E1Complex.d 0 (pELin_M1 0 u) = pELin_M1 (0 + 1) (dME (singleComplex M1) 0 u)
        rw [hpE_M1_0, E1Complex_d0, e1Obj0.apply_symm_apply, hpE1']
        change e1Obj1.symm ⟨0, πH_M1 u.p⟩ = e1Obj1.symm
          ⟨πH_M1 (homE_eq _ _ (homE_eq _ _ (dHomE (singleComplex M1) (-1) u.q1))),
           πH_M1 (homE_eq _ _ (homE_eq _ _ (dHomE (singleComplex M1) (-1) u.q2) +
             homE_eq _ _ u.p))⟩
        rw [dHomE_M1_neg1, dHomE_M1_neg1, map_zero, map_zero, map_zero,
          zero_add (homE_eq (singleComplex M1) _ u.p), homE_eq_comp, homE_eq_rfl]
      · by_cases h1 : n = 1
        · subst h1
          change E1Complex.d 1 (pELin_M1 1 u) = pELin_M1 (1 + 1) (dME (singleComplex M1) 1 u)
          rw [hpE_M1_1, E1Complex_d1, e1Obj1.apply_symm_apply, hpE2']
          change e1Obj2.symm ⟨πH_M1 (homE_eq _ _ u.q1)⟩ = e1Obj2.symm
            ⟨πH_M1 (homE_eq _ _ (homE_eq _ _ (dHomE (singleComplex M1) (-1) u.r) +
              homE_eq _ _ u.q1))⟩
          rw [dHomE_M1_neg1, map_zero, zero_add (homE_eq (singleComplex M1) _ u.q1), homE_eq_comp]
        · have _ : Subsingleton (E1Complex.obj (n + 1)).carrier := by
            by_cases hlt : n + 1 < 0
            · exact E1Complex.zero_lt (n + 1) hlt
            · exact E1Complex.zero_gt (n + 1) (by omega)
          exact Subsingleton.elim _ _

lemma pE_M1_comp_iE_M1 : pE_M1.comp iE_M1 = ChainMap.id E1Complex := by
  have _ : E1Complex.lo = 0 := rfl
  have _ : E1Complex.hi = 2 := rfl
  refine ChainMap.ext fun n v => ?_
  by_cases h0 : n = 0
  · subst h0
    change pELin_M1 0 (iELin_M1 0 v) = v
    rw [hiE_M1_0, hpE_M1_0, hπ_ι_M1]
    have hm : (⟨(e1Obj0 v).val⟩ : M1Carrier) = e1Obj0 v := by cases e1Obj0 v; rfl
    rw [hm, e1Obj0.symm_apply_apply]
  · by_cases h1 : n = 1
    · subst h1
      change pELin_M1 1 (iELin_M1 1 v) = v
      rw [hiE_M1_1, hpE_M1_1, homE_eq_comp, homE_eq_rfl, homE_eq_comp, homE_eq_rfl,
        hπ_ι_M1, hπ_ι_M1]
      have hm : (⟨(e1Obj1 v).fst, (e1Obj1 v).snd⟩ : M2Carrier) = e1Obj1 v := by
        cases e1Obj1 v; rfl
      rw [hm, e1Obj1.symm_apply_apply]
    · by_cases h2 : n = 2
      · subst h2
        change pELin_M1 2 (iELin_M1 2 v) = v
        rw [hiE_M1_2, hpE_M1_2, homE_eq_comp, homE_eq_rfl, hπ_ι_M1]
        have hm : (⟨(e1Obj2 v).val⟩ : M1Carrier) = e1Obj2 v := by cases e1Obj2 v; rfl
        rw [hm, e1Obj2.symm_apply_apply]
      · have _ : Subsingleton (E1Complex.obj n).carrier := by
          by_cases hlt : n < 0
          · exact E1Complex.zero_lt n hlt
          · exact E1Complex.zero_gt n (by omega)
        exact Subsingleton.elim _ _

lemma ev_comp_iE_M1 : (ev (singleComplex M1)).comp iE_M1 = evE1 := by
  have _ : (singleComplex M1).lo = 0 := rfl
  have _ : (singleComplex M1).hi = 0 := rfl
  refine ChainMap.ext fun n v => ?_
  by_cases h0 : n = 0
  · subst h0
    change evLin (singleComplex M1) 0 (iELin_M1 0 v) = evE1.f 0 v
    rw [hiE_M1_0, evE1_f0]
    change singleObj0M1.symm ⟨(e1Obj0 v).val⟩ + xCast _ _ 0 + xA3 • xCast _ _ 0 + xCast _ _ 0 =
      singleObj0M1.symm (e1Obj0 v)
    have hm : (⟨(e1Obj0 v).val⟩ : M1Carrier) = e1Obj0 v := by cases e1Obj0 v; rfl
    simp [hm]
  · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
      by_cases hlt : n < 0
      · exact (singleComplex M1).zero_lt n hlt
      · exact (singleComplex M1).zero_gt n (by omega)
    exact Subsingleton.elim _ _

def hV_M1 (n : ℤ) : HomE (singleComplex M1) (n + 1) →ₗ[k2] HomE (singleComplex M1) n :=
  if h2 : n = -2 then
    { toFun := fun w =>
        (0, 0, ⟨w.2.1.1, by
          change xA3 • w.2.1.1 = 0
          have h0 : xA3 • singleObj0M1 (xCast (singleComplex M1)
              (by omega : n + 1 + 1 = 0) w.2.1.1) = 0 := by
            apply M1Carrier.ext
            change (0 : k2) * _ = 0
            rw [zero_mul]
          have h1 := congrArg (fun z => xCast (singleComplex M1)
            (by omega : 0 = n + 1 + 1) (singleObj0M1.symm z)) h0
          rw [map_smul, map_smul, singleObj0M1.symm_apply_apply, xCast_comp, xCast_rfl,
            map_zero, map_zero] at h1
          exact h1⟩)
      map_add' := fun _ _ =>
        Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun c _ =>
        Prod.ext (smul_zero c).symm (Prod.ext (smul_zero c).symm rfl) }
  else 0

def Φ_M1 (m : ℤ) : HomE (singleComplex M1) m →ₗ[k2] HomE (singleComplex M1) m :=
  (if h0 : m = 0 then
    (homE_eq (singleComplex M1) h0.symm).comp
      (ιH_M1.comp (πH_M1.comp (homE_eq (singleComplex M1) h0)))
  else 0) - LinearMap.id

lemma hΦ_M1_zero (m : ℤ) (hm : m = 0) (w : HomE (singleComplex M1) m) :
    Φ_M1 m w =
      homE_eq (singleComplex M1) hm.symm (ιH_M1 (πH_M1 (homE_eq (singleComplex M1) hm w))) + w := by
  dsimp only [Φ_M1]
  rw [LinearMap.sub_apply, dif_pos hm, LinearMap.id_apply, sub_eq_add_neg, modK2_neg_eq w]
  rfl

lemma hΦ_M1_ne {m : ℤ} (hm : m ≠ 0) (w : HomE (singleComplex M1) m) : Φ_M1 m w = w := by
  dsimp only [Φ_M1]
  rw [LinearMap.sub_apply, dif_neg hm, LinearMap.zero_apply, LinearMap.id_apply, zero_sub,
    modK2_neg_eq w]

lemma hV_M1_m2 (w : HomE (singleComplex M1) (-2 + 1)) : (hV_M1 (-2) w).2.2.1 = w.2.1.1 := by
  dsimp only [hV_M1]; rw [dif_pos rfl]; rfl

lemma hV_M1_m2_21 (w : HomE (singleComplex M1) (-2 + 1)) : (hV_M1 (-2) w).2.1.1 = 0 := by
  dsimp only [hV_M1]; rw [dif_pos rfl]; rfl

lemma hV_M1_ne {m : ℤ} (hm : m ≠ -2) (w : HomE (singleComplex M1) (m + 1)) : hV_M1 m w = 0 := by
  dsimp only [hV_M1]; rw [dif_neg hm]; rfl

lemma hhV_diff_M1 (n : ℤ) (w : HomE (singleComplex M1) (n + 1)) :
    Φ_M1 (n + 1) w =
      dHomE (singleComplex M1) n (hV_M1 n w) +
        hV_M1 (n + 1) (dHomE (singleComplex M1) (n + 1) w) := by
  have _ : (singleComplex M1).lo = 0 := rfl
  have _ : (singleComplex M1).hi = 0 := rfl
  have hV_m2' : ∀ u, (hV_M1 (-3 + 1) u).2.2.1 = u.2.1.1 := hV_M1_m2
  by_cases hn1 : n = -1
  · subst hn1
    rw [hV_M1_ne (by omega : (-1 : ℤ) ≠ -2), hV_M1_ne (by omega : (-1 + 1 : ℤ) ≠ -2),
      map_zero, add_zero, hΦ_M1_zero (-1 + 1) (by omega) w, homE_eq_rfl, homE_eq_rfl, hι_π_M1,
      modK2_add_self]
  · by_cases hn2 : n = -2
    · subst hn2
      have _ : Subsingleton ((singleComplex M1).obj (-2 + 1)).carrier :=
        (singleComplex M1).zero_lt _ (by omega)
      have _ : Subsingleton ((singleComplex M1).obj (-2 + 1 + 1 + 1)).carrier :=
        (singleComplex M1).zero_gt _ (by omega)
      rw [hV_M1_ne (by omega : (-2 + 1 : ℤ) ≠ -2), add_zero, hΦ_M1_ne (by omega : (-2 + 1 : ℤ) ≠ 0)]
      apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
      apply Prod.ext _ (Subtype.ext (Subsingleton.elim _ _))
      apply Subtype.ext
      change w.2.1.1 =
        (singleComplex M1).d (-2 + 1) (hV_M1 (-2) w).2.1.1 + (hV_M1 (-2) w).2.2.1
      rw [hV_M1_m2_21, map_zero, zero_add, hV_M1_m2]
    · by_cases hn3 : n = -3
      · subst hn3
        have _ : Subsingleton ((singleComplex M1).obj (-3 + 1)).carrier :=
          (singleComplex M1).zero_lt _ (by omega)
        have _ : Subsingleton ((singleComplex M1).obj (-3 + 1 + 1)).carrier :=
          (singleComplex M1).zero_lt _ (by omega)
        rw [hV_M1_ne (by omega : (-3 : ℤ) ≠ -2), map_zero, zero_add,
          hΦ_M1_ne (by omega : (-3 + 1 : ℤ) ≠ 0)]
        apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
        apply Prod.ext (Subtype.ext (Subsingleton.elim _ _))
        apply Subtype.ext
        rw [hV_m2']
        change w.2.2.1 = (0 : ((singleComplex M1).obj _).carrier) + w.2.2.1
        rw [zero_add]
      · have _ : Subsingleton (HomE (singleComplex M1) (n + 1)) := by
          by_cases hlt : n + 1 < -2
          · exact homE_subsingleton_lt (singleComplex M1) (n + 1) (by omega)
          · exact homE_subsingleton_gt (singleComplex M1) (n + 1) (by omega)
        exact Subsingleton.elim _ _

lemma hEq_M1 (n : ℤ) (u : MECarrier (singleComplex M1) (n + 1)) :
    iELin_M1 (n + 1) (pELin_M1 (n + 1) u) - u =
      ⟨Φ_M1 (n + 1) u.p, Φ_M1 (n + 1 - 1) u.q1,
       Φ_M1 (n + 1 - 1) u.q2, Φ_M1 (n + 1 - 2) u.r⟩ := by
  have hiE0' : ∀ v, iELin_M1 (-1 + 1) v = ⟨ιH_M1 (e1Obj0 v).val, 0, 0, 0⟩ := hiE_M1_0
  have hiE1' : ∀ v, iELin_M1 (0 + 1) v =
      ⟨0, homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 v).fst),
       homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 v).snd), 0⟩ :=
    hiE_M1_1
  have hiE2' : ∀ v, iELin_M1 (1 + 1) v =
      ⟨0, 0, 0,
       homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 2 - 2) (ιH_M1 (e1Obj2 v).val)⟩ := hiE_M1_2
  have hpE0' : ∀ v, pELin_M1 (-1 + 1) v = e1Obj0.symm ⟨πH_M1 v.p⟩ := hpE_M1_0
  have hpE1' : ∀ v, pELin_M1 (0 + 1) v =
      e1Obj1.symm ⟨πH_M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) v.q1),
                   πH_M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) v.q2)⟩ :=
    hpE_M1_1
  have hpE2' : ∀ v, pELin_M1 (1 + 1) v =
      e1Obj2.symm ⟨πH_M1 (homE_eq (singleComplex M1) (by omega : (2 : ℤ) - 2 = 0) v.r)⟩ :=
    hpE_M1_2
  rw [sub_eq_add_neg, modA3_neg_eq u]
  by_cases h0 : n + 1 = 0
  · have hn : n = -1 := by omega
    subst hn
    rw [hpE0', hiE0', e1Obj0.apply_symm_apply]
    apply MECarrier.ext
    · let v0 : HomE (singleComplex M1) (-1 + 1) := ιH_M1 (πH_M1 u.p)
      change v0 + u.p = Φ_M1 (-1 + 1) u.p
      rw [hΦ_M1_zero (-1 + 1) (by omega), homE_eq_rfl, homE_eq_rfl]
    · change (0 : HomE (singleComplex M1) _) + u.q1 = Φ_M1 (-1 + 1 - 1) u.q1
      rw [zero_add u.q1, hΦ_M1_ne (by omega)]
    · change (0 : HomE (singleComplex M1) _) + u.q2 = Φ_M1 (-1 + 1 - 1) u.q2
      rw [zero_add u.q2, hΦ_M1_ne (by omega)]
    · change (0 : HomE (singleComplex M1) _) + u.r = Φ_M1 (-1 + 1 - 2) u.r
      rw [zero_add u.r, hΦ_M1_ne (by omega)]
  · by_cases h1 : n + 1 = 1
    · have hn : n = 0 := by omega
      subst hn
      rw [hpE1', hiE1', e1Obj1.apply_symm_apply]
      apply MECarrier.ext
      · change (0 : HomE (singleComplex M1) _) + u.p = Φ_M1 (0 + 1) u.p
        rw [zero_add u.p, hΦ_M1_ne (by omega)]
      · change homE_eq _ _ (ιH_M1 (πH_M1 (homE_eq _ _ u.q1))) + u.q1 = Φ_M1 (0 + 1 - 1) u.q1
        rw [hΦ_M1_zero (0 + 1 - 1) (by omega)]
      · change homE_eq _ _ (ιH_M1 (πH_M1 (homE_eq _ _ u.q2))) + u.q2 = Φ_M1 (0 + 1 - 1) u.q2
        rw [hΦ_M1_zero (0 + 1 - 1) (by omega)]
      · change (0 : HomE (singleComplex M1) _) + u.r = Φ_M1 (0 + 1 - 2) u.r
        rw [zero_add u.r, hΦ_M1_ne (by omega)]
    · by_cases h2 : n + 1 = 2
      · have hn : n = 1 := by omega
        subst hn
        rw [hpE2', hiE2', e1Obj2.apply_symm_apply]
        apply MECarrier.ext
        · change (0 : HomE (singleComplex M1) _) + u.p = Φ_M1 (1 + 1) u.p
          rw [zero_add u.p, hΦ_M1_ne (by omega)]
        · change (0 : HomE (singleComplex M1) _) + u.q1 = Φ_M1 (1 + 1 - 1) u.q1
          rw [zero_add u.q1, hΦ_M1_ne (by omega)]
        · change (0 : HomE (singleComplex M1) _) + u.q2 = Φ_M1 (1 + 1 - 1) u.q2
          rw [zero_add u.q2, hΦ_M1_ne (by omega)]
        · change homE_eq _ _ (ιH_M1 (πH_M1 (homE_eq _ _ u.r))) + u.r = Φ_M1 (1 + 1 - 2) u.r
          rw [hΦ_M1_zero (1 + 1 - 2) (by omega)]
      · rw [hpE_M1_other h0 h1 h2, map_zero, zero_add]
        apply MECarrier.ext
        · exact (hΦ_M1_ne h0 u.p).symm
        · exact (hΦ_M1_ne (by omega) u.q1).symm
        · exact (hΦ_M1_ne (by omega) u.q2).symm
        · exact (hΦ_M1_ne (by omega) u.r).symm

lemma hhi_M1 (n : ℤ) (v : (E1Complex.obj (n + 1)).carrier) :
    liftHomEHomotopy hV_M1 n (iELin_M1 (n + 1) v) = 0 := by
  have hiE0' : ∀ u, iELin_M1 (-1 + 1) u = ⟨ιH_M1 (e1Obj0 u).val, 0, 0, 0⟩ := hiE_M1_0
  have hiE1' : ∀ u, iELin_M1 (0 + 1) u =
      ⟨0, homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 u).fst),
       homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 1 - 1) (ιH_M1 (e1Obj1 u).snd), 0⟩ :=
    hiE_M1_1
  have hiE2' : ∀ u, iELin_M1 (1 + 1) u =
      ⟨0, 0, 0,
       homE_eq (singleComplex M1) (by omega : (0 : ℤ) = 2 - 2) (ιH_M1 (e1Obj2 u).val)⟩ := hiE_M1_2
  apply MECarrier.ext
  · change hV_M1 n (iELin_M1 (n + 1) v).p = 0
    by_cases h0 : n + 1 = 0
    · exact hV_M1_ne (by omega) _
    · by_cases h1 : n + 1 = 1
      · have hn : n = 0 := by omega
        subst hn; rw [hiE1']; exact map_zero _
      · by_cases h2 : n + 1 = 2
        · have hn : n = 1 := by omega
          subst hn; rw [hiE2']; exact map_zero _
        · rw [hiE_M1_other h0 h1 h2]; exact map_zero (hV_M1 n)
  · change hV_M1 (n - 1) (homE_eq (singleComplex M1) _ (iELin_M1 (n + 1) v).q1) = 0
    by_cases h1 : n + 1 = 1
    · exact hV_M1_ne (by omega) _
    · by_cases h0 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn; rw [hiE0']; exact map_zero _
      · by_cases h2 : n + 1 = 2
        · have hn : n = 1 := by omega
          subst hn; rw [hiE2']; exact map_zero _
        · rw [hiE_M1_other h0 h1 h2]; simp only [MECarrier.zero_q1, map_zero]
  · change hV_M1 (n - 1) (homE_eq (singleComplex M1) _ (iELin_M1 (n + 1) v).q2) = 0
    by_cases h1 : n + 1 = 1
    · exact hV_M1_ne (by omega) _
    · by_cases h0 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn; rw [hiE0']; exact map_zero _
      · by_cases h2 : n + 1 = 2
        · have hn : n = 1 := by omega
          subst hn; rw [hiE2']; exact map_zero _
        · rw [hiE_M1_other h0 h1 h2]; simp only [MECarrier.zero_q2, map_zero]
  · change hV_M1 (n - 2) (homE_eq (singleComplex M1) _ (iELin_M1 (n + 1) v).r) = 0
    by_cases h2 : n + 1 = 2
    · exact hV_M1_ne (by omega) _
    · by_cases h0 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn; rw [hiE0']; exact map_zero _
      · by_cases h1 : n + 1 = 1
        · have hn : n = 0 := by omega
          subst hn; rw [hiE1']; exact map_zero _
        · rw [hiE_M1_other h0 h1 h2]; simp only [MECarrier.zero_r, map_zero]

lemma hM_M1_retract :
    ∃ hM : ∀ n : ℤ, ((ME (singleComplex M1)).obj (n + 1)).carrier →ₗ[A3]
        ((ME (singleComplex M1)).obj n).carrier,
      (∀ n (u : ((ME (singleComplex M1)).obj (n + 1)).carrier),
        iE_M1.f (n + 1) (pE_M1.f (n + 1) u) - u =
          (ME (singleComplex M1)).d n (hM n u) +
            hM (n + 1) ((ME (singleComplex M1)).d (n + 1) u)) ∧
      (∀ n v, hM n (iE_M1.f (n + 1) v) = 0) :=
  ⟨liftHomEHomotopy hV_M1,
   fun n u => (hEq_M1 n u).trans (dME_liftHomEHomotopy_eq Φ_M1 hV_M1 hhV_diff_M1 n u),
   hhi_M1⟩

lemma cone_he_transport {U V W : BComplex k2 A3} {u1 u2 : ChainMap U V} (h : u1 = u2)
    (P : ∀ (u : ChainMap U V), ChainMap W (mappingCone u) → ChainMap (mappingCone u) W → Prop)
    (H : ∃ (f : ChainMap W (mappingCone u2)) (g : ChainMap (mappingCone u2) W), P u2 f g) :
    ∃ (f : ChainMap W (mappingCone u1)) (g : ChainMap (mappingCone u1) W), P u1 f g := by
  subst h; exact H

/-- `C_M1 ≃ F_obj (singleComplex M1)` with explicit strict retraction `gM1 ∘ fM1 = id`. -/
lemma F_singleM1_retract :
    ∃ (f : ChainMap C_M1 (F_obj (singleComplex M1)))
      (g : ChainMap (F_obj (singleComplex M1)) C_M1),
      g.comp f = ChainMap.id C_M1 ∧
      ChainHomotopic (f.comp g) (ChainMap.id (F_obj (singleComplex M1))) ∧
      (∀ (y : ((singleComplex M1).obj 0).carrier),
        cm1Obj0 (g.f 0 (0, y)) = iotaM12 (singleObj0M1 y)) ∧
      (∀ (v : (C_M1.obj 0).carrier),
        (f.f 0 v).2 = 0 ∧
        (f.f 0 v).1.p = 0 ∧
        (f.f 0 v).1.r = 0 ∧
        (singleObj0M1
          (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) (f.f 0 v).1.q1).1.1).val =
          (cm1Obj0 v).fst ∧
        (singleObj0M1
          (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) (f.f 0 v).1.q2).1.1).val =
          (cm1Obj0 v).snd) := by
  let X := singleComplex M1
  let e0 : (X.obj 0).carrier ≃ₗ[A3] M1Carrier := singleObj0M1
  obtain ⟨hM, hhM, hhi⟩ := hM_M1_retract
  obtain ⟨f2, g2, hg2f2, hf2g2, hg2_0, hf2_0⟩ :=
    cone_he_transport ev_comp_iE_M1
      (fun u f g =>
        g.comp f = ChainMap.id C_M1 ∧
        ChainHomotopic (f.comp g) (ChainMap.id (mappingCone u)) ∧
        (∀ y : (X.obj 0).carrier, cm1Obj0 (g.f 0 (0, y)) = iotaM12 (e0 y)) ∧
        (∀ v : (C_M1.obj 0).carrier, f.f 0 v = (e1Obj1.symm (cm1Obj0 v), 0)))
      C_M1_he_coneEvE1
  obtain ⟨φExp, ψExp, hψφExp, hφψExp, hφ_f, hψ_f⟩ :=
    cone_ME_retract X E1Complex iE_M1 pE_M1 pE_M1_comp_iE_M1 hM hhM hhi
  let f : ChainMap C_M1 (F_obj X) := φExp.comp f2
  let g : ChainMap (F_obj X) C_M1 := g2.comp ψExp
  refine ⟨f, g, ?_, ?_, fun y => ?_, fun v => ?_⟩
  · calc g.comp f = g2.comp ((ψExp.comp φExp).comp f2) := ChainMap.ext fun _ _ => rfl
      _ = g2.comp ((ChainMap.id _).comp f2) := by rw [hψφExp]
      _ = g2.comp f2 := by rw [chainMap_id_comp]
      _ = ChainMap.id C_M1 := hg2f2
  · have e1 : f.comp g = φExp.comp ((f2.comp g2).comp ψExp) := ChainMap.ext fun _ _ => rfl
    rw [e1]
    exact chainHomotopic_trans
      (chainHomotopic_comp_left φExp
        (chainHomotopic_trans (chainHomotopic_comp_right hf2g2 ψExp)
          (chainHomotopic_of_eq (chainMap_id_comp ψExp))))
      hφψExp
  · change cm1Obj0 (g2.f 0 (ψExp.f 0 (0, y))) = iotaM12 (e0 y)
    rw [hψ_f 0 (0, y)]
    simp only [map_zero, add_zero]
    exact hg2_0 y
  · change (φExp.f 0 (f2.f 0 v)).2 = 0 ∧
      (φExp.f 0 (f2.f 0 v)).1.p = 0 ∧
      (φExp.f 0 (f2.f 0 v)).1.r = 0 ∧
      (e0 (homE_eq X (by omega : (1 : ℤ) - 1 = 0) (φExp.f 0 (f2.f 0 v)).1.q1).1.1).val =
        (cm1Obj0 v).fst ∧
      (e0 (homE_eq X (by omega : (1 : ℤ) - 1 = 0) (φExp.f 0 (f2.f 0 v)).1.q2).1.1).val =
        (cm1Obj0 v).snd
    rw [hf2_0 v, hφ_f 0 (e1Obj1.symm (cm1Obj0 v), 0)]
    change (0 : (X.obj 0).carrier) = 0 ∧
      (iELin_M1 1 (e1Obj1.symm (cm1Obj0 v))).p = 0 ∧
      (iELin_M1 1 (e1Obj1.symm (cm1Obj0 v))).r = 0 ∧
      (e0 (homE_eq X (by omega : (1 : ℤ) - 1 = 0)
        (iELin_M1 1 (e1Obj1.symm (cm1Obj0 v))).q1).1.1).val = (cm1Obj0 v).fst ∧
      (e0 (homE_eq X (by omega : (1 : ℤ) - 1 = 0)
        (iELin_M1 1 (e1Obj1.symm (cm1Obj0 v))).q2).1.1).val = (cm1Obj0 v).snd
    rw [hiE_M1_1, e1Obj1.apply_symm_apply]
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · rw [homE_eq_comp, homE_eq_rfl]; exact hπ_ι_M1 (cm1Obj0 v).fst
    · rw [homE_eq_comp, homE_eq_rfl]; exact hπ_ι_M1 (cm1Obj0 v).snd

/-- `F_obj (singleComplex M1) ≃ C_M1`. -/
lemma F_singleM1_he : HomotopyEquiv C_M1 (F_obj (singleComplex M1)) := by
  obtain ⟨f, g, h1, h2, _, _⟩ := F_singleM1_retract
  exact ⟨f, g, chainHomotopic_of_eq h1, h2⟩

/-! ### Explicit `d0, d1, d2` and `chiA1, chiA2` values on `M1, M2, C_M1` -/

lemma d0_M1 : d0 M1 = 1 := by
  unfold d0
  have h : Module.finrank k2 M1.carrier = Module.finrank k2 k2 := m1LinearEquiv.finrank_eq
  rw [h, Module.finrank_self]; rfl

lemma d1_M1 : d1 M1 = 0 := by
  unfold d1
  have hs : Subsingleton ((mulX M1).restrictScalars k2).range := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    rcases a.2 with ⟨u, hu⟩; rcases b.2 with ⟨v, hv⟩
    rw [← hu, ← hv]
    apply M1Carrier.ext; change (0 : k2) * u.val = 0 * v.val; simp
  simp [Module.finrank_zero_of_subsingleton]

lemma d2_M1 : d2 M1 = 0 := by
  unfold d2
  have hs : Subsingleton ((mulX2 M1).restrictScalars k2).range := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    rcases a.2 with ⟨u, hu⟩; rcases b.2 with ⟨v, hv⟩
    rw [← hu, ← hv]
    apply M1Carrier.ext; change (0 : k2) * u.val = 0 * v.val; simp
  simp [Module.finrank_zero_of_subsingleton]

lemma d0_M2 : d0 M2 = 2 := by
  unfold d0
  have h : Module.finrank k2 M2.carrier = Module.finrank k2 (k2 × k2) := m2LinearEquiv.finrank_eq
  rw [h, Module.finrank_prod, Module.finrank_self]; rfl

lemma d1_M2 : d1 M2 = 1 := by
  unfold d1
  let e : ((mulX M2).restrictScalars k2).range ≃ₗ[k2] k2 :=
    { toFun := fun v => v.1.snd
      invFun := fun c => ⟨(⟨0, c⟩ : M2Carrier), ⟨(⟨c, 0⟩ : M2Carrier), by
        apply M2Carrier.ext
        · change (0 : k2) * c = 0; simp
        · change (0 : k2) * 0 + 1 * c = c; simp⟩⟩
      left_inv := fun v => Subtype.ext (by
        rcases v.2 with ⟨u, hu⟩
        apply M2Carrier.ext
        · rw [← hu]; change (0 : k2) = 0 * u.fst; simp
        · change v.1.snd = v.1.snd; rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : Module.finrank k2 ((mulX M2).restrictScalars k2).range = Module.finrank k2 k2 :=
    e.finrank_eq
  rw [h, Module.finrank_self]; rfl

lemma d2_M2 : d2 M2 = 0 := by
  unfold d2
  have hs : Subsingleton ((mulX2 M2).restrictScalars k2).range := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    rcases a.2 with ⟨u, hu⟩; rcases b.2 with ⟨v, hv⟩
    rw [← hu, ← hv]
    apply M2Carrier.ext
    · change (0 : k2) * u.fst = 0 * v.fst; simp
    · change (0 : k2) * u.snd + 0 * u.fst = 0 * v.snd + 0 * v.fst; simp
  simp [Module.finrank_zero_of_subsingleton]

lemma chiA1_singleM2 : chiA1 (singleComplex M2) = 0 := by
  have hIcc : Finset.Icc (0 : ℤ) 0 = {0} := by decide
  have hz0 : zsign 0 = 1 := by simp [zsign]
  unfold chiA1 chi0 chi1 chi2 chi
  simp only [singleComplex, hIcc, Finset.sum_singleton, hz0, one_mul, ite_true]
  rw [d0_M2, d1_M2, d2_M2]; norm_num

lemma chiA2_C_M1 : chiA2 C_M1 = 1 := by
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  have hz0 : zsign 0 = 1 := by simp [zsign]
  have hz1 : zsign 1 = -1 := by simp [zsign]
  unfold chiA2 chi1 chi2 chi
  simp only [C_M1, cm1Obj, hIcc, Finset.sum_pair (show (0 : ℤ) ≠ 1 by decide), hz0, hz1,
    ite_true, show (1 : ℤ) ≠ 0 by decide, ite_false]
  rw [d1_M2, d1_M1, d2_M2, d2_M1]; norm_num

lemma chiA1_F_singleM2 : chiA1 (F_obj (singleComplex M2)) = 0 := by
  obtain ⟨g, h1, h2, _⟩ := F_singleM2_coneIn_he
  have H : HomotopyEquiv (singleComplex M2) (F_obj (singleComplex M2)) :=
    ⟨coneIn (ev (singleComplex M2)), g, chainHomotopic_of_eq h1, h2⟩
  rw [← (chiA_eq_of_homotopyEquiv H).1, chiA1_singleM2]

lemma chiA2_F_singleM1 : chiA2 (F_obj (singleComplex M1)) = 1 := by
  rw [← (chiA_eq_of_homotopyEquiv F_singleM1_he).2, chiA2_C_M1]

/-! ### Part 4A: Complex constructors, shifts, direct sums, and strict isomorphisms -/

lemma chainMap_add_self {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    f.add f = ChainMap.zero X Y :=
  ChainMap.ext fun n x => modA3_add_self (f.f n x)

lemma chainMap_zero_comp {X Y Z : BComplex k2 A3} (f : ChainMap X Y) :
    (ChainMap.zero Y Z).comp f = ChainMap.zero X Z :=
  ChainMap.ext fun _ _ => rfl

lemma chainMap_comp_zero {X Y Z : BComplex k2 A3} (g : ChainMap Y Z) :
    g.comp (ChainMap.zero X Y) = ChainMap.zero X Z :=
  ChainMap.ext fun n _ => map_zero (g.f n)

lemma chainMap_add_zero {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    f.add (ChainMap.zero X Y) = f :=
  ChainMap.ext fun n x => add_zero (f.f n x)

lemma chainMap_zero_add {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    (ChainMap.zero X Y).add f = f :=
  ChainMap.ext fun n x => zero_add (f.f n x)

lemma chainMap_add_comm {X Y : BComplex k2 A3} (f g : ChainMap X Y) :
    f.add g = g.add f :=
  ChainMap.ext fun n x => add_comm (f.f n x) (g.f n x)

lemma chainMap_add_assoc {X Y : BComplex k2 A3} (f g h : ChainMap X Y) :
    (f.add g).add h = f.add (g.add h) :=
  ChainMap.ext fun n x => add_assoc (f.f n x) (g.f n x) (h.f n x)

lemma chainMap_comp_add {X Y Z : BComplex k2 A3} (h : ChainMap Y Z) (f g : ChainMap X Y) :
    h.comp (f.add g) = (h.comp f).add (h.comp g) :=
  ChainMap.ext fun n x => map_add (h.f n) (f.f n x) (g.f n x)

lemma chainMap_add_comp {X Y Z : BComplex k2 A3} (g h : ChainMap Y Z) (f : ChainMap X Y) :
    (g.add h).comp f = (g.comp f).add (h.comp f) :=
  ChainMap.ext fun _ _ => rfl

lemma chainHomotopic_iff_add_zero {X Y : BComplex k2 A3} {f g : ChainMap X Y} :
    ChainHomotopic f g ↔ ChainHomotopic (f.add g) (ChainMap.zero X Y) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, fun n x => ?_⟩
    change (f.f (n + 1) x + g.f (n + 1) x) - 0 = _
    rw [sub_zero, ← modA3_neg_eq (g.f (n + 1) x), ← sub_eq_add_neg]
    exact hs n x
  · rintro ⟨s, hs⟩
    refine ⟨s, fun n x => ?_⟩
    have h := hs n x
    change (f.f (n + 1) x + g.f (n + 1) x) - 0 = _ at h
    rw [sub_zero] at h
    rw [sub_eq_add_neg, modA3_neg_eq]
    exact h

lemma chainHomotopic_of_add_cancel {X Y : BComplex k2 A3} {f g h : ChainMap X Y}
    (h1 : ChainHomotopic (f.add g) h) : ChainHomotopic f (g.add h) := by
  have h2 := chainHomotopic_add (chainHomotopic_refl g) h1
  rw [← chainMap_add_assoc, chainMap_add_comm g f, chainMap_add_assoc, chainMap_add_self,
    chainMap_add_zero] at h2
  exact h2

/-- The zero bounded complex. -/
def zeroComplex : BComplex k2 A3 where
  obj _ := zeroMod
  d _ := 0
  d_comp_d _ _ := rfl
  lo := 0
  hi := 0
  zero_lt _ _ := inferInstance
  zero_gt _ _ := inferInstance

instance zeroComplex_obj_subsingleton (n : ℤ) : Subsingleton (zeroComplex.obj n).carrier := by
  change Subsingleton PUnit; infer_instance

lemma F_map_zero (X Y : BComplex k2 A3) :
    F_map (ChainMap.zero X Y) = ChainMap.zero (F_obj X) (F_obj Y) :=
  ChainMap.ext fun n p0 => by
    let p : MECarrier X (n + 1) × (X.obj n).carrier := p0
    apply Prod.ext
    · apply MECarrier.ext <;>
        exact Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
    · rfl

/-- Explicit equivalence `((mappingCone u).obj n).carrier ≃ₗ[A3] U^{n+1} × V^n`. -/
def coneEquiv {A B : BComplex k2 A3} (u : ChainMap A B) (n : ℤ) :
    ((mappingCone u).obj n).carrier ≃ₗ[A3] (A.obj (n + 1)).carrier × (B.obj n).carrier where
  toFun p := p
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Shift by `-1`: `(X[-1])^n = X^{n-1}`. -/
def shiftObjNeg (X : BComplex k2 A3) : BComplex k2 A3 where
  obj n := X.obj (n - 1)
  d n := (xCast X (by omega : n - 1 + 1 = n + 1 - 1)).comp (-X.d (n - 1))
  d_comp_d n x := by
    change xCast X _ (-X.d (n + 1 - 1) (xCast X _ (-X.d (n - 1) x))) = 0
    rw [modA3_neg_eq, modA3_neg_eq, xCast_d, X.d_comp_d (n - 1) x, map_zero, map_zero]
  lo := X.lo + 1
  hi := X.hi + 1
  zero_lt n h := X.zero_lt (n - 1) (by omega)
  zero_gt n h := X.zero_gt (n - 1) (by omega)

/-- Strict chain isomorphism `shiftObj (shiftObjNeg X) ≃ X`. -/
def shiftShiftNegIso (X : BComplex k2 A3) : ChainMap (shiftObj (shiftObjNeg X)) X where
  f n := xCast X (by omega : n + 1 - 1 = n)
  comm n x0 := by
    let x : (X.obj (n + 1 - 1)).carrier := x0
    change X.d n (xCast X (by omega : n + 1 - 1 = n) x) =
      xCast X (by omega : n + 1 + 1 - 1 = n + 1)
        (-(xCast X (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1) (-X.d (n + 1 - 1) x)))
    rw [modA3_neg_eq, modA3_neg_eq, xCast_d, xCast_comp]

def shiftShiftNegIsoInv (X : BComplex k2 A3) : ChainMap X (shiftObj (shiftObjNeg X)) where
  f n := xCast X (by omega : n = n + 1 - 1)
  comm n x := by
    change -(xCast X (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1)
        (-X.d (n + 1 - 1) (xCast X (by omega : n = n + 1 - 1) x))) =
      xCast X (by omega : n + 1 = n + 1 + 1 - 1) (X.d n x)
    rw [modA3_neg_eq, modA3_neg_eq, xCast_d, xCast_comp]

lemma shiftShiftNeg_he (X : BComplex k2 A3) : HomotopyEquiv (shiftObj (shiftObjNeg X)) X :=
  ⟨shiftShiftNegIso X, shiftShiftNegIsoInv X,
    chainHomotopic_of_eq (ChainMap.ext fun n x0 => by
      let x : (X.obj (n + 1 - 1)).carrier := x0
      change xCast X _ (xCast X _ x) = x; rw [xCast_comp, xCast_rfl]),
    chainHomotopic_of_eq (ChainMap.ext fun n x => by
      change xCast X _ (xCast X _ x) = x; rw [xCast_comp, xCast_rfl])⟩

/-- Strict chain isomorphism `shiftObjNeg (shiftObj X) ≃ X`. -/
def shiftNegShiftIso (X : BComplex k2 A3) : ChainMap (shiftObjNeg (shiftObj X)) X where
  f n := xCast X (by omega : n - 1 + 1 = n)
  comm n x0 := by
    let x : (X.obj (n - 1 + 1)).carrier := x0
    change X.d n (xCast X (by omega : n - 1 + 1 = n) x) =
      xCast X (by omega : n + 1 - 1 + 1 = n + 1)
        (xCast (shiftObj X) (by omega : n - 1 + 1 = n + 1 - 1) (-(-X.d (n - 1 + 1) x)))
    have hx : ∀ {a b : ℤ} (h : a = b) (v : (X.obj (a + 1)).carrier),
        xCast (shiftObj X) h v = xCast X (congrArg (· + 1) h) v := fun h v => by subst h; rfl
    rw [modA3_neg_eq, modA3_neg_eq, hx, xCast_d, xCast_comp]

def shiftNegShiftIsoInv (X : BComplex k2 A3) : ChainMap X (shiftObjNeg (shiftObj X)) where
  f n := xCast X (by omega : n = n - 1 + 1)
  comm n x := by
    change xCast (shiftObj X) (by omega : n - 1 + 1 = n + 1 - 1)
        (-(-X.d (n - 1 + 1) (xCast X (by omega : n = n - 1 + 1) x))) =
      xCast X (by omega : n + 1 = n + 1 - 1 + 1) (X.d n x)
    have hx : ∀ {a b : ℤ} (h : a = b) (v : (X.obj (a + 1)).carrier),
        xCast (shiftObj X) h v = xCast X (congrArg (· + 1) h) v := fun h v => by subst h; rfl
    rw [modA3_neg_eq, modA3_neg_eq, hx, xCast_d, xCast_comp]

lemma shiftNegShift_he (X : BComplex k2 A3) : HomotopyEquiv (shiftObjNeg (shiftObj X)) X :=
  ⟨shiftNegShiftIso X, shiftNegShiftIsoInv X,
    chainHomotopic_of_eq (ChainMap.ext fun n x0 => by
      let x : (X.obj (n - 1 + 1)).carrier := x0
      change xCast X _ (xCast X _ x) = x; rw [xCast_comp, xCast_rfl]),
    chainHomotopic_of_eq (ChainMap.ext fun n x => by
      change xCast X _ (xCast X _ x) = x; rw [xCast_comp, xCast_rfl])⟩

/-- Inverse of `shiftMap` on chain maps. -/
def unshiftMap {X Y : BComplex k2 A3} (g : ChainMap (shiftObj X) (shiftObj Y)) :
    ChainMap X Y where
  f n := (xCast Y (by omega : n - 1 + 1 = n)).comp
    ((g.f (n - 1)).comp (xCast X (by omega : n = n - 1 + 1)))
  comm n x := by
    have h1 : X.d n x = xCast X (by omega : n - 1 + 1 + 1 = n + 1)
        (X.d (n - 1 + 1) (xCast X (by omega : n = n - 1 + 1) x)) := by
      rw [xCast_d, xCast_comp, xCast_rfl]
    let g0 : (Y.obj (n - 1 + 1)).carrier := g.f (n - 1) (xCast X (by omega : n = n - 1 + 1) x)
    change Y.d n (xCast Y (by omega : n - 1 + 1 = n) g0) =
      xCast Y (by omega : n + 1 - 1 + 1 = n + 1)
        (g.f (n + 1 - 1) (xCast X (by omega : n + 1 = n + 1 - 1 + 1) (X.d n x)))
    rw [xCast_d]
    have hg := g.comm (n - 1) (xCast X (by omega : n = n - 1 + 1) x)
    change -Y.d (n - 1 + 1) g0 =
      g.f (n - 1 + 1) (-X.d (n - 1 + 1) (xCast X (by omega : n = n - 1 + 1) x)) at hg
    rw [modA3_neg_eq, modA3_neg_eq] at hg
    rw [hg, h1, xCast_comp]
    have hstep : ∀ {a b c : ℤ} (hab : a = b) (hca : a + 1 = c) (hcb : b + 1 = c)
        (v : (X.obj (a + 1)).carrier),
        xCast Y hca (g.f a v) = xCast Y hcb (g.f b (xCast X (congrArg (· + 1) hab) v)) := by
      intro a b c hab hca hcb v; subst hab; rfl
    exact hstep (by omega : n - 1 + 1 = n + 1 - 1) (by omega) (by omega) _

lemma shiftMap_unshiftMap {X Y : BComplex k2 A3} (g : ChainMap (shiftObj X) (shiftObj Y)) :
    shiftMap (unshiftMap g) = g := by
  refine ChainMap.ext fun n x => ?_
  have hstep : ∀ {a b : ℤ} (hab : a = b) (hba : b + 1 = a + 1) (hab1 : a + 1 = b + 1)
      (v : (X.obj (b + 1)).carrier),
      xCast Y hab1 (g.f a (xCast X hba v)) = g.f b v := by
    intro a b hab hba hab1 v; subst hab; rfl
  exact hstep (by omega : n + 1 - 1 = n) (by omega) (by omega) x

lemma unshiftMap_shiftMap {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    unshiftMap (shiftMap f) = f := by
  refine ChainMap.ext fun n x => ?_
  have hstep : ∀ {a b : ℤ} (hab : a = b) (hba : b = a) (v : (X.obj b).carrier),
      xCast Y hab (f.f a (xCast X hba v)) = f.f b v := by
    intro a b hab hba v; subst hab; rfl
  exact hstep (by omega : n - 1 + 1 = n) (by omega) x

lemma chainHomotopic_shiftMap_iff {X Y : BComplex k2 A3} {f g : ChainMap X Y} :
    ChainHomotopic (shiftMap f) (shiftMap g) ↔ ChainHomotopic f g := by
  constructor
  · rintro ⟨s, hs⟩
    let t : ∀ n : ℤ, (X.obj (n + 1)).carrier →ₗ[A3] (Y.obj n).carrier := fun n =>
      (xCast Y (by omega : n - 1 + 1 = n)).comp
        ((s (n - 1)).comp (xCast X (by omega : n + 1 = n - 1 + 1 + 1)))
    refine ⟨t, fun n x => ?_⟩
    have hstep : ∀ {a b : ℤ} (hab : a + 1 = b) (hba : b = a + 1)
        (h1 : b + 1 = a + 1 + 1) (h2 : a + 1 + 1 = b + 1)
        (v : (X.obj (b + 1)).carrier),
        f.f (b + 1) v - g.f (b + 1) v =
          Y.d b (xCast Y hab (s a (xCast X h1 v))) +
            xCast Y h2 (s (a + 1) (xCast X (congrArg (· + 1) h1) (X.d (b + 1) v))) := by
      intro a b hab hba h1 h2 v
      subst hab
      have h := hs a v
      let y1 : (Y.obj (a + 1 + 1)).carrier := s (a + 1) (-X.d (a + 1 + 1) v)
      change f.f (a + 1 + 1) v - g.f (a + 1 + 1) v = -Y.d (a + 1) (s a v) + y1 at h
      rw [modA3_neg_eq (Y.d (a + 1) (s a v))] at h
      have hy1 : y1 = (s (a + 1) (X.d (a + 1 + 1) v) : (Y.obj (a + 1 + 1)).carrier) := by
        dsimp only [y1]; rw [modA3_neg_eq (X.d (a + 1 + 1) v)]
      rw [hy1] at h
      exact h
    have hstep2 : ∀ {a b c : ℤ} (hab : a + 1 = b) (hac : a + 1 = c)
        (h1 : b + 1 = a + 1 + 1) (h2 : c + 1 = b + 1) (h3 : b + 1 + 1 = c + 1 + 1)
        (v : (X.obj (b + 1)).carrier),
        f.f (b + 1) v - g.f (b + 1) v =
          Y.d b (xCast Y hab (s a (xCast X h1 v))) +
            xCast Y h2 (s c (xCast X h3 (X.d (b + 1) v))) := by
      intro a b c hab hac h1 h2 h3 v
      subst hab; subst hac
      exact hstep rfl rfl rfl rfl v
    exact hstep2 (by omega : n - 1 + 1 = n) (by omega : n - 1 + 1 = n + 1 - 1)
      (by omega) (by omega) (by omega) x
  · rintro ⟨s, hs⟩
    refine ⟨fun n => s (n + 1), fun n x => ?_⟩
    have h := hs (n + 1) x
    change f.f (n + 1 + 1) x - g.f (n + 1 + 1) x =
      -Y.d (n + 1) (s (n + 1) x) + s (n + 1 + 1) (-X.d (n + 1 + 1) x)
    rw [modA3_neg_eq, modA3_neg_eq]
    exact h

/-- Single module `M` concentrated in arbitrary degree `r : ℤ`. -/
def singleAtObj (r : ℤ) (M : FinMod k2 A3) (n : ℤ) : FinMod k2 A3 :=
  if n = r then M else zeroMod

def singleAt (r : ℤ) (M : FinMod k2 A3) : BComplex k2 A3 where
  obj := singleAtObj r M
  d _ := 0
  d_comp_d _ _ := rfl
  lo := r
  hi := r
  zero_lt n h := by
    dsimp only [singleAtObj]; rw [if_neg (by omega)]; infer_instance
  zero_gt n h := by
    dsimp only [singleAtObj]; rw [if_neg (by omega)]; infer_instance

def singleAtEquiv (r : ℤ) (M : FinMod k2 A3) :
    ((singleAt r M).obj r).carrier ≃ₗ[A3] M.carrier :=
  finModEqEquiv (by simp [singleAt, singleAtObj])

lemma singleAt0_he (M : FinMod k2 A3) : HomotopyEquiv (singleAt 0 M) (singleComplex M) := by
  have heq : ∀ n : ℤ, (singleAt 0 M).obj n = (singleComplex M).obj n := fun n => by
    simp [singleAt, singleAtObj, singleComplex]
  refine ⟨⟨fun n => (finModEqEquiv (heq n)).toLinearMap, fun n _ => by
      change (0 : ((singleComplex M).obj (n + 1)).carrier) = finModEqEquiv (heq (n + 1)) 0
      exact (map_zero _).symm⟩,
    ⟨fun n => (finModEqEquiv (heq n)).symm.toLinearMap, fun n _ => by
      change (0 : ((singleAt 0 M).obj (n + 1)).carrier) = (finModEqEquiv (heq (n + 1))).symm 0
      exact (map_zero _).symm⟩,
    chainHomotopic_of_eq (ChainMap.ext fun n x => (finModEqEquiv (heq n)).symm_apply_apply x),
    chainHomotopic_of_eq (ChainMap.ext fun n x => (finModEqEquiv (heq n)).apply_symm_apply x)⟩

lemma shiftSingleAt_he (r : ℤ) (M : FinMod k2 A3) :
    HomotopyEquiv (shiftObj (singleAt r M)) (singleAt (r - 1) M) := by
  have heq : ∀ n : ℤ, (shiftObj (singleAt r M)).obj n = (singleAt (r - 1) M).obj n := fun n => by
    change singleAtObj r M (n + 1) = singleAtObj (r - 1) M n
    dsimp only [singleAtObj]
    by_cases h : n + 1 = r
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  refine ⟨⟨fun n => (finModEqEquiv (heq n)).toLinearMap, fun n _ => by
      change (0 : ((singleAt (r - 1) M).obj (n + 1)).carrier) =
        finModEqEquiv (heq (n + 1)) (-(0 : ((shiftObj (singleAt r M)).obj (n + 1)).carrier))
      rw [neg_zero, map_zero]⟩,
    ⟨fun n => (finModEqEquiv (heq n)).symm.toLinearMap, fun n _ => by
      change -(0 : ((shiftObj (singleAt r M)).obj (n + 1)).carrier) =
        (finModEqEquiv (heq (n + 1))).symm 0
      rw [neg_zero, map_zero]⟩,
    chainHomotopic_of_eq (ChainMap.ext fun n x => (finModEqEquiv (heq n)).symm_apply_apply x),
    chainHomotopic_of_eq (ChainMap.ext fun n x => (finModEqEquiv (heq n)).apply_symm_apply x)⟩

lemma singleAt_congr {r : ℤ} {M N : FinMod k2 A3} (e : M.carrier ≃ₗ[A3] N.carrier) :
    HomotopyEquiv (singleAt r M) (singleAt r N) := by
  have _ : (singleAt r M).lo = r := rfl
  have _ : (singleAt r M).hi = r := rfl
  have _ : (singleAt r N).lo = r := rfl
  have _ : (singleAt r N).hi = r := rfl
  let fLin : ∀ n, ((singleAt r M).obj n).carrier →ₗ[A3] ((singleAt r N).obj n).carrier := fun n =>
    if h : n = r then
      (xCast (singleAt r N) h.symm).comp
        ((singleAtEquiv r N).symm.toLinearMap.comp
          (e.toLinearMap.comp ((singleAtEquiv r M).toLinearMap.comp (xCast (singleAt r M) h))))
    else 0
  let gLin : ∀ n, ((singleAt r N).obj n).carrier →ₗ[A3] ((singleAt r M).obj n).carrier := fun n =>
    if h : n = r then
      (xCast (singleAt r M) h.symm).comp
        ((singleAtEquiv r M).symm.toLinearMap.comp
          (e.symm.toLinearMap.comp
            ((singleAtEquiv r N).toLinearMap.comp (xCast (singleAt r N) h))))
    else 0
  refine ⟨⟨fLin, fun n _ => by
      change (0 : ((singleAt r N).obj (n + 1)).carrier) = fLin (n + 1) 0
      exact (map_zero _).symm⟩,
    ⟨gLin, fun n _ => by
      change (0 : ((singleAt r M).obj (n + 1)).carrier) = gLin (n + 1) 0
      exact (map_zero _).symm⟩,
    chainHomotopic_of_eq (ChainMap.ext fun n x => ?_),
    chainHomotopic_of_eq (ChainMap.ext fun n x => ?_)⟩
  · by_cases h : n = r
    · subst h
      change gLin n (fLin n x) = x
      dsimp only [fLin, gLin]; rw [dif_pos rfl, dif_pos rfl]
      simp [xCast_rfl]
    · have _ : Subsingleton ((singleAt r M).obj n).carrier := by
        by_cases hlt : n < r
        · exact (singleAt r M).zero_lt n hlt
        · exact (singleAt r M).zero_gt n (by omega)
      exact Subsingleton.elim _ _
  · by_cases h : n = r
    · subst h
      change fLin n (gLin n x) = x
      dsimp only [fLin, gLin]; rw [dif_pos rfl, dif_pos rfl]
      simp [xCast_rfl]
    · have _ : Subsingleton ((singleAt r N).obj n).carrier := by
        by_cases hlt : n < r
        · exact (singleAt r N).zero_lt n hlt
        · exact (singleAt r N).zero_gt n (by omega)
      exact Subsingleton.elim _ _

lemma singleAt_subsingleton (r : ℤ) (M : FinMod k2 A3) [Subsingleton M.carrier] :
    HomotopyEquiv (singleAt r M) zeroComplex := by
  have _ : (singleAt r M).lo = r := rfl
  have _ : (singleAt r M).hi = r := rfl
  refine ⟨ChainMap.zero _ _, ChainMap.zero _ _,
    chainHomotopic_of_eq (ChainMap.ext fun n x => ?_),
    chainHomotopic_of_eq (ChainMap.ext fun _ _ => Subsingleton.elim _ _)⟩
  have _ : Subsingleton ((singleAt r M).obj n).carrier := by
    by_cases h : n = r
    · subst h; exact (singleAtEquiv n M).toEquiv.subsingleton
    · by_cases hlt : n < r
      · exact (singleAt r M).zero_lt n hlt
      · exact (singleAt r M).zero_gt n (by omega)
  exact Subsingleton.elim _ _

/-- Direct sum (product) of two bounded complexes. -/
def prodComplex (X Y : BComplex k2 A3) : BComplex k2 A3 where
  obj n := prodFinMod (X.obj n) (Y.obj n)
  d n :=
    { toFun := fun p => (X.d n p.1, Y.d n p.2)
      map_add' := fun p q => Prod.ext (map_add _ p.1 q.1) (map_add _ p.2 q.2)
      map_smul' := fun a p => Prod.ext (map_smul _ a p.1) (map_smul _ a p.2) }
  d_comp_d n p := Prod.ext (X.d_comp_d n p.1) (Y.d_comp_d n p.2)
  lo := min X.lo Y.lo
  hi := max X.hi Y.hi
  zero_lt n h := by
    have _ := X.zero_lt n (lt_min_iff.mp h).1
    have _ := Y.zero_lt n (lt_min_iff.mp h).2
    exact ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  zero_gt n h := by
    have _ := X.zero_gt n (max_lt_iff.mp h).1
    have _ := Y.zero_gt n (max_lt_iff.mp h).2
    exact ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- `prodComplex X Y` is strictly chain-isomorphic to `mappingCone (0 : X[-1] → Y)`. -/
lemma prodComplex_he_coneZero (X Y : BComplex k2 A3) :
    HomotopyEquiv (mappingCone (ChainMap.zero (shiftObjNeg X) Y)) (prodComplex X Y) := by
  let f : ChainMap (mappingCone (ChainMap.zero (shiftObjNeg X) Y)) (prodComplex X Y) :=
    { f := fun n =>
        { toFun := fun (p : (X.obj (n + 1 - 1)).carrier × (Y.obj n).carrier) =>
            (xCast X (by omega : n + 1 - 1 = n) p.1, p.2)
          map_add' := fun p q => Prod.ext (map_add _ p.1 q.1) rfl
          map_smul' := fun a p => Prod.ext (map_smul _ a p.1) rfl }
      comm := fun n p0 => by
        let p : (X.obj (n + 1 - 1)).carrier × (Y.obj n).carrier := p0
        refine Prod.ext ?_ ?_
        · change X.d n (xCast X (by omega : n + 1 - 1 = n) p.1) =
            xCast X (by omega : n + 1 + 1 - 1 = n + 1)
              (-(xCast X (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1) (-X.d (n + 1 - 1) p.1)))
          rw [modA3_neg_eq, modA3_neg_eq, xCast_d, xCast_comp]
        · change Y.d n p.2 = 0 + Y.d n p.2; rw [zero_add] }
  let g : ChainMap (prodComplex X Y) (mappingCone (ChainMap.zero (shiftObjNeg X) Y)) :=
    { f := fun n =>
        { toFun := fun (p : (X.obj n).carrier × (Y.obj n).carrier) =>
            (xCast X (by omega : n = n + 1 - 1) p.1, p.2)
          map_add' := fun p q => Prod.ext (map_add _ p.1 q.1) rfl
          map_smul' := fun a p => Prod.ext (map_smul _ a p.1) rfl }
      comm := fun n p0 => by
        let p : (X.obj n).carrier × (Y.obj n).carrier := p0
        refine Prod.ext ?_ ?_
        · change -(xCast X (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1)
              (-X.d (n + 1 - 1) (xCast X (by omega : n = n + 1 - 1) p.1))) =
            xCast X (by omega : n + 1 = n + 1 + 1 - 1) (X.d n p.1)
          rw [modA3_neg_eq, modA3_neg_eq, xCast_d, xCast_comp]
        · change 0 + Y.d n p.2 = Y.d n p.2; rw [zero_add] }
  exact ⟨f, g,
    chainHomotopic_of_eq (ChainMap.ext fun n p0 => by
      let p : (X.obj (n + 1 - 1)).carrier × (Y.obj n).carrier := p0
      exact Prod.ext (by change xCast X _ (xCast X _ p.1) = p.1; rw [xCast_comp, xCast_rfl]) rfl),
    chainHomotopic_of_eq (ChainMap.ext fun n p0 => by
      let p : (X.obj n).carrier × (Y.obj n).carrier := p0
      exact Prod.ext (by change xCast X _ (xCast X _ p.1) = p.1; rw [xCast_comp, xCast_rfl]) rfl)⟩

lemma singleAt_prod_he (r : ℤ) (M N : FinMod k2 A3) :
    HomotopyEquiv (singleAt r (prodFinMod M N)) (prodComplex (singleAt r M) (singleAt r N)) := by
  have _ : (singleAt r (prodFinMod M N)).lo = r := rfl
  have _ : (singleAt r (prodFinMod M N)).hi = r := rfl
  have _ : (singleAt r M).lo = r := rfl
  have _ : (singleAt r M).hi = r := rfl
  have _ : (singleAt r N).lo = r := rfl
  have _ : (singleAt r N).hi = r := rfl
  let eP : ((singleAt r (prodFinMod M N)).obj r).carrier ≃ₗ[A3] M.carrier × N.carrier :=
    (singleAtEquiv r (prodFinMod M N)).trans
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fLin : ∀ n, ((singleAt r (prodFinMod M N)).obj n).carrier →ₗ[A3]
      ((singleAt r M).obj n).carrier × ((singleAt r N).obj n).carrier := fun n =>
    if h : n = r then
      { toFun := fun v =>
          let p := eP (xCast (singleAt r (prodFinMod M N)) h v)
          (xCast (singleAt r M) h.symm ((singleAtEquiv r M).symm p.1),
           xCast (singleAt r N) h.symm ((singleAtEquiv r N).symm p.2))
        map_add' := fun _ _ => Prod.ext (by simp only [map_add, Prod.fst_add])
          (by simp only [map_add, Prod.snd_add])
        map_smul' := fun _ _ => Prod.ext (by simp only [map_smul, Prod.smul_fst]; rfl)
          (by simp only [map_smul, Prod.smul_snd]; rfl) }
    else 0
  let gLin : ∀ n, ((singleAt r M).obj n).carrier × ((singleAt r N).obj n).carrier →ₗ[A3]
      ((singleAt r (prodFinMod M N)).obj n).carrier := fun n =>
    if h : n = r then
      { toFun := fun p =>
          xCast (singleAt r (prodFinMod M N)) h.symm (eP.symm
            (singleAtEquiv r M (xCast (singleAt r M) h p.1),
             singleAtEquiv r N (xCast (singleAt r N) h p.2)))
        map_add' := fun p q => by
          rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
          change xCast (singleAt r (prodFinMod M N)) h.symm (eP.symm
            (singleAtEquiv r M (xCast (singleAt r M) h (p1 + q1)),
             singleAtEquiv r N (xCast (singleAt r N) h (p2 + q2)))) = _
          rw [map_add, map_add, map_add, map_add, ← Prod.mk_add_mk, map_add, map_add]
        map_smul' := fun a p => by
          rcases p with ⟨p1, p2⟩
          change xCast (singleAt r (prodFinMod M N)) h.symm (eP.symm
            (singleAtEquiv r M (xCast (singleAt r M) h (a • p1)),
             singleAtEquiv r N (xCast (singleAt r N) h (a • p2)))) = _
          rw [map_smul, map_smul, map_smul, map_smul, ← Prod.smul_mk, map_smul, map_smul]; rfl }
    else 0
  refine ⟨⟨fLin, fun n _ => by
      change ((0 : ((singleAt r M).obj (n + 1)).carrier),
        (0 : ((singleAt r N).obj (n + 1)).carrier)) = fLin (n + 1) 0
      exact (map_zero _).symm⟩,
    ⟨gLin, fun n _ => by
      change (0 : ((singleAt r (prodFinMod M N)).obj (n + 1)).carrier) = gLin (n + 1) 0
      exact (map_zero _).symm⟩,
    chainHomotopic_of_eq (ChainMap.ext fun n v => ?_),
    chainHomotopic_of_eq (ChainMap.ext fun n p0 => ?_)⟩
  · by_cases h : n = r
    · subst h
      change gLin n (fLin n v) = v
      dsimp only [fLin, gLin]; rw [dif_pos rfl, dif_pos rfl]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, xCast_rfl, LinearEquiv.apply_symm_apply,
        Prod.mk.eta, LinearEquiv.symm_apply_apply]
    · have _ : Subsingleton ((singleAt r (prodFinMod M N)).obj n).carrier := by
        by_cases hlt : n < r
        · exact (singleAt r (prodFinMod M N)).zero_lt n hlt
        · exact (singleAt r (prodFinMod M N)).zero_gt n (by omega)
      exact Subsingleton.elim _ _
  · let p : ((singleAt r M).obj n).carrier × ((singleAt r N).obj n).carrier := p0
    by_cases h : n = r
    · subst h
      change fLin n (gLin n p) = p
      dsimp only [fLin, gLin]; rw [dif_pos rfl, dif_pos rfl]
      rcases p with ⟨p1, p2⟩
      apply Prod.ext <;>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, xCast_rfl, LinearEquiv.apply_symm_apply,
          LinearEquiv.symm_apply_apply]
    · have _ : Subsingleton ((singleAt r M).obj n).carrier := by
        by_cases hlt : n < r
        · exact (singleAt r M).zero_lt n hlt
        · exact (singleAt r M).zero_gt n (by omega)
      have _ : Subsingleton ((singleAt r N).obj n).carrier := by
        by_cases hlt : n < r
        · exact (singleAt r N).zero_lt n hlt
        · exact (singleAt r N).zero_gt n (by omega)
      exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-! ### Part 4B: Mapping-cone exactness and `IsFF` closure properties -/

lemma coneIn_comp_null {A B : BComplex k2 A3} (u : ChainMap A B) :
    ChainHomotopic ((coneIn u).comp u) (ChainMap.zero A (mappingCone u)) := by
  let s : ∀ n, (A.obj (n + 1)).carrier →ₗ[A3]
      (A.obj (n + 1)).carrier × (B.obj n).carrier := fun n =>
    LinearMap.inl A3 (A.obj (n + 1)).carrier (B.obj n).carrier
  refine ⟨s, fun n a => Prod.ext ?_ ?_⟩
  · change (0 : (A.obj (n + 1 + 1)).carrier) - 0 = -A.d (n + 1) a + A.d (n + 1) a
    rw [sub_self, modA3_neg_eq, modA3_add_self]
  · change u.f (n + 1) a - 0 = (u.f (n + 1) a + B.d n 0) + 0
    simp

lemma shiftMap_comp_coneOut_null {A B : BComplex k2 A3} (u : ChainMap A B) :
    ChainHomotopic ((shiftMap u).comp (coneOut u))
      (ChainMap.zero (mappingCone u) (shiftObj B)) := by
  let s : ∀ n, (A.obj (n + 1 + 1)).carrier × (B.obj (n + 1)).carrier →ₗ[A3]
      (B.obj (n + 1)).carrier := fun n =>
    LinearMap.snd A3 (A.obj (n + 1 + 1)).carrier (B.obj (n + 1)).carrier
  refine ⟨s, fun n p => ?_⟩
  change u.f (n + 1 + 1) p.1 - 0 = -B.d (n + 1) p.2 + (u.f (n + 1 + 1) p.1 + B.d (n + 1) p.2)
  rw [sub_zero, modA3_neg_eq, add_comm (u.f (n + 1 + 1) p.1), ← add_assoc, modA3_add_self, zero_add]

lemma cone_lift_to_B {X A B : BComplex k2 A3} (u : ChainMap A B) (h : ChainMap X (mappingCone u))
    (h0 : ChainHomotopic ((coneOut u).comp h) (ChainMap.zero X (shiftObj A))) :
    ∃ k : ChainMap X B, ChainHomotopic ((coneIn u).comp k) h := by
  rcases h0 with ⟨s, hs⟩
  let t : ∀ n : ℤ, (X.obj n).carrier →ₗ[A3] (A.obj n).carrier := fun n =>
    (xCast A (by omega : n - 1 + 1 = n)).comp
      ((s (n - 1)).comp (xCast X (by omega : n = n - 1 + 1)))
  have ht : ∀ (n : ℤ) (x : (X.obj n).carrier),
      (h.f n x).1 = A.d n (t n x) + t (n + 1) (X.d n x) := by
    intro n x
    have hstep : ∀ {a b c : ℤ} (hab : a + 1 = b) (hba : b = a + 1)
        (hac : a + 1 = c) (hcb : c + 1 = b + 1) (hbc : b + 1 = c + 1)
        (v : (X.obj b).carrier),
        (h.f b v).1 = A.d b (xCast A hab (s a (xCast X hba v))) +
          xCast A hcb (s c (xCast X hbc (X.d b v))) := by
      intro a b c hab hba hac hcb hbc v
      subst hab; subst hac
      have hx := hs a v
      let a1 : (A.obj (a + 1 + 1)).carrier := s (a + 1) (X.d (a + 1) v)
      change (h.f (a + 1) v).1 - 0 = -A.d (a + 1) (s a v) + a1 at hx
      rw [sub_zero, modA3_neg_eq] at hx
      exact hx
    exact hstep (by omega : n - 1 + 1 = n) (by omega) (by omega : n - 1 + 1 = n + 1 - 1)
      (by omega) (by omega) x
  let k : ChainMap X B :=
    { f := fun n =>
        { toFun := fun x => (coneEquiv u n (h.f n x)).2 + u.f n (t n x)
          map_add' := fun x y => by
            simp only [map_add, Prod.snd_add]; abel
          map_smul' := fun a x => by
            simp only [map_smul, Prod.smul_snd, smul_add]; rfl }
      comm := fun n x => by
        have hc := congrArg Prod.snd (h.comm n x)
        change u.f (n + 1) (h.f n x).1 + B.d n (h.f n x).2 = (h.f (n + 1) (X.d n x)).2 at hc
        change B.d n ((h.f n x).2 + u.f n (t n x)) =
          (h.f (n + 1) (X.d n x)).2 + u.f (n + 1) (t (n + 1) (X.d n x))
        rw [map_add, u.comm, ← hc, ht n x, map_add]
        calc B.d n (h.f n x).2 + u.f (n + 1) (A.d n (t n x))
            = B.d n (h.f n x).2 + u.f (n + 1) (A.d n (t n x)) +
              (u.f (n + 1) (t (n + 1) (X.d n x)) + u.f (n + 1) (t (n + 1) (X.d n x))) := by
                rw [modA3_add_self, add_zero]
          _ = _ := by abel }
  let K : ∀ n, (X.obj (n + 1)).carrier →ₗ[A3] (A.obj (n + 1)).carrier × (B.obj n).carrier :=
    fun n => (LinearMap.inl A3 (A.obj (n + 1)).carrier (B.obj n).carrier).comp (t (n + 1))
  refine ⟨k, ⟨K, fun n x => Prod.ext ?_ ?_⟩⟩
  · change (0 : (A.obj (n + 1 + 1)).carrier) - (h.f (n + 1) x).1 =
      -A.d (n + 1) (t (n + 1) x) + t (n + 1 + 1) (X.d (n + 1) x)
    rw [zero_sub, modA3_neg_eq, modA3_neg_eq]
    exact ht (n + 1) x
  · change ((h.f (n + 1) x).2 + u.f (n + 1) (t (n + 1) x)) - (h.f (n + 1) x).2 =
      (u.f (n + 1) (t (n + 1) x) + B.d n 0) + 0
    simp

lemma cone_in_null {X A B : BComplex k2 A3} (u : ChainMap A B) (k : ChainMap X B)
    (h0 : ChainHomotopic ((coneIn u).comp k) (ChainMap.zero X (mappingCone u))) :
    ∃ a : ChainMap X A, ChainHomotopic (u.comp a) k := by
  rcases h0 with ⟨s, hs⟩
  let aLin : ∀ n : ℤ, (X.obj n).carrier →ₗ[A3] (A.obj n).carrier := fun n =>
    (xCast A (by omega : n - 1 + 1 = n)).comp
      ((LinearMap.fst A3 _ _).comp ((s (n - 1)).comp (xCast X (by omega : n = n - 1 + 1))))
  have ha_comm : ∀ (n : ℤ) (x : (X.obj n).carrier), A.d n (aLin n x) = aLin (n + 1) (X.d n x) := by
    intro n x
    have hstep : ∀ {p q r : ℤ} (hpq : p + 1 = q) (hqp : q = p + 1)
        (hpr : p + 1 = r) (hrq : r + 1 = q + 1) (hqr : q + 1 = r + 1)
        (v : (X.obj q).carrier),
        A.d q (xCast A hpq (s p (xCast X hqp v)).1) =
          xCast A hrq (s r (xCast X hqr (X.d q v))).1 := by
      intro p q r hpq hqp hpr hrq hqr v
      subst hpq; subst hpr
      have h1 := congrArg Prod.fst (hs p v)
      let y1 : (A.obj (p + 1 + 1)).carrier := (coneEquiv u (p + 1) (s (p + 1) (X.d (p + 1) v))).1
      let y0 : (A.obj (p + 1 + 1)).carrier := A.d (p + 1) (coneEquiv u p (s p v)).1
      change (0 : (A.obj (p + 1 + 1)).carrier) - 0 = -y0 + y1 at h1
      rw [sub_self, modA3_neg_eq] at h1
      change y0 = y1
      calc y0 = (y0 + y1) + y1 := by rw [add_assoc y0 y1 y1, modA3_add_self y1, add_zero]
        _ = 0 + y1 := by rw [← h1]
        _ = y1 := zero_add _
    exact hstep (by omega : n - 1 + 1 = n) (by omega) (by omega : n - 1 + 1 = n + 1 - 1)
      (by omega) (by omega) x
  let a : ChainMap X A := ⟨aLin, ha_comm⟩
  refine ⟨a, ⟨fun n => (LinearMap.snd A3 _ _).comp (s n), fun n x => ?_⟩⟩
  have h2 := congrArg Prod.snd (hs n x)
  change k.f (n + 1) x - 0 =
    (u.f (n + 1) (s n x).1 + B.d n (s n x).2) + (s (n + 1) (X.d (n + 1) x)).2 at h2
  rw [sub_zero] at h2
  have ha1 : aLin (n + 1) x = (s n x).1 := by
    have hstep : ∀ {p q : ℤ} (hpq : p = q) (hqp : q + 1 = p + 1) (hpq1 : p + 1 = q + 1)
        (v : (X.obj (q + 1)).carrier),
        xCast A hpq1 (s p (xCast X hqp v)).1 = (s q v).1 := by
      intro p q hpq hqp hpq1 v; subst hpq; rfl
    exact hstep (by omega : n + 1 - 1 = n) (by omega) (by omega) x
  change u.f (n + 1) (aLin (n + 1) x) - k.f (n + 1) x =
    B.d n (s n x).2 + (s (n + 1) (X.d (n + 1) x)).2
  rw [ha1, h2, sub_eq_add_neg, modA3_neg_eq]
  calc u.f (n + 1) (s n x).1 +
        ((u.f (n + 1) (s n x).1 + B.d n (s n x).2) + (s (n + 1) (X.d (n + 1) x)).2)
      = (u.f (n + 1) (s n x).1 + u.f (n + 1) (s n x).1) +
        (B.d n (s n x).2 + (s (n + 1) (X.d (n + 1) x)).2) := by abel
    _ = B.d n (s n x).2 + (s (n + 1) (X.d (n + 1) x)).2 := by rw [modA3_add_self, zero_add]

lemma cone_lift_from_Ashift {X A B : BComplex k2 A3} (u : ChainMap A B)
    (v : ChainMap X (shiftObj A))
    (h0 : ChainHomotopic ((shiftMap u).comp v) (ChainMap.zero X (shiftObj B))) :
    ∃ h : ChainMap X (mappingCone u), (coneOut u).comp h = v := by
  rcases h0 with ⟨s, hs⟩
  let t : ∀ n : ℤ, (X.obj n).carrier →ₗ[A3] (B.obj n).carrier := fun n =>
    (xCast B (by omega : n - 1 + 1 = n)).comp
      ((s (n - 1)).comp (xCast X (by omega : n = n - 1 + 1)))
  have ht : ∀ (n : ℤ) (x : (X.obj n).carrier),
      u.f (n + 1) (v.f n x) = B.d n (t n x) + t (n + 1) (X.d n x) := by
    intro n x
    have hstep : ∀ {p q r : ℤ} (hpq : p + 1 = q) (hqp : q = p + 1)
        (hpr : p + 1 = r) (hrq : r + 1 = q + 1) (hqr : q + 1 = r + 1)
        (z : (X.obj q).carrier),
        u.f (q + 1) (v.f q z) =
          B.d q (xCast B hpq (s p (xCast X hqp z))) +
            xCast B hrq (s r (xCast X hqr (X.d q z))) := by
      intro p q r hpq hqp hpr hrq hqr z
      subst hpq; subst hpr
      have hx := hs p z
      let b1 : (B.obj (p + 1 + 1)).carrier := s (p + 1) (X.d (p + 1) z)
      change u.f (p + 1 + 1) (v.f (p + 1) z) - 0 = -B.d (p + 1) (s p z) + b1 at hx
      rw [sub_zero, modA3_neg_eq] at hx
      exact hx
    exact hstep (by omega : n - 1 + 1 = n) (by omega) (by omega : n - 1 + 1 = n + 1 - 1)
      (by omega) (by omega) x
  let h : ChainMap X (mappingCone u) :=
    { f := fun n =>
        { toFun := fun x => (v.f n x, t n x)
          map_add' := fun x y => Prod.ext (map_add _ x y) (map_add _ x y)
          map_smul' := fun a x => Prod.ext (map_smul _ a x) (map_smul _ a x) }
      comm := fun n x => Prod.ext (v.comm n x) (by
        change u.f (n + 1) (v.f n x) + B.d n (t n x) = t (n + 1) (X.d n x)
        rw [ht n x, add_comm (B.d n (t n x)), add_assoc, modA3_add_self, add_zero]) }
  exact ⟨h, ChainMap.ext fun _ _ => rfl⟩

lemma cone_lift_from_Ashift_left {A B Y : BComplex k2 A3} (u : ChainMap A B)
    (h : ChainMap (mappingCone u) Y)
    (h0 : ChainHomotopic (h.comp (coneIn u)) (ChainMap.zero B Y)) :
    ∃ v : ChainMap (shiftObj A) Y, ChainHomotopic (v.comp (coneOut u)) h := by
  rcases h0 with ⟨s, hs⟩
  let hP (n : ℤ) : (A.obj (n + 1)).carrier × (B.obj n).carrier →ₗ[A3] (Y.obj n).carrier :=
    (h.f n).comp (coneEquiv u n).symm.toLinearMap
  let v : ChainMap (shiftObj A) Y :=
    { f := fun n =>
        { toFun := fun a => hP n (a, 0) + s n (u.f (n + 1) a)
          map_add' := fun a1 a2 => by
            let b1 : (A.obj (n + 1)).carrier := a1
            let b2 : (A.obj (n + 1)).carrier := a2
            have hp : (b1 + b2, (0 : (B.obj n).carrier)) = (b1, 0) + (b2, 0) :=
              Prod.ext rfl (add_zero 0).symm
            change hP n (b1 + b2, 0) + s n (u.f (n + 1) (b1 + b2)) = _
            rw [hp, map_add, map_add, map_add]; abel
          map_smul' := fun c a => by
            let b : (A.obj (n + 1)).carrier := a
            have hp : (c • b, (0 : (B.obj n).carrier)) = c • (b, 0) :=
              Prod.ext rfl (smul_zero c).symm
            change hP n (c • b, 0) + s n (u.f (n + 1) (c • b)) = _
            rw [hp, map_smul, map_smul, map_smul, smul_add]; rfl }
      comm := fun n a0 => by
        let a : (A.obj (n + 1)).carrier := a0
        change Y.d n (hP n (a, 0) + s n (u.f (n + 1) a)) =
          hP (n + 1) (-A.d (n + 1) a, 0) + s (n + 1) (u.f (n + 1 + 1) (-A.d (n + 1) a))
        rw [map_add]
        have hc : Y.d n (hP n (a, 0)) = hP (n + 1) (-A.d (n + 1) a, u.f (n + 1) a + B.d n 0) :=
          h.comm n ((coneEquiv u n).symm (a, 0))
        rw [hc, map_zero, add_zero]
        have hp : (-A.d (n + 1) a, u.f (n + 1) a) =
            (-A.d (n + 1) a, 0) + (0, u.f (n + 1) a) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        rw [hp, map_add]
        have hs1 := hs n (u.f (n + 1) a)
        change hP (n + 1) (0, u.f (n + 1) a) - 0 =
          Y.d n (s n (u.f (n + 1) a)) + s (n + 1) (B.d (n + 1) (u.f (n + 1) a)) at hs1
        rw [sub_zero, u.comm (n + 1) a] at hs1
        rw [hs1, modA3_neg_eq (A.d (n + 1) a)]
        calc hP (n + 1) (A.d (n + 1) a, 0) +
              (Y.d n (s n (u.f (n + 1) a)) + s (n + 1) (u.f (n + 1 + 1) (A.d (n + 1) a))) +
              Y.d n (s n (u.f (n + 1) a))
            = hP (n + 1) (A.d (n + 1) a, 0) + s (n + 1) (u.f (n + 1 + 1) (A.d (n + 1) a)) +
              (Y.d n (s n (u.f (n + 1) a)) + Y.d n (s n (u.f (n + 1) a))) := by abel
          _ = _ := by rw [modA3_add_self, add_zero] }
  let K : ∀ n, (A.obj (n + 1 + 1)).carrier × (B.obj (n + 1)).carrier →ₗ[A3] (Y.obj n).carrier :=
    fun n => (s n).comp (LinearMap.snd A3 _ _)
  refine ⟨v, ⟨K, fun n p0 => ?_⟩⟩
  let p : (A.obj (n + 1 + 1)).carrier × (B.obj (n + 1)).carrier := p0
  change (hP (n + 1) (p.1, 0) + s (n + 1) (u.f (n + 1 + 1) p.1)) - hP (n + 1) p =
    Y.d n (s n p.2) + s (n + 1) (u.f (n + 1 + 1) p.1 + B.d (n + 1) p.2)
  have hp : hP (n + 1) p = hP (n + 1) (p.1, 0) + hP (n + 1) (0, p.2) := by
    rw [← map_add]; congr 1; exact Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  rw [hp, sub_eq_add_neg, modA3_neg_eq, map_add]
  have hs1 := hs n p.2
  change hP (n + 1) (0, p.2) - 0 = Y.d n (s n p.2) + s (n + 1) (B.d (n + 1) p.2) at hs1
  rw [sub_zero] at hs1
  rw [hs1]
  calc hP (n + 1) (p.1, 0) + s (n + 1) (u.f (n + 1 + 1) p.1) +
        (hP (n + 1) (p.1, 0) + (Y.d n (s n p.2) + s (n + 1) (B.d (n + 1) p.2)))
      = (hP (n + 1) (p.1, 0) + hP (n + 1) (p.1, 0)) +
        (Y.d n (s n p.2) + (s (n + 1) (u.f (n + 1 + 1) p.1) +
          s (n + 1) (B.d (n + 1) p.2))) := by abel
    _ = _ := by rw [modA3_add_self, zero_add]

lemma cone_out_null_left {A B Y : BComplex k2 A3} (u : ChainMap A B)
    (v : ChainMap (shiftObj A) Y)
    (h0 : ChainHomotopic (v.comp (coneOut u)) (ChainMap.zero (mappingCone u) Y)) :
    ∃ w : ChainMap (shiftObj B) Y, ChainHomotopic (w.comp (shiftMap u)) v := by
  rcases h0 with ⟨s, hs⟩
  let sP (n : ℤ) : (A.obj (n + 1 + 1)).carrier × (B.obj (n + 1)).carrier →ₗ[A3] (Y.obj n).carrier :=
    (s n).comp (coneEquiv u (n + 1)).symm.toLinearMap
  let w : ChainMap (shiftObj B) Y :=
    { f := fun n =>
        (sP n).comp (LinearMap.inr A3 (A.obj (n + 1 + 1)).carrier (B.obj (n + 1)).carrier)
      comm := fun n b => by
        have h := hs n ((coneEquiv u (n + 1)).symm (0, b))
        change v.f (n + 1) 0 - 0 =
          Y.d n (sP n (0, b)) +
            sP (n + 1) (-A.d (n + 1 + 1) 0, u.f (n + 1 + 1) 0 + B.d (n + 1) b) at h
        simp only [map_zero, neg_zero, zero_add, sub_self] at h
        change Y.d n (sP n (0, b)) = sP (n + 1) (0, -B.d (n + 1) b)
        rw [modA3_neg_eq]
        let y0 : (Y.obj (n + 1)).carrier := Y.d n (sP n (0, b))
        let y1 : (Y.obj (n + 1)).carrier := sP (n + 1) (0, B.d (n + 1) b)
        change y0 = y1
        calc y0 = (y0 + y1) + y1 := by rw [add_assoc y0 y1 y1, modA3_add_self y1, add_zero]
          _ = 0 + y1 := by rw [← h]
          _ = y1 := zero_add _ }
  let K : ∀ n, (A.obj (n + 1 + 1)).carrier →ₗ[A3] (Y.obj n).carrier :=
    fun n => (sP n).comp (LinearMap.inl A3 (A.obj (n + 1 + 1)).carrier (B.obj (n + 1)).carrier)
  refine ⟨w, ⟨K, fun n a => ?_⟩⟩
  have h := hs n ((coneEquiv u (n + 1)).symm (a, 0))
  change v.f (n + 1) a - 0 =
    Y.d n (sP n (a, 0)) + sP (n + 1) (-A.d (n + 1 + 1) a, u.f (n + 1 + 1) a + B.d (n + 1) 0) at h
  rw [sub_zero, map_zero, add_zero] at h
  have hp : (-A.d (n + 1 + 1) a, u.f (n + 1 + 1) a) =
      (-A.d (n + 1 + 1) a, 0) + (0, u.f (n + 1 + 1) a) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [hp, map_add] at h
  change sP (n + 1) (0, u.f (n + 1 + 1) a) - v.f (n + 1) a =
    Y.d n (sP n (a, 0)) + sP (n + 1) (-A.d (n + 1 + 1) a, 0)
  rw [h, sub_eq_add_neg, modA3_neg_eq]
  calc sP (n + 1) (0, u.f (n + 1 + 1) a) +
        (Y.d n (sP n (a, 0)) + (sP (n + 1) (-A.d (n + 1 + 1) a, 0) +
          sP (n + 1) (0, u.f (n + 1 + 1) a)))
      = (sP (n + 1) (0, u.f (n + 1 + 1) a) + sP (n + 1) (0, u.f (n + 1 + 1) a)) +
        (Y.d n (sP n (a, 0)) + sP (n + 1) (-A.d (n + 1 + 1) a, 0)) := by abel
    _ = _ := by rw [modA3_add_self, zero_add]

lemma cone_lift_to_B_left {A B Y : BComplex k2 A3} (u : ChainMap A B) (k : ChainMap B Y)
    (h0 : ChainHomotopic (k.comp u) (ChainMap.zero A Y)) :
    ∃ h : ChainMap (mappingCone u) Y, h.comp (coneIn u) = k := by
  rcases h0 with ⟨s, hs⟩
  let hLin : ∀ n, (A.obj (n + 1)).carrier × (B.obj n).carrier →ₗ[A3] (Y.obj n).carrier := fun n =>
    { toFun := fun p => s n p.1 + k.f n p.2
      map_add' := fun p q => by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp only [Prod.mk_add_mk, map_add]; abel
      map_smul' := fun a p => by
        rcases p with ⟨p1, p2⟩
        simp only [Prod.smul_mk, map_smul, smul_add]; rfl }
  let h : ChainMap (mappingCone u) Y :=
    { f := fun n => (hLin n).comp (coneEquiv u n).toLinearMap
      comm := fun n p0 => by
        let p : (A.obj (n + 1)).carrier × (B.obj n).carrier := p0
        have hx := hs n p.1
        change k.f (n + 1) (u.f (n + 1) p.1) - 0 =
          Y.d n (s n p.1) + s (n + 1) (A.d (n + 1) p.1) at hx
        rw [sub_zero] at hx
        change Y.d n (s n p.1 + k.f n p.2) =
          s (n + 1) (-A.d (n + 1) p.1) + k.f (n + 1) (u.f (n + 1) p.1 + B.d n p.2)
        rw [map_add, map_add, modA3_neg_eq, k.comm, hx]
        calc Y.d n (s n p.1) + k.f (n + 1) (B.d n p.2)
            = Y.d n (s n p.1) + k.f (n + 1) (B.d n p.2) +
              (s (n + 1) (A.d (n + 1) p.1) + s (n + 1) (A.d (n + 1) p.1)) := by
                rw [modA3_add_self, add_zero]
          _ = _ := by abel }
  refine ⟨h, ChainMap.ext fun n b => ?_⟩
  change s n 0 + k.f n b = k.f n b
  rw [map_zero, zero_add]

/-- Direct predicates for faithfulness and fullness of `F` on `K^b(A3-mod)`. -/
def IsFaithfulAt (X Y : BComplex k2 A3) : Prop :=
  ∀ f : ChainMap X Y,
    ChainHomotopic (F_map f) (ChainMap.zero (F_obj X) (F_obj Y)) →
    ChainHomotopic f (ChainMap.zero X Y)

def IsFullAt (X Y : BComplex k2 A3) : Prop :=
  ∀ g : ChainMap (F_obj X) (F_obj Y), ∃ f : ChainMap X Y, ChainHomotopic (F_map f) g

def IsFF (X Y : BComplex k2 A3) : Prop :=
  IsFaithfulAt X Y ∧ IsFullAt X Y

lemma isFaithfulAt_iff_inj {X Y : BComplex k2 A3} :
    IsFaithfulAt X Y ↔
      ∀ f1 f2 : ChainMap X Y, ChainHomotopic (F_map f1) (F_map f2) → ChainHomotopic f1 f2 := by
  constructor
  · intro h f1 f2 hF
    rw [chainHomotopic_iff_add_zero] at hF ⊢
    rw [← F_map_add] at hF
    exact h (f1.add f2) hF
  · intro h f hF
    rw [← F_map_zero] at hF
    exact h f (ChainMap.zero X Y) hF

lemma isFF_congr_left {X1 X2 Y : BComplex k2 A3} (H : HomotopyEquiv X1 X2) (h : IsFF X1 Y) :
    IsFF X2 Y := by
  rcases H with ⟨u, v, hvu, huv⟩
  refine ⟨fun f hf => ?_, fun g => ?_⟩
  · have h1 : ChainHomotopic (F_map (f.comp u)) (ChainMap.zero _ _) := by
      rw [F_map_comp]
      exact chainHomotopic_trans (chainHomotopic_comp_right hf (F_map u))
        (chainHomotopic_of_eq (chainMap_zero_comp _))
    have h2 : ChainHomotopic (f.comp u) (ChainMap.zero X1 Y) := h.1 (f.comp u) h1
    have h3 : ChainHomotopic ((f.comp u).comp v) (ChainMap.zero X2 Y) :=
      chainHomotopic_trans (chainHomotopic_comp_right h2 v)
        (chainHomotopic_of_eq (chainMap_zero_comp v))
    rw [chainMap_comp_assoc] at h3
    exact chainHomotopic_trans
      (chainHomotopic_symm (chainHomotopic_trans (chainHomotopic_comp_left f huv)
        (chainHomotopic_of_eq (chainMap_comp_id f)))) h3
  · obtain ⟨f1, hf1⟩ := h.2 (g.comp (F_map u))
    refine ⟨f1.comp v, ?_⟩
    rw [F_map_comp]
    have h1 := chainHomotopic_comp_right hf1 (F_map v)
    rw [chainMap_comp_assoc, ← F_map_comp] at h1
    exact chainHomotopic_trans h1
      (chainHomotopic_trans (chainHomotopic_comp_left g
        (chainHomotopic_trans (F_map_homotopic huv) (chainHomotopic_of_eq (F_map_id X2))))
        (chainHomotopic_of_eq (chainMap_comp_id g)))

lemma isFF_congr_right {X Y1 Y2 : BComplex k2 A3} (H : HomotopyEquiv Y1 Y2) (h : IsFF X Y1) :
    IsFF X Y2 := by
  rcases H with ⟨u, v, hvu, huv⟩
  refine ⟨fun f hf => ?_, fun g => ?_⟩
  · have h1 : ChainHomotopic (F_map (v.comp f)) (ChainMap.zero _ _) := by
      rw [F_map_comp]
      exact chainHomotopic_trans (chainHomotopic_comp_left (F_map v) hf)
        (chainHomotopic_of_eq (chainMap_comp_zero _))
    have h2 := h.1 (v.comp f) h1
    have h3 := chainHomotopic_trans (chainHomotopic_comp_left u h2)
      (chainHomotopic_of_eq (chainMap_comp_zero u))
    rw [← chainMap_comp_assoc] at h3
    exact chainHomotopic_trans
      (chainHomotopic_symm (chainHomotopic_trans (chainHomotopic_comp_right huv f)
        (chainHomotopic_of_eq (chainMap_id_comp f)))) h3
  · obtain ⟨f1, hf1⟩ := h.2 ((F_map v).comp g)
    refine ⟨u.comp f1, ?_⟩
    rw [F_map_comp]
    have h1 := chainHomotopic_comp_left (F_map u) hf1
    rw [← chainMap_comp_assoc, ← F_map_comp] at h1
    exact chainHomotopic_trans h1
      (chainHomotopic_trans (chainHomotopic_comp_right
        (chainHomotopic_trans (F_map_homotopic huv) (chainHomotopic_of_eq (F_map_id Y2))) g)
        (chainHomotopic_of_eq (chainMap_id_comp g)))

lemma isFF_zero_left (Y : BComplex k2 A3) : IsFF zeroComplex Y := by
  have hsub : ∀ n, Subsingleton ((F_obj zeroComplex).obj n).carrier := fun n => by
    have hE : ∀ m, Subsingleton (HomE zeroComplex m) := fun m =>
      ⟨fun a b => Prod.ext (Subtype.ext (Subsingleton.elim _ _))
        (Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _)))⟩
    have _ : Subsingleton ((ME zeroComplex).obj (n + 1)).carrier :=
      ⟨fun a b => MECarrier.ext (@Subsingleton.elim _ (hE _) _ _) (@Subsingleton.elim _ (hE _) _ _)
        (@Subsingleton.elim _ (hE _) _ _) (@Subsingleton.elim _ (hE _) _ _)⟩
    exact ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  refine ⟨fun f _ => chainHomotopic_of_eq (ChainMap.ext fun n x => by
      rw [Subsingleton.elim x 0, map_zero]; rfl),
    fun g => ⟨ChainMap.zero _ _, chainHomotopic_of_eq (ChainMap.ext fun n x => by
      have _ := hsub n; rw [Subsingleton.elim x 0, map_zero, map_zero])⟩⟩

lemma isFF_zero_right (X : BComplex k2 A3) : IsFF X zeroComplex := by
  have hsub : ∀ n, Subsingleton ((F_obj zeroComplex).obj n).carrier := fun n => by
    have hE : ∀ m, Subsingleton (HomE zeroComplex m) := fun m =>
      ⟨fun a b => Prod.ext (Subtype.ext (Subsingleton.elim _ _))
        (Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _)))⟩
    have _ : Subsingleton ((ME zeroComplex).obj (n + 1)).carrier :=
      ⟨fun a b => MECarrier.ext (@Subsingleton.elim _ (hE _) _ _) (@Subsingleton.elim _ (hE _) _ _)
        (@Subsingleton.elim _ (hE _) _ _) (@Subsingleton.elim _ (hE _) _ _)⟩
    exact ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  refine ⟨fun _ _ => chainHomotopic_of_eq (ChainMap.ext fun _ _ => Subsingleton.elim _ _),
    fun _ => ⟨ChainMap.zero _ _, chainHomotopic_of_eq (ChainMap.ext fun n _ => by
      have _ := hsub n; exact Subsingleton.elim _ _)⟩⟩

lemma isFF_shift_both {X Y : BComplex k2 A3} :
    IsFF X Y ↔ IsFF (shiftObj X) (shiftObj Y) := by
  constructor
  · intro h
    refine ⟨fun f hf => ?_, fun g => ?_⟩
    · have hf' : ChainHomotopic (F_map (unshiftMap f)) (ChainMap.zero _ _) := by
        have h1 : shiftMap (F_map (unshiftMap f)) =
            ((F_shiftIso Y).comp (F_map f)).comp (F_shiftIsoInv X) := by
          have hf0 : F_map f = F_map (shiftMap (unshiftMap f)) :=
            congrArg F_map (shiftMap_unshiftMap f).symm
          rw [hf0, ← F_shiftIso_nat, chainMap_comp_assoc, F_shiftIso_right, chainMap_comp_id]
        have h2 : ChainHomotopic (shiftMap (F_map (unshiftMap f))) (ChainMap.zero _ _) := by
          rw [h1]
          exact chainHomotopic_trans
            (chainHomotopic_comp_right (chainHomotopic_comp_left (F_shiftIso Y) hf) _)
            (chainHomotopic_of_eq (by rw [chainMap_comp_zero, chainMap_zero_comp]))
        exact chainHomotopic_shiftMap_iff.mp h2
      have h3 := h.1 (unshiftMap f) hf'
      rw [← shiftMap_unshiftMap f]
      exact chainHomotopic_shiftMap_iff.mpr h3
    · let g0 : ChainMap (F_obj X) (F_obj Y) :=
        unshiftMap (((F_shiftIso Y).comp g).comp (F_shiftIsoInv X))
      obtain ⟨f0, hf0⟩ := h.2 g0
      refine ⟨shiftMap f0, ?_⟩
      have h1 : ChainHomotopic (shiftMap (F_map f0))
          (((F_shiftIso Y).comp g).comp (F_shiftIsoInv X)) := by
        have hs := chainHomotopic_shiftMap_iff.mpr hf0
        rwa [shiftMap_unshiftMap] at hs
      have h2 : F_map (shiftMap f0) =
          ((F_shiftIsoInv Y).comp (shiftMap (F_map f0))).comp (F_shiftIso X) := by
        rw [chainMap_comp_assoc, F_shiftIso_nat, ← chainMap_comp_assoc,
          F_shiftIso_left, chainMap_id_comp]
      rw [h2]
      refine chainHomotopic_trans
        (chainHomotopic_comp_right (chainHomotopic_comp_left (F_shiftIsoInv Y) h1) (F_shiftIso X))
        (chainHomotopic_of_eq ?_)
      rw [← chainMap_comp_assoc, ← chainMap_comp_assoc, F_shiftIso_left, chainMap_id_comp,
        chainMap_comp_assoc, F_shiftIso_left, chainMap_comp_id]
  · intro h
    refine ⟨fun f hf => ?_, fun g => ?_⟩
    · have h1 : F_map (shiftMap f) =
          ((F_shiftIsoInv Y).comp (shiftMap (F_map f))).comp (F_shiftIso X) := by
        rw [chainMap_comp_assoc, F_shiftIso_nat, ← chainMap_comp_assoc,
          F_shiftIso_left, chainMap_id_comp]
      have h2 : ChainHomotopic (F_map (shiftMap f)) (ChainMap.zero _ _) := by
        rw [h1]
        have hs : ChainHomotopic (shiftMap (F_map f)) (ChainMap.zero _ _) :=
          chainHomotopic_shiftMap_iff.mpr hf
        exact chainHomotopic_trans
          (chainHomotopic_comp_right (chainHomotopic_comp_left (F_shiftIsoInv Y) hs) _)
          (chainHomotopic_of_eq (by rw [chainMap_comp_zero, chainMap_zero_comp]))
      exact chainHomotopic_shiftMap_iff.mp (h.1 (shiftMap f) h2)
    · obtain ⟨f1, hf1⟩ := h.2 (((F_shiftIsoInv Y).comp (shiftMap g)).comp (F_shiftIso X))
      refine ⟨unshiftMap f1, ?_⟩
      have h1 : shiftMap (F_map (unshiftMap f1)) =
          ((F_shiftIso Y).comp (F_map f1)).comp (F_shiftIsoInv X) := by
        have hf0 : F_map f1 = F_map (shiftMap (unshiftMap f1)) :=
          congrArg F_map (shiftMap_unshiftMap f1).symm
        rw [hf0, ← F_shiftIso_nat, chainMap_comp_assoc, F_shiftIso_right, chainMap_comp_id]
      have h2 : ChainHomotopic (shiftMap (F_map (unshiftMap f1))) (shiftMap g) := by
        rw [h1]
        refine chainHomotopic_trans
          (chainHomotopic_comp_right (chainHomotopic_comp_left (F_shiftIso Y) hf1)
            (F_shiftIsoInv X)) (chainHomotopic_of_eq ?_)
        rw [← chainMap_comp_assoc, ← chainMap_comp_assoc, F_shiftIso_right, chainMap_id_comp,
          chainMap_comp_assoc, F_shiftIso_right, chainMap_comp_id]
      exact chainHomotopic_shiftMap_iff.mp h2

lemma isFF_cone_right {X A B : BComplex k2 A3} (u : ChainMap A B)
    (hA : IsFF X A) (hB : IsFF X B)
    (hAs : IsFF X (shiftObj A)) (hBs : IsFF X (shiftObj B)) :
    IsFF X (mappingCone u) := by
  obtain ⟨c, cInv, hcInv_c, hc_cInv, hc_in, hc_out⟩ := F_preservesCone u
  refine ⟨fun h hh => ?_, fun g => ?_⟩
  · -- Faithful
    have houtF : ChainHomotopic (F_map ((coneOut u).comp h)) (ChainMap.zero _ _) := by
      rw [F_map_comp]
      exact chainHomotopic_trans (chainHomotopic_comp_left (F_map (coneOut u)) hh)
        (chainHomotopic_of_eq (chainMap_comp_zero _))
    have hout : ChainHomotopic ((coneOut u).comp h) (ChainMap.zero _ _) := hAs.1 _ houtF
    obtain ⟨k, hk⟩ := cone_lift_to_B u h hout
    have hinkF : ChainHomotopic ((coneIn (F_map u)).comp (F_map k)) (ChainMap.zero _ _) := by
      have h1 : ChainHomotopic (c.comp (F_map ((coneIn u).comp k))) (ChainMap.zero _ _) :=
        chainHomotopic_trans (chainHomotopic_comp_left c (F_map_homotopic hk))
          (chainHomotopic_trans (chainHomotopic_comp_left c hh)
            (chainHomotopic_of_eq (chainMap_comp_zero c)))
      rw [F_map_comp, ← chainMap_comp_assoc] at h1
      exact chainHomotopic_trans (chainHomotopic_symm (chainHomotopic_comp_right hc_in (F_map k)))
        h1
    obtain ⟨a', ha'⟩ := cone_in_null (F_map u) (F_map k) hinkF
    obtain ⟨a, ha⟩ := hA.2 a'
    have huaF : ChainHomotopic (F_map (u.comp a)) (F_map k) := by
      rw [F_map_comp]
      exact chainHomotopic_trans (chainHomotopic_comp_left (F_map u) ha) ha'
    have hua : ChainHomotopic (u.comp a) k := isFaithfulAt_iff_inj.mp hB.1 _ _ huaF
    have hcin : ChainHomotopic ((coneIn u).comp k) (ChainMap.zero _ _) := by
      have h1 := chainHomotopic_comp_left (coneIn u) (chainHomotopic_symm hua)
      rw [← chainMap_comp_assoc] at h1
      exact chainHomotopic_trans h1
        (chainHomotopic_trans (chainHomotopic_comp_right (coneIn_comp_null u) a)
          (chainHomotopic_of_eq (chainMap_zero_comp a)))
    exact chainHomotopic_trans (chainHomotopic_symm hk) hcin
  · -- Full
    let g' : ChainMap (F_obj X) (mappingCone (F_map u)) := c.comp g
    let v' : ChainMap (F_obj X) (F_obj (shiftObj A)) :=
      (F_shiftIsoInv A).comp ((coneOut (F_map u)).comp g')
    obtain ⟨v, hv⟩ := hAs.2 v'
    have huvF : ChainHomotopic (F_map ((shiftMap u).comp v)) (ChainMap.zero _ _) := by
      have hnat : F_map (shiftMap u) =
          ((F_shiftIsoInv B).comp (shiftMap (F_map u))).comp (F_shiftIso A) := by
        rw [chainMap_comp_assoc, F_shiftIso_nat, ← chainMap_comp_assoc,
          F_shiftIso_left, chainMap_id_comp]
      rw [F_map_comp, hnat]
      have h1 := chainHomotopic_comp_left
        (((F_shiftIsoInv B).comp (shiftMap (F_map u))).comp (F_shiftIso A)) hv
      refine chainHomotopic_trans h1 ?_
      have heq : (((F_shiftIsoInv B).comp (shiftMap (F_map u))).comp (F_shiftIso A)).comp v' =
          (F_shiftIsoInv B).comp (((shiftMap (F_map u)).comp (coneOut (F_map u))).comp g') := by
        dsimp only [v']
        rw [chainMap_comp_assoc, chainMap_comp_assoc, ← chainMap_comp_assoc (F_shiftIso A),
          F_shiftIso_right, chainMap_id_comp, ← chainMap_comp_assoc (shiftMap (F_map u))]
      rw [heq]
      exact chainHomotopic_trans
        (chainHomotopic_comp_left (F_shiftIsoInv B)
          (chainHomotopic_comp_right (shiftMap_comp_coneOut_null (F_map u)) g'))
        (chainHomotopic_of_eq (by rw [chainMap_zero_comp, chainMap_comp_zero]))
    have huv : ChainHomotopic ((shiftMap u).comp v) (ChainMap.zero _ _) := hBs.1 _ huvF
    obtain ⟨h1, hh1⟩ := cone_lift_from_Ashift u v huv
    let d : ChainMap (F_obj X) (mappingCone (F_map u)) := (c.comp (F_map h1)).add g'
    have hd_out : ChainHomotopic ((coneOut (F_map u)).comp d) (ChainMap.zero _ _) := by
      dsimp only [d]
      rw [chainMap_comp_add, ← chainMap_comp_assoc]
      have hstep : ChainHomotopic (((coneOut (F_map u)).comp c).comp (F_map h1))
          ((coneOut (F_map u)).comp g') := by
        refine chainHomotopic_trans (chainHomotopic_comp_right hc_out (F_map h1)) ?_
        rw [chainMap_comp_assoc, ← F_map_comp, hh1]
        refine chainHomotopic_trans (chainHomotopic_comp_left (F_shiftIso A) hv)
          (chainHomotopic_of_eq ?_)
        dsimp only [v']
        rw [← chainMap_comp_assoc, F_shiftIso_right, chainMap_id_comp]
      exact chainHomotopic_iff_add_zero.mp hstep
    obtain ⟨k', hk'⟩ := cone_lift_to_B (F_map u) d hd_out
    obtain ⟨k, hk⟩ := hB.2 k'
    refine ⟨h1.add ((coneIn u).comp k), ?_⟩
    have hcF : ChainHomotopic (c.comp (F_map (h1.add ((coneIn u).comp k)))) g' := by
      rw [F_map_add, F_map_comp, chainMap_comp_add, ← chainMap_comp_assoc]
      have hpart : ChainHomotopic ((c.comp (F_map (coneIn u))).comp (F_map k)) d :=
        chainHomotopic_trans (chainHomotopic_comp hc_in hk) hk'
      have hsum := chainHomotopic_add (chainHomotopic_refl (c.comp (F_map h1))) hpart
      dsimp only [d] at hsum
      rw [← chainMap_add_assoc, chainMap_add_self, chainMap_zero_add] at hsum
      exact hsum
    have h2 := chainHomotopic_comp_left cInv hcF
    rw [← chainMap_comp_assoc] at h2
    have hl := chainHomotopic_trans
      (chainHomotopic_comp_right hcInv_c (F_map (h1.add ((coneIn u).comp k))))
      (chainHomotopic_of_eq (chainMap_id_comp _))
    have hr : ChainHomotopic (cInv.comp g') g := by
      dsimp only [g']
      rw [← chainMap_comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_right hcInv_c g)
        (chainHomotopic_of_eq (chainMap_id_comp g))
    exact chainHomotopic_trans (chainHomotopic_symm hl) (chainHomotopic_trans h2 hr)

lemma isFF_cone_left {A B Y : BComplex k2 A3} (u : ChainMap A B)
    (hA : IsFF A Y) (hB : IsFF B Y)
    (hAs : IsFF (shiftObj A) Y) (hBs : IsFF (shiftObj B) Y) :
    IsFF (mappingCone u) Y := by
  obtain ⟨c, cInv, hcInv_c, hc_cInv, hc_in, hc_out⟩ := F_preservesCone u
  refine ⟨fun h hh => ?_, fun g => ?_⟩
  · -- Faithful
    have hinF : ChainHomotopic (F_map (h.comp (coneIn u))) (ChainMap.zero _ _) := by
      rw [F_map_comp]
      exact chainHomotopic_trans (chainHomotopic_comp_right hh (F_map (coneIn u)))
        (chainHomotopic_of_eq (chainMap_zero_comp _))
    have hin : ChainHomotopic (h.comp (coneIn u)) (ChainMap.zero _ _) := hB.1 _ hinF
    obtain ⟨v, hv⟩ := cone_lift_from_Ashift_left u h hin
    have hv_out : ChainHomotopic
        (((F_map v).comp (F_shiftIsoInv A)).comp (coneOut (F_map u))) (ChainMap.zero _ _) := by
      have h1 : ChainHomotopic ((F_map (v.comp (coneOut u))).comp cInv) (ChainMap.zero _ _) :=
        chainHomotopic_trans (chainHomotopic_comp_right (F_map_homotopic hv) cInv)
          (chainHomotopic_trans (chainHomotopic_comp_right hh cInv)
            (chainHomotopic_of_eq (chainMap_zero_comp cInv)))
      rw [F_map_comp] at h1
      have h2 : ChainHomotopic
          (((F_map v).comp (F_shiftIsoInv A)).comp ((coneOut (F_map u)).comp c))
          ((F_map v).comp (F_map (coneOut u))) := by
        refine chainHomotopic_trans
          (chainHomotopic_comp_left ((F_map v).comp (F_shiftIsoInv A)) hc_out)
          (chainHomotopic_of_eq ?_)
        rw [chainMap_comp_assoc, ← chainMap_comp_assoc (F_shiftIsoInv A),
          F_shiftIso_left, chainMap_id_comp]
      have h3 := chainHomotopic_trans (chainHomotopic_comp_right h2 cInv) h1
      rw [chainMap_comp_assoc, chainMap_comp_assoc] at h3
      have h4 := chainHomotopic_comp_left
        (((F_map v).comp (F_shiftIsoInv A)).comp (coneOut (F_map u))) hc_cInv
      rw [chainMap_comp_assoc] at h4
      exact chainHomotopic_trans
        (chainHomotopic_symm (chainHomotopic_trans h4
          (chainHomotopic_of_eq (chainMap_comp_id _)))) h3
    obtain ⟨w', hw'⟩ := cone_out_null_left (F_map u) ((F_map v).comp (F_shiftIsoInv A)) hv_out
    obtain ⟨w, hw⟩ := hBs.2 (w'.comp (F_shiftIso B))
    have hwuF : ChainHomotopic (F_map (w.comp (shiftMap u))) (F_map v) := by
      rw [F_map_comp]
      refine chainHomotopic_trans (chainHomotopic_comp_right hw (F_map (shiftMap u))) ?_
      rw [chainMap_comp_assoc, ← F_shiftIso_nat u, ← chainMap_comp_assoc]
      refine chainHomotopic_trans (chainHomotopic_comp_right hw' (F_shiftIso A))
        (chainHomotopic_of_eq ?_)
      rw [chainMap_comp_assoc, F_shiftIso_left, chainMap_comp_id]
    have hwu : ChainHomotopic (w.comp (shiftMap u)) v := isFaithfulAt_iff_inj.mp hAs.1 _ _ hwuF
    have hvout0 : ChainHomotopic (v.comp (coneOut u)) (ChainMap.zero _ _) := by
      have h1 := chainHomotopic_comp_right (chainHomotopic_symm hwu) (coneOut u)
      rw [chainMap_comp_assoc] at h1
      exact chainHomotopic_trans h1
        (chainHomotopic_trans (chainHomotopic_comp_left w (shiftMap_comp_coneOut_null u))
          (chainHomotopic_of_eq (chainMap_comp_zero w)))
    exact chainHomotopic_trans (chainHomotopic_symm hv) hvout0
  · -- Full
    let g' : ChainMap (mappingCone (F_map u)) (F_obj Y) := g.comp cInv
    let k' : ChainMap (F_obj B) (F_obj Y) := g'.comp (coneIn (F_map u))
    obtain ⟨k, hk⟩ := hB.2 k'
    have hkuF : ChainHomotopic (F_map (k.comp u)) (ChainMap.zero _ _) := by
      rw [F_map_comp]
      refine chainHomotopic_trans (chainHomotopic_comp_right hk (F_map u)) ?_
      dsimp only [k']
      rw [chainMap_comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_left g' (coneIn_comp_null (F_map u)))
        (chainHomotopic_of_eq (chainMap_comp_zero g'))
    have hku : ChainHomotopic (k.comp u) (ChainMap.zero _ _) := hA.1 _ hkuF
    obtain ⟨h1, hh1⟩ := cone_lift_to_B_left u k hku
    let d : ChainMap (mappingCone (F_map u)) (F_obj Y) := ((F_map h1).comp cInv).add g'
    have hd_in : ChainHomotopic (d.comp (coneIn (F_map u))) (ChainMap.zero _ _) := by
      dsimp only [d]
      rw [chainMap_add_comp]
      have hstep : ChainHomotopic (((F_map h1).comp cInv).comp (coneIn (F_map u))) k' := by
        have h2 : ChainHomotopic (cInv.comp (coneIn (F_map u))) (F_map (coneIn u)) := by
          refine chainHomotopic_trans
            (chainHomotopic_comp_left cInv (chainHomotopic_symm hc_in)) ?_
          rw [← chainMap_comp_assoc]
          exact chainHomotopic_trans (chainHomotopic_comp_right hcInv_c _)
            (chainHomotopic_of_eq (chainMap_id_comp _))
        rw [chainMap_comp_assoc]
        refine chainHomotopic_trans (chainHomotopic_comp_left (F_map h1) h2) ?_
        rw [← F_map_comp, hh1]
        exact hk
      exact chainHomotopic_iff_add_zero.mp hstep
    obtain ⟨v', hv'⟩ := cone_lift_from_Ashift_left (F_map u) d hd_in
    obtain ⟨v, hv⟩ := hAs.2 (v'.comp (F_shiftIso A))
    refine ⟨h1.add (v.comp (coneOut u)), ?_⟩
    have hFc : ChainHomotopic ((F_map (h1.add (v.comp (coneOut u)))).comp cInv) g' := by
      rw [F_map_add, F_map_comp, chainMap_add_comp]
      have hpart : ChainHomotopic (((F_map v).comp (F_map (coneOut u))).comp cInv) d := by
        have h2 : ChainHomotopic
            ((v'.comp ((F_shiftIso A).comp (F_map (coneOut u)))).comp cInv)
            (v'.comp (coneOut (F_map u))) := by
          refine chainHomotopic_trans
            (chainHomotopic_comp_right
              (chainHomotopic_comp_left v' (chainHomotopic_symm hc_out)) cInv) ?_
          rw [chainMap_comp_assoc, chainMap_comp_assoc]
          exact chainHomotopic_trans (chainHomotopic_comp_left (v'.comp (coneOut (F_map u)))
            hc_cInv) (chainHomotopic_of_eq (chainMap_comp_id _))
        refine chainHomotopic_trans
          (chainHomotopic_comp_right (chainHomotopic_comp_right hv (F_map (coneOut u))) cInv) ?_
        rw [chainMap_comp_assoc v']
        exact chainHomotopic_trans h2 hv'
      have hsum := chainHomotopic_add (chainHomotopic_refl ((F_map h1).comp cInv)) hpart
      dsimp only [d] at hsum
      rw [← chainMap_add_assoc, chainMap_add_self, chainMap_zero_add] at hsum
      exact hsum
    have h2 := chainHomotopic_comp_right hFc c
    rw [chainMap_comp_assoc] at h2
    have hl := chainHomotopic_trans
      (chainHomotopic_comp_left (F_map (h1.add (v.comp (coneOut u)))) hcInv_c)
      (chainHomotopic_of_eq (chainMap_comp_id _))
    have hr : ChainHomotopic (g'.comp c) g := by
      dsimp only [g']
      rw [chainMap_comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_left g hcInv_c)
        (chainHomotopic_of_eq (chainMap_comp_id g))
    exact chainHomotopic_trans (chainHomotopic_symm hl) (chainHomotopic_trans h2 hr)

/-! ### Part 4C: `A3`-module classification and bounded complex truncation -/

lemma exists_k2_functional {M : FinMod k2 A3} {v : M.carrier} (hv : v ≠ 0) :
    ∃ ψ : M.carrier →ₗ[k2] k2, ψ v = 1 := by
  let ι : k2 →ₗ[k2] M.carrier :=
    { toFun := fun c => c • v
      map_add' := fun a b => add_smul a b v
      map_smul' := fun c a => by simp [smul_smul] }
  have hker : ι.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    have h0 : (a - b) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact hab
    rcases smul_eq_zero.mp h0 with h1 | h2
    · exact sub_eq_zero.mp h1
    · exact absurd h2 hv
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective ι hker
  refine ⟨ψ, ?_⟩
  have h1 : ψ (ι 1) = 1 := LinearMap.congr_fun hψ 1
  simpa [ι] using h1

lemma finMod_split_of_retract {M G : FinMod k2 A3} (i : G.carrier →ₗ[A3] M.carrier)
    (r : M.carrier →ₗ[A3] G.carrier) (hri : ∀ g, r (i g) = g)
    (hG : 0 < Module.finrank k2 G.carrier) :
    ∃ K : FinMod k2 A3,
      Nonempty (M.carrier ≃ₗ[A3] (prodFinMod K G).carrier) ∧
      Module.finrank k2 K.carrier < Module.finrank k2 M.carrier := by
  let _ : Module k2 ↥r.ker := Submodule.module' (r.ker.restrictScalars k2)
  let eK : ↥(r.ker.restrictScalars k2) ≃ₗ[k2] ↥r.ker :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K : FinMod k2 A3 :=
    { carrier := r.ker
      addCommGroup := inferInstance
      modK := Submodule.module' (r.ker.restrictScalars k2)
      modA := inferInstance
      isScalarTower := IsScalarTower.of_algebraMap_smul fun c x => by
        apply Subtype.ext; exact algebraMap_smul A3 c x.1
      finDim := Module.Finite.equiv eK }
  let e : M.carrier ≃ₗ[A3] (prodFinMod K G).carrier :=
    { toFun := fun m => (⟨m - i (r m), by
        change r (m - i (r m)) = 0
        rw [map_sub, hri, sub_self]⟩, r m)
      invFun := fun q => q.1.1 + i q.2
      left_inv := fun m => by change (m - i (r m)) + i (r m) = m; abel
      right_inv := fun q => by
        apply Prod.ext
        · apply Subtype.ext
          change (q.1.1 + i q.2) - i (r (q.1.1 + i q.2)) = q.1.1
          have hq : r q.1.1 = 0 := q.1.2
          rw [map_add, hq, zero_add, hri, add_sub_cancel_right]
        · change r (q.1.1 + i q.2) = q.2
          have hq : r q.1.1 = 0 := q.1.2
          rw [map_add, hq, zero_add, hri]
      map_add' := fun m1 m2 => by
        apply Prod.ext
        · apply Subtype.ext
          change (m1 + m2) - i (r (m1 + m2)) = (m1 - i (r m1)) + (m2 - i (r m2))
          rw [map_add, map_add]; abel
        · exact map_add r m1 m2
      map_smul' := fun a m => by
        apply Prod.ext
        · apply Subtype.ext
          change a • m - i (r (a • m)) = a • (m - i (r m))
          rw [map_smul, map_smul, smul_sub]
        · exact map_smul r a m }
  have hfr : Module.finrank k2 M.carrier =
      Module.finrank k2 K.carrier + Module.finrank k2 G.carrier := by
    have h1 := (e.restrictScalars k2).finrank_eq
    rw [h1]
    have _ : FiniteDimensional k2 K.carrier := K.finDim
    have _ : FiniteDimensional k2 G.carrier := G.finDim
    exact Module.finrank_prod
  exact ⟨K, ⟨e⟩, by omega⟩

/-- Every finite-dimensional `A3`-module is either zero or splits off a summand `G ∈ {M1, M2, M3}`
with strictly smaller `k2`-dimension. -/
lemma finMod_split_or_zero (M : FinMod k2 A3) :
    Subsingleton M.carrier ∨
    ∃ (G : FinMod k2 A3) (K : FinMod k2 A3),
      (G = M1 ∨ G = M2 ∨ G = M3) ∧
      Nonempty (M.carrier ≃ₗ[A3] (prodFinMod K G).carrier) ∧
      Module.finrank k2 K.carrier < Module.finrank k2 M.carrier := by
  by_cases h2 : ∃ v : M.carrier, xA3sq • v ≠ 0
  · right
    rcases h2 with ⟨v, hv⟩
    let e3 : M3.carrier ≃ₗ[A3] A3 :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let i0 : A3 →ₗ[A3] M.carrier :=
      { toFun := fun a => a • v
        map_add' := fun a b => add_smul a b v
        map_smul' := fun a b => mul_smul a b v }
    have hi0 : Function.Injective i0 := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have ha' : a • v = 0 := ha
      have hc0 : a.c0 = 0 := by
        have h0 : xA3sq • (a • v) = 0 := by rw [ha', smul_zero]
        rw [smul_smul] at h0
        have hm : xA3sq * a = a.c0 • xA3sq := by apply A3.ext <;> simp
        rw [hm, smul_assoc] at h0
        exact (smul_eq_zero.mp h0).resolve_right hv
      have hc1 : a.c1 = 0 := by
        have h0 : xA3 • (a • v) = 0 := by rw [ha', smul_zero]
        rw [smul_smul] at h0
        have hm : xA3 * a = a.c1 • xA3sq := by apply A3.ext <;> simp [hc0]
        rw [hm, smul_assoc] at h0
        exact (smul_eq_zero.mp h0).resolve_right hv
      have hc2 : a.c2 = 0 := by
        have hm : a = a.c2 • xA3sq := by apply A3.ext <;> simp [hc0, hc1]
        rw [hm, smul_assoc] at ha'
        exact (smul_eq_zero.mp ha').resolve_right hv
      apply A3.ext <;> simp [hc0, hc1, hc2]
    obtain ⟨r0, hr0⟩ := @Module.Injective.out A3 _ A3 _ _ instInjectiveA3Left A3 M.carrier _ _ _ _
      i0 hi0 LinearMap.id
    let i : M3.carrier →ₗ[A3] M.carrier := i0.comp e3.toLinearMap
    let r : M.carrier →ₗ[A3] M3.carrier := e3.symm.toLinearMap.comp r0
    have hr : ∀ a : M3.carrier, r (i a) = a := fun a => by
      change e3.symm (r0 (i0 (e3 a))) = a
      rw [hr0 (e3 a), LinearMap.id_apply, e3.symm_apply_apply]
    have hM3 : 0 < Module.finrank k2 M3.carrier := by
      have h := a3LinearEquiv.finrank_eq
      change 0 < Module.finrank k2 A3
      rw [h, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega
    obtain ⟨K, he, hlt⟩ := finMod_split_of_retract (G := M3) i r hr hM3
    exact ⟨M3, K, Or.inr (Or.inr rfl), he, hlt⟩
  · have h2' : ∀ v : M.carrier, xA3sq • v = 0 := fun v =>
      Classical.byContradiction fun hv => h2 ⟨v, hv⟩
    by_cases h1 : ∃ v : M.carrier, xA3 • v ≠ 0
    · right
      rcases h1 with ⟨v, hv⟩
      obtain ⟨ψ, hψ⟩ := exists_k2_functional hv
      let i : M2.carrier →ₗ[A3] M.carrier :=
        { toFun := fun p => (m2Equiv p).fst • v + (m2Equiv p).snd • (xA3 • v)
          map_add' := fun p q => by
            change ((m2Equiv p).fst + (m2Equiv q).fst) • v +
              ((m2Equiv p).snd + (m2Equiv q).snd) • (xA3 • v) = _
            rw [add_smul, add_smul]; abel
          map_smul' := fun a p => by
            let p' : M2Carrier := m2Equiv p
            have hsm : a • (p'.fst • v + p'.snd • (xA3 • v)) =
                (a.c0 * p'.fst) • v + (a.c0 * p'.snd + a.c1 * p'.fst) • (xA3 • v) := by
              conv_lhs => rw [a3_decomp a]
              simp only [add_smul, smul_add, smul_assoc, one_smul]
              have hx : xA3 • (p'.snd • (xA3 • v)) = 0 := by
                rw [← algebraMap_smul A3 p'.snd, smul_smul, mul_comm xA3, ← smul_smul,
                  algebraMap_smul, smul_smul, xA3_mul_xA3, h2' v, smul_zero]
              have hx1 : xA3 • (p'.fst • v) = p'.fst • (xA3 • v) := by
                rw [← algebraMap_smul A3 p'.fst, smul_smul, mul_comm xA3, ← smul_smul,
                  algebraMap_smul]
              have hx2 : xA3sq • (p'.fst • v) = 0 := by
                rw [← algebraMap_smul A3 p'.fst, smul_smul, mul_comm xA3sq, ← smul_smul,
                  algebraMap_smul, h2' v, smul_zero]
              have hx3 : xA3sq • (p'.snd • (xA3 • v)) = 0 := by
                rw [← algebraMap_smul A3 p'.snd, smul_smul, mul_comm xA3sq, ← smul_smul,
                  algebraMap_smul, smul_smul, xA3sq_mul_xA3, zero_smul, smul_zero]
              rw [hx, hx1, hx2, hx3, smul_zero, smul_zero, add_zero, add_zero, add_zero,
                smul_smul, smul_smul, smul_smul]
              abel
            exact hsm.symm }
      let r : M.carrier →ₗ[A3] M2.carrier :=
        { toFun := fun m => m2Equiv.symm ⟨ψ (xA3 • m), ψ m + ψ v * ψ (xA3 • m)⟩
          map_add' := fun m1 m2 => by
            apply m2Equiv.injective
            change (⟨ψ (xA3 • (m1 + m2)), ψ (m1 + m2) + ψ v * ψ (xA3 • (m1 + m2))⟩ : M2Carrier) =
              m2Equiv (m2Equiv.symm ⟨ψ (xA3 • m1), ψ m1 + ψ v * ψ (xA3 • m1)⟩ +
                m2Equiv.symm ⟨ψ (xA3 • m2), ψ m2 + ψ v * ψ (xA3 • m2)⟩)
            rw [m2Equiv.map_add, m2Equiv.apply_symm_apply, m2Equiv.apply_symm_apply]
            apply M2Carrier.ext
            · simp [smul_add, map_add]
            · simp [smul_add, map_add, mul_add]; abel
          map_smul' := fun a m => by
            apply m2Equiv.injective
            change (⟨ψ (xA3 • (a • m)), ψ (a • m) + ψ v * ψ (xA3 • (a • m))⟩ : M2Carrier) =
              m2Equiv (a • m2Equiv.symm ⟨ψ (xA3 • m), ψ m + ψ v * ψ (xA3 • m)⟩)
            rw [m2Equiv.map_smul, m2Equiv.apply_symm_apply]
            have hm1 : xA3 • (a • m) = a.c0 • (xA3 • m) := by
              rw [smul_smul]
              have e : xA3 * a = a.c0 • xA3 + a.c1 • xA3sq := by apply A3.ext <;> simp
              rw [e, add_smul, smul_assoc, smul_assoc, h2' m, smul_zero, add_zero]
            have hm2 : a • m = a.c0 • m + a.c1 • (xA3 • m) := by
              conv_lhs => rw [a3_decomp a]
              simp only [add_smul, smul_assoc, one_smul, h2' m, smul_zero, add_zero]
            apply M2Carrier.ext
            · change ψ (xA3 • (a • m)) = a.c0 * ψ (xA3 • m)
              rw [hm1, ψ.map_smul, smul_eq_mul]
            · change ψ (a • m) + ψ v * ψ (xA3 • (a • m)) =
                a.c0 * (ψ m + ψ v * ψ (xA3 • m)) + a.c1 * ψ (xA3 • m)
              rw [hm1, hm2, map_add]
              simp only [ψ.map_smul, smul_eq_mul]
              ring }
      have hri : ∀ p, r (i p) = p := fun p => by
        apply m2Equiv.injective
        let p' : M2Carrier := m2Equiv p
        have hxi : xA3 • i p = p'.fst • (xA3 • v) := by
          change xA3 • (p'.fst • v + p'.snd • (xA3 • v)) = p'.fst • (xA3 • v)
          rw [smul_add]
          have h1 : xA3 • (p'.fst • v) = p'.fst • (xA3 • v) := by
            rw [← algebraMap_smul A3 p'.fst, smul_smul, mul_comm xA3, ← smul_smul, algebraMap_smul]
          have h2'' : xA3 • (p'.snd • (xA3 • v)) = 0 := by
            rw [← algebraMap_smul A3 p'.snd, smul_smul, mul_comm xA3, ← smul_smul,
              algebraMap_smul, smul_smul, xA3_mul_xA3, h2' v, smul_zero]
          rw [h1, h2'', add_zero]
        change (⟨ψ (xA3 • i p), ψ (i p) + ψ v * ψ (xA3 • i p)⟩ : M2Carrier) = p'
        apply M2Carrier.ext
        · change ψ (xA3 • i p) = p'.fst
          rw [hxi, ψ.map_smul, hψ, smul_eq_mul, mul_one]
        · change ψ (i p) + ψ v * ψ (xA3 • i p) = p'.snd
          rw [hxi]
          change ψ (p'.fst • v + p'.snd • (xA3 • v)) + ψ v * ψ (p'.fst • (xA3 • v)) = p'.snd
          rw [map_add, ψ.map_smul, ψ.map_smul, ψ.map_smul, hψ, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, mul_one, mul_one]
          calc p'.fst * ψ v + p'.snd + ψ v * p'.fst
              = p'.snd + (p'.fst * ψ v + p'.fst * ψ v) := by ring
            _ = p'.snd := by rw [k2_add_self, add_zero]
      have hM2 : 0 < Module.finrank k2 M2.carrier := by
        have h := d0_M2; unfold d0 at h; omega
      obtain ⟨K, he, hlt⟩ := finMod_split_of_retract (G := M2) i r hri hM2
      exact ⟨M2, K, Or.inr (Or.inl rfl), he, hlt⟩
    · have h1' : ∀ v : M.carrier, xA3 • v = 0 := fun v =>
        Classical.byContradiction fun hv => h1 ⟨v, hv⟩
      by_cases h0 : ∃ v : M.carrier, v ≠ 0
      · right
        rcases h0 with ⟨v, hv⟩
        obtain ⟨ψ, hψ⟩ := exists_k2_functional hv
        let i : M1.carrier →ₗ[A3] M.carrier :=
          { toFun := fun u => (m1Equiv u).val • v
            map_add' := fun u1 u2 => add_smul (m1Equiv u1).val (m1Equiv u2).val v
            map_smul' := fun a u => by
              change (a.c0 * (m1Equiv u).val) • v = a • ((m1Equiv u).val • v)
              conv_rhs => rw [a3_decomp a]
              have hx1 : xA3 • ((m1Equiv u).val • v) = 0 := h1' _
              have hx2 : xA3sq • ((m1Equiv u).val • v) = 0 := h2' _
              simp only [add_smul, smul_assoc, one_smul, hx1, hx2, smul_zero, add_zero, smul_smul] }
        let r : M.carrier →ₗ[A3] M1.carrier :=
          { toFun := fun m => m1Equiv.symm ⟨ψ m⟩
            map_add' := fun m1 m2 => by
              apply m1Equiv.injective
              change (⟨ψ (m1 + m2)⟩ : M1Carrier) =
                m1Equiv (m1Equiv.symm ⟨ψ m1⟩ + m1Equiv.symm ⟨ψ m2⟩)
              rw [m1Equiv.map_add, m1Equiv.apply_symm_apply, m1Equiv.apply_symm_apply]
              apply M1Carrier.ext; exact map_add ψ m1 m2
            map_smul' := fun a m => by
              apply m1Equiv.injective
              change (⟨ψ (a • m)⟩ : M1Carrier) = m1Equiv (a • m1Equiv.symm ⟨ψ m⟩)
              rw [m1Equiv.map_smul, m1Equiv.apply_symm_apply]
              have hm : a • m = a.c0 • m := by
                conv_lhs => rw [a3_decomp a]
                simp only [add_smul, smul_assoc, one_smul, h1' m, h2' m, smul_zero, add_zero]
              apply M1Carrier.ext
              change ψ (a • m) = a.c0 * ψ m
              rw [hm, ψ.map_smul, smul_eq_mul] }
        have hri : ∀ u, r (i u) = u := fun u => by
          apply m1Equiv.injective
          change (⟨ψ ((m1Equiv u).val • v)⟩ : M1Carrier) = m1Equiv u
          apply M1Carrier.ext
          change ψ ((m1Equiv u).val • v) = (m1Equiv u).val
          rw [ψ.map_smul, hψ, smul_eq_mul, mul_one]
        have hM1 : 0 < Module.finrank k2 M1.carrier := by
          have h := d0_M1; unfold d0 at h; omega
        obtain ⟨K, he, hlt⟩ := finMod_split_of_retract (G := M1) i r hri hM1
        exact ⟨M1, K, Or.inl rfl, he, hlt⟩
      · have h0' : ∀ v : M.carrier, v = 0 := fun v =>
          Classical.byContradiction fun hv => h0 ⟨v, hv⟩
        left
        exact ⟨fun a b => by rw [h0' a, h0' b]⟩

/-- Any bounded complex `X` with `X.lo < X.hi` is strictly chain-isomorphic to a mapping cone
`mappingCone φ` where the source `A` has `(A.hi - A.lo).toNat < (X.hi - X.lo).toNat` and the
target is `singleAt X.hi (X.obj X.hi)`. -/
lemma bcomplex_cone_decomp (X : BComplex k2 A3) (hlt : X.lo < X.hi) :
    ∃ (A : BComplex k2 A3) (φ : ChainMap A (singleAt X.hi (X.obj X.hi))),
      (A.hi - A.lo).toNat < (X.hi - X.lo).toNat ∧
      HomotopyEquiv (mappingCone φ) X := by
  let restObj : ℤ → FinMod k2 A3 := fun n => if n < X.hi then X.obj n else zeroMod
  let restD : ∀ n, (restObj n).carrier →ₗ[A3] (restObj (n + 1)).carrier := fun n =>
    if h : n + 1 < X.hi then
      (finModEqEquiv (by dsimp only [restObj]; rw [if_pos h])).symm.toLinearMap.comp
        ((X.d n).comp (finModEqEquiv (by dsimp only [restObj]; rw [if_pos (by omega)])).toLinearMap)
    else 0
  let Xrest : BComplex k2 A3 :=
    { obj := restObj
      d := restD
      d_comp_d := fun n x => by
        by_cases h1 : n + 1 + 1 < X.hi
        · have h0 : n + 1 < X.hi := by omega
          dsimp only [restD]
          rw [dif_pos h0, dif_pos h1]
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, finModEqEquiv_apply_symm,
            X.d_comp_d, map_zero]
        · dsimp only [restD]; rw [dif_neg h1]; rfl
      lo := X.lo
      hi := X.hi - 1
      zero_lt := fun n hn => by
        dsimp only [restObj]; rw [if_pos (by omega)]; exact X.zero_lt n hn
      zero_gt := fun n hn => by
        dsimp only [restObj]; rw [if_neg (by omega)]; infer_instance }
  let A := shiftObjNeg Xrest
  let B := singleAt X.hi (X.obj X.hi)
  have hAlo : A.lo = X.lo + 1 := rfl
  have hAhi : A.hi = X.hi := by change X.hi - 1 + 1 = X.hi; omega
  have hBlo : B.lo = X.hi := rfl
  have hBhi : B.hi = X.hi := rfl
  have hR : ∀ {n : ℤ} (hn : n < X.hi), Xrest.obj n = X.obj n := fun {n} hn => by
    change (if n < X.hi then X.obj n else zeroMod) = X.obj n
    rw [if_pos hn]
  let φLin : ∀ n, (A.obj n).carrier →ₗ[A3] (B.obj n).carrier := fun n =>
    if h : n = X.hi then
      (xCast B h.symm).comp
        ((singleAtEquiv X.hi (X.obj X.hi)).symm.toLinearMap.comp
          ((xCast X (by omega : X.hi - 1 + 1 = X.hi)).comp
            ((X.d (X.hi - 1)).comp
              ((finModEqEquiv (hR (by omega : X.hi - 1 < X.hi))).toLinearMap.comp
                (xCast Xrest (by omega : n - 1 = X.hi - 1))))))
    else 0
  let φ : ChainMap A B :=
    { f := φLin
      comm := fun n x0 => by
        let x : (Xrest.obj (n - 1)).carrier := x0
        change (0 : (B.obj (n + 1)).carrier) = φLin (n + 1) (A.d n x)
        by_cases h : n + 1 = X.hi
        · have hn : n = X.hi - 1 := by omega
          subst hn
          dsimp only [φLin]
          rw [dif_pos (by omega : X.hi - 1 + 1 = X.hi)]
          change (0 : (B.obj (X.hi - 1 + 1)).carrier) =
            xCast B _ ((singleAtEquiv X.hi _).symm (xCast X _
              (X.d (X.hi - 1) (finModEqEquiv _
                (xCast Xrest _ (xCast Xrest _ (-Xrest.d (X.hi - 1 - 1) x)))))))
          rw [modA3_neg_eq, xCast_comp]
          by_cases h2 : X.hi - 1 - 1 + 1 < X.hi
          · have hd : finModEqEquiv (hR (by omega : X.hi - 1 < X.hi))
                (xCast Xrest (by omega : X.hi - 1 - 1 + 1 = X.hi - 1)
                  (Xrest.d (X.hi - 1 - 1) x)) =
                xCast X (by omega : X.hi - 1 - 1 + 1 = X.hi - 1)
                  (X.d (X.hi - 1 - 1) (finModEqEquiv (hR (by omega : X.hi - 1 - 1 < X.hi)) x)) := by
              have hstep : ∀ {p q : ℤ} (hpq : p = q) (hp : p < X.hi) (hq : q < X.hi)
                  (z : (Xrest.obj p).carrier),
                  finModEqEquiv (hR hq) (xCast Xrest hpq z) =
                    xCast X hpq (finModEqEquiv (hR hp) z) := by
                intro p q hpq hp hq z; subst hpq; rfl
              rw [hstep (by omega) h2 (by omega)]
              congr 1
              change finModEqEquiv (hR h2) (restD (X.hi - 1 - 1) x) = _
              dsimp only [restD]; rw [dif_pos h2]
              change finModEqEquiv (hR h2) ((finModEqEquiv _).symm _) = _
              rw [finModEqEquiv_apply_symm]; rfl
            rw [hd, xCast_d, X.d_comp_d, map_zero, map_zero, map_zero, map_zero]
          · omega
        · dsimp only [φLin]; rw [dif_neg h]; rfl }
  let fLin : ∀ n, (Xrest.obj (n + 1 - 1)).carrier × (B.obj n).carrier →ₗ[A3] (X.obj n).carrier :=
    fun n =>
      if hlt' : n < X.hi then
        (finModEqEquiv (hR hlt')).toLinearMap.comp
          ((xCast Xrest (by omega : n + 1 - 1 = n)).comp
            (LinearMap.fst A3 (Xrest.obj (n + 1 - 1)).carrier (B.obj n).carrier))
      else if heq : n = X.hi then
        (xCast X heq.symm).comp
          ((singleAtEquiv X.hi (X.obj X.hi)).toLinearMap.comp
            ((xCast B heq).comp
              (LinearMap.snd A3 (Xrest.obj (n + 1 - 1)).carrier (B.obj n).carrier)))
      else 0
  let gLin : ∀ n, (X.obj n).carrier →ₗ[A3] (Xrest.obj (n + 1 - 1)).carrier × (B.obj n).carrier :=
    fun n =>
      if hlt' : n < X.hi then
        (LinearMap.inl A3 (Xrest.obj (n + 1 - 1)).carrier (B.obj n).carrier).comp
          ((xCast Xrest (by omega : n = n + 1 - 1)).comp (finModEqEquiv (hR hlt')).symm.toLinearMap)
      else if heq : n = X.hi then
        (LinearMap.inr A3 (Xrest.obj (n + 1 - 1)).carrier (B.obj n).carrier).comp
          ((xCast B heq.symm).comp
            ((singleAtEquiv X.hi (X.obj X.hi)).symm.toLinearMap.comp (xCast X heq)))
      else 0
  have hf_lt : ∀ {n : ℤ} (hn : n < X.hi) (p : (Xrest.obj (n + 1 - 1)).carrier × (B.obj n).carrier),
      fLin n p = finModEqEquiv (hR hn) (xCast Xrest (by omega : n + 1 - 1 = n) p.1) :=
    fun hn p => by dsimp only [fLin]; rw [dif_pos hn]; rfl
  have hf_eq : ∀ {n : ℤ} (hn : n = X.hi) (p : (Xrest.obj (n + 1 - 1)).carrier × (B.obj n).carrier),
      fLin n p = xCast X hn.symm (singleAtEquiv X.hi (X.obj X.hi) (xCast B hn p.2)) :=
    fun hn p => by dsimp only [fLin]; rw [dif_neg (by omega), dif_pos hn]; rfl
  have hg_lt : ∀ {n : ℤ} (hn : n < X.hi) (x : (X.obj n).carrier),
      gLin n x = (xCast Xrest (by omega : n = n + 1 - 1) ((finModEqEquiv (hR hn)).symm x), 0) :=
    fun hn x => by dsimp only [gLin]; rw [dif_pos hn]; rfl
  have hg_eq : ∀ {n : ℤ} (hn : n = X.hi) (x : (X.obj n).carrier),
      gLin n x = (0, xCast B hn.symm ((singleAtEquiv X.hi (X.obj X.hi)).symm (xCast X hn x))) :=
    fun hn x => by dsimp only [gLin]; rw [dif_neg (by omega), dif_pos hn]; rfl
  have hcast_d : ∀ {n : ℤ} (hn1 : n + 1 < X.hi) (p1 : (Xrest.obj (n + 1 - 1)).carrier),
      X.d n (finModEqEquiv (hR (by omega : n < X.hi))
        (xCast Xrest (by omega : n + 1 - 1 = n) p1)) =
      finModEqEquiv (hR hn1)
        (xCast Xrest (by omega : n + 1 + 1 - 1 = n + 1)
          (xCast Xrest (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1) (Xrest.d (n + 1 - 1) p1))) := by
    intro n hn1 p1
    have hstep : ∀ {a b : ℤ} (hab : a = b) (hb1 : b + 1 < X.hi) (z : (Xrest.obj a).carrier),
        X.d b (finModEqEquiv (hR (by omega : b < X.hi)) (xCast Xrest hab z)) =
          finModEqEquiv (hR hb1) (xCast Xrest (congrArg (· + 1) hab) (Xrest.d a z)) := by
      intro a b hab hb1 z
      subst hab
      change X.d a (finModEqEquiv (hR (by omega : a < X.hi)) z) = finModEqEquiv (hR hb1) (restD a z)
      dsimp only [restD]; rw [dif_pos hb1]
      change _ = finModEqEquiv (hR hb1) ((finModEqEquiv _).symm _)
      rw [finModEqEquiv_apply_symm]; rfl
    rw [xCast_comp]
    exact hstep (by omega : n + 1 - 1 = n) hn1 p1
  let dCone (m : ℤ) (r : (Xrest.obj (m + 1 - 1)).carrier × (B.obj m).carrier) :
      (Xrest.obj (m + 1 + 1 - 1)).carrier × (B.obj (m + 1)).carrier :=
    (mappingCone φ).d m r
  let f : ChainMap (mappingCone φ) X :=
    { f := fLin
      comm := fun n p0 => by
        let p : (Xrest.obj (n + 1 - 1)).carrier × (B.obj n).carrier := p0
        change X.d n (fLin n p) = fLin (n + 1) (dCone n p)
        by_cases hn1 : n + 1 < X.hi
        · rw [hf_lt (by omega : n < X.hi), hf_lt hn1]
          change X.d n (finModEqEquiv _ (xCast Xrest _ p.1)) =
            finModEqEquiv (hR hn1) (xCast Xrest _ (-(xCast Xrest _ (-Xrest.d (n + 1 - 1) p.1))))
          rw [modA3_neg_eq, modA3_neg_eq]
          exact hcast_d hn1 p.1
        · by_cases heq : n + 1 = X.hi
          · rw [hf_lt (by omega : n < X.hi), hf_eq heq]
            change X.d n (finModEqEquiv (hR (by omega : n < X.hi)) (xCast Xrest _ p.1)) =
              xCast X heq.symm (singleAtEquiv X.hi (X.obj X.hi)
                (xCast B heq (φLin (n + 1) p.1 + 0)))
            rw [add_zero]
            dsimp only [φLin]; rw [dif_pos heq]
            change X.d n (finModEqEquiv (hR (by omega : n < X.hi))
                (xCast Xrest (by omega : n + 1 - 1 = n) p.1)) =
              xCast X heq.symm (singleAtEquiv X.hi (X.obj X.hi)
                (xCast B heq (xCast B heq.symm ((singleAtEquiv X.hi (X.obj X.hi)).symm
                  (xCast X (by omega : X.hi - 1 + 1 = X.hi)
                    (X.d (X.hi - 1) (finModEqEquiv (hR (by omega : X.hi - 1 < X.hi))
                      (xCast Xrest (by omega : n + 1 - 1 = X.hi - 1) p.1))))))))
            rw [xCast_comp, xCast_rfl, (singleAtEquiv X.hi (X.obj X.hi)).apply_symm_apply,
              xCast_comp]
            have hstep : ∀ {a b : ℤ} (hab : a = b) (hb : b < X.hi) (h1 : b + 1 = a + 1)
                (z : (Xrest.obj (a + 1 - 1)).carrier),
                X.d a (finModEqEquiv (hR (by omega : a < X.hi)) (xCast Xrest (by omega) z)) =
                  xCast X h1 (X.d b (finModEqEquiv (hR hb) (xCast Xrest (by omega) z))) := by
              intro a b hab hb h1 z; subst hab; rfl
            exact hstep (by omega : n = X.hi - 1) (by omega) (by omega) p.1
          · have _ : Subsingleton (X.obj (n + 1)).carrier := X.zero_gt (n + 1) (by omega)
            exact Subsingleton.elim _ _ }
  have hfg : ∀ n x, fLin n (gLin n x) = x := fun n x => by
    by_cases hlt' : n < X.hi
    · rw [hg_lt hlt', hf_lt hlt', xCast_comp, xCast_rfl, (finModEqEquiv (hR hlt')).apply_symm_apply]
    · by_cases heq : n = X.hi
      · rw [hg_eq heq, hf_eq heq, xCast_comp, xCast_rfl,
          (singleAtEquiv X.hi (X.obj X.hi)).apply_symm_apply, xCast_comp, xCast_rfl]
      · have _ : Subsingleton (X.obj n).carrier := X.zero_gt n (by omega)
        exact Subsingleton.elim _ _
  have hgf : ∀ n (p : (Xrest.obj (n + 1 - 1)).carrier × (B.obj n).carrier),
      gLin n (fLin n p) = p := fun n p => by
    by_cases hlt' : n < X.hi
    · rw [hf_lt hlt', hg_lt hlt']
      apply Prod.ext
      · change xCast Xrest _ ((finModEqEquiv (hR hlt')).symm (finModEqEquiv (hR hlt')
          (xCast Xrest _ p.1))) = p.1
        rw [(finModEqEquiv (hR hlt')).symm_apply_apply, xCast_comp, xCast_rfl]
      · have _ : Subsingleton (B.obj n).carrier := B.zero_lt n (by omega)
        exact Subsingleton.elim _ _
    · by_cases heq : n = X.hi
      · rw [hf_eq heq, hg_eq heq]
        apply Prod.ext
        · have _ : Subsingleton (Xrest.obj (n + 1 - 1)).carrier := A.zero_gt (n + 1) (by omega)
          exact Subsingleton.elim _ _
        · change xCast B heq.symm ((singleAtEquiv X.hi _).symm
            (xCast X heq (xCast X heq.symm (singleAtEquiv X.hi _ (xCast B heq p.2))))) = p.2
          rw [xCast_comp, xCast_rfl, (singleAtEquiv X.hi _).symm_apply_apply, xCast_comp, xCast_rfl]
      · have _ : Subsingleton (Xrest.obj (n + 1 - 1)).carrier := A.zero_gt (n + 1) (by omega)
        have _ : Subsingleton (B.obj n).carrier := B.zero_gt n (by omega)
        exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let g : ChainMap X (mappingCone φ) :=
    { f := gLin
      comm := fun n x => by
        have hinj : Function.Injective (fLin (n + 1)) := fun a b hab => by
          have h := congrArg (gLin (n + 1)) hab
          rwa [hgf, hgf] at h
        apply hinj
        have hfc : X.d n (fLin n (gLin n x)) = fLin (n + 1) (dCone n (gLin n x)) :=
          f.comm n (gLin n x)
        change fLin (n + 1) (dCone n (gLin n x)) = fLin (n + 1) (gLin (n + 1) (X.d n x))
        rw [← hfc, hfg n x, hfg (n + 1) (X.d n x)] }
  refine ⟨A, φ, by omega, ⟨f, g,
    chainHomotopic_of_eq (ChainMap.ext fun n p0 => hgf n p0),
    chainHomotopic_of_eq (ChainMap.ext hfg)⟩⟩


lemma bcomplex_eq_single_or_zero (X : BComplex k2 A3) (hge : X.hi ≤ X.lo) :
    HomotopyEquiv X zeroComplex ∨ HomotopyEquiv X (singleAt X.lo (X.obj X.lo)) := by
  by_cases hlt : X.hi < X.lo
  · left
    refine ⟨ChainMap.zero _ _, ChainMap.zero _ _,
      chainHomotopic_of_eq (ChainMap.ext fun n _ => ?_),
      chainHomotopic_of_eq (ChainMap.ext fun _ _ => Subsingleton.elim _ _)⟩
    have _ : Subsingleton (X.obj n).carrier := by
      by_cases h : n < X.lo
      · exact X.zero_lt n h
      · exact X.zero_gt n (by omega)
    exact Subsingleton.elim _ _
  · right
    have heq : X.hi = X.lo := by omega
    let B := singleAt X.lo (X.obj X.lo)
    have hBlo : B.lo = X.lo := rfl
    have hBhi : B.hi = X.lo := rfl
    let fLin : ∀ n, (X.obj n).carrier →ₗ[A3] (B.obj n).carrier := fun n =>
      if h : n = X.lo then
        (xCast B h.symm).comp
          ((singleAtEquiv X.lo (X.obj X.lo)).symm.toLinearMap.comp (xCast X h))
      else 0
    let gLin : ∀ n, (B.obj n).carrier →ₗ[A3] (X.obj n).carrier := fun n =>
      if h : n = X.lo then
        (xCast X h.symm).comp
          ((singleAtEquiv X.lo (X.obj X.lo)).toLinearMap.comp (xCast B h))
      else 0
    refine ⟨⟨fLin, fun n x => ?_⟩, ⟨gLin, fun n x => ?_⟩,
      chainHomotopic_of_eq (ChainMap.ext fun n x => ?_),
      chainHomotopic_of_eq (ChainMap.ext fun n x => ?_)⟩
    · by_cases h : n + 1 = X.lo
      · have _ : Subsingleton (X.obj n).carrier := X.zero_lt n (by omega)
        rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
      · have _ : Subsingleton (B.obj (n + 1)).carrier := by
          by_cases hl : n + 1 < X.lo
          · exact B.zero_lt (n + 1) hl
          · exact B.zero_gt (n + 1) (by omega)
        exact Subsingleton.elim _ _
    · by_cases h : n + 1 = X.lo
      · have _ : Subsingleton (B.obj n).carrier := B.zero_lt n (by omega)
        rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
      · have _ : Subsingleton (X.obj (n + 1)).carrier := by
          by_cases hl : n + 1 < X.lo
          · exact X.zero_lt (n + 1) hl
          · exact X.zero_gt (n + 1) (by omega)
        exact Subsingleton.elim _ _
    · by_cases h : n = X.lo
      · subst h
        change gLin X.lo (fLin X.lo x) = x
        dsimp only [fLin, gLin]; rw [dif_pos rfl, dif_pos rfl]
        simp [xCast_rfl]
      · have _ : Subsingleton (X.obj n).carrier := by
          by_cases hl : n < X.lo
          · exact X.zero_lt n hl
          · exact X.zero_gt n (by omega)
        exact Subsingleton.elim _ _
    · by_cases h : n = X.lo
      · subst h
        change fLin X.lo (gLin X.lo x) = x
        dsimp only [fLin, gLin]; rw [dif_pos rfl, dif_pos rfl]
        simp [xCast_rfl]
      · have _ : Subsingleton (B.obj n).carrier := by
          by_cases hl : n < X.lo
          · exact B.zero_lt n hl
          · exact B.zero_gt n (by omega)
        exact Subsingleton.elim _ _

/-! ### Part 4D: All 9 generator pairs and global `F_faithful` & `F_full` -/

lemma linearMap_smul_k2 {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module k2 M] [Module A3 M] [IsScalarTower k2 A3 M]
    [Module k2 N] [Module A3 N] [IsScalarTower k2 A3 N]
    (f : M →ₗ[A3] N) (c : k2) (x : M) : f (c • x) = c • f x := by
  rw [← algebraMap_smul A3 c x, f.map_smul, algebraMap_smul]

lemma linearEquiv_smul_k2 {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module k2 M] [Module A3 M] [IsScalarTower k2 A3 M]
    [Module k2 N] [Module A3 N] [IsScalarTower k2 A3 N]
    (e : M ≃ₗ[A3] N) (c : k2) (x : M) : e (c • x) = c • e x := by
  rw [← algebraMap_smul A3 c x, e.map_smul, algebraMap_smul]

def shiftNegMap {A B : BComplex k2 A3} (m : ChainMap A B) :
    ChainMap (shiftObjNeg A) (shiftObjNeg B) where
  f n := m.f (n - 1)
  comm n x0 := by
    let x : (A.obj (n - 1)).carrier := x0
    change xCast B (by omega : n - 1 + 1 = n + 1 - 1) (-B.d (n - 1) (m.f (n - 1) x)) =
      m.f (n + 1 - 1) (xCast A (by omega : n - 1 + 1 = n + 1 - 1) (-A.d (n - 1) x))
    rw [modA3_neg_eq, modA3_neg_eq, m.comm (n - 1) x, xCast_map]

lemma chainHomotopic_shiftNegMap {A B : BComplex k2 A3} {m1 m2 : ChainMap A B}
    (h : ChainHomotopic m1 m2) : ChainHomotopic (shiftNegMap m1) (shiftNegMap m2) := by
  rcases h with ⟨s, hs⟩
  let t : ∀ n : ℤ, (A.obj (n + 1 - 1)).carrier →ₗ[A3] (B.obj (n - 1)).carrier :=
    fun n => (s (n - 1)).comp (xCast A (by omega : n + 1 - 1 = n - 1 + 1))
  refine ⟨t, fun n x0 => ?_⟩
  let x : (A.obj (n + 1 - 1)).carrier := x0
  have hstep : ∀ {a b d : ℤ} (hab : a + 1 = b) (hba : b = a + 1)
      (hbd : b + 1 = d) (hdb : d = b + 1) (z : (A.obj b).carrier),
      m1.f b z - m2.f b z =
        xCast B hab (-B.d a (s a (xCast A hba z))) +
          s b (xCast A hdb (xCast A hbd (-A.d b z))) := by
    intro a b d hab hba hbd hdb z
    subst hab; subst hbd
    rw [modA3_neg_eq, modA3_neg_eq]; exact hs a z
  exact hstep (by omega : n - 1 + 1 = n + 1 - 1) (by omega)
    (by omega : n + 1 - 1 + 1 = n + 1 + 1 - 1) (by omega) x

lemma shiftNeg_he {A B : BComplex k2 A3} (H : HomotopyEquiv A B) :
    HomotopyEquiv (shiftObjNeg A) (shiftObjNeg B) := by
  rcases H with ⟨u, v, huv, hvu⟩
  refine ⟨shiftNegMap u, shiftNegMap v, ?_, ?_⟩
  · have e : (shiftNegMap v).comp (shiftNegMap u) = shiftNegMap (v.comp u) :=
      ChainMap.ext fun _ _ => rfl
    rw [e]; exact chainHomotopic_shiftNegMap huv
  · have e : (shiftNegMap u).comp (shiftNegMap v) = shiftNegMap (u.comp v) :=
      ChainMap.ext fun _ _ => rfl
    rw [e]; exact chainHomotopic_shiftNegMap hvu

lemma singleAt_succ_he_shiftNeg (r : ℤ) (M : FinMod k2 A3) :
    HomotopyEquiv (singleAt (r + 1) M) (shiftObjNeg (singleAt r M)) := by
  have h1 : HomotopyEquiv (shiftObj (singleAt (r + 1) M)) (singleAt r M) := by
    have h0 := shiftSingleAt_he (r + 1) M
    have he : r + 1 - 1 = r := by omega
    rwa [he] at h0
  exact homotopyEquiv_trans (homotopyEquiv_symm (shiftNegShift_he _)) (shiftNeg_he h1)

lemma F_map_comp_coneIn {X Y : BComplex k2 A3} (f : ChainMap X Y) :
    (F_map f).comp (coneIn (ev X)) = (coneIn (ev Y)).comp f :=
  ChainMap.ext fun n _ => Prod.ext (map_zero (meMapLin f (n + 1))) rfl

/-- `coneIn (ev X) : X → F_obj X` is a homotopy equivalence. -/
def ConeInHE (X : BComplex k2 A3) : Prop :=
  ∃ g : ChainMap (F_obj X) X,
    ChainHomotopic (g.comp (coneIn (ev X))) (ChainMap.id X) ∧
    ChainHomotopic ((coneIn (ev X)).comp g) (ChainMap.id (F_obj X))

lemma coneInHE_of_he {X Y : BComplex k2 A3} (H : HomotopyEquiv X Y) (hX : ConeInHE X) :
    ConeInHE Y := by
  rcases H with ⟨u, v, hvu, huv⟩
  rcases hX with ⟨gX, h1, h2⟩
  let gY : ChainMap (F_obj Y) Y := (u.comp gX).comp (F_map v)
  refine ⟨gY, ?_, ?_⟩
  · dsimp only [gY]
    rw [chainMap_comp_assoc, F_map_comp_coneIn, chainMap_comp_assoc u,
      ← chainMap_comp_assoc gX]
    refine chainHomotopic_trans
      (chainHomotopic_comp_left u (chainHomotopic_trans (chainHomotopic_comp_right h1 v)
        (chainHomotopic_of_eq (chainMap_id_comp v)))) huv
  · dsimp only [gY]
    rw [← chainMap_comp_assoc, ← chainMap_comp_assoc, ← F_map_comp_coneIn,
      chainMap_comp_assoc (F_map u), chainMap_comp_assoc (F_map u)]
    refine chainHomotopic_trans
      (chainHomotopic_comp_left (F_map u)
        (chainHomotopic_trans (chainHomotopic_comp_right h2 (F_map v))
          (chainHomotopic_of_eq (chainMap_id_comp (F_map v))))) ?_
    rw [← F_map_comp]
    exact chainHomotopic_trans (F_map_homotopic huv) (chainHomotopic_of_eq (F_map_id Y))

lemma coneInHE_shift_iff {X : BComplex k2 A3} : ConeInHE X ↔ ConeInHE (shiftObj X) := by
  have hnat : (F_shiftIso X).comp (coneIn (ev (shiftObj X))) = shiftMap (coneIn (ev X)) := by
    refine ChainMap.ext fun n x => ?_
    refine Prod.ext ?_ rfl
    change meShiftEquiv X (n + 1) 0 = 0
    exact map_zero _
  constructor
  · rintro ⟨g, h1, h2⟩
    refine ⟨(shiftMap g).comp (F_shiftIso X), ?_, ?_⟩
    · rw [chainMap_comp_assoc, hnat]
      have hs : (shiftMap g).comp (shiftMap (coneIn (ev X))) = shiftMap (g.comp (coneIn (ev X))) :=
        ChainMap.ext fun _ _ => rfl
      rw [hs]
      exact chainHomotopic_shiftMap_iff.mpr h1
    · have hci : coneIn (ev (shiftObj X)) =
          (F_shiftIsoInv X).comp (shiftMap (coneIn (ev X))) := by
        rw [← hnat, ← chainMap_comp_assoc, F_shiftIso_left, chainMap_id_comp]
      rw [hci, chainMap_comp_assoc, ← chainMap_comp_assoc (shiftMap (coneIn (ev X)))]
      have hs : (shiftMap (coneIn (ev X))).comp (shiftMap g) =
          shiftMap ((coneIn (ev X)).comp g) := ChainMap.ext fun _ _ => rfl
      rw [hs]
      refine chainHomotopic_trans
        (chainHomotopic_comp_left (F_shiftIsoInv X)
          (chainHomotopic_comp_right (chainHomotopic_shiftMap_iff.mpr h2) (F_shiftIso X)))
        (chainHomotopic_of_eq ?_)
      change (F_shiftIsoInv X).comp ((ChainMap.id _).comp (F_shiftIso X)) = _
      rw [chainMap_id_comp, F_shiftIso_left]
  · rintro ⟨g, h1, h2⟩
    let g0 : ChainMap (F_obj X) X := unshiftMap (g.comp (F_shiftIsoInv X))
    refine ⟨g0, ?_, ?_⟩
    · refine chainHomotopic_shiftMap_iff.mp ?_
      change ChainHomotopic ((shiftMap g0).comp (shiftMap (coneIn (ev X)))) (ChainMap.id _)
      rw [shiftMap_unshiftMap, ← hnat, chainMap_comp_assoc, ← chainMap_comp_assoc (F_shiftIsoInv X),
        F_shiftIso_left, chainMap_id_comp]
      exact h1
    · refine chainHomotopic_shiftMap_iff.mp ?_
      change ChainHomotopic ((shiftMap (coneIn (ev X))).comp (shiftMap g0)) (ChainMap.id _)
      rw [shiftMap_unshiftMap, ← hnat, chainMap_comp_assoc, ← chainMap_comp_assoc (coneIn _)]
      refine chainHomotopic_trans
        (chainHomotopic_comp_left (F_shiftIso X)
          (chainHomotopic_comp_right h2 (F_shiftIsoInv X))) (chainHomotopic_of_eq ?_)
      rw [chainMap_id_comp, F_shiftIso_right]

lemma coneInHE_singleAt_M3 (r : ℤ) : ConeInHE (singleAt r M3) := by
  have h0 : ConeInHE (singleAt 0 M3) := by
    obtain ⟨g, h1, h2, _⟩ := F_singleM3_coneIn_he
    exact coneInHE_of_he (homotopyEquiv_symm (singleAt0_he M3)) ⟨g, chainHomotopic_of_eq h1, h2⟩
  refine Int.induction_on r h0 (fun n ih => ?_) (fun n ih => ?_)
  · have hsh : HomotopyEquiv (singleAt ↑n M3) (shiftObj (singleAt (↑n + 1) M3)) := by
      have h1 := homotopyEquiv_symm (shiftSingleAt_he (↑n + 1) M3)
      have he : (↑n + 1 : ℤ) - 1 = ↑n := by omega
      rwa [he] at h1
    exact coneInHE_shift_iff.mpr (coneInHE_of_he hsh ih)
  · exact coneInHE_of_he (shiftSingleAt_he (-↑n) M3) (coneInHE_shift_iff.mp ih)

lemma coneInHE_singleAt_M2 (r : ℤ) : ConeInHE (singleAt r M2) := by
  have h0 : ConeInHE (singleAt 0 M2) := by
    obtain ⟨g, h1, h2, _⟩ := F_singleM2_coneIn_he
    exact coneInHE_of_he (homotopyEquiv_symm (singleAt0_he M2)) ⟨g, chainHomotopic_of_eq h1, h2⟩
  refine Int.induction_on r h0 (fun n ih => ?_) (fun n ih => ?_)
  · have hsh : HomotopyEquiv (singleAt ↑n M2) (shiftObj (singleAt (↑n + 1) M2)) := by
      have h1 := homotopyEquiv_symm (shiftSingleAt_he (↑n + 1) M2)
      have he : (↑n + 1 : ℤ) - 1 = ↑n := by omega
      rwa [he] at h1
    exact coneInHE_shift_iff.mpr (coneInHE_of_he hsh ih)
  · exact coneInHE_of_he (shiftSingleAt_he (-↑n) M2) (coneInHE_shift_iff.mp ih)

/-- If `coneIn (ev X)` and `coneIn (ev Y)` are homotopy equivalences, `IsFF X Y` in 6 lines! -/
lemma isFF_of_coneInHE {X Y : BComplex k2 A3} (hX : ConeInHE X) (hY : ConeInHE Y) : IsFF X Y := by
  rcases hX with ⟨gX, hgXi, hiXg⟩
  rcases hY with ⟨gY, hgYi, hiYg⟩
  refine ⟨fun f hf => ?_, fun g => ?_⟩
  · have h1 : ChainHomotopic ((coneIn (ev Y)).comp f) (ChainMap.zero X (F_obj Y)) := by
      rw [← F_map_comp_coneIn]
      exact chainHomotopic_trans (chainHomotopic_comp_right hf (coneIn (ev X)))
        (chainHomotopic_of_eq (chainMap_zero_comp _))
    have h2 := chainHomotopic_trans (chainHomotopic_comp_left gY h1)
      (chainHomotopic_of_eq (chainMap_comp_zero gY))
    rw [← chainMap_comp_assoc] at h2
    exact chainHomotopic_trans (chainHomotopic_symm (chainHomotopic_trans
      (chainHomotopic_comp_right hgYi f) (chainHomotopic_of_eq (chainMap_id_comp f)))) h2
  · let f : ChainMap X Y := (gY.comp g).comp (coneIn (ev X))
    refine ⟨f, ?_⟩
    have h1 : ChainHomotopic ((F_map f).comp (coneIn (ev X))) (g.comp (coneIn (ev X))) := by
      rw [F_map_comp_coneIn]
      dsimp only [f]
      rw [← chainMap_comp_assoc, ← chainMap_comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_right hiYg (g.comp (coneIn (ev X))))
        (chainHomotopic_of_eq (chainMap_id_comp _))
    have h2 := chainHomotopic_comp_right h1 gX
    rw [chainMap_comp_assoc, chainMap_comp_assoc] at h2
    exact chainHomotopic_trans (chainHomotopic_symm (chainHomotopic_trans
      (chainHomotopic_comp_left (F_map f) hiXg) (chainHomotopic_of_eq (chainMap_comp_id _))))
      (chainHomotopic_trans h2 (chainHomotopic_trans (chainHomotopic_comp_left g hiXg)
        (chainHomotopic_of_eq (chainMap_comp_id g))))

lemma isFF_singleAt_shift (r s k : ℤ) (M N : FinMod k2 A3) :
    IsFF (singleAt (r + k) M) (singleAt (s + k) N) ↔ IsFF (singleAt r M) (singleAt s N) := by
  refine Int.induction_on k (by simp) (fun n ih => ?_) (fun n ih => ?_)
  · have hstep : IsFF (singleAt (r + (↑n + 1)) M) (singleAt (s + (↑n + 1)) N) ↔
        IsFF (singleAt (r + ↑n) M) (singleAt (s + ↑n) N) := by
      constructor
      · intro h
        have h1 := isFF_shift_both.mp h
        have hr : r + (↑n + 1) - 1 = r + ↑n := by omega
        have hs : s + (↑n + 1) - 1 = s + ↑n := by omega
        exact hr ▸ hs ▸ isFF_congr_left (shiftSingleAt_he _ M)
          (isFF_congr_right (shiftSingleAt_he _ N) h1)
      · intro h
        have hr : r + (↑n + 1) - 1 = r + ↑n := by omega
        have hs : s + (↑n + 1) - 1 = s + ↑n := by omega
        exact isFF_shift_both.mpr (isFF_congr_left (homotopyEquiv_symm (shiftSingleAt_he _ M))
          (isFF_congr_right (homotopyEquiv_symm (shiftSingleAt_he _ N)) (hr.symm ▸ hs.symm ▸ h)))
    exact hstep.trans ih
  · have hstep : IsFF (singleAt (r + (-↑n - 1)) M) (singleAt (s + (-↑n - 1)) N) ↔
        IsFF (singleAt (r + -↑n) M) (singleAt (s + -↑n) N) := by
      have hr : r + (-↑n - 1) = r + -↑n - 1 := by omega
      have hs : s + (-↑n - 1) = s + -↑n - 1 := by omega
      rw [hr, hs]
      constructor
      · intro h
        exact isFF_shift_both.mpr (isFF_congr_left (homotopyEquiv_symm (shiftSingleAt_he _ M))
          (isFF_congr_right (homotopyEquiv_symm (shiftSingleAt_he _ N)) h))
      · intro h
        exact isFF_congr_left (shiftSingleAt_he _ M)
          (isFF_congr_right (shiftSingleAt_he _ N) (isFF_shift_both.mp h))
    exact hstep.trans ih

/-- Pairs `(M2, M1)` and `(M3, M1)`. -/
lemma isFF_singleAt_to_M1 (r : ℤ) (G : FinMod k2 A3)
    (hG : G = M2 ∨ G = M3) (hGci : ConeInHE (singleAt r G)) :
    IsFF (singleAt r G) (singleComplex M1) := by
  obtain ⟨gG, hgGi, hiGg⟩ := hGci
  obtain ⟨fM1, gM1, hgM1f, hfM1g, hgM1_0, _⟩ := F_singleM1_retract
  have _ : (singleAt r G).lo = r := rfl
  have _ : (singleAt r G).hi = r := rfl
  have _ : (singleComplex M1).lo = 0 := rfl
  have _ : (singleComplex M1).hi = 0 := rfl
  have _ : C_M1.lo = 0 := rfl
  have _ : C_M1.hi = 1 := rfl
  -- Under `coneIn` and `gM1`, `F(f)` matches `gM1 ∘ coneIn(M1) ∘ f : singleAt r G → C_M1`.
  have hcorr : ∀ f : ChainMap (singleAt r G) (singleComplex M1),
      ChainHomotopic (F_map f) (ChainMap.zero _ _) ↔
      ChainHomotopic ((gM1.comp (coneIn (ev (singleComplex M1)))).comp f) (ChainMap.zero _ _) := by
    intro f
    constructor
    · intro hf
      have h1 : ChainHomotopic ((coneIn (ev (singleComplex M1))).comp f) (ChainMap.zero _ _) := by
        rw [← F_map_comp_coneIn]
        exact chainHomotopic_trans (chainHomotopic_comp_right hf _)
          (chainHomotopic_of_eq (chainMap_zero_comp _))
      rw [chainMap_comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_left gM1 h1)
        (chainHomotopic_of_eq (chainMap_comp_zero gM1))
    · intro hφ
      have h1 : ChainHomotopic ((F_map f).comp (coneIn (ev (singleAt r G))))
          (ChainMap.zero _ _) := by
        rw [F_map_comp_coneIn]
        have h2 := chainHomotopic_comp_left fM1 hφ
        rw [← chainMap_comp_assoc, ← chainMap_comp_assoc] at h2
        have h3 := chainHomotopic_trans (chainHomotopic_comp_right hfM1g
          ((coneIn (ev (singleComplex M1))).comp f)) (chainHomotopic_of_eq (chainMap_id_comp _))
        rw [chainMap_comp_assoc] at h3
        exact chainHomotopic_trans (chainHomotopic_symm h3)
          (chainHomotopic_trans h2 (chainHomotopic_of_eq (chainMap_comp_zero fM1)))
      have h2 := chainHomotopic_comp_right h1 gG
      rw [chainMap_comp_assoc] at h2
      exact chainHomotopic_trans (chainHomotopic_symm (chainHomotopic_trans
        (chainHomotopic_comp_left (F_map f) hiGg) (chainHomotopic_of_eq (chainMap_comp_id _))))
        (chainHomotopic_trans h2 (chainHomotopic_of_eq (chainMap_zero_comp gG)))
  have hfull_from_C : ∀ g : ChainMap (F_obj (singleAt r G)) (F_obj (singleComplex M1)),
      (∃ f : ChainMap (singleAt r G) (singleComplex M1),
        ChainHomotopic ((gM1.comp (coneIn (ev (singleComplex M1)))).comp f)
          ((gM1.comp g).comp (coneIn (ev (singleAt r G))))) →
      ∃ f : ChainMap (singleAt r G) (singleComplex M1), ChainHomotopic (F_map f) g := by
    intro g ⟨f, hf⟩
    refine ⟨f, ?_⟩
    have h1 : ChainHomotopic ((F_map f).comp (coneIn (ev (singleAt r G))))
        (g.comp (coneIn (ev (singleAt r G)))) := by
      rw [F_map_comp_coneIn]
      have h2 := chainHomotopic_comp_left fM1 hf
      rw [← chainMap_comp_assoc fM1, ← chainMap_comp_assoc fM1,
        ← chainMap_comp_assoc fM1, ← chainMap_comp_assoc fM1] at h2
      have hl : ChainHomotopic ((fM1.comp gM1).comp ((coneIn (ev (singleComplex M1))).comp f))
          ((coneIn (ev (singleComplex M1))).comp f) :=
        chainHomotopic_trans (chainHomotopic_comp_right hfM1g _)
          (chainHomotopic_of_eq (chainMap_id_comp _))
      have hr : ChainHomotopic ((fM1.comp gM1).comp (g.comp (coneIn (ev (singleAt r G)))))
          (g.comp (coneIn (ev (singleAt r G)))) :=
        chainHomotopic_trans (chainHomotopic_comp_right hfM1g _)
          (chainHomotopic_of_eq (chainMap_id_comp _))
      rw [← chainMap_comp_assoc (fM1.comp gM1)] at hl hr
      exact chainHomotopic_trans (chainHomotopic_symm hl) (chainHomotopic_trans h2 hr)
    have h2 := chainHomotopic_comp_right h1 gG
    rw [chainMap_comp_assoc, chainMap_comp_assoc] at h2
    exact chainHomotopic_trans (chainHomotopic_symm (chainHomotopic_trans
      (chainHomotopic_comp_left (F_map f) hiGg) (chainHomotopic_of_eq (chainMap_comp_id _))))
      (chainHomotopic_trans h2 (chainHomotopic_trans (chainHomotopic_comp_left g hiGg)
        (chainHomotopic_of_eq (chainMap_comp_id g))))
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨fun f hf => ?_, fun g => hfull_from_C g ?_⟩
    · rcases (hcorr f).mp hf with ⟨s, hs⟩
      refine chainHomotopic_of_eq (ChainMap.ext fun n x => ?_)
      by_cases hn : n = 0
      · subst hn
        let x' : ((singleAt 0 G).obj (-1 + 1)).carrier := x
        have h0 := hs (-1) x'
        change gM1.f (-1 + 1) (0, f.f (-1 + 1) x') - 0 =
          C_M1.d (-1) (s (-1) x') + s (-1 + 1) ((singleAt 0 G).d (-1 + 1) x') at h0
        have _ : Subsingleton (C_M1.obj (-1)).carrier := C_M1.zero_lt (-1) (by omega)
        rw [Subsingleton.elim (s (-1) x') 0, map_zero, zero_add, sub_zero] at h0
        change gM1.f 0 (0, f.f 0 x) = s 0 0 at h0
        rw [map_zero] at h0
        have hi := congrArg cm1Obj0 h0
        rw [hgM1_0 (f.f 0 x), map_zero] at hi
        apply singleObj0M1.injective
        change singleObj0M1 (f.f 0 x) = singleObj0M1 0
        rw [map_zero]
        apply M1Carrier.ext
        exact congrArg M2Carrier.snd hi
      · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
          by_cases hl : n < 0
          · exact (singleComplex M1).zero_lt n hl
          · exact (singleComplex M1).zero_gt n (by omega)
        exact Subsingleton.elim _ _
    · let φ : ChainMap (singleAt 0 G) C_M1 := (gM1.comp g).comp (coneIn (ev (singleAt 0 G)))
      have hfst0 : ∀ x : ((singleAt 0 G).obj 0).carrier, (cm1Obj0 (φ.f 0 x)).fst = 0 := fun x => by
        have hc := φ.comm 0 x
        change C_M1.d 0 (φ.f 0 x) = φ.f 1 0 at hc
        rw [map_zero, C_M1_d0] at hc
        have hc' := congrArg cm1Obj1 hc
        rw [cm1Obj1.apply_symm_apply, map_zero] at hc'
        exact congrArg M1Carrier.val hc'
      let f0 : ((singleAt 0 G).obj 0).carrier →ₗ[A3] ((singleComplex M1).obj 0).carrier :=
        { toFun := fun x => singleObj0M1.symm ⟨(cm1Obj0 (φ.f 0 x)).snd⟩
          map_add' := fun x y => by
            apply singleObj0M1.injective
            change (⟨(cm1Obj0 (φ.f 0 (x + y))).snd⟩ : M1Carrier) =
              singleObj0M1 (singleObj0M1.symm ⟨(cm1Obj0 (φ.f 0 x)).snd⟩ +
                singleObj0M1.symm ⟨(cm1Obj0 (φ.f 0 y)).snd⟩)
            rw [singleObj0M1.map_add, singleObj0M1.apply_symm_apply, singleObj0M1.apply_symm_apply]
            apply M1Carrier.ext; simp [map_add]
          map_smul' := fun a x => by
            apply singleObj0M1.injective
            change (⟨(cm1Obj0 (φ.f 0 (a • x))).snd⟩ : M1Carrier) =
              singleObj0M1 (a • singleObj0M1.symm ⟨(cm1Obj0 (φ.f 0 x)).snd⟩)
            rw [singleObj0M1.map_smul, singleObj0M1.apply_symm_apply]
            apply M1Carrier.ext
            change (cm1Obj0 (φ.f 0 (a • x))).snd = a.c0 * (cm1Obj0 (φ.f 0 x)).snd
            rw [map_smul, map_smul, M2Carrier.smul_A3_snd, hfst0 x, mul_zero, add_zero] }
      let f : ChainMap (singleAt 0 G) (singleComplex M1) :=
        { f := fun n =>
            if h : n = 0 then (xCast (singleComplex M1) h.symm).comp
              (f0.comp (xCast (singleAt 0 G) h))
            else 0
          comm := fun _ _ => by change 0 = _; exact (map_zero _).symm }
      refine ⟨f, chainHomotopic_of_eq (ChainMap.ext fun n x => ?_)⟩
      by_cases hn : n = 0
      · subst hn
        change gM1.f 0 (0, f.f 0 x) = φ.f 0 x
        apply cm1Obj0.injective
        rw [hgM1_0]
        have hf0x : f.f 0 x = f0 x := by
          change (if h : (0 : ℤ) = 0 then _ else
            (0 : ((singleAt 0 G).obj 0).carrier →ₗ[A3] _)) x = _
          rw [dif_pos rfl]; rfl
        rw [hf0x]
        apply M2Carrier.ext
        · exact (hfst0 x).symm
        · change (singleObj0M1 (singleObj0M1.symm ⟨(cm1Obj0 (φ.f 0 x)).snd⟩)).val = _
          rw [singleObj0M1.apply_symm_apply]
      · have _ : Subsingleton ((singleAt 0 G).obj n).carrier := by
          by_cases hl : n < 0
          · exact (singleAt 0 G).zero_lt n hl
          · exact (singleAt 0 G).zero_gt n (by omega)
        rw [Subsingleton.elim x 0, map_zero, map_zero]
  · by_cases hr1 : r = 1
    · subst hr1
      refine ⟨fun f _ => chainHomotopic_of_eq (ChainMap.ext fun n x => ?_),
        fun g => hfull_from_C g ⟨ChainMap.zero _ _, ?_⟩⟩
      · by_cases hn : n = 1
        · subst hn
          have _ : Subsingleton ((singleComplex M1).obj 1).carrier :=
            (singleComplex M1).zero_gt 1 (by omega)
          exact Subsingleton.elim _ _
        · have _ : Subsingleton ((singleAt 1 G).obj n).carrier := by
            by_cases hl : n < 1
            · exact (singleAt 1 G).zero_lt n hl
            · exact (singleAt 1 G).zero_gt n (by omega)
          rw [Subsingleton.elim x 0, map_zero, map_zero]
      · rw [chainMap_comp_zero]
        apply chainHomotopic_symm
        let φ : ChainMap (singleAt 1 G) C_M1 := (gM1.comp g).comp (coneIn (ev (singleAt 1 G)))
        -- Any `φ : singleAt 1 G → C_M1` (`G ∈ {M2, M3}`) is null-homotopic via lifting along `π`.
        have hlift : ∃ s0 : ((singleAt 1 G).obj 1).carrier →ₗ[A3] (C_M1.obj 0).carrier,
            ∀ x, C_M1.d 0 (s0 x) = φ.f 1 x := by
          rcases hG with rfl | rfl
          · let e1 := (singleAtEquiv 1 M2).trans m2Equiv
            let c : k2 := (cm1Obj1 (φ.f 1 (e1.symm ⟨1, 0⟩))).val
            let s0 : ((singleAt 1 M2).obj 1).carrier →ₗ[A3] (C_M1.obj 0).carrier :=
              cm1Obj0.symm.toLinearMap.comp ((c • LinearMap.id).comp e1.toLinearMap)
            refine ⟨s0, fun x => ?_⟩
            rw [C_M1_d0]
            apply cm1Obj1.injective
            rw [cm1Obj1.apply_symm_apply]
            have hx : e1 x = (e1 x).fst • (⟨1, 0⟩ : M2Carrier) +
                (e1 x).snd • (xA3 • (⟨1, 0⟩ : M2Carrier)) := by
              apply M2Carrier.ext <;> simp
            have hx' : x = (e1 x).fst • e1.symm ⟨1, 0⟩ + (e1 x).snd • (xA3 • e1.symm ⟨1, 0⟩) := by
              apply e1.injective
              rw [map_add, ← algebraMap_smul A3 (e1 x).fst, map_smul, algebraMap_smul,
                ← algebraMap_smul A3 (e1 x).snd, map_smul, algebraMap_smul, map_smul,
                e1.apply_symm_apply]
              exact hx
            have hφx : cm1Obj1 (φ.f 1 x) = ⟨c * (e1 x).fst⟩ := by
              conv_lhs => rw [hx']
              rw [map_add, map_add, linearMap_smul_k2 (φ.f 1), linearMap_smul_k2 (φ.f 1),
                linearEquiv_smul_k2 cm1Obj1, linearEquiv_smul_k2 cm1Obj1,
                map_smul, map_smul]
              have hz : xA3 • cm1Obj1 (φ.f 1 (e1.symm ⟨1, 0⟩)) = 0 := by
                apply M1Carrier.ext; simp
              rw [hz, smul_zero, add_zero]
              apply M1Carrier.ext; simp [c, mul_comm]
            rw [hφx]
            apply M1Carrier.ext
            change (c • e1 x).fst = c * (e1 x).fst
            rfl
          · let e1 : ((singleAt 1 M3).obj 1).carrier ≃ₗ[A3] A3 := singleAtEquiv 1 M3
            let c : k2 := (cm1Obj1 (φ.f 1 (e1.symm 1))).val
            let l : A3 →ₗ[A3] M2Carrier :=
              { toFun := fun a => ⟨c * a.c0, c * a.c1⟩
                map_add' := fun a b => by apply M2Carrier.ext <;> simp [mul_add]
                map_smul' := fun a b => by
                  apply M2Carrier.ext
                  · change c * (a * b).c0 = a.c0 * (c * b.c0); simp; ring
                  · change c * (a * b).c1 = a.c0 * (c * b.c1) + a.c1 * (c * b.c0); simp; ring }
            let s0 : ((singleAt 1 M3).obj 1).carrier →ₗ[A3] (C_M1.obj 0).carrier :=
              cm1Obj0.symm.toLinearMap.comp (l.comp e1.toLinearMap)
            refine ⟨s0, fun x => ?_⟩
            rw [C_M1_d0]
            apply cm1Obj1.injective
            rw [cm1Obj1.apply_symm_apply]
            have hx : x = e1 x • e1.symm 1 := by
              apply e1.injective; rw [map_smul, e1.apply_symm_apply, smul_eq_mul, mul_one]
            have hφx : cm1Obj1 (φ.f 1 x) = ⟨c * (e1 x).c0⟩ := by
              conv_lhs => rw [hx]
              rw [map_smul, map_smul]
              apply M1Carrier.ext; simp [c, mul_comm]
            rw [hφx]
            apply M1Carrier.ext; rfl
        obtain ⟨s0, hs0⟩ := hlift
        let K : ∀ n, ((singleAt 1 G).obj (n + 1)).carrier →ₗ[A3] (C_M1.obj n).carrier := fun n =>
          if h : n = 0 then (xCast C_M1 h.symm).comp
            (s0.comp (xCast (singleAt 1 G) (by omega : n + 1 = 1)))
          else 0
        refine ⟨K, fun n x => ?_⟩
        by_cases hn : n = 0
        · subst hn
          change φ.f (0 + 1) x - 0 = C_M1.d 0 (K 0 x) + K (0 + 1) 0
          rw [sub_zero, map_zero, add_zero]
          have hK0 : K 0 x = s0 x := by dsimp only [K]; rw [dif_pos rfl]; rfl
          rw [hK0, hs0 x]; rfl
        · have _ : Subsingleton ((singleAt 1 G).obj (n + 1)).carrier := by
            by_cases hl : n + 1 < 1
            · exact (singleAt 1 G).zero_lt (n + 1) hl
            · exact (singleAt 1 G).zero_gt (n + 1) (by omega)
          rw [Subsingleton.elim x 0]; simp only [map_zero, sub_zero, add_zero]
    · refine ⟨fun f _ => chainHomotopic_of_eq (ChainMap.ext fun n x => ?_),
        fun g => hfull_from_C g
          ⟨ChainMap.zero _ _, chainHomotopic_of_eq (ChainMap.ext fun n x => ?_)⟩⟩
      · by_cases hn : n = r
        · subst hn
          have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
            by_cases hl : n < 0
            · exact (singleComplex M1).zero_lt n hl
            · exact (singleComplex M1).zero_gt n (by omega)
          exact Subsingleton.elim _ _
        · have _ : Subsingleton ((singleAt r G).obj n).carrier := by
            by_cases hl : n < r
            · exact (singleAt r G).zero_lt n hl
            · exact (singleAt r G).zero_gt n (by omega)
          rw [Subsingleton.elim x 0, map_zero, map_zero]
      · by_cases hn : n = r
        · subst hn
          have _ : Subsingleton (C_M1.obj n).carrier := by
            by_cases hl : n < 0
            · exact C_M1.zero_lt n hl
            · exact C_M1.zero_gt n (by omega)
          exact Subsingleton.elim _ _
        · have _ : Subsingleton ((singleAt r G).obj n).carrier := by
            by_cases hl : n < r
            · exact (singleAt r G).zero_lt n hl
            · exact (singleAt r G).zero_gt n (by omega)
          rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Canonical chain map `M1 → M2` (`iotaM12` in degree `0`). -/
def iotaChain : ChainMap (singleComplex M1) (singleComplex M2) where
  f n :=
    if h : n = 0 then
      (xCast (singleComplex M2) h.symm).comp
        (((singleObj0 M2).trans m2Equiv).symm.toLinearMap.comp
          (iotaM12.comp (singleObj0M1.toLinearMap.comp (xCast (singleComplex M1) h))))
    else 0
  comm _ _ := by change 0 = _; exact (map_zero _).symm

lemma iotaChain_f0 (x : ((singleComplex M1).obj 0).carrier) :
    m2Equiv (singleObj0 M2 (iotaChain.f 0 x)) = iotaM12 (singleObj0M1 x) := by
  change m2Equiv (singleObj0 M2 ((if h : (0 : ℤ) = 0 then _ else
    (0 : ((singleComplex M1).obj 0).carrier →ₗ[A3] _)) x)) = _
  rw [dif_pos rfl]
  exact ((singleObj0 M2).trans m2Equiv).apply_symm_apply _

/-- Canonical chain map `M1 → M3` (`⟨c⟩ ↦ ⟨0, 0, c⟩` in degree `0`). -/
def iota13Lin : M1Carrier →ₗ[A3] A3 where
  toFun u := ⟨0, 0, u.val⟩
  map_add' _ _ := by apply A3.ext <;> simp
  map_smul' _ _ := by apply A3.ext <;> simp

def iota13Chain : ChainMap (singleComplex M1) (singleComplex M3) where
  f n :=
    if h : n = 0 then
      (xCast (singleComplex M3) h.symm).comp
        ((singleObj0 M3).symm.toLinearMap.comp
          (iota13Lin.comp (singleObj0M1.toLinearMap.comp (xCast (singleComplex M1) h))))
    else 0
  comm _ _ := by change 0 = _; exact (map_zero _).symm

lemma iota13Chain_f0 (x : ((singleComplex M1).obj 0).carrier) :
    singleObj0 M3 (iota13Chain.f 0 x) = iota13Lin (singleObj0M1 x) := by
  change singleObj0 M3 ((if h : (0 : ℤ) = 0 then _ else
    (0 : ((singleComplex M1).obj 0).carrier →ₗ[A3] _)) x) = _
  rw [dif_pos rfl]
  exact (singleObj0 M3).apply_symm_apply _

/-- Pair `(M1, M2)`. -/
lemma isFF_M1_to_singleAt_M2 (s : ℤ) : IsFF (singleComplex M1) (singleAt s M2) := by
  obtain ⟨fM1, gM1, hgM1f, hfM1g, _, hfM1_0⟩ := F_singleM1_retract
  have _ : (singleComplex M1).lo = 0 := rfl
  have _ : (singleComplex M1).hi = 0 := rfl
  have _ : C_M1.lo = 0 := rfl
  have _ : C_M1.hi = 1 := rfl
  by_cases hs0 : s = 0
  · subst hs0
    refine isFF_congr_right (homotopyEquiv_symm (singleAt0_he M2)) ?_
    obtain ⟨gM2, hgM2i, hiM2g, hgM2_0⟩ := F_singleM2_coneIn_he
    have _ : (singleComplex M2).lo = 0 := rfl
    have _ : (singleComplex M2).hi = 0 := rfl
    let e2 := (singleObj0 M2).trans m2Equiv
    have hcomp_iota : ∀ v : (C_M1.obj 0).carrier,
        e2 (gM2.f 0 ((F_map iotaChain).f 0 (fM1.f 0 v))) = cm1Obj0 v := fun v => by
      obtain ⟨h2, hp, hr, hq1, hq2⟩ := hfM1_0 v
      have hp0 : ((F_map iotaChain).f 0 (fM1.f 0 v)).1.p = 0 := by
        change homEMap iotaChain 1 (fM1.f 0 v).1.p = 0; rw [hp, map_zero]
      have hr0 : ((F_map iotaChain).f 0 (fM1.f 0 v)).1.r = 0 := by
        change homEMap iotaChain (1 - 2) (fM1.f 0 v).1.r = 0; rw [hr, map_zero]
      have h20 : ((F_map iotaChain).f 0 (fM1.f 0 v)).2 = 0 := by
        change iotaChain.f 0 (fM1.f 0 v).2 = 0; rw [h2, map_zero]
      have hpair : (F_map iotaChain).f 0 (fM1.f 0 v) =
          (((F_map iotaChain).f 0 (fM1.f 0 v)).1, 0) := Prod.ext rfl h20
      rw [hpair]
      change m2Equiv (singleObj0 M2 (gM2.f 0 (((F_map iotaChain).f 0 (fM1.f 0 v)).1, 0))) = _
      rw [hgM2_0 _ hp0 hr0]
      have hq : ∀ (w : HomE (singleComplex M1) ((1 : ℤ) - 1)),
          (m2Equiv (singleObj0 M2 (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0)
            (homEMap iotaChain ((1 : ℤ) - 1) w)).1.1)).snd =
          (singleObj0M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) w).1.1).val := by
        intro w
        rw [← homEMap_eq]
        change (m2Equiv (singleObj0 M2 (iotaChain.f 0
          (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) w).1.1))).snd = _
        rw [iotaChain_f0]; rfl
      apply M2Carrier.ext
      · change (m2Equiv (singleObj0 M2 (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0)
          (homEMap iotaChain ((1 : ℤ) - 1) (fM1.f 0 v).1.q1)).1.1)).snd = (cm1Obj0 v).fst
        rw [hq, hq1]
      · change (m2Equiv (singleObj0 M2 (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0)
          (homEMap iotaChain ((1 : ℤ) - 1) (fM1.f 0 v).1.q2)).1.1)).snd = (cm1Obj0 v).snd
        rw [hq, hq2]
    refine ⟨fun f hf => ?_, fun g => ?_⟩
    · -- Any `f : singleComplex M1 → singleComplex M2` is `c • iotaChain`.
      let c : k2 := (e2 (f.f 0 (singleObj0M1.symm ⟨1⟩))).snd
      have hf_eq : f = iotaChain.smul c := by
        refine ChainMap.ext fun n x => ?_
        by_cases hn : n = 0
        · subst hn
          apply e2.injective
          have hx : x = (singleObj0M1 x).val • singleObj0M1.symm ⟨1⟩ := by
            apply singleObj0M1.injective
            rw [← algebraMap_smul A3 (singleObj0M1 x).val, map_smul, algebraMap_smul,
              singleObj0M1.apply_symm_apply]
            apply M1Carrier.ext; simp
          have hfst : (e2 (f.f 0 (singleObj0M1.symm ⟨1⟩))).fst = 0 := by
            have h0 : xA3 • e2 (f.f 0 (singleObj0M1.symm ⟨1⟩)) = 0 := by
              rw [← map_smul, ← map_smul]
              have hz : xA3 • singleObj0M1.symm ⟨1⟩ = 0 := by
                apply singleObj0M1.injective; rw [map_smul, map_zero, singleObj0M1.apply_symm_apply]
                apply M1Carrier.ext; simp
              rw [hz, map_zero, map_zero]
            have := congrArg M2Carrier.snd h0; simpa using this
          conv_lhs => rw [hx]
          rw [← algebraMap_smul A3 (singleObj0M1 x).val, map_smul, map_smul, algebraMap_smul]
          change (singleObj0M1 x).val • e2 (f.f 0 (singleObj0M1.symm ⟨1⟩)) =
            e2 (c • iotaChain.f 0 x)
          rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
          change (singleObj0M1 x).val • e2 (f.f 0 (singleObj0M1.symm ⟨1⟩)) =
            c • m2Equiv (singleObj0 M2 (iotaChain.f 0 x))
          rw [iotaChain_f0]
          apply M2Carrier.ext
          · change (singleObj0M1 x).val * (e2 (f.f 0 (singleObj0M1.symm ⟨1⟩))).fst = c * 0
            rw [hfst, mul_zero, mul_zero]
          · change (singleObj0M1 x).val * c = c * (singleObj0M1 x).val
            exact mul_comm _ _
        · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
            by_cases hl : n < 0
            · exact (singleComplex M1).zero_lt n hl
            · exact (singleComplex M1).zero_gt n (by omega)
          rw [Subsingleton.elim x 0, map_zero, map_zero]
      have hφ0 : ChainHomotopic ((gM2.comp (F_map f)).comp fM1) (ChainMap.zero _ _) :=
        chainHomotopic_trans (chainHomotopic_comp_right (chainHomotopic_comp_left gM2 hf) fM1)
          (chainHomotopic_of_eq (by rw [chainMap_comp_zero, chainMap_zero_comp]))
      rcases hφ0 with ⟨K, hK⟩
      let v0 : (C_M1.obj (-1 + 1)).carrier := cm1Obj0.symm ⟨0, 1⟩
      have h0 := hK (-1) v0
      change gM2.f (-1 + 1) ((F_map f).f (-1 + 1) (fM1.f (-1 + 1) v0)) - 0 =
        (singleComplex M2).d (-1) (K (-1) v0) + K (-1 + 1) (C_M1.d (-1 + 1) v0) at h0
      have hd0 : C_M1.d (-1 + 1) v0 = 0 := by
        change C_M1.d 0 (cm1Obj0.symm ⟨0, 1⟩) = 0
        rw [C_M1_d0, cm1Obj0.apply_symm_apply]
        have : piM21 ⟨0, 1⟩ = 0 := rfl
        rw [this, map_zero]
      have _ : Subsingleton ((singleComplex M2).obj (-1)).carrier :=
        (singleComplex M2).zero_lt (-1) (by omega)
      rw [sub_zero, hd0, map_zero, add_zero, Subsingleton.elim (K (-1) v0) 0, map_zero] at h0
      have hc0 : c = 0 := by
        have h1 := congrArg e2 h0
        rw [hf_eq, F_map_smul, map_zero] at h1
        change e2 (gM2.f 0 (c • (F_map iotaChain).f 0 (fM1.f 0 v0))) = 0 at h1
        rw [← algebraMap_smul A3 c, map_smul, map_smul, algebraMap_smul, hcomp_iota,
          cm1Obj0.apply_symm_apply] at h1
        have := congrArg M2Carrier.snd h1; simpa using this
      rw [hf_eq, hc0]
      exact chainHomotopic_of_eq (ChainMap.ext fun n x => zero_smul k2 _)
    · -- Fullness: given `g : F(M1) → F(M2)`, set `φ = gM2 ∘ g ∘ fM1 : C_M1 → M2`.
      let φ : ChainMap C_M1 (singleComplex M2) := (gM2.comp g).comp fM1
      let w : M2Carrier := e2 (φ.f 0 (cm1Obj0.symm ⟨1, 0⟩))
      let f : ChainMap (singleComplex M1) (singleComplex M2) := iotaChain.smul w.fst
      refine ⟨f, ?_⟩
      have hφ_eq : ChainHomotopic ((gM2.comp (F_map f)).comp fM1) φ := by
        let K : ∀ n, (C_M1.obj (n + 1)).carrier →ₗ[A3] ((singleComplex M2).obj n).carrier :=
          fun n =>
          if h : n = 0 then
            (xCast (singleComplex M2) h.symm).comp
              (e2.symm.toLinearMap.comp
                ((w.snd • iotaM12).comp (cm1Obj1.toLinearMap.comp
                  (xCast C_M1 (by omega : n + 1 = 1)))))
          else 0
        refine ⟨K, fun n v => ?_⟩
        by_cases hn : n = -1
        · subst hn
          change gM2.f (-1 + 1) ((F_map f).f (-1 + 1) (fM1.f (-1 + 1) v)) - φ.f (-1 + 1) v =
            (singleComplex M2).d (-1) (K (-1) v) + K (-1 + 1) (C_M1.d (-1 + 1) v)
          have hK0 : K (-1 + 1) (C_M1.d (-1 + 1) v) =
              e2.symm (w.snd • iotaM12 (piM21 (cm1Obj0 v))) := by
            change K 0 (C_M1.d 0 v) = _
            dsimp only [K]; rw [dif_pos rfl]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, xCast_rfl]
            rw [C_M1_d0 v, cm1Obj1.apply_symm_apply]; rfl
          have _ : Subsingleton ((singleComplex M2).obj (-1)).carrier :=
            (singleComplex M2).zero_lt (-1) (by omega)
          rw [Subsingleton.elim (K (-1) v) 0, map_zero, zero_add, hK0]
          apply e2.injective
          rw [map_sub, e2.apply_symm_apply]
          have hv : cm1Obj0 v = (cm1Obj0 v).fst • (⟨1, 0⟩ : M2Carrier) +
              (cm1Obj0 v).snd • (xA3 • (⟨1, 0⟩ : M2Carrier)) := by
            apply M2Carrier.ext <;> simp
          have hv' : v = (cm1Obj0 v).fst • cm1Obj0.symm ⟨1, 0⟩ +
              (cm1Obj0 v).snd • (xA3 • cm1Obj0.symm ⟨1, 0⟩) := by
            apply cm1Obj0.injective
            rw [map_add, ← algebraMap_smul A3 (cm1Obj0 v).fst, map_smul, algebraMap_smul,
              ← algebraMap_smul A3 (cm1Obj0 v).snd, map_smul, algebraMap_smul, map_smul,
              cm1Obj0.apply_symm_apply]
            exact hv
          have hφv : e2 (φ.f 0 v) = ⟨w.fst * (cm1Obj0 v).fst,
              w.fst * (cm1Obj0 v).snd + w.snd * (cm1Obj0 v).fst⟩ := by
            conv_lhs => rw [hv']
            rw [map_add, map_add, linearMap_smul_k2 (φ.f 0), linearMap_smul_k2 (φ.f 0),
              linearEquiv_smul_k2 e2, linearEquiv_smul_k2 e2, map_smul, map_smul]
            apply M2Carrier.ext <;> (simp [w]; ring)
          have hFf : e2 (gM2.f 0 ((F_map f).f 0 (fM1.f 0 v))) = w.fst • cm1Obj0 v := by
            change e2 (gM2.f 0 (w.fst • (F_map iotaChain).f 0 (fM1.f 0 v))) = _
            rw [← algebraMap_smul A3 w.fst, map_smul, map_smul, algebraMap_smul, hcomp_iota]
          change e2 (gM2.f 0 ((F_map f).f 0 (fM1.f 0 v))) - e2 (φ.f 0 v) = _
          rw [hFf, hφv]
          apply M2Carrier.ext
          · simp [k2_add_self, iotaM12]
          · change w.fst * (cm1Obj0 v).snd + (w.fst * (cm1Obj0 v).snd + w.snd * (cm1Obj0 v).fst) =
              w.snd * (cm1Obj0 v).fst
            rw [← add_assoc, k2_add_self, zero_add]
        · have _ : Subsingleton ((singleComplex M2).obj (n + 1)).carrier := by
            by_cases hl : n + 1 < 0
            · exact (singleComplex M2).zero_lt (n + 1) hl
            · exact (singleComplex M2).zero_gt (n + 1) (by omega)
          exact Subsingleton.elim _ _
      -- Conjugate `hφ_eq` back from `C_M1 → M2` to `F(M1) → F(M2)`.
      have h1 := chainHomotopic_comp_right (chainHomotopic_comp_left (coneIn (ev _)) hφ_eq) gM1
      have hL : ChainHomotopic ((((coneIn (ev _)).comp gM2).comp (F_map f)).comp (fM1.comp gM1))
          (F_map f) := by
        refine chainHomotopic_trans
          (chainHomotopic_comp (chainHomotopic_comp_right hiM2g (F_map f)) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      have hR : ChainHomotopic ((((coneIn (ev _)).comp gM2).comp g).comp (fM1.comp gM1)) g := by
        refine chainHomotopic_trans
          (chainHomotopic_comp (chainHomotopic_comp_right hiM2g g) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      have h1' : ChainHomotopic ((((coneIn (ev _)).comp gM2).comp (F_map f)).comp (fM1.comp gM1))
          ((((coneIn (ev _)).comp gM2).comp g).comp (fM1.comp gM1)) := by
        dsimp only [φ] at h1
        simpa only [chainMap_comp_assoc] using h1
      exact chainHomotopic_trans (chainHomotopic_symm hL) (chainHomotopic_trans h1' hR)
  · -- Case `s ≠ 0`: both `Hom_{Kb}(M1, singleAt s M2)` and `Hom_{Kb}(C_M1, singleAt s M2)` are `0`!
    obtain ⟨gG, hgGi, hiGg⟩ := coneInHE_singleAt_M2 s
    have _ : (singleAt s M2).lo = s := rfl
    have _ : (singleAt s M2).hi = s := rfl
    have hzeroC : ∀ φ : ChainMap C_M1 (singleAt s M2), φ = ChainMap.zero C_M1 (singleAt s M2) := by
      intro φ
      refine ChainMap.ext fun n v => ?_
      by_cases hs1 : s = 1
      · subst hs1
        by_cases hn1 : n = 1
        · subst hn1
          have hv : ∃ w : (C_M1.obj 0).carrier, C_M1.d 0 w = v := by
            refine ⟨cm1Obj0.symm ⟨(cm1Obj1 v).val, 0⟩, ?_⟩
            rw [C_M1_d0, cm1Obj0.apply_symm_apply]
            apply cm1Obj1.injective
            rw [cm1Obj1.apply_symm_apply]; cases cm1Obj1 v; rfl
          rcases hv with ⟨w, rfl⟩
          have hc := φ.comm 0 w
          change (0 : ((singleAt 1 M2).obj 1).carrier) = φ.f 1 (C_M1.d 0 w) at hc
          exact hc.symm
        · have _ : Subsingleton ((singleAt 1 M2).obj n).carrier := by
            by_cases hl : n < 1
            · exact (singleAt 1 M2).zero_lt n hl
            · exact (singleAt 1 M2).zero_gt n (by omega)
          exact Subsingleton.elim _ _
      · by_cases hn : n = s
        · subst hn
          have _ : Subsingleton (C_M1.obj n).carrier := by
            by_cases hl : n < 0
            · exact C_M1.zero_lt n hl
            · exact C_M1.zero_gt n (by omega)
          rw [Subsingleton.elim v 0, map_zero]; rfl
        · have _ : Subsingleton ((singleAt s M2).obj n).carrier := by
            by_cases hl : n < s
            · exact (singleAt s M2).zero_lt n hl
            · exact (singleAt s M2).zero_gt n (by omega)
          exact Subsingleton.elim _ _
    refine ⟨fun f _ => chainHomotopic_of_eq (ChainMap.ext fun n x => ?_), fun g => ?_⟩
    · by_cases hn : n = 0
      · subst hn
        have _ : Subsingleton ((singleAt s M2).obj 0).carrier := by
          by_cases hl : 0 < s
          · exact (singleAt s M2).zero_lt 0 hl
          · exact (singleAt s M2).zero_gt 0 (by omega)
        exact Subsingleton.elim _ _
      · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
          by_cases hl : n < 0
          · exact (singleComplex M1).zero_lt n hl
          · exact (singleComplex M1).zero_gt n (by omega)
        rw [Subsingleton.elim x 0, map_zero, map_zero]
    · refine ⟨ChainMap.zero _ _, ?_⟩
      rw [F_map_zero]
      have h0 : (gG.comp g).comp fM1 = ChainMap.zero _ _ := hzeroC ((gG.comp g).comp fM1)
      have h1 : ChainHomotopic ((((coneIn (ev _)).comp gG).comp g).comp (fM1.comp gM1))
          (ChainMap.zero _ _) := by
        have e : ((((coneIn (ev _)).comp gG).comp g).comp (fM1.comp gM1)) =
            ((coneIn (ev _)).comp ((gG.comp g).comp fM1)).comp gM1 :=
          ChainMap.ext fun _ _ => rfl
        rw [e, h0, chainMap_comp_zero, chainMap_zero_comp]
        exact chainHomotopic_refl _
      have hR : ChainHomotopic ((((coneIn (ev _)).comp gG).comp g).comp (fM1.comp gM1)) g :=
        chainHomotopic_trans (chainHomotopic_comp (chainHomotopic_comp_right hiGg g) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      exact chainHomotopic_symm (chainHomotopic_trans (chainHomotopic_symm hR) h1)

/-- Pair `(M1, M3)`. -/
lemma isFF_M1_to_singleAt_M3 (s : ℤ) : IsFF (singleComplex M1) (singleAt s M3) := by
  obtain ⟨fM1, gM1, hgM1f, hfM1g, _, hfM1_0⟩ := F_singleM1_retract
  have _ : (singleComplex M1).lo = 0 := rfl
  have _ : (singleComplex M1).hi = 0 := rfl
  have _ : C_M1.lo = 0 := rfl
  have _ : C_M1.hi = 1 := rfl
  by_cases hs0 : s = 0
  · subst hs0
    refine isFF_congr_right (homotopyEquiv_symm (singleAt0_he M3)) ?_
    obtain ⟨gM3, hgM3i, hiM3g, hgM3_0⟩ := F_singleM3_coneIn_he
    have _ : (singleComplex M3).lo = 0 := rfl
    have _ : (singleComplex M3).hi = 0 := rfl
    let e3 : ((singleComplex M3).obj 0).carrier ≃ₗ[A3] A3 := singleObj0 M3
    have hcomp_iota : ∀ v : (C_M1.obj 0).carrier,
        e3 (gM3.f 0 ((F_map iota13Chain).f 0 (fM1.f 0 v))) =
          ⟨0, (cm1Obj0 v).fst, (cm1Obj0 v).snd⟩ := fun v => by
      obtain ⟨h2, hp, hr, hq1, hq2⟩ := hfM1_0 v
      have hp0 : ((F_map iota13Chain).f 0 (fM1.f 0 v)).1.p = 0 := by
        change homEMap iota13Chain 1 (fM1.f 0 v).1.p = 0; rw [hp, map_zero]
      have hr0 : ((F_map iota13Chain).f 0 (fM1.f 0 v)).1.r = 0 := by
        change homEMap iota13Chain (1 - 2) (fM1.f 0 v).1.r = 0; rw [hr, map_zero]
      have h20 : ((F_map iota13Chain).f 0 (fM1.f 0 v)).2 = 0 := by
        change iota13Chain.f 0 (fM1.f 0 v).2 = 0; rw [h2, map_zero]
      have hpair : (F_map iota13Chain).f 0 (fM1.f 0 v) =
          (((F_map iota13Chain).f 0 (fM1.f 0 v)).1, 0) := Prod.ext rfl h20
      rw [hpair]
      change singleObj0 M3 (gM3.f 0 (((F_map iota13Chain).f 0 (fM1.f 0 v)).1, 0)) = _
      rw [hgM3_0 _ hp0 hr0]
      have hq : ∀ (w : HomE (singleComplex M1) ((1 : ℤ) - 1)),
          (singleObj0 M3 (homE_eq (singleComplex M3) (by omega : (1 : ℤ) - 1 = 0)
            (homEMap iota13Chain ((1 : ℤ) - 1) w)).1.1).c2 =
          (singleObj0M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) w).1.1).val := by
        intro w
        rw [← homEMap_eq]
        change (singleObj0 M3 (iota13Chain.f 0
          (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) w).1.1)).c2 = _
        rw [iota13Chain_f0]; rfl
      apply A3.ext
      · rfl
      · change (singleObj0 M3 (homE_eq (singleComplex M3) (by omega : (1 : ℤ) - 1 = 0)
          (homEMap iota13Chain ((1 : ℤ) - 1) (fM1.f 0 v).1.q1)).1.1).c2 = (cm1Obj0 v).fst
        rw [hq, hq1]
      · change (singleObj0 M3 (homE_eq (singleComplex M3) (by omega : (1 : ℤ) - 1 = 0)
          (homEMap iota13Chain ((1 : ℤ) - 1) (fM1.f 0 v).1.q2)).1.1).c2 = (cm1Obj0 v).snd
        rw [hq, hq2]
    refine ⟨fun f hf => ?_, fun g => ?_⟩
    · let c : k2 := (e3 (f.f 0 (singleObj0M1.symm ⟨1⟩))).c2
      have hf_eq : f = iota13Chain.smul c := by
        refine ChainMap.ext fun n x => ?_
        by_cases hn : n = 0
        · subst hn
          apply e3.injective
          have hx : x = (singleObj0M1 x).val • singleObj0M1.symm ⟨1⟩ := by
            apply singleObj0M1.injective
            rw [← algebraMap_smul A3 (singleObj0M1 x).val, map_smul, algebraMap_smul,
              singleObj0M1.apply_symm_apply]
            apply M1Carrier.ext; simp
          have hxA : xA3 * e3 (f.f 0 (singleObj0M1.symm ⟨1⟩)) = 0 := by
            change xA3 • e3 (f.f 0 (singleObj0M1.symm ⟨1⟩)) = 0
            rw [← map_smul, ← map_smul]
            have hz : xA3 • singleObj0M1.symm ⟨1⟩ = 0 := by
              apply singleObj0M1.injective; rw [map_smul, map_zero, singleObj0M1.apply_symm_apply]
              apply M1Carrier.ext; simp
            rw [hz, map_zero, map_zero]
          have hc0 : (e3 (f.f 0 (singleObj0M1.symm ⟨1⟩))).c0 = 0 := by
            have := congrArg A3.c1 hxA; simpa using this
          have hc1 : (e3 (f.f 0 (singleObj0M1.symm ⟨1⟩))).c1 = 0 := by
            have := congrArg A3.c2 hxA; simpa using this
          conv_lhs => rw [hx]
          rw [← algebraMap_smul A3 (singleObj0M1 x).val, map_smul, map_smul, algebraMap_smul]
          change (singleObj0M1 x).val • e3 (f.f 0 (singleObj0M1.symm ⟨1⟩)) =
            e3 (c • iota13Chain.f 0 x)
          rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
          change (singleObj0M1 x).val • e3 (f.f 0 (singleObj0M1.symm ⟨1⟩)) =
            c • singleObj0 M3 (iota13Chain.f 0 x)
          rw [iota13Chain_f0]
          apply A3.ext
          · change (singleObj0M1 x).val * (e3 (f.f 0 (singleObj0M1.symm ⟨1⟩))).c0 = c * 0
            rw [hc0, mul_zero, mul_zero]
          · change (singleObj0M1 x).val * (e3 (f.f 0 (singleObj0M1.symm ⟨1⟩))).c1 = c * 0
            rw [hc1, mul_zero, mul_zero]
          · change (singleObj0M1 x).val * c = c * (singleObj0M1 x).val
            exact mul_comm _ _
        · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
            by_cases hl : n < 0
            · exact (singleComplex M1).zero_lt n hl
            · exact (singleComplex M1).zero_gt n (by omega)
          rw [Subsingleton.elim x 0, map_zero, map_zero]
      have hφ0 : ChainHomotopic ((gM3.comp (F_map f)).comp fM1) (ChainMap.zero _ _) :=
        chainHomotopic_trans (chainHomotopic_comp_right (chainHomotopic_comp_left gM3 hf) fM1)
          (chainHomotopic_of_eq (by rw [chainMap_comp_zero, chainMap_zero_comp]))
      rcases hφ0 with ⟨K, hK⟩
      let v0 : (C_M1.obj (-1 + 1)).carrier := cm1Obj0.symm ⟨0, 1⟩
      have h0 := hK (-1) v0
      change gM3.f (-1 + 1) ((F_map f).f (-1 + 1) (fM1.f (-1 + 1) v0)) - 0 =
        (singleComplex M3).d (-1) (K (-1) v0) + K (-1 + 1) (C_M1.d (-1 + 1) v0) at h0
      have hd0 : C_M1.d (-1 + 1) v0 = 0 := by
        change C_M1.d 0 (cm1Obj0.symm ⟨0, 1⟩) = 0
        rw [C_M1_d0, cm1Obj0.apply_symm_apply]
        have : piM21 ⟨0, 1⟩ = 0 := rfl
        rw [this, map_zero]
      have _ : Subsingleton ((singleComplex M3).obj (-1)).carrier :=
        (singleComplex M3).zero_lt (-1) (by omega)
      rw [sub_zero, hd0, map_zero, add_zero, Subsingleton.elim (K (-1) v0) 0, map_zero] at h0
      have hc0 : c = 0 := by
        have h1 := congrArg e3 h0
        rw [hf_eq, F_map_smul, map_zero] at h1
        change e3 (gM3.f 0 (c • (F_map iota13Chain).f 0 (fM1.f 0 v0))) = 0 at h1
        rw [← algebraMap_smul A3 c, map_smul, map_smul, algebraMap_smul, hcomp_iota,
          cm1Obj0.apply_symm_apply] at h1
        have := congrArg A3.c2 h1; simpa using this
      rw [hf_eq, hc0]
      exact chainHomotopic_of_eq (ChainMap.ext fun n x => zero_smul k2 _)
    · let φ : ChainMap C_M1 (singleComplex M3) := (gM3.comp g).comp fM1
      let w : A3 := e3 (φ.f 0 (cm1Obj0.symm ⟨1, 0⟩))
      have hwc0 : w.c0 = 0 := by
        have h0 : xA3sq * w = 0 := by
          change xA3sq • e3 (φ.f 0 (cm1Obj0.symm ⟨1, 0⟩)) = 0
          rw [← map_smul, ← map_smul]
          have hz : xA3sq • cm1Obj0.symm ⟨1, 0⟩ = 0 := by
            apply cm1Obj0.injective; rw [map_smul, map_zero, cm1Obj0.apply_symm_apply]
            apply M2Carrier.ext <;> simp
          rw [hz, map_zero, map_zero]
        have := congrArg A3.c2 h0; simpa using this
      let f : ChainMap (singleComplex M1) (singleComplex M3) := iota13Chain.smul w.c1
      refine ⟨f, ?_⟩
      have hφ_eq : ChainHomotopic ((gM3.comp (F_map f)).comp fM1) φ := by
        let K : ∀ n, (C_M1.obj (n + 1)).carrier →ₗ[A3] ((singleComplex M3).obj n).carrier :=
          fun n =>
          if h : n = 0 then
            (xCast (singleComplex M3) h.symm).comp
              (e3.symm.toLinearMap.comp
                ((w.c2 • iota13Lin).comp (cm1Obj1.toLinearMap.comp
                  (xCast C_M1 (by omega : n + 1 = 1)))))
          else 0
        refine ⟨K, fun n v => ?_⟩
        by_cases hn : n = -1
        · subst hn
          change gM3.f (-1 + 1) ((F_map f).f (-1 + 1) (fM1.f (-1 + 1) v)) - φ.f (-1 + 1) v =
            (singleComplex M3).d (-1) (K (-1) v) + K (-1 + 1) (C_M1.d (-1 + 1) v)
          have hK0 : K (-1 + 1) (C_M1.d (-1 + 1) v) =
              e3.symm (w.c2 • iota13Lin (piM21 (cm1Obj0 v))) := by
            change K 0 (C_M1.d 0 v) = _
            dsimp only [K]; rw [dif_pos rfl]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, xCast_rfl]
            rw [C_M1_d0 v, cm1Obj1.apply_symm_apply]; rfl
          have _ : Subsingleton ((singleComplex M3).obj (-1)).carrier :=
            (singleComplex M3).zero_lt (-1) (by omega)
          rw [Subsingleton.elim (K (-1) v) 0, map_zero, zero_add, hK0]
          apply e3.injective
          rw [map_sub, e3.apply_symm_apply]
          have hv : cm1Obj0 v = (cm1Obj0 v).fst • (⟨1, 0⟩ : M2Carrier) +
              (cm1Obj0 v).snd • (xA3 • (⟨1, 0⟩ : M2Carrier)) := by
            apply M2Carrier.ext <;> simp
          have hv' : v = (cm1Obj0 v).fst • cm1Obj0.symm ⟨1, 0⟩ +
              (cm1Obj0 v).snd • (xA3 • cm1Obj0.symm ⟨1, 0⟩) := by
            apply cm1Obj0.injective
            rw [map_add, ← algebraMap_smul A3 (cm1Obj0 v).fst, map_smul, algebraMap_smul,
              ← algebraMap_smul A3 (cm1Obj0 v).snd, map_smul, algebraMap_smul, map_smul,
              cm1Obj0.apply_symm_apply]
            exact hv
          have hφv : e3 (φ.f 0 v) = ⟨0, w.c1 * (cm1Obj0 v).fst,
              w.c1 * (cm1Obj0 v).snd + w.c2 * (cm1Obj0 v).fst⟩ := by
            conv_lhs => rw [hv']
            rw [map_add, map_add, linearMap_smul_k2 (φ.f 0), linearMap_smul_k2 (φ.f 0),
              linearEquiv_smul_k2 e3, linearEquiv_smul_k2 e3, map_smul, map_smul]
            apply A3.ext
            · simp [w, hwc0]
            · simp [w, hwc0]; ring
            · simp [w]; ring
          have hFf : e3 (gM3.f 0 ((F_map f).f 0 (fM1.f 0 v))) =
              w.c1 • (⟨0, (cm1Obj0 v).fst, (cm1Obj0 v).snd⟩ : A3) := by
            change e3 (gM3.f 0 (w.c1 • (F_map iota13Chain).f 0 (fM1.f 0 v))) = _
            rw [← algebraMap_smul A3 w.c1, map_smul, map_smul, algebraMap_smul, hcomp_iota]
          change e3 (gM3.f 0 ((F_map f).f 0 (fM1.f 0 v))) - e3 (φ.f 0 v) = _
          rw [hFf, hφv]
          apply A3.ext
          · simp [iota13Lin]
          · simp [iota13Lin, k2_add_self]
          · change w.c1 * (cm1Obj0 v).snd + (w.c1 * (cm1Obj0 v).snd + w.c2 * (cm1Obj0 v).fst) =
              w.c2 * (cm1Obj0 v).fst
            rw [← add_assoc, k2_add_self, zero_add]
        · have _ : Subsingleton ((singleComplex M3).obj (n + 1)).carrier := by
            by_cases hl : n + 1 < 0
            · exact (singleComplex M3).zero_lt (n + 1) hl
            · exact (singleComplex M3).zero_gt (n + 1) (by omega)
          exact Subsingleton.elim _ _
      have h1 := chainHomotopic_comp_right (chainHomotopic_comp_left (coneIn (ev _)) hφ_eq) gM1
      have hL : ChainHomotopic ((((coneIn (ev _)).comp gM3).comp (F_map f)).comp (fM1.comp gM1))
          (F_map f) :=
        chainHomotopic_trans (chainHomotopic_comp (chainHomotopic_comp_right hiM3g (F_map f)) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      have hR : ChainHomotopic ((((coneIn (ev _)).comp gM3).comp g).comp (fM1.comp gM1)) g :=
        chainHomotopic_trans (chainHomotopic_comp (chainHomotopic_comp_right hiM3g g) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      have h1' : ChainHomotopic ((((coneIn (ev _)).comp gM3).comp (F_map f)).comp (fM1.comp gM1))
          ((((coneIn (ev _)).comp gM3).comp g).comp (fM1.comp gM1)) := by
        dsimp only [φ] at h1
        simpa only [chainMap_comp_assoc] using h1
      exact chainHomotopic_trans (chainHomotopic_symm hL) (chainHomotopic_trans h1' hR)
  · obtain ⟨gG, hgGi, hiGg⟩ := coneInHE_singleAt_M3 s
    have _ : (singleAt s M3).lo = s := rfl
    have _ : (singleAt s M3).hi = s := rfl
    have hzeroC : ∀ φ : ChainMap C_M1 (singleAt s M3), φ = ChainMap.zero C_M1 (singleAt s M3) := by
      intro φ
      refine ChainMap.ext fun n v => ?_
      by_cases hs1 : s = 1
      · subst hs1
        by_cases hn1 : n = 1
        · subst hn1
          have hv : ∃ w : (C_M1.obj 0).carrier, C_M1.d 0 w = v := by
            refine ⟨cm1Obj0.symm ⟨(cm1Obj1 v).val, 0⟩, ?_⟩
            rw [C_M1_d0, cm1Obj0.apply_symm_apply]
            apply cm1Obj1.injective
            rw [cm1Obj1.apply_symm_apply]; cases cm1Obj1 v; rfl
          rcases hv with ⟨w, rfl⟩
          have hc := φ.comm 0 w
          change (0 : ((singleAt 1 M3).obj 1).carrier) = φ.f 1 (C_M1.d 0 w) at hc
          exact hc.symm
        · have _ : Subsingleton ((singleAt 1 M3).obj n).carrier := by
            by_cases hl : n < 1
            · exact (singleAt 1 M3).zero_lt n hl
            · exact (singleAt 1 M3).zero_gt n (by omega)
          exact Subsingleton.elim _ _
      · by_cases hn : n = s
        · subst hn
          have _ : Subsingleton (C_M1.obj n).carrier := by
            by_cases hl : n < 0
            · exact C_M1.zero_lt n hl
            · exact C_M1.zero_gt n (by omega)
          rw [Subsingleton.elim v 0, map_zero]; rfl
        · have _ : Subsingleton ((singleAt s M3).obj n).carrier := by
            by_cases hl : n < s
            · exact (singleAt s M3).zero_lt n hl
            · exact (singleAt s M3).zero_gt n (by omega)
          exact Subsingleton.elim _ _
    refine ⟨fun f _ => chainHomotopic_of_eq (ChainMap.ext fun n x => ?_), fun g => ?_⟩
    · by_cases hn : n = 0
      · subst hn
        have _ : Subsingleton ((singleAt s M3).obj 0).carrier := by
          by_cases hl : 0 < s
          · exact (singleAt s M3).zero_lt 0 hl
          · exact (singleAt s M3).zero_gt 0 (by omega)
        exact Subsingleton.elim _ _
      · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
          by_cases hl : n < 0
          · exact (singleComplex M1).zero_lt n hl
          · exact (singleComplex M1).zero_gt n (by omega)
        rw [Subsingleton.elim x 0, map_zero, map_zero]
    · refine ⟨ChainMap.zero _ _, ?_⟩
      rw [F_map_zero]
      have h0 : (gG.comp g).comp fM1 = ChainMap.zero _ _ := hzeroC ((gG.comp g).comp fM1)
      have h1 : ChainHomotopic ((((coneIn (ev _)).comp gG).comp g).comp (fM1.comp gM1))
          (ChainMap.zero _ _) := by
        have e : ((((coneIn (ev _)).comp gG).comp g).comp (fM1.comp gM1)) =
            ((coneIn (ev _)).comp ((gG.comp g).comp fM1)).comp gM1 :=
          ChainMap.ext fun _ _ => rfl
        rw [e, h0, chainMap_comp_zero, chainMap_zero_comp]
        exact chainHomotopic_refl _
      have hR : ChainHomotopic ((((coneIn (ev _)).comp gG).comp g).comp (fM1.comp gM1)) g :=
        chainHomotopic_trans (chainHomotopic_comp (chainHomotopic_comp_right hiGg g) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      exact chainHomotopic_symm (chainHomotopic_trans (chainHomotopic_symm hR) h1)

lemma F_map_he {X Y : BComplex k2 A3} (H : HomotopyEquiv X Y) :
    HomotopyEquiv (F_obj X) (F_obj Y) := by
  rcases H with ⟨f, g, h1, h2⟩
  refine ⟨F_map f, F_map g, ?_, ?_⟩
  · rw [← F_map_comp]
    exact chainHomotopic_trans (F_map_homotopic h1) (chainHomotopic_of_eq (F_map_id X))
  · rw [← F_map_comp]
    exact chainHomotopic_trans (F_map_homotopic h2) (chainHomotopic_of_eq (F_map_id Y))

lemma F_shiftObjNeg_he (X : BComplex k2 A3) :
    HomotopyEquiv (F_obj (shiftObjNeg X)) (shiftObjNeg (F_obj X)) := by
  have h1 : HomotopyEquiv (shiftObj (F_obj (shiftObjNeg X))) (F_obj X) :=
    homotopyEquiv_trans
      ⟨F_shiftIsoInv (shiftObjNeg X), F_shiftIso (shiftObjNeg X),
        chainHomotopic_of_eq (F_shiftIso_right _), chainHomotopic_of_eq (F_shiftIso_left _)⟩
      (F_map_he (shiftShiftNeg_he X))
  exact homotopyEquiv_trans (homotopyEquiv_symm (shiftNegShift_he _)) (shiftNeg_he h1)

/-- 9th pair `(M1, M1)`. -/
lemma isFF_M1_to_singleAt_M1 (s : ℤ) : IsFF (singleComplex M1) (singleAt s M1) := by
  obtain ⟨fM1, gM1, hgM1f, hfM1g, _, _⟩ := F_singleM1_retract
  have _ : (singleComplex M1).lo = 0 := rfl
  have _ : (singleComplex M1).hi = 0 := rfl
  have _ : C_M1.lo = 0 := rfl
  have _ : C_M1.hi = 1 := rfl
  by_cases hs0 : s = 0
  · subst hs0
    refine isFF_congr_right (homotopyEquiv_symm (singleAt0_he M1)) ?_
    refine ⟨fun f hf => ?_, fun g => ?_⟩
    · let c : k2 := (singleObj0M1 (f.f 0 (singleObj0M1.symm ⟨1⟩))).val
      have hf_eq : f = (ChainMap.id (singleComplex M1)).smul c := by
        refine ChainMap.ext fun n x => ?_
        by_cases hn : n = 0
        · subst hn
          apply singleObj0M1.injective
          have hx : x = (singleObj0M1 x).val • singleObj0M1.symm ⟨1⟩ := by
            apply singleObj0M1.injective
            rw [← algebraMap_smul A3 (singleObj0M1 x).val, map_smul, algebraMap_smul,
              singleObj0M1.apply_symm_apply]
            apply M1Carrier.ext; simp
          conv_lhs => rw [hx]
          rw [← algebraMap_smul A3 (singleObj0M1 x).val, map_smul, map_smul, algebraMap_smul]
          change (singleObj0M1 x).val • singleObj0M1 (f.f 0 (singleObj0M1.symm ⟨1⟩)) =
            singleObj0M1 (c • x)
          rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
          apply M1Carrier.ext; simp [c, mul_comm]
        · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
            by_cases hl : n < 0
            · exact (singleComplex M1).zero_lt n hl
            · exact (singleComplex M1).zero_gt n (by omega)
          rw [Subsingleton.elim x 0, map_zero, map_zero]
      have hφ0 : ChainHomotopic ((gM1.comp (F_map f)).comp fM1) (ChainMap.zero _ _) :=
        chainHomotopic_trans (chainHomotopic_comp_right (chainHomotopic_comp_left gM1 hf) fM1)
          (chainHomotopic_of_eq (by rw [chainMap_comp_zero, chainMap_zero_comp]))
      have hφ_id : (gM1.comp (F_map f)).comp fM1 = (ChainMap.id C_M1).smul c := by
        rw [hf_eq, F_map_smul, F_map_id]
        refine ChainMap.ext fun n v => ?_
        change gM1.f n (c • fM1.f n v) = c • v
        rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul]
        have h := congrArg (fun (m : ChainMap C_M1 C_M1) => m.f n v) hgM1f
        change gM1.f n (fM1.f n v) = v at h
        rw [h]
      rw [hφ_id] at hφ0
      rcases hφ0 with ⟨K, hK⟩
      let v0 : (C_M1.obj (-1 + 1)).carrier := cm1Obj0.symm ⟨0, 1⟩
      have h0 := hK (-1) v0
      change c • v0 - 0 = C_M1.d (-1) (K (-1) v0) + K (-1 + 1) (C_M1.d (-1 + 1) v0) at h0
      have hd0 : C_M1.d (-1 + 1) v0 = 0 := by
        change C_M1.d 0 (cm1Obj0.symm ⟨0, 1⟩) = 0
        rw [C_M1_d0, cm1Obj0.apply_symm_apply]
        have : piM21 ⟨0, 1⟩ = 0 := rfl
        rw [this, map_zero]
      have _ : Subsingleton (C_M1.obj (-1)).carrier := C_M1.zero_lt (-1) (by omega)
      rw [sub_zero, hd0, map_zero, add_zero, Subsingleton.elim (K (-1) v0) 0, map_zero] at h0
      have hc0 : c = 0 := by
        have h1 := congrArg cm1Obj0 h0
        rw [← algebraMap_smul A3 c, map_smul, algebraMap_smul, map_zero,
          cm1Obj0.apply_symm_apply] at h1
        have := congrArg M2Carrier.snd h1; simpa using this
      rw [hf_eq, hc0]
      exact chainHomotopic_of_eq (ChainMap.ext fun _ _ => zero_smul k2 _)
    · let φ : ChainMap C_M1 C_M1 := (gM1.comp g).comp fM1
      let w : M2Carrier := cm1Obj0 (φ.f 0 (cm1Obj0.symm ⟨1, 0⟩))
      let f : ChainMap (singleComplex M1) (singleComplex M1) :=
        (ChainMap.id (singleComplex M1)).smul w.fst
      refine ⟨f, ?_⟩
      have hφ_id : (gM1.comp (F_map f)).comp fM1 = (ChainMap.id C_M1).smul w.fst := by
        dsimp only [f]
        rw [F_map_smul, F_map_id]
        refine ChainMap.ext fun n v => ?_
        change gM1.f n (w.fst • fM1.f n v) = w.fst • v
        rw [← algebraMap_smul A3 w.fst, map_smul, algebraMap_smul]
        have h := congrArg (fun (m : ChainMap C_M1 C_M1) => m.f n v) hgM1f
        change gM1.f n (fM1.f n v) = v at h
        rw [h]
      have hφ0 : ∀ v : (C_M1.obj 0).carrier,
          cm1Obj0 (φ.f 0 v) = ⟨w.fst * (cm1Obj0 v).fst,
            w.fst * (cm1Obj0 v).snd + w.snd * (cm1Obj0 v).fst⟩ := fun v => by
        have hv : cm1Obj0 v = (cm1Obj0 v).fst • (⟨1, 0⟩ : M2Carrier) +
            (cm1Obj0 v).snd • (xA3 • (⟨1, 0⟩ : M2Carrier)) := by
          apply M2Carrier.ext <;> simp
        have hv' : v = (cm1Obj0 v).fst • cm1Obj0.symm ⟨1, 0⟩ +
            (cm1Obj0 v).snd • (xA3 • cm1Obj0.symm ⟨1, 0⟩) := by
          apply cm1Obj0.injective
          rw [map_add, ← algebraMap_smul A3 (cm1Obj0 v).fst, map_smul, algebraMap_smul,
            ← algebraMap_smul A3 (cm1Obj0 v).snd, map_smul, algebraMap_smul, map_smul,
            cm1Obj0.apply_symm_apply]
          exact hv
        conv_lhs => rw [hv']
        rw [map_add, map_add, linearMap_smul_k2 (φ.f 0), linearMap_smul_k2 (φ.f 0),
          linearEquiv_smul_k2 cm1Obj0, linearEquiv_smul_k2 cm1Obj0,
          map_smul, map_smul]
        apply M2Carrier.ext <;> (simp [w]; ring)
      have hφ1 : ∀ u : (C_M1.obj 1).carrier, φ.f 1 u = w.fst • u := fun u => by
        let v : (C_M1.obj 0).carrier := cm1Obj0.symm ⟨(cm1Obj1 u).val, 0⟩
        have hdv : C_M1.d 0 v = u := by
          rw [C_M1_d0, cm1Obj0.apply_symm_apply]
          apply cm1Obj1.injective
          rw [cm1Obj1.apply_symm_apply]; cases cm1Obj1 u; rfl
        have hφc : C_M1.d 0 (φ.f 0 v) = φ.f 1 (C_M1.d 0 v) := φ.comm 0 v
        rw [← hdv, ← hφc]
        apply cm1Obj1.injective
        rw [C_M1_d0, cm1Obj1.apply_symm_apply, ← algebraMap_smul A3 w.fst, map_smul,
          algebraMap_smul, hφ0 v, hdv]
        apply M1Carrier.ext
        change w.fst * (cm1Obj0 (cm1Obj0.symm ⟨(cm1Obj1 u).val, 0⟩)).fst = w.fst * (cm1Obj1 u).val
        rw [cm1Obj0.apply_symm_apply]
      have hφ_eq : ChainHomotopic ((gM1.comp (F_map f)).comp fM1) φ := by
        rw [hφ_id]
        let K : ∀ n, (C_M1.obj (n + 1)).carrier →ₗ[A3] (C_M1.obj n).carrier := fun n =>
          if h : n = 0 then
            (xCast C_M1 h.symm).comp
              (cm1Obj0.symm.toLinearMap.comp
                ((w.snd • iotaM12).comp (cm1Obj1.toLinearMap.comp
                  (xCast C_M1 (by omega : n + 1 = 1)))))
          else 0
        refine ⟨K, fun n v => ?_⟩
        by_cases hn : n = -1
        · subst hn
          change w.fst • v - φ.f (-1 + 1) v =
            C_M1.d (-1) (K (-1) v) + K (-1 + 1) (C_M1.d (-1 + 1) v)
          have hK0 : K (-1 + 1) (C_M1.d (-1 + 1) v) =
              cm1Obj0.symm (w.snd • iotaM12 (piM21 (cm1Obj0 v))) := by
            change K 0 (C_M1.d 0 v) = _
            dsimp only [K]; rw [dif_pos rfl]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, xCast_rfl]
            rw [C_M1_d0 v, cm1Obj1.apply_symm_apply]; rfl
          have _ : Subsingleton (C_M1.obj (-1)).carrier := C_M1.zero_lt (-1) (by omega)
          rw [Subsingleton.elim (K (-1) v) 0, map_zero, zero_add, hK0]
          apply cm1Obj0.injective
          rw [map_sub, ← algebraMap_smul A3 w.fst, map_smul, algebraMap_smul,
            cm1Obj0.apply_symm_apply]
          change w.fst • cm1Obj0 v - cm1Obj0 (φ.f 0 v) = _
          rw [hφ0 v]
          apply M2Carrier.ext
          · simp [k2_add_self, iotaM12]
          · change w.fst * (cm1Obj0 v).snd + (w.fst * (cm1Obj0 v).snd + w.snd * (cm1Obj0 v).fst) =
              w.snd * (cm1Obj0 v).fst
            rw [← add_assoc, k2_add_self, zero_add]
        · by_cases hn0 : n = 0
          · subst hn0
            let v1 : (C_M1.obj 1).carrier := v
            let d0 : (C_M1.obj 1).carrier := C_M1.d 0 (K 0 v)
            let k1 : (C_M1.obj 1).carrier := K (0 + 1) (C_M1.d (0 + 1) v)
            change w.fst • v1 - φ.f 1 v1 = d0 + k1
            rw [hφ1 v1, sub_self]
            have hK0 : K 0 v = cm1Obj0.symm (w.snd • iotaM12 (cm1Obj1 v1)) := by
              dsimp only [K]; rw [dif_pos rfl]; rfl
            have hK1 : k1 = 0 := by dsimp only [k1, K]; rw [dif_neg (by omega)]; rfl
            have hd0 : d0 = 0 := by
              change C_M1.d 0 (K 0 v) = 0
              rw [hK0, C_M1_d0, cm1Obj0.apply_symm_apply]
              have hpi : piM21 (w.snd • iotaM12 (cm1Obj1 v1)) = 0 := by
                apply M1Carrier.ext; rfl
              rw [hpi, map_zero]
            rw [hd0, hK1, add_zero]
          · have _ : Subsingleton (C_M1.obj (n + 1)).carrier := by
              by_cases hl : n + 1 < 0
              · exact C_M1.zero_lt (n + 1) hl
              · exact C_M1.zero_gt (n + 1) (by omega)
            exact Subsingleton.elim _ _
      have h1 := chainHomotopic_comp_right (chainHomotopic_comp_left fM1 hφ_eq) gM1
      have hL : ChainHomotopic (((fM1.comp gM1).comp (F_map f)).comp (fM1.comp gM1)) (F_map f) :=
        chainHomotopic_trans (chainHomotopic_comp (chainHomotopic_comp_right hfM1g (F_map f)) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      have hR : ChainHomotopic (((fM1.comp gM1).comp g).comp (fM1.comp gM1)) g :=
        chainHomotopic_trans (chainHomotopic_comp (chainHomotopic_comp_right hfM1g g) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      have h1' : ChainHomotopic (((fM1.comp gM1).comp (F_map f)).comp (fM1.comp gM1))
          (((fM1.comp gM1).comp g).comp (fM1.comp gM1)) := by
        dsimp only [φ] at h1
        simpa only [chainMap_comp_assoc] using h1
      exact chainHomotopic_trans (chainHomotopic_symm hL) (chainHomotopic_trans h1' hR)
  · -- Case `s ≠ 0`: `Hom_{Kb}(M1, singleAt s M1) = 0`, every `g : F(M1) → F(singleAt s M1)` is 0.
    have _ : (singleAt s M1).lo = s := rfl
    have _ : (singleAt s M1).hi = s := rfl
    have hF_rep : ∃ (T : BComplex k2 A3), HomotopyEquiv (F_obj (singleAt s M1)) T ∧
        (∀ φ : ChainMap C_M1 T, ChainHomotopic φ (ChainMap.zero C_M1 T)) := by
      by_cases hs1 : s = 1
      · subst hs1
        have hS1 : HomotopyEquiv (singleAt 1 M1) (shiftObjNeg (singleComplex M1)) :=
          homotopyEquiv_trans (singleAt_succ_he_shiftNeg 0 M1) (shiftNeg_he (singleAt0_he M1))
        have hF1 : HomotopyEquiv (F_obj (singleAt 1 M1)) (shiftObjNeg C_M1) :=
          homotopyEquiv_trans (F_map_he hS1)
            (homotopyEquiv_trans (F_shiftObjNeg_he (singleComplex M1))
              (shiftNeg_he (homotopyEquiv_symm F_singleM1_he)))
        refine ⟨shiftObjNeg C_M1, hF1, fun φ => chainHomotopic_of_eq (ChainMap.ext fun n v => ?_)⟩
        have _ : (shiftObjNeg C_M1).lo = 1 := rfl
        have _ : (shiftObjNeg C_M1).hi = 2 := rfl
        by_cases hn1 : n = 1
        · subst hn1
          have hv : ∃ w : (C_M1.obj 0).carrier, C_M1.d 0 w = v := by
            refine ⟨cm1Obj0.symm ⟨(cm1Obj1 v).val, 0⟩, ?_⟩
            rw [C_M1_d0, cm1Obj0.apply_symm_apply]
            apply cm1Obj1.injective
            rw [cm1Obj1.apply_symm_apply]; cases cm1Obj1 v; rfl
          rcases hv with ⟨w, rfl⟩
          have hc := φ.comm 0 w
          have _ : Subsingleton ((shiftObjNeg C_M1).obj 0).carrier :=
            (shiftObjNeg C_M1).zero_lt 0 (by omega)
          rw [Subsingleton.elim (φ.f 0 w) 0, map_zero] at hc
          exact hc.symm
        · by_cases hlt : n < 1
          · have _ : Subsingleton ((shiftObjNeg C_M1).obj n).carrier :=
              (shiftObjNeg C_M1).zero_lt n hlt
            exact Subsingleton.elim _ _
          · have _ : Subsingleton (C_M1.obj n).carrier := C_M1.zero_gt n (by omega)
            rw [Subsingleton.elim v 0, map_zero, map_zero]
      · by_cases hsm1 : s = -1
        · subst hsm1
          have hSm1 : HomotopyEquiv (singleAt (-1) M1) (shiftObj (singleComplex M1)) :=
            homotopyEquiv_trans
              (homotopyEquiv_symm (shiftSingleAt_he 0 M1))
              (by
                rcases singleAt0_he M1 with ⟨u, v, huv, hvu⟩
                exact ⟨shiftMap u, shiftMap v,
                  chainHomotopic_shiftMap_iff.mpr huv, chainHomotopic_shiftMap_iff.mpr hvu⟩)
          have hFm1 : HomotopyEquiv (F_obj (singleAt (-1) M1)) (shiftObj C_M1) :=
            homotopyEquiv_trans (F_map_he hSm1)
              (homotopyEquiv_trans
                ⟨F_shiftIso _, F_shiftIsoInv _,
                  chainHomotopic_of_eq (F_shiftIso_left _),
                  chainHomotopic_of_eq (F_shiftIso_right _)⟩
                (by
                  rcases homotopyEquiv_symm F_singleM1_he with ⟨u, v, huv, hvu⟩
                  exact ⟨shiftMap u, shiftMap v,
                    chainHomotopic_shiftMap_iff.mpr huv, chainHomotopic_shiftMap_iff.mpr hvu⟩))
          refine ⟨shiftObj C_M1, hFm1, fun φ => ?_⟩
          have _ : (shiftObj C_M1).lo = -1 := rfl
          have _ : (shiftObj C_M1).hi = 0 := rfl
          let c : k2 := (cm1Obj1 (φ.f 0 (cm1Obj0.symm ⟨1, 0⟩))).val
          let K : ∀ n, (C_M1.obj (n + 1)).carrier →ₗ[A3] ((shiftObj C_M1).obj n).carrier :=
            fun n =>
              if h : n = -1 then
                (xCast (shiftObj C_M1) h.symm).comp
                  ((c • LinearMap.id).comp (xCast C_M1 (by omega : n + 1 = 0)))
              else 0
          refine ⟨K, fun n v => ?_⟩
          by_cases hn : n = -1
          · subst hn
            let v0 : (C_M1.obj 0).carrier := v
            let φ0 : (C_M1.obj 0).carrier →ₗ[A3] (C_M1.obj 1).carrier := φ.f 0
            let km1 : (C_M1.obj 0).carrier := K (-1) v
            let dkm1 : (C_M1.obj 1).carrier := C_M1.d 0 km1
            let k0 : (C_M1.obj 1).carrier := K (-1 + 1) (C_M1.d (-1 + 1) v)
            change φ0 v0 - 0 = -dkm1 + k0
            have hK0 : k0 = 0 := by dsimp only [k0, K]; rw [dif_neg (by omega)]; rfl
            have hKm1 : km1 = c • v0 := by dsimp only [km1, v0, K]; rw [dif_pos rfl]; rfl
            have hdkm1 : dkm1 = c • cm1Obj1.symm (piM21 (cm1Obj0 v0)) := by
              change C_M1.d 0 km1 = _
              rw [hKm1, linearMap_smul_k2 (C_M1.d 0), C_M1_d0 v0]
            rw [sub_zero, hK0, add_zero, modA3_neg_eq dkm1, hdkm1]
            apply cm1Obj1.injective
            rw [linearEquiv_smul_k2 cm1Obj1, cm1Obj1.apply_symm_apply]
            have hv : cm1Obj0 v0 = (cm1Obj0 v0).fst • (⟨1, 0⟩ : M2Carrier) +
                (cm1Obj0 v0).snd • (xA3 • (⟨1, 0⟩ : M2Carrier)) := by
              apply M2Carrier.ext <;> simp
            have hv' : v0 = (cm1Obj0 v0).fst • cm1Obj0.symm ⟨1, 0⟩ +
                (cm1Obj0 v0).snd • (xA3 • cm1Obj0.symm ⟨1, 0⟩) := by
              apply cm1Obj0.injective
              rw [map_add, ← algebraMap_smul A3 (cm1Obj0 v0).fst, map_smul, algebraMap_smul,
                ← algebraMap_smul A3 (cm1Obj0 v0).snd, map_smul, algebraMap_smul, map_smul,
                cm1Obj0.apply_symm_apply]
              exact hv
            conv_lhs => rw [hv']
            rw [map_add, map_add, linearMap_smul_k2 φ0, linearMap_smul_k2 φ0,
              linearEquiv_smul_k2 cm1Obj1, linearEquiv_smul_k2 cm1Obj1,
              map_smul, map_smul]
            have hz : xA3 • cm1Obj1 (φ0 (cm1Obj0.symm ⟨1, 0⟩)) = 0 := by
              apply M1Carrier.ext; simp
            rw [hz, smul_zero, add_zero]
            apply M1Carrier.ext
            change (cm1Obj0 v0).fst * (cm1Obj1 (φ0 (cm1Obj0.symm ⟨1, 0⟩))).val =
              c * (cm1Obj0 v0).fst
            rw [mul_comm]; rfl
          · by_cases hlt : n + 1 < 0
            · have _ : Subsingleton (C_M1.obj (n + 1)).carrier := C_M1.zero_lt (n + 1) hlt
              rw [Subsingleton.elim v 0]; simp only [map_zero, sub_zero, add_zero]
            · have _ : Subsingleton ((shiftObj C_M1).obj (n + 1)).carrier :=
                (shiftObj C_M1).zero_gt (n + 1) (by omega)
              exact Subsingleton.elim _ _
        · -- `|s| ≥ 2`: shift `C_M1` by `s` — disjoint support from `{0, 1}`!
          have hsupp : ∀ k : ℤ, ∃ T : BComplex k2 A3,
              HomotopyEquiv (F_obj (singleAt k M1)) T ∧ T.lo = k ∧ T.hi = k + 1 := by
            intro k
            refine Int.induction_on k
              ⟨C_M1, homotopyEquiv_symm F_singleM1_he, rfl, rfl⟩
              (fun m ⟨T, hT, hlo, hhi⟩ => ?_)
              (fun m ⟨T, hT, hlo, hhi⟩ => ?_)
            · -- `m + 1`: use `shiftObjNeg T`
              refine ⟨shiftObjNeg T,
                homotopyEquiv_trans (F_map_he (singleAt_succ_he_shiftNeg ↑m M1))
                  (homotopyEquiv_trans (F_shiftObjNeg_he _) (shiftNeg_he hT)),
                by change T.lo + 1 = ↑m + 1; omega, by change T.hi + 1 = ↑m + 1 + 1; omega⟩
            · -- `-m - 1`: use `shiftObj T`
              have hS : HomotopyEquiv (singleAt (-↑m - 1) M1) (shiftObj (singleAt (-↑m) M1)) :=
                homotopyEquiv_symm (shiftSingleAt_he (-↑m) M1)
              refine ⟨shiftObj T, homotopyEquiv_trans (F_map_he hS)
                (homotopyEquiv_trans
                  ⟨F_shiftIso _, F_shiftIsoInv _,
                    chainHomotopic_of_eq (F_shiftIso_left _),
                    chainHomotopic_of_eq (F_shiftIso_right _)⟩
                  (by
                    rcases hT with ⟨u, v, huv, hvu⟩
                    exact ⟨shiftMap u, shiftMap v,
                      chainHomotopic_shiftMap_iff.mpr huv, chainHomotopic_shiftMap_iff.mpr hvu⟩)),
                by change T.lo - 1 = -↑m - 1; omega, by change T.hi - 1 = -↑m - 1 + 1; omega⟩
          obtain ⟨T, hT, hTlo, hThi⟩ := hsupp s
          refine ⟨T, hT, fun φ => chainHomotopic_of_eq (ChainMap.ext fun n v => ?_)⟩
          by_cases hC : 0 ≤ n ∧ n ≤ 1
          · have _ : Subsingleton (T.obj n).carrier := by
              by_cases hl : n < T.lo
              · exact T.zero_lt n hl
              · exact T.zero_gt n (by omega)
            exact Subsingleton.elim _ _
          · have _ : Subsingleton (C_M1.obj n).carrier := by
              by_cases hl : n < 0
              · exact C_M1.zero_lt n hl
              · exact C_M1.zero_gt n (by omega)
            rw [Subsingleton.elim v 0, map_zero, map_zero]
    obtain ⟨T, ⟨uT, vT, hvTu, huTv⟩, hT0⟩ := hF_rep
    refine ⟨fun f _ => chainHomotopic_of_eq (ChainMap.ext fun n x => ?_), fun g => ?_⟩
    · by_cases hn : n = 0
      · subst hn
        have _ : Subsingleton ((singleAt s M1).obj 0).carrier := by
          by_cases hl : 0 < s
          · exact (singleAt s M1).zero_lt 0 hl
          · exact (singleAt s M1).zero_gt 0 (by omega)
        exact Subsingleton.elim _ _
      · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
          by_cases hl : n < 0
          · exact (singleComplex M1).zero_lt n hl
          · exact (singleComplex M1).zero_gt n (by omega)
        rw [Subsingleton.elim x 0, map_zero, map_zero]
    · refine ⟨ChainMap.zero _ _, ?_⟩
      rw [F_map_zero]
      have h0 : ChainHomotopic ((uT.comp g).comp fM1) (ChainMap.zero _ _) :=
        hT0 ((uT.comp g).comp fM1)
      have h1 : ChainHomotopic (((vT.comp uT).comp g).comp (fM1.comp gM1)) (ChainMap.zero _ _) := by
        have e : (((vT.comp uT).comp g).comp (fM1.comp gM1)) =
            (vT.comp ((uT.comp g).comp fM1)).comp gM1 := ChainMap.ext fun _ _ => rfl
        rw [e]
        exact chainHomotopic_trans
          (chainHomotopic_comp_right (chainHomotopic_comp_left vT h0) gM1)
          (chainHomotopic_of_eq (by rw [chainMap_comp_zero, chainMap_zero_comp]))
      have hR : ChainHomotopic (((vT.comp uT).comp g).comp (fM1.comp gM1)) g :=
        chainHomotopic_trans (chainHomotopic_comp (chainHomotopic_comp_right hvTu g) hfM1g)
          (chainHomotopic_of_eq (by rw [chainMap_id_comp, chainMap_comp_id]))
      exact chainHomotopic_symm (chainHomotopic_trans (chainHomotopic_symm hR) h1)

/-- All 9 generator pairs `(G1, G2) ∈ {M1, M2, M3}²` at all shifts `r, s : ℤ`! -/
lemma isFF_generators (r s : ℤ) (G1 G2 : FinMod k2 A3)
    (h1 : G1 = M1 ∨ G1 = M2 ∨ G1 = M3) (h2 : G2 = M1 ∨ G2 = M2 ∨ G2 = M3) :
    IsFF (singleAt r G1) (singleAt s G2) := by
  rcases h1 with rfl | rfl | rfl
  · rcases h2 with rfl | rfl | rfl
    · have h := (isFF_singleAt_shift 0 (s - r) r M1 M1).mpr
        (isFF_congr_left (homotopyEquiv_symm (singleAt0_he M1)) (isFF_M1_to_singleAt_M1 (s - r)))
      have hr : 0 + r = r := zero_add r
      have hs : s - r + r = s := sub_add_cancel s r
      exact hr ▸ hs ▸ h
    · have h := (isFF_singleAt_shift 0 (s - r) r M1 M2).mpr
        (isFF_congr_left (homotopyEquiv_symm (singleAt0_he M1)) (isFF_M1_to_singleAt_M2 (s - r)))
      have hr : 0 + r = r := zero_add r
      have hs : s - r + r = s := sub_add_cancel s r
      exact hr ▸ hs ▸ h
    · have h := (isFF_singleAt_shift 0 (s - r) r M1 M3).mpr
        (isFF_congr_left (homotopyEquiv_symm (singleAt0_he M1)) (isFF_M1_to_singleAt_M3 (s - r)))
      have hr : 0 + r = r := zero_add r
      have hs : s - r + r = s := sub_add_cancel s r
      exact hr ▸ hs ▸ h
  · rcases h2 with rfl | rfl | rfl
    · have h := (isFF_singleAt_shift (r - s) 0 s M2 M1).mpr
        (isFF_congr_right (homotopyEquiv_symm (singleAt0_he M1))
          (isFF_singleAt_to_M1 (r - s) M2 (Or.inl rfl) (coneInHE_singleAt_M2 (r - s))))
      simpa only [sub_add_cancel, zero_add] using h
    · exact isFF_of_coneInHE (coneInHE_singleAt_M2 r) (coneInHE_singleAt_M2 s)
    · exact isFF_of_coneInHE (coneInHE_singleAt_M2 r) (coneInHE_singleAt_M3 s)
  · rcases h2 with rfl | rfl | rfl
    · have h := (isFF_singleAt_shift (r - s) 0 s M3 M1).mpr
        (isFF_congr_right (homotopyEquiv_symm (singleAt0_he M1))
          (isFF_singleAt_to_M1 (r - s) M3 (Or.inr rfl) (coneInHE_singleAt_M3 (r - s))))
      simpa only [sub_add_cancel, zero_add] using h
    · exact isFF_of_coneInHE (coneInHE_singleAt_M3 r) (coneInHE_singleAt_M2 s)
    · exact isFF_of_coneInHE (coneInHE_singleAt_M3 r) (coneInHE_singleAt_M3 s)

/-- `IsFF` on `singleAt r M` vs any `Y` (by strong induction on `finrank k2 M`), and dually. -/
lemma isFF_prod_right {X Y1 Y2 : BComplex k2 A3}
    (h1 : IsFF X Y1) (h2 : IsFF X Y2) (h1n : IsFF X (shiftObjNeg Y1)) (h2s : IsFF X (shiftObj Y2)) :
    IsFF X (prodComplex Y1 Y2) := by
  refine isFF_congr_right (prodComplex_he_coneZero Y1 Y2) ?_
  exact isFF_cone_right (ChainMap.zero (shiftObjNeg Y1) Y2) h1n h2
    (isFF_congr_right (homotopyEquiv_symm (shiftShiftNeg_he Y1)) h1) h2s

lemma isFF_prod_left {X1 X2 Y : BComplex k2 A3}
    (h1 : IsFF X1 Y) (h2 : IsFF X2 Y) (h1n : IsFF (shiftObjNeg X1) Y) (h2s : IsFF (shiftObj X2) Y) :
    IsFF (prodComplex X1 X2) Y := by
  refine isFF_congr_left (prodComplex_he_coneZero X1 X2) ?_
  exact isFF_cone_left (ChainMap.zero (shiftObjNeg X1) X2) h1n h2
    (isFF_congr_left (homotopyEquiv_symm (shiftShiftNeg_he X1)) h1) h2s

lemma isFF_singleAt_gen_right (r : ℤ) (G : FinMod k2 A3)
    (hG : G = M1 ∨ G = M2 ∨ G = M3) :
    ∀ (d : ℕ) (s : ℤ) (N : FinMod k2 A3), Module.finrank k2 N.carrier ≤ d →
      IsFF (singleAt r G) (singleAt s N) := by
  intro d
  induction d with
  | zero =>
    intro s N hN
    have h0 : Module.finrank k2 N.carrier = 0 := by omega
    have _ : Subsingleton N.carrier :=
      (Module.finrank_zero_iff (R := k2) (M := N.carrier)).mp h0
    exact isFF_congr_right (homotopyEquiv_symm (singleAt_subsingleton s N)) (isFF_zero_right _)
  | succ d ih =>
    intro s N hN
    rcases finMod_split_or_zero N with hsub | ⟨G2, K, hG2, ⟨e⟩, hlt⟩
    · have _ := hsub
      exact isFF_congr_right (homotopyEquiv_symm (singleAt_subsingleton s N)) (isFF_zero_right _)
    · refine isFF_congr_right (homotopyEquiv_symm
        (homotopyEquiv_trans (singleAt_congr e) (singleAt_prod_he s K G2))) ?_
      have hK : ∀ t, IsFF (singleAt r G) (singleAt t K) := fun t => ih t K (by omega)
      have hG2' : ∀ t, IsFF (singleAt r G) (singleAt t G2) := fun t =>
        isFF_generators r t G G2 hG hG2
      have hKn : IsFF (singleAt r G) (shiftObjNeg (singleAt s K)) :=
        isFF_congr_right (singleAt_succ_he_shiftNeg s K) (hK (s + 1))
      exact isFF_prod_right (hK s) (hG2' s) hKn
        (isFF_congr_right (homotopyEquiv_symm (shiftSingleAt_he s G2)) (hG2' (s - 1)))

lemma isFF_singleAt_all (r s : ℤ) (M N : FinMod k2 A3) : IsFF (singleAt r M) (singleAt s N) := by
  suffices h : ∀ (d : ℕ) (r s : ℤ) (M N : FinMod k2 A3), Module.finrank k2 M.carrier ≤ d →
      IsFF (singleAt r M) (singleAt s N) by
    exact h (Module.finrank k2 M.carrier) r s M N le_rfl
  intro d
  induction d with
  | zero =>
    intro r s M N hM
    have h0 : Module.finrank k2 M.carrier = 0 := by omega
    have _ : Subsingleton M.carrier :=
      (Module.finrank_zero_iff (R := k2) (M := M.carrier)).mp h0
    exact isFF_congr_left (homotopyEquiv_symm (singleAt_subsingleton r M)) (isFF_zero_left _)
  | succ d ih =>
    intro r s M N hM
    rcases finMod_split_or_zero M with hsub | ⟨G1, K, hG1, ⟨e⟩, hlt⟩
    · have _ := hsub
      exact isFF_congr_left (homotopyEquiv_symm (singleAt_subsingleton r M)) (isFF_zero_left _)
    · refine isFF_congr_left (homotopyEquiv_symm
        (homotopyEquiv_trans (singleAt_congr e) (singleAt_prod_he r K G1))) ?_
      have hK : ∀ t, IsFF (singleAt t K) (singleAt s N) := fun t => ih t s K N (by omega)
      have hG1' : ∀ t, IsFF (singleAt t G1) (singleAt s N) := fun t =>
        isFF_singleAt_gen_right t G1 hG1 (Module.finrank k2 N.carrier) s N le_rfl
      have hKn : IsFF (shiftObjNeg (singleAt r K)) (singleAt s N) := by
        -- Use `isFF_shift_both`: `shiftObj (shiftObjNeg (singleAt r K)) ≃ singleAt r K`
        refine isFF_shift_both.mpr ?_
        refine isFF_congr_left (homotopyEquiv_symm (shiftShiftNeg_he (singleAt r K))) ?_
        exact isFF_congr_right (homotopyEquiv_symm (shiftSingleAt_he s N))
          (ih r (s - 1) K N (by omega))
      exact isFF_prod_left (hK r) (hG1' r) hKn
        (isFF_congr_left (homotopyEquiv_symm (shiftSingleAt_he r G1)) (hG1' (r - 1)))

lemma isFF_singleAt_bcomplex (r : ℤ) (M : FinMod k2 A3) :
    ∀ (L : ℕ) (Y : BComplex k2 A3), (Y.hi - Y.lo).toNat ≤ L → IsFF (singleAt r M) Y := by
  intro L
  induction L with
  | zero =>
    intro Y hY
    have hge : Y.hi ≤ Y.lo := by omega
    rcases bcomplex_eq_single_or_zero Y hge with h0 | h1
    · exact isFF_congr_right (homotopyEquiv_symm h0) (isFF_zero_right _)
    · exact isFF_congr_right (homotopyEquiv_symm h1) (isFF_singleAt_all r Y.lo M (Y.obj Y.lo))
  | succ L ih =>
    intro Y hY
    by_cases hlt : Y.lo < Y.hi
    · obtain ⟨A, φ, hltA, hhe⟩ := bcomplex_cone_decomp Y hlt
      refine isFF_congr_right hhe ?_
      have hA : IsFF (singleAt r M) A := ih A (by omega)
      have hB : IsFF (singleAt r M) (singleAt Y.hi (Y.obj Y.hi)) :=
        isFF_singleAt_all r Y.hi M (Y.obj Y.hi)
      have hAs : IsFF (singleAt r M) (shiftObj A) := by
        refine ih (shiftObj A) ?_
        change (A.hi - 1 - (A.lo - 1)).toNat ≤ L; omega
      have hBs : IsFF (singleAt r M) (shiftObj (singleAt Y.hi (Y.obj Y.hi))) :=
        isFF_congr_right (homotopyEquiv_symm (shiftSingleAt_he Y.hi (Y.obj Y.hi)))
          (isFF_singleAt_all r (Y.hi - 1) M (Y.obj Y.hi))
      exact isFF_cone_right φ hA hB hAs hBs
    · have hge : Y.hi ≤ Y.lo := by omega
      rcases bcomplex_eq_single_or_zero Y hge with h0 | h1
      · exact isFF_congr_right (homotopyEquiv_symm h0) (isFF_zero_right _)
      · exact isFF_congr_right (homotopyEquiv_symm h1) (isFF_singleAt_all r Y.lo M (Y.obj Y.lo))

/-- Global full faithfulness of `F` on `K^b(A3-mod)`! -/
lemma F_isFF_all (X Y : BComplex k2 A3) : IsFF X Y := by
  suffices h : ∀ (L : ℕ) (X Y : BComplex k2 A3), (X.hi - X.lo).toNat ≤ L → IsFF X Y by
    exact h (X.hi - X.lo).toNat X Y le_rfl
  intro L
  induction L with
  | zero =>
    intro X Y hX
    have hge : X.hi ≤ X.lo := by omega
    rcases bcomplex_eq_single_or_zero X hge with h0 | h1
    · exact isFF_congr_left (homotopyEquiv_symm h0) (isFF_zero_left Y)
    · exact isFF_congr_left (homotopyEquiv_symm h1)
        (isFF_singleAt_bcomplex X.lo (X.obj X.lo) (Y.hi - Y.lo).toNat Y le_rfl)
  | succ L ih =>
    intro X Y hX
    by_cases hlt : X.lo < X.hi
    · obtain ⟨A, φ, hltA, hhe⟩ := bcomplex_cone_decomp X hlt
      refine isFF_congr_left hhe ?_
      have hA : IsFF A Y := ih A Y (by omega)
      have hB : IsFF (singleAt X.hi (X.obj X.hi)) Y :=
        isFF_singleAt_bcomplex X.hi (X.obj X.hi) (Y.hi - Y.lo).toNat Y le_rfl
      have hAs : IsFF (shiftObj A) Y := by
        refine ih (shiftObj A) Y ?_
        change (A.hi - 1 - (A.lo - 1)).toNat ≤ L; omega
      have hBs : IsFF (shiftObj (singleAt X.hi (X.obj X.hi))) Y :=
        isFF_congr_left (homotopyEquiv_symm (shiftSingleAt_he X.hi (X.obj X.hi)))
          (isFF_singleAt_bcomplex (X.hi - 1) (X.obj X.hi) (Y.hi - Y.lo).toNat Y le_rfl)
      exact isFF_cone_left φ hA hB hAs hBs
    · have hge : X.hi ≤ X.lo := by omega
      rcases bcomplex_eq_single_or_zero X hge with h0 | h1
      · exact isFF_congr_left (homotopyEquiv_symm h0) (isFF_zero_left Y)
      · exact isFF_congr_left (homotopyEquiv_symm h1)
          (isFF_singleAt_bcomplex X.lo (X.obj X.lo) (Y.hi - Y.lo).toNat Y le_rfl)

lemma F_faithful {X Y : BComplex k2 A3} {f1 f2 : ChainMap X Y}
    (h : ChainHomotopic (F_map f1) (F_map f2)) : ChainHomotopic f1 f2 :=
  isFaithfulAt_iff_inj.mp (F_isFF_all X Y).1 f1 f2 h

lemma F_full {X Y : BComplex k2 A3} (g : ChainMap (F_obj X) (F_obj Y)) :
    ∃ f : ChainMap X Y, ChainHomotopic (F_map f) g :=
  (F_isFF_all X Y).2 g

/-! ### Part 4E: Essential surjectivity, `KbTriEquiv` construction, and disproof -/

/-- A homotopy-commutative square induces a chain map between mapping cones that strictly commutes
with `coneIn` and `coneOut`. -/
lemma mappingCone_map_of_square {A' B' A B : BComplex k2 A3}
    (u' : ChainMap A' B') (v : ChainMap A B) (α : ChainMap A' A) (β : ChainMap B' B)
    (hsq : ChainHomotopic (β.comp u') (v.comp α)) :
    ∃ Φ : ChainMap (mappingCone u') (mappingCone v),
      Φ.comp (coneIn u') = (coneIn v).comp β ∧
      (coneOut v).comp Φ = (shiftMap α).comp (coneOut u') := by
  rcases hsq with ⟨s, hs⟩
  let ΦLin : ∀ n, (A'.obj (n + 1)).carrier × (B'.obj n).carrier →ₗ[A3]
      (A.obj (n + 1)).carrier × (B.obj n).carrier := fun n =>
    { toFun := fun p => (α.f (n + 1) p.1, s n p.1 + β.f n p.2)
      map_add' := fun p q => by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        refine Prod.ext (map_add _ p1 q1) ?_
        simp only [Prod.mk_add_mk, map_add]; abel
      map_smul' := fun a p => by
        rcases p with ⟨p1, p2⟩
        refine Prod.ext (map_smul _ a p1) ?_
        simp only [Prod.smul_mk, map_smul, smul_add]; rfl }
  let Φ : ChainMap (mappingCone u') (mappingCone v) :=
    { f := ΦLin
      comm := fun n p0 => by
        let p : (A'.obj (n + 1)).carrier × (B'.obj n).carrier := p0
        refine Prod.ext (by
          change -A.d (n + 1) (α.f (n + 1) p.1) = α.f (n + 1 + 1) (-A'.d (n + 1) p.1)
          rw [modA3_neg_eq, modA3_neg_eq, α.comm]) (by
          have h := hs n p.1
          change β.f (n + 1) (u'.f (n + 1) p.1) - v.f (n + 1) (α.f (n + 1) p.1) =
            B.d n (s n p.1) + s (n + 1) (A'.d (n + 1) p.1) at h
          rw [sub_eq_add_neg, modA3_neg_eq] at h
          change v.f (n + 1) (α.f (n + 1) p.1) + B.d n (s n p.1 + β.f n p.2) =
            s (n + 1) (-A'.d (n + 1) p.1) + β.f (n + 1) (u'.f (n + 1) p.1 + B'.d n p.2)
          rw [map_add, map_add, modA3_neg_eq, β.comm]
          have hsum : v.f (n + 1) (α.f (n + 1) p.1) + B.d n (s n p.1) =
              s (n + 1) (A'.d (n + 1) p.1) + β.f (n + 1) (u'.f (n + 1) p.1) := by
            calc v.f (n + 1) (α.f (n + 1) p.1) + B.d n (s n p.1)
                = (v.f (n + 1) (α.f (n + 1) p.1) + B.d n (s n p.1)) +
                  ((β.f (n + 1) (u'.f (n + 1) p.1) + v.f (n + 1) (α.f (n + 1) p.1)) +
                   (B.d n (s n p.1) + s (n + 1) (A'.d (n + 1) p.1))) := by
                    rw [h, modA3_add_self, add_zero]
              _ = s (n + 1) (A'.d (n + 1) p.1) + β.f (n + 1) (u'.f (n + 1) p.1) +
                  (v.f (n + 1) (α.f (n + 1) p.1) + v.f (n + 1) (α.f (n + 1) p.1)) +
                  (B.d n (s n p.1) + B.d n (s n p.1)) := by abel
              _ = s (n + 1) (A'.d (n + 1) p.1) + β.f (n + 1) (u'.f (n + 1) p.1) := by
                    rw [modA3_add_self, modA3_add_self, add_zero, add_zero]
          rw [← add_assoc, hsum, add_assoc]) }
  refine ⟨Φ, ChainMap.ext fun n b => Prod.ext (map_zero _) (by
      change s n 0 + β.f n b = β.f n b; rw [map_zero, zero_add]),
    ChainMap.ext fun _ _ => rfl⟩

/-- Over `ZMod 2`, any endomorphism `θ` of `mappingCone u` fixing `coneIn` and `coneOut` up to
homotopy satisfies `θ ∘ θ ~ id` (its own homotopy inverse!). -/
lemma cone_end_involution {A B : BComplex k2 A3} (u : ChainMap A B)
    (θ : ChainMap (mappingCone u) (mappingCone u))
    (hin : ChainHomotopic (θ.comp (coneIn u)) (coneIn u))
    (hout : ChainHomotopic ((coneOut u).comp θ) (coneOut u)) :
    ChainHomotopic (θ.comp θ) (ChainMap.id (mappingCone u)) := by
  let δ : ChainMap (mappingCone u) (mappingCone u) := θ.add (ChainMap.id (mappingCone u))
  have hδ_in : ChainHomotopic (δ.comp (coneIn u)) (ChainMap.zero _ _) := by
    dsimp only [δ]
    rw [chainMap_add_comp, chainMap_id_comp]
    exact chainHomotopic_iff_add_zero.mp hin
  have hδ_out : ChainHomotopic ((coneOut u).comp δ) (ChainMap.zero _ _) := by
    dsimp only [δ]
    rw [chainMap_comp_add, chainMap_comp_id]
    exact chainHomotopic_iff_add_zero.mp hout
  obtain ⟨p, hp⟩ := cone_lift_from_Ashift_left u δ hδ_in
  obtain ⟨q, hq⟩ := cone_lift_to_B u δ hδ_out
  have hδ2 : ChainHomotopic (δ.comp δ) (ChainMap.zero _ _) := by
    have h1 := chainHomotopic_comp (chainHomotopic_symm hp) (chainHomotopic_symm hq)
    have h2 : (p.comp (coneOut u)).comp ((coneIn u).comp q) = ChainMap.zero _ _ :=
      ChainMap.ext fun n x => by
        change p.f n ((coneOut u).f n ((coneIn u).f n (q.f n x))) = 0
        change p.f n 0 = 0
        exact map_zero _
    rw [h2] at h1
    exact h1
  have hsq : δ.comp δ = (θ.comp θ).add (ChainMap.id (mappingCone u)) := by
    dsimp only [δ]
    rw [chainMap_add_comp, chainMap_comp_add, chainMap_comp_add, chainMap_comp_id,
      chainMap_id_comp, chainMap_id_comp, chainMap_add_assoc, ← chainMap_add_assoc θ θ,
      chainMap_add_self, chainMap_zero_add]
  rw [hsq] at hδ2
  exact chainHomotopic_iff_add_zero.mpr hδ2

/-- A homotopy-commutative square with homotopy equivalences on both sides induces a homotopy
equivalence of mapping cones. -/
lemma mappingCone_he_of_homotopySquare {A' B' A B : BComplex k2 A3}
    (u' : ChainMap A' B') (v : ChainMap A B)
    (α : ChainMap A' A) (α' : ChainMap A A')
    (hα1 : ChainHomotopic (α'.comp α) (ChainMap.id A'))
    (hα2 : ChainHomotopic (α.comp α') (ChainMap.id A))
    (β : ChainMap B' B) (β' : ChainMap B B')
    (hβ1 : ChainHomotopic (β'.comp β) (ChainMap.id B'))
    (hβ2 : ChainHomotopic (β.comp β') (ChainMap.id B))
    (hsq : ChainHomotopic (β.comp u') (v.comp α)) :
    HomotopyEquiv (mappingCone u') (mappingCone v) := by
  have hsq' : ChainHomotopic (β'.comp v) (u'.comp α') := by
    have h1 : ChainHomotopic (β'.comp (v.comp (α.comp α'))) (β'.comp v) :=
      chainHomotopic_comp_left β' (chainHomotopic_trans (chainHomotopic_comp_left v hα2)
        (chainHomotopic_of_eq (chainMap_comp_id v)))
    have h2 : ChainHomotopic (β'.comp ((v.comp α).comp α')) ((β'.comp (β.comp u')).comp α') := by
      rw [← chainMap_comp_assoc β']
      exact chainHomotopic_comp_right (chainHomotopic_comp_left β' (chainHomotopic_symm hsq)) α'
    have h3 : ChainHomotopic ((β'.comp (β.comp u')).comp α') (u'.comp α') := by
      rw [← chainMap_comp_assoc β']
      exact chainHomotopic_comp_right (chainHomotopic_trans (chainHomotopic_comp_right hβ1 u')
        (chainHomotopic_of_eq (chainMap_id_comp u'))) α'
    rw [← chainMap_comp_assoc v] at h1
    exact chainHomotopic_trans (chainHomotopic_symm h1) (chainHomotopic_trans h2 h3)
  obtain ⟨Φ, hΦin, hΦout⟩ := mappingCone_map_of_square u' v α β hsq
  obtain ⟨Ψ, hΨin, hΨout⟩ := mappingCone_map_of_square v u' α' β' hsq'
  have hθ1 : ChainHomotopic ((Ψ.comp Φ).comp (Ψ.comp Φ)) (ChainMap.id (mappingCone u')) := by
    refine cone_end_involution u' (Ψ.comp Φ) ?_ ?_
    · rw [chainMap_comp_assoc, hΦin, ← chainMap_comp_assoc, hΨin, chainMap_comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_left (coneIn u') hβ1)
        (chainHomotopic_of_eq (chainMap_comp_id _))
    · rw [← chainMap_comp_assoc, hΨout, chainMap_comp_assoc, hΦout, ← chainMap_comp_assoc]
      have hs : (shiftMap α').comp (shiftMap α) = shiftMap (α'.comp α) :=
        ChainMap.ext fun _ _ => rfl
      rw [hs]
      exact chainHomotopic_trans
        (chainHomotopic_comp_right (chainHomotopic_shiftMap_iff.mpr hα1) (coneOut u'))
        (chainHomotopic_of_eq (chainMap_id_comp _))
  have hθ2 : ChainHomotopic ((Φ.comp Ψ).comp (Φ.comp Ψ)) (ChainMap.id (mappingCone v)) := by
    refine cone_end_involution v (Φ.comp Ψ) ?_ ?_
    · rw [chainMap_comp_assoc, hΨin, ← chainMap_comp_assoc, hΦin, chainMap_comp_assoc]
      exact chainHomotopic_trans (chainHomotopic_comp_left (coneIn v) hβ2)
        (chainHomotopic_of_eq (chainMap_comp_id _))
    · rw [← chainMap_comp_assoc, hΦout, chainMap_comp_assoc, hΨout, ← chainMap_comp_assoc]
      have hs : (shiftMap α).comp (shiftMap α') = shiftMap (α.comp α') :=
        ChainMap.ext fun _ _ => rfl
      rw [hs]
      exact chainHomotopic_trans
        (chainHomotopic_comp_right (chainHomotopic_shiftMap_iff.mpr hα2) (coneOut v))
        (chainHomotopic_of_eq (chainMap_id_comp _))
  refine ⟨Φ, (Ψ.comp Φ).comp Ψ, ?_, ?_⟩
  · have e : ((Ψ.comp Φ).comp Ψ).comp Φ = (Ψ.comp Φ).comp (Ψ.comp Φ) :=
      ChainMap.ext fun _ _ => rfl
    rw [e]; exact hθ1
  · have e : Φ.comp ((Ψ.comp Φ).comp Ψ) = (Φ.comp Ψ).comp (Φ.comp Ψ) :=
      ChainMap.ext fun _ _ => rfl
    rw [e]; exact hθ2

/-- Essential image of `F` in `K^b(A3-mod)`. -/
def InEssImg (Y : BComplex k2 A3) : Prop :=
  ∃ X : BComplex k2 A3, HomotopyEquiv (F_obj X) Y

lemma inEssImg_of_he {Y1 Y2 : BComplex k2 A3} (H : HomotopyEquiv Y1 Y2) (h : InEssImg Y1) :
    InEssImg Y2 := by
  rcases h with ⟨X, hX⟩
  exact ⟨X, homotopyEquiv_trans hX H⟩

lemma inEssImg_zero : InEssImg zeroComplex := by
  refine ⟨zeroComplex, ChainMap.zero _ _, ChainMap.zero _ _,
    chainHomotopic_of_eq (ChainMap.ext fun n _ => ?_),
    chainHomotopic_of_eq (ChainMap.ext fun _ _ => Subsingleton.elim _ _)⟩
  have hE : ∀ m, Subsingleton (HomE zeroComplex m) := fun m =>
    ⟨fun a b => Prod.ext (Subtype.ext (Subsingleton.elim _ _))
      (Prod.ext (Subtype.ext (Subsingleton.elim _ _)) (Subtype.ext (Subsingleton.elim _ _)))⟩
  have _ : Subsingleton ((ME zeroComplex).obj (n + 1)).carrier :=
    ⟨fun a b => MECarrier.ext (@Subsingleton.elim _ (hE _) _ _) (@Subsingleton.elim _ (hE _) _ _)
      (@Subsingleton.elim _ (hE _) _ _) (@Subsingleton.elim _ (hE _) _ _)⟩
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

lemma inEssImg_shift {Y : BComplex k2 A3} (h : InEssImg Y) : InEssImg (shiftObj Y) := by
  rcases h with ⟨X, ⟨u, v, huv, hvu⟩⟩
  refine ⟨shiftObj X, homotopyEquiv_trans
    ⟨F_shiftIso X, F_shiftIsoInv X,
      chainHomotopic_of_eq (F_shiftIso_left X), chainHomotopic_of_eq (F_shiftIso_right X)⟩
    ⟨shiftMap u, shiftMap v,
      chainHomotopic_shiftMap_iff.mpr huv, chainHomotopic_shiftMap_iff.mpr hvu⟩⟩

lemma inEssImg_shiftNeg {Y : BComplex k2 A3} (h : InEssImg Y) : InEssImg (shiftObjNeg Y) := by
  rcases h with ⟨X, hX⟩
  exact ⟨shiftObjNeg X, homotopyEquiv_trans (F_shiftObjNeg_he X) (shiftNeg_he hX)⟩

lemma inEssImg_cone {Y1 Y2 : BComplex k2 A3} (v : ChainMap Y1 Y2)
    (h1 : InEssImg Y1) (h2 : InEssImg Y2) : InEssImg (mappingCone v) := by
  rcases h1 with ⟨X1, α, α', hα1, hα2⟩
  rcases h2 with ⟨X2, β, β', hβ1, hβ2⟩
  obtain ⟨u, hu⟩ := F_full ((β'.comp v).comp α)
  obtain ⟨c, cInv, hc1, hc2, _, _⟩ := F_preservesCone u
  have hsq : ChainHomotopic (β.comp (F_map u)) (v.comp α) := by
    refine chainHomotopic_trans (chainHomotopic_comp_left β hu) ?_
    rw [← chainMap_comp_assoc β, ← chainMap_comp_assoc β]
    exact chainHomotopic_trans (chainHomotopic_comp_right hβ2 (v.comp α))
      (chainHomotopic_of_eq (chainMap_id_comp _))
  exact ⟨mappingCone u, homotopyEquiv_trans ⟨c, cInv, hc1, hc2⟩
    (mappingCone_he_of_homotopySquare (F_map u) v α α' hα1 hα2 β β' hβ1 hβ2 hsq)⟩

lemma inEssImg_prod {Y1 Y2 : BComplex k2 A3} (h1 : InEssImg Y1) (h2 : InEssImg Y2) :
    InEssImg (prodComplex Y1 Y2) :=
  inEssImg_of_he (prodComplex_he_coneZero Y1 Y2)
    (inEssImg_cone (ChainMap.zero (shiftObjNeg Y1) Y2) (inEssImg_shiftNeg h1) h2)

/-- `singleComplex M1` is in the essential image of `F` via `F(mappingCone iotaChain) ≃ M1`! -/
lemma inEssImg_singleM1 : InEssImg (singleComplex M1) := by
  obtain ⟨fM1, gM1, hgM1f, hfM1g, _, hfM1_0⟩ := F_singleM1_retract
  obtain ⟨gM2, hgM2i, hiM2g, hgM2_0⟩ := F_singleM2_coneIn_he
  let e2 := (singleObj0 M2).trans m2Equiv
  let φ : ChainMap C_M1 (singleComplex M2) := (gM2.comp (F_map iotaChain)).comp fM1
  have hφ0 : ∀ v : (C_M1.obj 0).carrier, e2 (φ.f 0 v) = cm1Obj0 v := fun v => by
    obtain ⟨h2, hp, hr, hq1, hq2⟩ := hfM1_0 v
    have hp0 : ((F_map iotaChain).f 0 (fM1.f 0 v)).1.p = 0 := by
      change homEMap iotaChain 1 (fM1.f 0 v).1.p = 0; rw [hp, map_zero]
    have hr0 : ((F_map iotaChain).f 0 (fM1.f 0 v)).1.r = 0 := by
      change homEMap iotaChain (1 - 2) (fM1.f 0 v).1.r = 0; rw [hr, map_zero]
    have h20 : ((F_map iotaChain).f 0 (fM1.f 0 v)).2 = 0 := by
      change iotaChain.f 0 (fM1.f 0 v).2 = 0; rw [h2, map_zero]
    have hpair : (F_map iotaChain).f 0 (fM1.f 0 v) =
        (((F_map iotaChain).f 0 (fM1.f 0 v)).1, 0) := Prod.ext rfl h20
    change m2Equiv (singleObj0 M2 (gM2.f 0 ((F_map iotaChain).f 0 (fM1.f 0 v)))) = _
    rw [hpair, hgM2_0 _ hp0 hr0]
    have hq : ∀ (w : HomE (singleComplex M1) ((1 : ℤ) - 1)),
        (m2Equiv (singleObj0 M2 (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0)
          (homEMap iotaChain ((1 : ℤ) - 1) w)).1.1)).snd =
        (singleObj0M1 (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) w).1.1).val := by
      intro w
      rw [← homEMap_eq]
      change (m2Equiv (singleObj0 M2 (iotaChain.f 0
        (homE_eq (singleComplex M1) (by omega : (1 : ℤ) - 1 = 0) w).1.1))).snd = _
      rw [iotaChain_f0]; rfl
    apply M2Carrier.ext
    · change (m2Equiv (singleObj0 M2 (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0)
        (homEMap iotaChain ((1 : ℤ) - 1) (fM1.f 0 v).1.q1)).1.1)).snd = (cm1Obj0 v).fst
      rw [hq, hq1]
    · change (m2Equiv (singleObj0 M2 (homE_eq (singleComplex M2) (by omega : (1 : ℤ) - 1 = 0)
        (homEMap iotaChain ((1 : ℤ) - 1) (fM1.f 0 v).1.q2)).1.1)).snd = (cm1Obj0 v).snd
      rw [hq, hq2]
  have hCone_he : HomotopyEquiv (mappingCone φ) (singleComplex M1) := by
    have _ : C_M1.lo = 0 := rfl
    have _ : C_M1.hi = 1 := rfl
    have _ : (singleComplex M2).lo = 0 := rfl
    have _ : (singleComplex M2).hi = 0 := rfl
    have _ : (singleComplex M1).lo = 0 := rfl
    have _ : (singleComplex M1).hi = 0 := rfl
    have _ : (mappingCone φ).lo = -1 := by change min (0 - 1 : ℤ) 0 = -1; omega
    have _ : (mappingCone φ).hi = 0 := by change max (1 - 1 : ℤ) 0 = 0; omega
    let fLin : ∀ n, ((singleComplex M1).obj n).carrier →ₗ[A3]
        (C_M1.obj (n + 1)).carrier × ((singleComplex M2).obj n).carrier :=
      fun n =>
        if h0 : n = 0 then
          { toFun := fun u =>
              (xCast C_M1 (by omega : 1 = n + 1)
                (cm1Obj1.symm (singleObj0M1 (xCast (singleComplex M1) h0 u))), 0)
            map_add' := fun _ _ => by
              apply Prod.ext
              · simp [map_add]
              · exact (add_zero 0).symm
            map_smul' := fun a _ => by
              apply Prod.ext
              · simp [map_smul]
              · exact (smul_zero a).symm }
        else 0
    have hf0 : ∀ u, fLin 0 u = (cm1Obj1.symm (singleObj0M1 u), 0) := fun u => by
      dsimp only [fLin]; rw [dif_pos rfl]; rfl
    have hf0' : ∀ u, fLin (-1 + 1) u = (cm1Obj1.symm (singleObj0M1 u), 0) := hf0
    have hφ0' : ∀ v, e2 (φ.f (-1 + 1) v) = cm1Obj0 v := hφ0
    have hφ0'' : ∀ v, e2 (φ.f (-2 + 1 + 1) v) = cm1Obj0 v := hφ0
    have hd0' : ∀ v, C_M1.d (-1 + 1) v = cm1Obj1.symm (piM21 (cm1Obj0 v)) := C_M1_d0
    let gLin : ∀ n, (C_M1.obj (n + 1)).carrier × ((singleComplex M2).obj n).carrier →ₗ[A3]
        ((singleComplex M1).obj n).carrier :=
      fun n =>
        if h0 : n = 0 then
          { toFun := fun q =>
              xCast (singleComplex M1) h0.symm (singleObj0M1.symm
                (cm1Obj1 (xCast C_M1 (by omega : n + 1 = 1) q.1) +
                  piM21 (e2 (xCast (singleComplex M2) h0 q.2))))
            map_add' := fun q r => by
              rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
              simp only [Prod.mk_add_mk, map_add]; abel
            map_smul' := fun a q => by
              rcases q with ⟨q1, q2⟩
              change xCast (singleComplex M1) h0.symm (singleObj0M1.symm
                (cm1Obj1 (xCast C_M1 _ (a • q1)) +
                  piM21 (e2 (xCast (singleComplex M2) h0 (a • q2))))) = _
              simp only [map_smul, ← smul_add]; rfl }
        else 0
    have hg0 : ∀ q, gLin 0 q = singleObj0M1.symm (cm1Obj1 q.1 + piM21 (e2 q.2)) := fun q => by
      dsimp only [gLin]; rw [dif_pos rfl]; rfl
    have hgm1 : ∀ q, gLin (-1) q = 0 := fun q => by
      dsimp only [gLin]; rw [dif_neg (by omega)]; rfl
    have hg0' : ∀ q, gLin (-1 + 1) q = singleObj0M1.symm (cm1Obj1 q.1 + piM21 (e2 q.2)) := hg0
    have hgm1' : ∀ q, gLin (-2 + 1) q = 0 := hgm1
    let dCone (m : ℤ)
        (r : (C_M1.obj (m + 1)).carrier × ((singleComplex M2).obj m).carrier) :
        (C_M1.obj (m + 1 + 1)).carrier × ((singleComplex M2).obj (m + 1)).carrier :=
      (mappingCone φ).d m r
    have hdCone_zero : ∀ m, dCone m 0 = 0 := fun m => map_zero ((mappingCone φ).d m)
    let f : ChainMap (singleComplex M1) (mappingCone φ) :=
      { f := fLin
        comm := fun n u => by
          by_cases h0 : n = 0
          · subst h0
            have _ : Subsingleton ((mappingCone φ).obj (0 + 1)).carrier :=
              (mappingCone φ).zero_gt (0 + 1) (by omega)
            exact Subsingleton.elim _ _
          · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
              by_cases hl : n < 0
              · exact (singleComplex M1).zero_lt n hl
              · exact (singleComplex M1).zero_gt n (by omega)
            have h1 : fLin n u = 0 := by rw [Subsingleton.elim u 0]; exact map_zero _
            have h2 : (singleComplex M1).d n u = 0 := by
              rw [Subsingleton.elim u 0]; exact map_zero _
            change (mappingCone φ).d n (fLin n u) = fLin (n + 1) ((singleComplex M1).d n u)
            rw [h1, h2]
            exact (map_zero ((mappingCone φ).d n)).trans (map_zero (fLin (n + 1))).symm }
    let g : ChainMap (mappingCone φ) (singleComplex M1) :=
      { f := gLin
        comm := fun n q0 => by
          let q : (C_M1.obj (n + 1)).carrier × ((singleComplex M2).obj n).carrier := q0
          by_cases hm1 : n = -1
          · subst hm1
            change (singleComplex M1).d (-1) (gLin (-1) q) =
              gLin (-1 + 1) (dCone (-1) q)
            rw [hgm1, map_zero, hg0']
            have hq2 : q.2 = 0 := by
              have _ : Subsingleton ((singleComplex M2).obj (-1)).carrier :=
                (singleComplex M2).zero_lt (-1) (by omega)
              exact Subsingleton.elim _ _
            change (0 : ((singleComplex M1).obj (-1 + 1)).carrier) =
              singleObj0M1.symm (cm1Obj1 (-C_M1.d (-1 + 1) q.1) +
                piM21 (e2 (φ.f (-1 + 1) q.1 + (singleComplex M2).d (-1) q.2)))
            rw [modA3_neg_eq (C_M1.d (-1 + 1) q.1), hq2, map_zero, add_zero, hd0',
              cm1Obj1.apply_symm_apply, hφ0' q.1, modA3_add_self, map_zero]
          · have _ : Subsingleton ((singleComplex M1).obj (n + 1)).carrier := by
              by_cases hl : n + 1 < 0
              · exact (singleComplex M1).zero_lt (n + 1) hl
              · exact (singleComplex M1).zero_gt (n + 1) (by omega)
            exact Subsingleton.elim _ _ }
    let K : ∀ n, (C_M1.obj (n + 1 + 1)).carrier × ((singleComplex M2).obj (n + 1)).carrier →ₗ[A3]
        (C_M1.obj (n + 1)).carrier × ((singleComplex M2).obj n).carrier :=
      fun n =>
        if hm1 : n = -1 then
          { toFun := fun q =>
              (xCast C_M1 (by omega : 0 = n + 1)
                (cm1Obj0.symm (e2 (xCast (singleComplex M2) (by omega : n + 1 = 0) q.2))), 0)
            map_add' := fun q r => by
              rcases q with ⟨q1, q2⟩; rcases r with ⟨r1, r2⟩
              apply Prod.ext
              · simp [map_add]
              · exact (add_zero 0).symm
            map_smul' := fun a q => by
              rcases q with ⟨q1, q2⟩
              apply Prod.ext
              · simp [map_smul]
              · exact (smul_zero a).symm }
        else 0
    have hKm1 : ∀ q, K (-1) q = (cm1Obj0.symm (e2 q.2), 0) := fun q => by
      dsimp only [K]; rw [dif_pos rfl]; rfl
    have hKm1' : ∀ q, K (-2 + 1) q = (cm1Obj0.symm (e2 q.2), 0) := hKm1
    have hKne : ∀ {m : ℤ} (hm : m ≠ -1) q, K m q = 0 := fun {m} hm q => by
      dsimp only [K]; rw [dif_neg hm]; rfl
    refine ⟨g, f, ⟨K, fun n q0 => ?_⟩, chainHomotopic_of_eq (ChainMap.ext fun n u => ?_)⟩
    · let q : (C_M1.obj (n + 1 + 1)).carrier × ((singleComplex M2).obj (n + 1)).carrier := q0
      by_cases hm2 : n = -2
      · subst hm2
        have hq2 : q.2 = 0 := by
          have _ : Subsingleton ((singleComplex M2).obj (-2 + 1)).carrier :=
            (singleComplex M2).zero_lt (-2 + 1) (by omega)
          exact Subsingleton.elim _ _
        change fLin (-2 + 1) (gLin (-2 + 1) q) - q =
          dCone (-2) (K (-2) q) + K (-2 + 1) (dCone (-2 + 1) q)
        rw [hgm1', map_zero, hKne (by omega : (-2 : ℤ) ≠ -1), hdCone_zero, zero_add, hKm1']
        apply Prod.ext
        · change (0 : (C_M1.obj (-2 + 1 + 1)).carrier) - q.1 =
            cm1Obj0.symm (e2 (φ.f (-2 + 1 + 1) q.1 + (singleComplex M2).d (-2 + 1) q.2))
          rw [zero_sub, modA3_neg_eq q.1, hq2, map_zero, add_zero, hφ0'' q.1,
            cm1Obj0.symm_apply_apply]
        · have _ : Subsingleton ((singleComplex M2).obj (-2 + 1)).carrier :=
            (singleComplex M2).zero_lt (-2 + 1) (by omega)
          exact Subsingleton.elim _ _
      · by_cases hm1 : n = -1
        · subst hm1
          change fLin (-1 + 1) (gLin (-1 + 1) q) - q =
            dCone (-1) (K (-1) q) + K (-1 + 1) (dCone (-1 + 1) q)
          rw [hf0', hg0', hKm1, hKne (by omega : (-1 + 1 : ℤ) ≠ -1), add_zero,
            singleObj0M1.apply_symm_apply]
          apply Prod.ext
          · let u1 : (C_M1.obj (-1 + 1 + 1)).carrier :=
              cm1Obj1.symm (cm1Obj1 q.1 + piM21 (e2 q.2))
            let u2 : (C_M1.obj (-1 + 1 + 1)).carrier := cm1Obj1.symm (piM21 (e2 q.2))
            change u1 - q.1 = -C_M1.d (-1 + 1) (cm1Obj0.symm (e2 q.2))
            have hu1 : u1 = q.1 + u2 := by
              dsimp only [u1, u2]; rw [map_add, cm1Obj1.symm_apply_apply]
            rw [hu1, sub_eq_add_neg, modA3_neg_eq q.1, modA3_neg_eq (C_M1.d (-1 + 1) _),
              add_comm q.1, add_assoc u2 q.1 q.1, modA3_add_self q.1, add_zero, hd0',
              cm1Obj0.apply_symm_apply]
          · change (0 : ((singleComplex M2).obj (-1 + 1)).carrier) - q.2 =
              φ.f (-1 + 1) (cm1Obj0.symm (e2 q.2)) + (singleComplex M2).d (-1) 0
            rw [zero_sub, modA3_neg_eq q.2, map_zero, add_zero]
            apply e2.injective
            rw [hφ0', cm1Obj0.apply_symm_apply]
        · have _ : Subsingleton ((mappingCone φ).obj (n + 1)).carrier := by
            by_cases hl : n + 1 < -1
            · exact (mappingCone φ).zero_lt (n + 1) hl
            · exact (mappingCone φ).zero_gt (n + 1) (by omega)
          exact Subsingleton.elim _ _
    · by_cases h0 : n = 0
      · subst h0
        change gLin 0 (fLin 0 u) = u
        rw [hf0, hg0, cm1Obj1.apply_symm_apply, map_zero, map_zero, add_zero,
          singleObj0M1.symm_apply_apply]
      · have _ : Subsingleton ((singleComplex M1).obj n).carrier := by
          by_cases hl : n < 0
          · exact (singleComplex M1).zero_lt n hl
          · exact (singleComplex M1).zero_gt n (by omega)
        exact Subsingleton.elim _ _
  have hsq : ChainHomotopic (gM2.comp (F_map iotaChain)) (φ.comp gM1) := by
    dsimp only [φ]
    rw [chainMap_comp_assoc]
    exact chainHomotopic_symm (chainHomotopic_trans
      (chainHomotopic_comp_left (gM2.comp (F_map iotaChain)) hfM1g)
      (chainHomotopic_of_eq (chainMap_comp_id _)))
  obtain ⟨c, cInv, hc1, hc2, _, _⟩ := F_preservesCone iotaChain
  refine ⟨mappingCone iotaChain, homotopyEquiv_trans ⟨c, cInv, hc1, hc2⟩ (homotopyEquiv_trans
    (mappingCone_he_of_homotopySquare (F_map iotaChain) φ gM1 fM1 hfM1g
      (chainHomotopic_of_eq hgM1f) gM2 (coneIn (ev (singleComplex M2))) hiM2g
      (chainHomotopic_of_eq hgM2i) hsq) hCone_he)⟩

lemma inEssImg_singleAt_gen (r : ℤ) (G : FinMod k2 A3)
    (hG : G = M1 ∨ G = M2 ∨ G = M3) : InEssImg (singleAt r G) := by
  have h0 : InEssImg (singleAt 0 G) := by
    refine inEssImg_of_he (homotopyEquiv_symm (singleAt0_he G)) ?_
    rcases hG with rfl | rfl | rfl
    · exact inEssImg_singleM1
    · obtain ⟨g, h1, h2, _⟩ := F_singleM2_coneIn_he
      exact ⟨singleComplex M2, g, coneIn (ev _), h2, chainHomotopic_of_eq h1⟩
    · obtain ⟨g, h1, h2, _⟩ := F_singleM3_coneIn_he
      exact ⟨singleComplex M3, g, coneIn (ev _), h2, chainHomotopic_of_eq h1⟩
  refine Int.induction_on r h0 (fun n ih => ?_) (fun n ih => ?_)
  · exact inEssImg_of_he (homotopyEquiv_symm (singleAt_succ_he_shiftNeg ↑n G))
      (inEssImg_shiftNeg ih)
  · exact inEssImg_of_he (shiftSingleAt_he (-↑n) G) (inEssImg_shift ih)

lemma inEssImg_singleAt (r : ℤ) (M : FinMod k2 A3) : InEssImg (singleAt r M) := by
  suffices h : ∀ (d : ℕ) (M : FinMod k2 A3), Module.finrank k2 M.carrier ≤ d →
      InEssImg (singleAt r M) by
    exact h (Module.finrank k2 M.carrier) M le_rfl
  intro d
  induction d with
  | zero =>
    intro M hM
    have h0 : Module.finrank k2 M.carrier = 0 := by omega
    have _ : Subsingleton M.carrier :=
      (Module.finrank_zero_iff (R := k2) (M := M.carrier)).mp h0
    exact inEssImg_of_he (homotopyEquiv_symm (singleAt_subsingleton r M)) inEssImg_zero
  | succ d ih =>
    intro M hM
    rcases finMod_split_or_zero M with hsub | ⟨G, K, hG, ⟨e⟩, hlt⟩
    · have _ := hsub
      exact inEssImg_of_he (homotopyEquiv_symm (singleAt_subsingleton r M)) inEssImg_zero
    · exact inEssImg_of_he (homotopyEquiv_symm
        (homotopyEquiv_trans (singleAt_congr e) (singleAt_prod_he r K G)))
        (inEssImg_prod (ih K (by omega)) (inEssImg_singleAt_gen r G hG))

/-- Global essential surjectivity of `F` on `K^b(A3-mod)`! -/
lemma F_essSurj (Y : BComplex k2 A3) : InEssImg Y := by
  suffices h : ∀ (L : ℕ) (Y : BComplex k2 A3), (Y.hi - Y.lo).toNat ≤ L → InEssImg Y by
    exact h (Y.hi - Y.lo).toNat Y le_rfl
  intro L
  induction L with
  | zero =>
    intro Y hY
    have hge : Y.hi ≤ Y.lo := by omega
    rcases bcomplex_eq_single_or_zero Y hge with h0 | h1
    · exact inEssImg_of_he (homotopyEquiv_symm h0) inEssImg_zero
    · exact inEssImg_of_he (homotopyEquiv_symm h1) (inEssImg_singleAt Y.lo (Y.obj Y.lo))
  | succ L ih =>
    intro Y hY
    by_cases hlt : Y.lo < Y.hi
    · obtain ⟨A, φ, hltA, hhe⟩ := bcomplex_cone_decomp Y hlt
      exact inEssImg_of_he hhe
        (inEssImg_cone φ (ih A (by omega)) (inEssImg_singleAt Y.hi (Y.obj Y.hi)))
    · have hge : Y.hi ≤ Y.lo := by omega
      rcases bcomplex_eq_single_or_zero Y hge with h0 | h1
      · exact inEssImg_of_he (homotopyEquiv_symm h0) inEssImg_zero
      · exact inEssImg_of_he (homotopyEquiv_symm h1) (inEssImg_singleAt Y.lo (Y.obj Y.lo))

/-- The spherical twist `F` packaged as a `KbTriEquiv k2 A3 A3`. -/
noncomputable def F_equiv : KbTriEquiv k2 A3 A3 :=
  let invObj : BComplex k2 A3 → BComplex k2 A3 := fun Y => Classical.choose (F_essSurj Y)
  let hHE : ∀ Y, HomotopyEquiv (F_obj (invObj Y)) Y := fun Y => Classical.choose_spec (F_essSurj Y)
  let counit : ∀ Y, ChainMap (F_obj (invObj Y)) Y := fun Y => Classical.choose (hHE Y)
  let counitInv : ∀ Y, ChainMap Y (F_obj (invObj Y)) :=
    fun Y => Classical.choose (Classical.choose_spec (hHE Y))
  let hcounit_l : ∀ Y, ChainHomotopic ((counitInv Y).comp (counit Y))
      (ChainMap.id (F_obj (invObj Y))) :=
    fun Y => (Classical.choose_spec (Classical.choose_spec (hHE Y))).1
  let hcounit_r : ∀ Y, ChainHomotopic ((counit Y).comp (counitInv Y)) (ChainMap.id Y) :=
    fun Y => (Classical.choose_spec (Classical.choose_spec (hHE Y))).2
  let invMap : ∀ {X Y : BComplex k2 A3}, ChainMap X Y → ChainMap (invObj X) (invObj Y) :=
    fun {X Y} g => Classical.choose (F_full (((counitInv Y).comp g).comp (counit X)))
  let hinvMap : ∀ {X Y : BComplex k2 A3} (g : ChainMap X Y),
      ChainHomotopic (F_map (invMap g)) (((counitInv Y).comp g).comp (counit X)) :=
    fun {X Y} g => Classical.choose_spec (F_full (((counitInv Y).comp g).comp (counit X)))
  let unit : ∀ X, ChainMap X (invObj (F_obj X)) :=
    fun X => Classical.choose (F_full (counitInv (F_obj X)))
  let hunit : ∀ X, ChainHomotopic (F_map (unit X)) (counitInv (F_obj X)) :=
    fun X => Classical.choose_spec (F_full (counitInv (F_obj X)))
  let unitInv : ∀ X, ChainMap (invObj (F_obj X)) X :=
    fun X => Classical.choose (F_full (counit (F_obj X)))
  let hunitInv : ∀ X, ChainHomotopic (F_map (unitInv X)) (counit (F_obj X)) :=
    fun X => Classical.choose_spec (F_full (counit (F_obj X)))
  { obj := F_obj
    map := F_map
    map_homotopic := F_map_homotopic
    map_id := fun X => chainHomotopic_of_eq (F_map_id X)
    map_comp := fun f g => chainHomotopic_of_eq (F_map_comp f g)
    map_add := fun f g => chainHomotopic_of_eq (F_map_add f g)
    map_smul := fun c f => chainHomotopic_of_eq (F_map_smul c f)
    invObj := invObj
    invMap := invMap
    invMap_homotopic := fun {X Y} {f g} hfg => by
      refine F_faithful ?_
      exact chainHomotopic_trans (hinvMap f) (chainHomotopic_trans
        (chainHomotopic_comp_right (chainHomotopic_comp_left (counitInv Y) hfg) (counit X))
        (chainHomotopic_symm (hinvMap g)))
    unit := unit
    unitInv := unitInv
    unit_left := fun X => by
      refine F_faithful ?_
      rw [F_map_comp, F_map_id]
      exact chainHomotopic_trans (chainHomotopic_comp (hunitInv X) (hunit X)) (hcounit_r (F_obj X))
    unit_right := fun X => by
      refine F_faithful ?_
      rw [F_map_comp, F_map_id]
      exact chainHomotopic_trans (chainHomotopic_comp (hunit X) (hunitInv X)) (hcounit_l (F_obj X))
    unit_nat := fun {X Y} f => by
      refine F_faithful ?_
      rw [F_map_comp, F_map_comp]
      have h1 := chainHomotopic_comp (hinvMap (F_map f)) (hunit X)
      have h2 : ChainHomotopic
          ((((counitInv (F_obj Y)).comp (F_map f)).comp (counit (F_obj X))).comp
            (counitInv (F_obj X)))
          ((counitInv (F_obj Y)).comp (F_map f)) := by
        rw [chainMap_comp_assoc]
        exact chainHomotopic_trans
          (chainHomotopic_comp_left ((counitInv (F_obj Y)).comp (F_map f)) (hcounit_r (F_obj X)))
          (chainHomotopic_of_eq (chainMap_comp_id _))
      exact chainHomotopic_trans h1 (chainHomotopic_trans h2
        (chainHomotopic_symm (chainHomotopic_comp_right (hunit Y) (F_map f))))
    counit := counit
    counitInv := counitInv
    counit_left := hcounit_l
    counit_right := hcounit_r
    counit_nat := fun {X Y} g => by
      have h1 := chainHomotopic_comp_left (counit Y) (hinvMap g)
      rw [← chainMap_comp_assoc (counit Y), ← chainMap_comp_assoc (counit Y)] at h1
      have h2 := chainHomotopic_trans (chainHomotopic_comp_right (hcounit_r Y) (g.comp (counit X)))
        (chainHomotopic_of_eq (chainMap_id_comp _))
      rw [chainMap_comp_assoc (counit Y)] at h2
      exact chainHomotopic_symm (chainHomotopic_trans h1 h2)
    shiftIso := F_shiftIso
    shiftIsoInv := F_shiftIsoInv
    shiftIso_left := fun X => chainHomotopic_of_eq (F_shiftIso_left X)
    shiftIso_right := fun X => chainHomotopic_of_eq (F_shiftIso_right X)
    shiftIso_nat := fun f => chainHomotopic_of_eq (F_shiftIso_nat f)
    preservesCone := F_preservesCone
    preservesAcyclic := F_preservesAcyclic
    preservesQuasiIso := F_preservesQuasiIso }

/-- Final disproof for MO 481811: the spherical twist `F_equiv` on `A3 = F_2[x]/(x^3)`
cannot agree on objects up to homotopy equivalence with `T ⊗_A -` for any two-sided tilting
complex `T`. -/
lemma disproof_aux :
    ¬ (∀ (k : Type) [Field k]
        (A B : Type) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
        [FiniteDimensional k A] [FiniteDimensional k B]
        [Module.Injective A A] [Module.Injective Aᵐᵒᵖ A]
        [Module.Injective B B] [Module.Injective Bᵐᵒᵖ B]
        (F : KbTriEquiv k A B),
        ∃ (T : BimodComplex k B A) (G : KbTriEquiv k A B),
          IsTwoSidedTilting T G ∧
          ∀ X : BComplex k A, HomotopyEquiv (G.obj X) (F.obj X)) := by
  intro h
  obtain ⟨T, G, ⟨hproj, hten⟩, hagree⟩ := h k2 A3 A3 F_equiv
  have hsym := tensor_single_symmetry T hproj (hten (singleComplex M1)) (hten (singleComplex M2))
  have h1 := (chiA_eq_of_homotopyEquiv (hagree (singleComplex M1))).2
  have h2 := (chiA_eq_of_homotopyEquiv (hagree (singleComplex M2))).1
  have h0 : chiA1 (F_obj (singleComplex M2)) = chiA2 (F_obj (singleComplex M1)) := by
    change chiA1 (F_equiv.obj (singleComplex M2)) = chiA2 (F_equiv.obj (singleComplex M1))
    rw [← h2, ← h1]; exact hsym
  rw [chiA1_F_singleM2, chiA2_F_singleM1] at h0
  omega

end OMA.P_mo_481811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481811.main) :=
  OMA.P_mo_481811.disproof_aux
