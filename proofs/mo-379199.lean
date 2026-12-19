-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_379199

namespace OMA.MO379199

open CategoryTheory MulOpposite TensorProduct Limits

/-! ### Part 1: The 11-dimensional counterexample algebra `A` over `ℚ` -/

structure Alg where
  e0 : ℚ
  e1 : ℚ
  e2 : ℚ
  a0 : ℚ
  a1 : ℚ
  b0 : ℚ
  b1 : ℚ
  c  : ℚ
  f0 : ℚ
  f1 : ℚ
  g  : ℚ

namespace Alg

lemma ext {x y : Alg}
    (he0 : x.e0 = y.e0) (he1 : x.e1 = y.e1) (he2 : x.e2 = y.e2)
    (ha0 : x.a0 = y.a0) (ha1 : x.a1 = y.a1)
    (hb0 : x.b0 = y.b0) (hb1 : x.b1 = y.b1) (hc : x.c = y.c)
    (hf0 : x.f0 = y.f0) (hf1 : x.f1 = y.f1) (hg : x.g = y.g) : x = y := by
  cases x; cases y; congr

def zero : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def one : Alg := ⟨1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
def add (x y : Alg) : Alg :=
  ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2,
   x.a0 + y.a0, x.a1 + y.a1, x.b0 + y.b0, x.b1 + y.b1, x.c + y.c,
   x.f0 + y.f0, x.f1 + y.f1, x.g + y.g⟩
def neg (x : Alg) : Alg :=
  ⟨-x.e0, -x.e1, -x.e2, -x.a0, -x.a1, -x.b0, -x.b1, -x.c, -x.f0, -x.f1, -x.g⟩
def sub (x y : Alg) : Alg :=
  ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2,
   x.a0 - y.a0, x.a1 - y.a1, x.b0 - y.b0, x.b1 - y.b1, x.c - y.c,
   x.f0 - y.f0, x.f1 - y.f1, x.g - y.g⟩
def smul (r : ℚ) (x : Alg) : Alg :=
  ⟨r * x.e0, r * x.e1, r * x.e2,
   r * x.a0, r * x.a1, r * x.b0, r * x.b1, r * x.c,
   r * x.f0, r * x.f1, r * x.g⟩
def mul (x y : Alg) : Alg :=
  ⟨x.e0 * y.e0,
   x.e1 * y.e1,
   x.e2 * y.e2,
   x.e0 * y.a0 + x.a0 * y.e1,
   x.e0 * y.a1 + x.a1 * y.e1,
   x.e1 * y.b0 + x.b0 * y.e0,
   x.e1 * y.b1 + x.b1 * y.e0,
   x.e1 * y.c  + x.c  * y.e2,
   x.e0 * y.f0 + x.f0 * y.e0 + x.a0 * y.b0 + x.a1 * y.b1,
   x.e1 * y.f1 + x.f1 * y.e1 + x.b0 * y.a0 + x.b0 * y.a1 + x.b1 * y.a1,
   x.e0 * y.g  + x.g  * y.e2 + x.a1 * y.c⟩

instance : Zero Alg := ⟨zero⟩
instance : One Alg := ⟨one⟩
instance : Add Alg := ⟨add⟩
instance : Neg Alg := ⟨neg⟩
instance : Sub Alg := ⟨sub⟩
instance : Mul Alg := ⟨mul⟩
instance : SMul ℚ Alg := ⟨smul⟩

instance : Ring Alg where
  add_assoc x y z := by change add (add x y) z = add x (add y z); cases x; cases y; cases z; apply ext <;> dsimp [add] <;> ring
  zero_add x := by change add zero x = x; cases x; apply ext <;> dsimp [add, zero] <;> ring
  add_zero x := by change add x zero = x; cases x; apply ext <;> dsimp [add, zero] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by change add (neg x) x = zero; cases x; apply ext <;> dsimp [add, neg, zero] <;> ring
  add_comm x y := by change add x y = add y x; cases x; cases y; apply ext <;> dsimp [add] <;> ring
  sub_eq_add_neg x y := by change sub x y = add x (neg y); cases x; cases y; apply ext <;> dsimp [sub, add, neg] <;> ring
  mul_assoc x y z := by change mul (mul x y) z = mul x (mul y z); cases x; cases y; cases z; apply ext <;> dsimp [mul] <;> ring
  zero_mul x := by change mul zero x = zero; cases x; apply ext <;> dsimp [mul, zero] <;> ring
  mul_zero x := by change mul x zero = zero; cases x; apply ext <;> dsimp [mul, zero] <;> ring
  one_mul x := by change mul one x = x; cases x; apply ext <;> dsimp [mul, one] <;> ring
  mul_one x := by change mul x one = x; cases x; apply ext <;> dsimp [mul, one] <;> ring
  left_distrib x y z := by change mul x (add y z) = add (mul x y) (mul x z); cases x; cases y; cases z; apply ext <;> dsimp [mul, add] <;> ring
  right_distrib x y z := by change mul (add x y) z = add (mul x z) (mul y z); cases x; cases y; cases z; apply ext <;> dsimp [mul, add] <;> ring

instance : Module ℚ Alg where
  one_smul x := by change smul 1 x = x; cases x; apply ext <;> dsimp [smul] <;> ring
  mul_smul r s x := by change smul (r * s) x = smul r (smul s x); cases x; apply ext <;> dsimp [smul] <;> ring
  smul_zero r := by change smul r zero = zero; apply ext <;> dsimp [smul, zero] <;> ring
  smul_add r x y := by change smul r (add x y) = add (smul r x) (smul r y); cases x; cases y; apply ext <;> dsimp [smul, add] <;> ring
  add_smul r s x := by change smul (r + s) x = add (smul r x) (smul s x); cases x; apply ext <;> dsimp [smul, add] <;> ring
  zero_smul x := by change smul 0 x = zero; cases x; apply ext <;> dsimp [smul, zero] <;> ring

instance : Algebra ℚ Alg :=
  Algebra.ofModule
    (fun r x y => by
      change mul (smul r x) y = smul r (mul x y)
      cases x; cases y; apply ext <;> dsimp [smul, mul] <;> ring)
    (fun r x y => by
      change mul x (smul r y) = smul r (mul x y)
      cases x; cases y; apply ext <;> dsimp [smul, mul] <;> ring)

lemma zero_eq : (0 : Alg) = zero := rfl
lemma one_eq : (1 : Alg) = one := rfl
lemma add_eq (x y : Alg) : x + y = add x y := rfl
lemma neg_eq (x : Alg) : -x = neg x := rfl
lemma sub_eq (x y : Alg) : x - y = sub x y := rfl
lemma mul_eq (x y : Alg) : x * y = mul x y := rfl
lemma smul_eq (r : ℚ) (x : Alg) : r • x = smul r x := rfl

instance : Nontrivial Alg :=
  ⟨⟨0, 1, fun h => by have := congrArg Alg.e0 h; change (0 : ℚ) = 1 at this; norm_num at this⟩⟩

def toFin11 : Alg ≃ₗ[ℚ] (Fin 11 → ℚ) where
  toFun x i := match i with
    | ⟨0, _⟩ => x.e0 | ⟨1, _⟩ => x.e1 | ⟨2, _⟩ => x.e2
    | ⟨3, _⟩ => x.a0 | ⟨4, _⟩ => x.a1 | ⟨5, _⟩ => x.b0
    | ⟨6, _⟩ => x.b1 | ⟨7, _⟩ => x.c  | ⟨8, _⟩ => x.f0
    | ⟨9, _⟩ => x.f1 | ⟨10, _⟩ => x.g
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10⟩
  left_inv x := by cases x; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

instance : FiniteDimensional ℚ Alg :=
  Module.Finite.equiv toFin11.symm

def bE0 : Alg := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def bE1 : Alg := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def bE2 : Alg := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
def bA0 : Alg := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
def bA1 : Alg := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
def bB0 : Alg := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
def bB1 : Alg := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
def bC  : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
def bF0 : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
def bF1 : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
def bG  : Alg := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

lemma connected :
    ∀ e ∈ Subalgebra.center ℚ Alg, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  intro x hx hid
  rw [Subalgebra.mem_center_iff] at hx
  have hE0 : mul bE0 x = mul x bE0 := hx bE0
  have hE1 : mul bE1 x = mul x bE1 := hx bE1
  have hA0 : mul bA0 x = mul x bA0 := hx bA0
  have hC : mul bC x = mul x bC := hx bC
  have ha0 : x.a0 = 0 := by have := congrArg Alg.a0 hE0; dsimp [mul, bE0] at this; linarith
  have ha1 : x.a1 = 0 := by have := congrArg Alg.a1 hE0; dsimp [mul, bE0] at this; linarith
  have hb0 : x.b0 = 0 := by have := congrArg Alg.b0 hE0; dsimp [mul, bE0] at this; linarith
  have hb1 : x.b1 = 0 := by have := congrArg Alg.b1 hE0; dsimp [mul, bE0] at this; linarith
  have hg  : x.g  = 0 := by have := congrArg Alg.g  hE0; dsimp [mul, bE0] at this; linarith
  have hc  : x.c  = 0 := by have := congrArg Alg.c  hE1; dsimp [mul, bE1] at this; linarith
  have he01 : x.e0 = x.e1 := by have := congrArg Alg.a0 hA0; dsimp [mul, bA0] at this; linarith
  have he12 : x.e1 = x.e2 := by have := congrArg Alg.c  hC;  dsimp [mul, bC]  at this; linarith
  have hid' : mul x x = x := hid
  have hid_e0 : x.e0 * x.e0 = x.e0 := by have := congrArg Alg.e0 hid'; dsimp [mul] at this; exact this
  have hid_f0 : x.e0 * x.f0 + x.f0 * x.e0 + x.a0 * x.b0 + x.a1 * x.b1 = x.f0 := by
    have := congrArg Alg.f0 hid'; dsimp [mul] at this; exact this
  have hid_f1 : x.e1 * x.f1 + x.f1 * x.e1 + x.b0 * x.a0 + x.b0 * x.a1 + x.b1 * x.a1 = x.f1 := by
    have := congrArg Alg.f1 hid'; dsimp [mul] at this; exact this
  have h01 : x.e0 = 0 ∨ x.e0 = 1 := by
    have : x.e0 * (x.e0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  rcases h01 with h0 | h1
  · left
    apply ext <;> first
      | (change x.e0 = 0; linarith) | (change x.e1 = 0; linarith) | (change x.e2 = 0; linarith)
      | (change x.a0 = 0; linarith) | (change x.a1 = 0; linarith) | (change x.b0 = 0; linarith)
      | (change x.b1 = 0; linarith) | (change x.c = 0; linarith)  | (change x.f0 = 0; nlinarith)
      | (change x.f1 = 0; nlinarith) | (change x.g = 0; linarith)
  · right
    apply ext <;> first
      | (change x.e0 = 1; linarith) | (change x.e1 = 1; linarith) | (change x.e2 = 1; linarith)
      | (change x.a0 = 0; linarith) | (change x.a1 = 0; linarith) | (change x.b0 = 0; linarith)
      | (change x.b1 = 0; linarith) | (change x.c = 0; linarith)  | (change x.f0 = 0; nlinarith)
      | (change x.f1 = 0; nlinarith) | (change x.g = 0; linarith)

lemma not_symmetric :
    ¬ Nonempty (OMA.S_mo_379199.diagBimodule ℚ Alg ≅ OMA.S_mo_379199.dualBimodule ℚ Alg) := by
  rintro ⟨iso⟩
  let _ : Module (Alg ⊗[ℚ] Algᵐᵒᵖ) Alg := instModuleTensorProductMop ℚ Alg
  let φ : OMA.S_mo_379199.DualBimodule ℚ Alg := iso.hom.hom (1 : Alg)
  have hL_act : ∀ x : Alg, iso.hom.hom x = (x ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • φ := by
    intro x
    have h1 : (x ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • (1 : Alg) = x := by
      rw [TensorProduct.Algebra.smul_def]; simp
    have h2 := iso.hom.hom.map_smul (x ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) (1 : Alg)
    change iso.hom.hom ((x ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • (1 : Alg)) =
      (x ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • φ at h2
    rw [h1] at h2
    exact h2
  have hR_act : ∀ x : Alg, iso.hom.hom x = ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op x) • φ := by
    intro x
    have h1 : ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op x) • (1 : Alg) = x := by
      rw [TensorProduct.Algebra.smul_def]; simp
    have h2 := iso.hom.hom.map_smul ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op x) (1 : Alg)
    change iso.hom.hom (((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op x) • (1 : Alg)) =
      ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op x) • φ at h2
    rw [h1] at h2
    exact h2
  have hsym : ∀ x y : Alg, φ.toDual (y * x) = φ.toDual (x * y) := by
    intro x y
    have heq : ((x ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • φ).toDual y =
               (((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op x) • φ).toDual y := by
      rw [← hL_act x, ← hR_act x]
    have hl : ((x ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • φ).toDual y = φ.toDual (y * x) := by
      rw [TensorProduct.Algebra.smul_def]
      change φ.toDual (1 * (y * x)) = φ.toDual (y * x)
      rw [one_mul]
    have hr : (((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op x) • φ).toDual y = φ.toDual (x * y) := by
      rw [TensorProduct.Algebra.smul_def]
      change φ.toDual (x * (y * 1)) = φ.toDual (x * y)
      rw [mul_one]
    rw [hl, hr] at heq
    exact heq
  have hC_ne : bC ≠ (0 : Alg) := by
    intro h; have := congrArg Alg.c h; change (1 : ℚ) = 0 at this; norm_num at this
  have himg_ne : iso.hom.hom bC ≠ 0 := by
    intro h
    have hinv : iso.inv.hom (iso.hom.hom bC) = bC := by
      have := ConcreteCategory.congr_hom iso.hom_inv_id bC
      exact this
    rw [h, map_zero] at hinv
    exact hC_ne hinv.symm
  have hzero : iso.hom.hom bC = 0 := by
    rw [hL_act bC]
    change OMA.S_mo_379199.DualBimodule.ofDual _ = OMA.S_mo_379199.DualBimodule.ofDual 0
    congr 1
    ext y
    have h1 : ((bC ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • φ).toDual y = φ.toDual (y * bC) := by
      rw [TensorProduct.Algebra.smul_def]
      change φ.toDual (1 * (y * bC)) = φ.toDual (y * bC)
      rw [one_mul]
    change ((bC ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • φ).toDual y = 0
    rw [h1]
    have hCE2 : y * bC = (y * bC) * bE2 := by
      change mul y bC = mul (mul y bC) bE2
      cases y; apply ext <;> dsimp [mul, bC, bE2] <;> ring
    have hE2C : bE2 * (y * bC) = 0 := by
      change mul bE2 (mul y bC) = zero
      cases y; apply ext <;> dsimp [mul, bC, bE2, zero] <;> ring
    rw [hCE2, hsym bE2 (y * bC), hE2C, map_zero]
  exact himg_ne hzero

end Alg

/-! ### Part 2: General Ext dimension-shifting cohomology bridge -/

section ExtBridge

variable {R : Type} [Field R]
variable {C : Type 1} [Category.{0} C] [Abelian C] [Linear R C]

/-- Precomposition as an `R`-linear map on Hom-spaces in an `R`-linear category. -/
def precompHom {U V Y : C} (f : U ⟶ V) : (V ⟶ Y) →ₗ[R] (U ⟶ Y) where
  toFun g := f ≫ g
  map_add' g₁ g₂ := Preadditive.comp_add _ _ _ _ _ _
  map_smul' r g := by simp

@[local simp]
lemma precompHom_apply {U V Y : C} (f : U ⟶ V) (g : V ⟶ Y) :
    precompHom (R := R) f g = f ≫ g := rfl

/-- Given a projective resolution `(P, d, ε)` of `X`, inductive syzygy data at degree `n`. -/
structure SyzygyStep (P : ℕ → C) (d : ∀ n, P (n + 1) ⟶ P n) (n : ℕ) where
  obj : C
  proj : P n ⟶ obj
  epi : Epi proj
  comp_zero : d n ≫ proj = 0
  exact : (ShortComplex.mk (d n) proj comp_zero).Exact

noncomputable def syzygyRec {X : C} (P : ℕ → C) (d : ∀ n, P (n + 1) ⟶ P n)
    (ε : P 0 ⟶ X) [Epi ε]
    (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact)
    (h : ∀ n, d (n + 1) ≫ d n = 0)
    (hd : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (h n)).Exact) :
    ∀ n, SyzygyStep P d n
  | 0 =>
    { obj := X
      proj := ε
      epi := inferInstance
      comp_zero := h0
      exact := hd0 }
  | n + 1 =>
    let prev := syzygyRec P d ε h0 hd0 h hd n
    haveI : Epi prev.proj := prev.epi
    let proj' : P (n + 1) ⟶ kernel prev.proj := kernel.lift prev.proj (d n) prev.comp_zero
    have hcomp : d (n + 1) ≫ proj' = 0 := by
      rw [← cancel_mono (kernel.ι prev.proj), Category.assoc, kernel.lift_ι, h n, zero_comp]
    have hepi : Epi proj' := by
      have hex := prev.exact
      let isoK : (ShortComplex.mk (d n) prev.proj prev.comp_zero).cycles ≅ kernel prev.proj :=
        (ShortComplex.mk (d n) prev.proj prev.comp_zero).cyclesIsoKernel
      have hepi_tc : Epi (ShortComplex.mk (d n) prev.proj prev.comp_zero).toCycles :=
        hex.epi_toCycles
      have hfac : proj' = (ShortComplex.mk (d n) prev.proj prev.comp_zero).toCycles ≫ isoK.hom := by
        rw [← cancel_mono (kernel.ι prev.proj), Category.assoc, kernel.lift_ι]
        simp [isoK, ShortComplex.cyclesIsoKernel]
      rw [hfac]
      exact epi_comp _ _
    have hex' : (ShortComplex.mk (d (n + 1)) proj' hcomp).Exact := by
      let S₁ := ShortComplex.mk (d (n + 1)) proj' hcomp
      let S₂ := ShortComplex.mk (d (n + 1)) (d n) (h n)
      let φ : S₁ ⟶ S₂ :=
        { τ₁ := 𝟙 _
          τ₂ := 𝟙 _
          τ₃ := kernel.ι prev.proj
          comm₁₂ := by simp [S₁, S₂]
          comm₂₃ := by simp [S₁, S₂, proj'] }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (hd n)
    { obj := kernel prev.proj
      proj := proj'
      epi := hepi
      comp_zero := hcomp
      exact := hex' }

/-- Short exact sequence `0 → Ω (k + 1) → P k → Ω k → 0` associated to `syzygyRec`. -/
noncomputable def syzygySES {X : C} (P : ℕ → C) (d : ∀ n, P (n + 1) ⟶ P n)
    (ε : P 0 ⟶ X) [Epi ε]
    (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact)
    (h : ∀ n, d (n + 1) ≫ d n = 0)
    (hd : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (h n)).Exact) (k : ℕ) :
    ShortComplex C :=
  let s := syzygyRec P d ε h0 hd0 h hd k
  ShortComplex.mk (kernel.ι s.proj) s.proj (kernel.condition s.proj)

lemma syzygySES_shortExact {X : C} (P : ℕ → C) (d : ∀ n, P (n + 1) ⟶ P n)
    (ε : P 0 ⟶ X) [Epi ε]
    (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact)
    (h : ∀ n, d (n + 1) ≫ d n = 0)
    (hd : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (h n)).Exact) (k : ℕ) :
    (syzygySES P d ε h0 hd0 h hd k).ShortExact := by
  dsimp [syzygySES]
  have _ : Epi (syzygyRec P d ε h0 hd0 h hd k).proj := (syzygyRec P d ε h0 hd0 h hd k).epi
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }

/-- Dimension shifting for `Abelian.Ext`: `Ext Ω_{k+1} Y (m + 1) ≃ₗ[R] Ext Ω_k Y (m + 2)`. -/
noncomputable def extShiftEquiv [HasExt.{0} C] {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (m : ℕ) :
    Abelian.Ext S.X₁ Y (m + 1) ≃ₗ[R] Abelian.Ext S.X₃ Y (m + 2) := by
  have hadd : 1 + (m + 1) = m + 2 := by omega
  refine LinearEquiv.ofBijective (hS.extClass.precompOfLinear R Y hadd) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x₁ hx₁
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y x₁ hadd hx₁
    have hz : x₂ = 0 := Abelian.Ext.eq_zero_of_projective x₂
    rw [hz] at hx₂
    simpa using hx₂.symm
  · intro x₃
    have hz : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add (m + 2)) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    exact Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hz hadd

/-- `Ext S.X₃ Y 1` as quotient of `(S.X₁ ⟶ Y)` by the range of precomposition with `S.f`. -/
noncomputable def extOneEquivQuot [HasExt.{0} C] {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) :
    ((S.X₁ ⟶ Y) ⧸ LinearMap.range (precompHom (R := R) (Y := Y) S.f)) ≃ₗ[R]
      Abelian.Ext S.X₃ Y 1 := by
  let δ : (S.X₁ ⟶ Y) →ₗ[R] Abelian.Ext S.X₃ Y 1 :=
    (hS.extClass.precompOfLinear R Y (add_zero 1)).comp
      (Abelian.Ext.linearEquiv₀ (R := R)).symm.toLinearMap
  have hsurj : Function.Surjective δ := by
    intro x₃
    have hz : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add 1) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hz (add_zero 1)
    refine ⟨Abelian.Ext.linearEquiv₀ (R := R) x₁, ?_⟩
    simpa [δ] using hx₁
  have hker : LinearMap.ker δ = LinearMap.range (precompHom (R := R) (Y := Y) S.f) := by
    ext u
    simp only [LinearMap.mem_ker, LinearMap.mem_range, precompHom_apply]
    constructor
    · intro hu
      have hu' : hS.extClass.comp (Abelian.Ext.mk₀ u) (add_zero 1) = 0 := by
        simpa [δ] using hu
      obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y (Abelian.Ext.mk₀ u) (add_zero 1) hu'
      refine ⟨Abelian.Ext.linearEquiv₀ (R := R) x₂, ?_⟩
      apply (Abelian.Ext.linearEquiv₀ (R := R)).symm.injective
      change Abelian.Ext.mk₀ (S.f ≫ Abelian.Ext.linearEquiv₀ (R := R) x₂) = Abelian.Ext.mk₀ u
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_linearEquiv₀_apply]
      exact hx₂
    · rintro ⟨g, rfl⟩
      change hS.extClass.comp (Abelian.Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
      rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc (h₁₂ := add_zero 1) (h₂₃ := zero_add 0) (h := add_zero 1)]
      simp [hS.extClass_comp]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective δ hsurj)

/-- For an exact complex `P_{k+1} → P_k ↠ Ω_k`, `(Ω_k ⟶ Y)` is `R`-linearly equivalent to
`ker (precomp (d k))`. -/
noncomputable def homSyzygyEquivKer {U V W : C} (f : U ⟶ V) (g : V ⟶ W) [Epi g]
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact) (Y : C) :
    (W ⟶ Y) ≃ₗ[R] LinearMap.ker (precompHom (R := R) (Y := Y) f) := by
  let φ : (W ⟶ Y) →ₗ[R] LinearMap.ker (precompHom (R := R) (Y := Y) f) :=
    LinearMap.codRestrict _ (precompHom (R := R) (Y := Y) g) (fun u => by
      simp [LinearMap.mem_ker, precompHom_apply, ← Category.assoc, hfg])
  have hcok : IsColimit (CokernelCofork.ofπ g hfg) := hex.gIsCokernel
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    have h1 : g ≫ u₁ = g ≫ u₂ := congrArg Subtype.val hu
    exact (cancel_epi g).mp h1
  · rintro ⟨v, hv⟩
    have hfv : f ≫ v = 0 := hv
    refine ⟨hcok.desc (CokernelCofork.ofπ v hfv), ?_⟩
    apply Subtype.ext
    exact hcok.fac (CokernelCofork.ofπ v hfv) WalkingParallelPair.one

/-- Main Ext computation formula in degree `0`: `Ext X Y 0 ≃ₗ[R] ker (precomp (d 0))`. -/
noncomputable def extZeroEquivKer [HasExt.{0} C] {X : C} (P : ℕ → C) (d : ∀ n, P (n + 1) ⟶ P n)
    (ε : P 0 ⟶ X) [Epi ε]
    (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact) (Y : C) :
    Abelian.Ext X Y 0 ≃ₗ[R] LinearMap.ker (precompHom (R := R) (Y := Y) (d 0)) :=
  (Abelian.Ext.linearEquiv₀ (R := R)).trans (homSyzygyEquivKer (R := R) (d 0) ε h0 hd0 Y)

/-- Inductive dimension shifting from degree `k + m + 1` on `Ω_0` to degree `m + 1` on `Ω_k`. -/
noncomputable def extShiftRec [HasExt.{0} C] {X : C} (P : ℕ → C) [∀ n, Projective (P n)]
    (d : ∀ n, P (n + 1) ⟶ P n) (ε : P 0 ⟶ X) [Epi ε]
    (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact)
    (h : ∀ n, d (n + 1) ≫ d n = 0)
    (hd : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (h n)).Exact)
    (Y : C) : ∀ k m : ℕ,
      Abelian.Ext (syzygyRec P d ε h0 hd0 h hd 0).obj Y (k + m + 1) ≃ₗ[R]
      Abelian.Ext (syzygyRec P d ε h0 hd0 h hd k).obj Y (m + 1)
  | 0, m => by
    rw [zero_add]
  | k + 1, m => by
    have h1 : k + (m + 1) + 1 = (k + 1) + m + 1 := by omega
    let e1 : Abelian.Ext (syzygyRec P d ε h0 hd0 h hd 0).obj Y ((k + 1) + m + 1) ≃ₗ[R]
              Abelian.Ext (syzygyRec P d ε h0 hd0 h hd k).obj Y (m + 2) := by
      rw [← h1]
      exact extShiftRec P d ε h0 hd0 h hd Y k (m + 1)
    haveI : Projective (syzygySES P d ε h0 hd0 h hd k).X₂ :=
      show Projective (P k) from inferInstance
    let e2 : Abelian.Ext (syzygyRec P d ε h0 hd0 h hd (k + 1)).obj Y (m + 1) ≃ₗ[R]
              Abelian.Ext (syzygyRec P d ε h0 hd0 h hd k).obj Y (m + 2) :=
      extShiftEquiv (R := R) (syzygySES_shortExact P d ε h0 hd0 h hd k) Y m
    exact e1.trans e2.symm

/-- Main Ext computation formula in degree `n + 1`:
`Ext X Y (n + 1) ≃ₗ[R] ker (d (n + 1)^*) ⧸ range (d n^*)` (as a submodule of `ker (d (n+1)^*)`). -/
noncomputable def extSuccEquivCohom [HasExt.{0} C] {X : C} (P : ℕ → C) [∀ n, Projective (P n)]
    (d : ∀ n, P (n + 1) ⟶ P n) (ε : P 0 ⟶ X) [Epi ε]
    (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact)
    (h : ∀ n, d (n + 1) ≫ d n = 0)
    (hd : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (h n)).Exact)
    (Y : C) (n : ℕ) :
    Abelian.Ext X Y (n + 1) ≃ₗ[R]
      (LinearMap.ker (precompHom (R := R) (Y := Y) (d (n + 1))) ⧸
        LinearMap.range (LinearMap.codRestrict (LinearMap.ker (precompHom (R := R) (Y := Y) (d (n + 1))))
          (precompHom (R := R) (Y := Y) (d n)) (fun u => by
            simp [LinearMap.mem_ker, precompHom_apply, ← Category.assoc, h n]))) := by
  let e_deg1 : Abelian.Ext X Y (n + 1) ≃ₗ[R]
      Abelian.Ext (syzygyRec P d ε h0 hd0 h hd n).obj Y 1 :=
    extShiftRec (R := R) P d ε h0 hd0 h hd Y n 0
  haveI : Projective (syzygySES P d ε h0 hd0 h hd n).X₂ :=
    show Projective (P n) from inferInstance
  let e_quot := (extOneEquivQuot (R := R) (syzygySES_shortExact P d ε h0 hd0 h hd n) Y).symm
  let sn1 := syzygyRec P d ε h0 hd0 h hd (n + 1)
  haveI : Epi sn1.proj := sn1.epi
  let e_ker : (sn1.obj ⟶ Y) ≃ₗ[R] LinearMap.ker (precompHom (R := R) (Y := Y) (d (n + 1))) :=
    homSyzygyEquivKer (R := R) (d (n + 1)) sn1.proj sn1.comp_zero sn1.exact Y
  -- Show e_ker maps `range (precompHom (kernel.ι _))` to `range (codRestrict (precompHom (d n)))`
  let S := syzygySES P d ε h0 hd0 h hd n
  let R₁ := LinearMap.range (precompHom (R := R) (Y := Y) S.f)
  let R₂ := LinearMap.range (LinearMap.codRestrict (LinearMap.ker (precompHom (R := R) (Y := Y) (d (n + 1))))
    (precompHom (R := R) (Y := Y) (d n)) (fun u => by
      simp [LinearMap.mem_ker, precompHom_apply, ← Category.assoc, h n]))
  have hmap : Submodule.map e_ker.toLinearMap R₁ = R₂ := by
    ext ⟨v, hv⟩
    simp only [R₁, R₂, LinearMap.mem_range]
    let p_n := (syzygyRec P d ε h0 hd0 h hd n).proj
    let l_n : P (n + 1) ⟶ kernel p_n := kernel.lift p_n (d n) (syzygyRec P d ε h0 hd0 h hd n).comp_zero
    have hlift : l_n ≫ kernel.ι p_n = d n := kernel.lift_ι _ _ _
    constructor
    · rintro ⟨w, ⟨g, rfl⟩, hvw⟩
      let g' : P n ⟶ Y := g
      refine ⟨g', Subtype.ext ?_⟩
      have hsub : l_n ≫ (kernel.ι p_n ≫ g') = v := congrArg Subtype.val hvw
      rw [← Category.assoc, hlift] at hsub
      exact hsub
    · rintro ⟨g, hg⟩
      let g' : S.X₂ ⟶ Y := g
      refine ⟨S.f ≫ g', ⟨g', rfl⟩, Subtype.ext ?_⟩
      have hsub : d n ≫ g = v := congrArg Subtype.val hg
      change l_n ≫ (kernel.ι p_n ≫ g) = v
      rw [← Category.assoc, hlift]
      exact hsub
  exact (e_deg1.trans e_quot).trans (Submodule.Quotient.equiv R₁ R₂ e_ker hmap)

lemma finrank_ext_zero [HasExt.{0} C] {X : C} (P : ℕ → C) (d : ∀ n, P (n + 1) ⟶ P n)
    (ε : P 0 ⟶ X) [Epi ε] (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact)
    (Y : C) [FiniteDimensional R (P 0 ⟶ Y)] :
    Module.finrank R (Abelian.Ext X Y 0) +
      Module.finrank R (LinearMap.range (precompHom (R := R) (Y := Y) (d 0))) =
      Module.finrank R (P 0 ⟶ Y) := by
  have he := (extZeroEquivKer (R := R) P d ε h0 hd0 Y).finrank_eq
  rw [he, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker (precompHom (R := R) (Y := Y) (d 0))

lemma finrank_ext_succ [HasExt.{0} C] {X : C} (P : ℕ → C) [∀ n, Projective (P n)]
    (d : ∀ n, P (n + 1) ⟶ P n) (ε : P 0 ⟶ X) [Epi ε]
    (h0 : d 0 ≫ ε = 0) (hd0 : (ShortComplex.mk (d 0) ε h0).Exact)
    (h : ∀ n, d (n + 1) ≫ d n = 0)
    (hd : ∀ n, (ShortComplex.mk (d (n + 1)) (d n) (h n)).Exact)
    (Y : C) (n : ℕ) [FiniteDimensional R (P (n + 1) ⟶ Y)] :
    Module.finrank R (Abelian.Ext X Y (n + 1)) +
      Module.finrank R (LinearMap.range (precompHom (R := R) (Y := Y) (d n))) +
      Module.finrank R (LinearMap.range (precompHom (R := R) (Y := Y) (d (n + 1)))) =
      Module.finrank R (P (n + 1) ⟶ Y) := by
  let f := precompHom (R := R) (Y := Y) (d n)
  let g := precompHom (R := R) (Y := Y) (d (n + 1))
  let fc : (P n ⟶ Y) →ₗ[R] LinearMap.ker g :=
    LinearMap.codRestrict (LinearMap.ker g) f (fun u => by
      simp [f, g, LinearMap.mem_ker, precompHom_apply, ← Category.assoc, h n])
  have he : Module.finrank R (Abelian.Ext X Y (n + 1)) =
      Module.finrank R (LinearMap.ker g ⧸ LinearMap.range fc) :=
    (extSuccEquivCohom (R := R) P d ε h0 hd0 h hd Y n).finrank_eq
  have hq : Module.finrank R (LinearMap.ker g ⧸ LinearMap.range fc) +
      Module.finrank R (LinearMap.range fc) = Module.finrank R (LinearMap.ker g) :=
    Submodule.finrank_quotient_add_finrank (LinearMap.range fc)
  have hr : Module.finrank R (LinearMap.range fc) = Module.finrank R (LinearMap.range f) := by
    have hmap : Submodule.map (LinearMap.ker g).subtype (LinearMap.range fc) = LinearMap.range f := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨w, hw⟩, ⟨u, hu⟩, rfl⟩
        exact ⟨u, congrArg Subtype.val hu⟩
      · rintro ⟨u, rfl⟩
        exact ⟨fc u, ⟨u, rfl⟩, rfl⟩
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (LinearMap.ker g).subtype
      (Submodule.injective_subtype _) (LinearMap.range fc)).finrank_eq
  have hrg : Module.finrank R (LinearMap.range g) + Module.finrank R (LinearMap.ker g) =
      Module.finrank R (P (n + 1) ⟶ Y) :=
    LinearMap.finrank_range_add_finrank_ker g
  change Module.finrank R (Abelian.Ext X Y (n + 1)) +
      Module.finrank R (LinearMap.range f) +
      Module.finrank R (LinearMap.range g) =
      Module.finrank R (P (n + 1) ⟶ Y)
  omega

end ExtBridge


/-! ### Part 3: Explicit Koszul projective bimodule resolution of `Alg` -/

section Resolution

abbrev Ae : Type := Alg ⊗[ℚ] Algᵐᵒᵖ

def vIdem : Fin 3 → Alg
  | ⟨0, _⟩ => Alg.bE0
  | ⟨1, _⟩ => Alg.bE1
  | ⟨2, _⟩ => Alg.bE2

@[local simp] lemma vIdem_0 : vIdem 0 = Alg.bE0 := rfl
@[local simp] lemma vIdem_1 : vIdem 1 = Alg.bE1 := rfl
@[local simp] lemma vIdem_2 : vIdem 2 = Alg.bE2 := rfl

def algBasis : Fin 11 → Alg
  | ⟨0, _⟩ => Alg.bE0  | ⟨1, _⟩ => Alg.bE1  | ⟨2, _⟩ => Alg.bE2
  | ⟨3, _⟩ => Alg.bA0  | ⟨4, _⟩ => Alg.bA1  | ⟨5, _⟩ => Alg.bB0
  | ⟨6, _⟩ => Alg.bB1  | ⟨7, _⟩ => Alg.bC   | ⟨8, _⟩ => Alg.bF0
  | ⟨9, _⟩ => Alg.bF1  | ⟨10, _⟩ => Alg.bG

lemma alg_eq_sum_basis (x : Alg) :
    x = ∑ i : Fin 11, (Alg.toFin11 x i) • algBasis i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  cases x
  apply Alg.ext <;> dsimp [Alg.toFin11, algBasis, Alg.bE0, Alg.bE1, Alg.bE2,
    Alg.bA0, Alg.bA1, Alg.bB0, Alg.bB1, Alg.bC, Alg.bF0, Alg.bF1, Alg.bG,
    Alg.add_eq, Alg.smul_eq, Alg.add, Alg.smul] <;> ring

lemma vIdem_mul_self (i : Fin 3) : vIdem i * vIdem i = vIdem i := by
  fin_cases i <;>
    (change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, vIdem, Alg.bE0, Alg.bE1, Alg.bE2] <;> ring)

lemma vIdem_mul_ne {i j : Fin 3} (h : i ≠ j) : vIdem i * vIdem j = 0 := by
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
    (change Alg.mul _ _ = Alg.zero; apply Alg.ext <;>
      dsimp [Alg.mul, Alg.zero, vIdem, Alg.bE0, Alg.bE1, Alg.bE2] <;> ring)

lemma vIdem_sum : vIdem 0 + vIdem 1 + vIdem 2 = 1 := by
  change Alg.add (Alg.add Alg.bE0 Alg.bE1) Alg.bE2 = Alg.one
  apply Alg.ext <;> dsimp [Alg.add, Alg.one, Alg.bE0, Alg.bE1, Alg.bE2] <;> ring

-- Multiplication rules for basis elements of `Alg`
@[local simp] lemma bE0_mul_bE0 : Alg.bE0 * Alg.bE0 = Alg.bE0 := vIdem_mul_self 0
@[local simp] lemma bE1_mul_bE1 : Alg.bE1 * Alg.bE1 = Alg.bE1 := vIdem_mul_self 1
@[local simp] lemma bE2_mul_bE2 : Alg.bE2 * Alg.bE2 = Alg.bE2 := vIdem_mul_self 2
@[local simp] lemma bE0_mul_bA0 : Alg.bE0 * Alg.bA0 = Alg.bA0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE0, Alg.bA0] <;> ring
@[local simp] lemma bE0_mul_bA1 : Alg.bE0 * Alg.bA1 = Alg.bA1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE0, Alg.bA1] <;> ring
@[local simp] lemma bA0_mul_bE1 : Alg.bA0 * Alg.bE1 = Alg.bA0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE1, Alg.bA0] <;> ring
@[local simp] lemma bA1_mul_bE1 : Alg.bA1 * Alg.bE1 = Alg.bA1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE1, Alg.bA1] <;> ring
@[local simp] lemma bE1_mul_bB0 : Alg.bE1 * Alg.bB0 = Alg.bB0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE1, Alg.bB0] <;> ring
@[local simp] lemma bE1_mul_bB1 : Alg.bE1 * Alg.bB1 = Alg.bB1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE1, Alg.bB1] <;> ring
@[local simp] lemma bB0_mul_bE0 : Alg.bB0 * Alg.bE0 = Alg.bB0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE0, Alg.bB0] <;> ring
@[local simp] lemma bB1_mul_bE0 : Alg.bB1 * Alg.bE0 = Alg.bB1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE0, Alg.bB1] <;> ring
@[local simp] lemma bE1_mul_bC : Alg.bE1 * Alg.bC = Alg.bC := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE1, Alg.bC] <;> ring
@[local simp] lemma bC_mul_bE2 : Alg.bC * Alg.bE2 = Alg.bC := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE2, Alg.bC] <;> ring
@[local simp] lemma bE0_mul_bF0 : Alg.bE0 * Alg.bF0 = Alg.bF0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE0, Alg.bF0] <;> ring
@[local simp] lemma bF0_mul_bE0 : Alg.bF0 * Alg.bE0 = Alg.bF0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE0, Alg.bF0] <;> ring
@[local simp] lemma bE1_mul_bF1 : Alg.bE1 * Alg.bF1 = Alg.bF1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE1, Alg.bF1] <;> ring
@[local simp] lemma bF1_mul_bE1 : Alg.bF1 * Alg.bE1 = Alg.bF1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE1, Alg.bF1] <;> ring
@[local simp] lemma bE0_mul_bG : Alg.bE0 * Alg.bG = Alg.bG := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE0, Alg.bG] <;> ring
@[local simp] lemma bG_mul_bE2 : Alg.bG * Alg.bE2 = Alg.bG := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bE2, Alg.bG] <;> ring
@[local simp] lemma bA0_mul_bB0 : Alg.bA0 * Alg.bB0 = Alg.bF0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bA0, Alg.bB0, Alg.bF0] <;> ring
@[local simp] lemma bA0_mul_bB1 : Alg.bA0 * Alg.bB1 = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bA0, Alg.bB1] <;> ring
@[local simp] lemma bA1_mul_bB0 : Alg.bA1 * Alg.bB0 = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bA1, Alg.bB0] <;> ring
@[local simp] lemma bA1_mul_bB1 : Alg.bA1 * Alg.bB1 = Alg.bF0 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bA1, Alg.bB1, Alg.bF0] <;> ring
@[local simp] lemma bB0_mul_bA0 : Alg.bB0 * Alg.bA0 = Alg.bF1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bB0, Alg.bA0, Alg.bF1] <;> ring
@[local simp] lemma bB0_mul_bA1 : Alg.bB0 * Alg.bA1 = Alg.bF1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bB0, Alg.bA1, Alg.bF1] <;> ring
@[local simp] lemma bB1_mul_bA0 : Alg.bB1 * Alg.bA0 = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bB1, Alg.bA0] <;> ring
@[local simp] lemma bB1_mul_bA1 : Alg.bB1 * Alg.bA1 = Alg.bF1 := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bB1, Alg.bA1, Alg.bF1] <;> ring
@[local simp] lemma bA0_mul_bC : Alg.bA0 * Alg.bC = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bA0, Alg.bC] <;> ring
@[local simp] lemma bA1_mul_bC : Alg.bA1 * Alg.bC = Alg.bG := by
  change Alg.mul _ _ = _; apply Alg.ext <;> dsimp [Alg.mul, Alg.bA1, Alg.bC, Alg.bG] <;> ring
@[local simp] lemma bB0_mul_bC : Alg.bB0 * Alg.bC = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bB0, Alg.bC] <;> ring
@[local simp] lemma bB1_mul_bC : Alg.bB1 * Alg.bC = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bB1, Alg.bC] <;> ring

noncomputable def Eij (i j : Fin 3) : Ae :=
  vIdem i ⊗ₜ[ℚ] MulOpposite.op (vIdem j)

lemma Eij_mul_self (i j : Fin 3) : Eij i j * Eij i j = Eij i j := by
  dsimp [Eij]
  rw [← MulOpposite.op_mul, vIdem_mul_self, vIdem_mul_self]

structure Pij (i j : Fin 3) : Type where
  val : Ae
  mul_idem : val * Eij i j = val

namespace Pij

lemma ext {i j : Fin 3} {x y : Pij i j} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance (i j : Fin 3) : Zero (Pij i j) := ⟨⟨0, zero_mul _⟩⟩
noncomputable instance (i j : Fin 3) : Add (Pij i j) :=
  ⟨fun x y => ⟨x.val + y.val, by rw [add_mul, x.mul_idem, y.mul_idem]⟩⟩
noncomputable instance (i j : Fin 3) : Neg (Pij i j) :=
  ⟨fun x => ⟨-x.val, by rw [neg_mul (x.val) (Eij i j), x.mul_idem]⟩⟩
noncomputable instance (i j : Fin 3) : Sub (Pij i j) :=
  ⟨fun x y => ⟨x.val - y.val, by rw [sub_mul, x.mul_idem, y.mul_idem]⟩⟩

noncomputable instance (i j : Fin 3) : AddCommGroup (Pij i j) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)

@[local simp] lemma zero_val (i j : Fin 3) : (0 : Pij i j).val = 0 := rfl
@[local simp] lemma add_val {i j : Fin 3} (x y : Pij i j) : (x + y).val = x.val + y.val := rfl
@[local simp] lemma neg_val {i j : Fin 3} (x : Pij i j) : (-x).val = -x.val := rfl
@[local simp] lemma sub_val {i j : Fin 3} (x y : Pij i j) : (x - y).val = x.val - y.val := rfl

noncomputable instance (i j : Fin 3) : Module Ae (Pij i j) where
  smul r x := ⟨r * x.val, by rw [mul_assoc, x.mul_idem]⟩
  one_smul x := ext (one_mul _)
  mul_smul r s x := ext (mul_assoc _ _ _)
  smul_zero r := ext (mul_zero _)
  smul_add r x y := ext (mul_add _ _ _)
  add_smul r s x := ext (add_mul _ _ _)
  zero_smul x := ext (zero_mul _)

noncomputable instance (i j : Fin 3) : Module ℚ (Pij i j) where
  smul q x := ⟨q • x.val, by rw [smul_mul_assoc, x.mul_idem]⟩
  one_smul x := ext (one_smul ℚ _)
  mul_smul q₁ q₂ x := ext (mul_smul q₁ q₂ _)
  smul_zero q := ext (smul_zero q)
  smul_add q x y := ext (smul_add q _ _)
  add_smul q₁ q₂ x := ext (add_smul q₁ q₂ _)
  zero_smul x := ext (zero_smul ℚ _)

@[local simp] lemma smul_ae_val {i j : Fin 3} (r : Ae) (x : Pij i j) :
    (r • x).val = r * x.val := rfl
@[local simp] lemma smul_q_val {i j : Fin 3} (q : ℚ) (x : Pij i j) :
    (q • x).val = q • x.val := rfl

instance (i j : Fin 3) : IsScalarTower ℚ Ae (Pij i j) where
  smul_assoc q r x := ext (smul_mul_assoc q r x.val)

instance (i j : Fin 3) : SMulCommClass ℚ Ae (Pij i j) where
  smul_comm q r x := ext (mul_smul_comm q r x.val).symm

instance (i j : Fin 3) : SMulCommClass Ae ℚ (Pij i j) where
  smul_comm r q x := ext (mul_smul_comm q r x.val)

end Pij

noncomputable def genPij (i j : Fin 3) : Pij i j :=
  ⟨Eij i j, Eij_mul_self i j⟩

lemma Pij_eq_smul_gen {i j : Fin 3} (x : Pij i j) : x = x.val • genPij i j :=
  Pij.ext x.mul_idem.symm

lemma Eij_smul_genPij (i j : Fin 3) : Eij i j • genPij i j = genPij i j :=
  Pij.ext (Eij_mul_self i j)

inductive Gen (n : ℕ) : Type
  | phi0 (k : Fin (n + 1)) : Gen n
  | phi1 (k : Fin (n + 1)) : Gen n
  | psi : Gen n
  deriving DecidableEq

def genEquivSum (n : ℕ) : Gen n ≃ (Fin (n + 1) ⊕ Fin (n + 1) ⊕ Unit) where
  toFun
    | .phi0 k => Sum.inl k
    | .phi1 k => Sum.inr (Sum.inl k)
    | .psi => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl k => .phi0 k
    | Sum.inr (Sum.inl k) => .phi1 k
    | Sum.inr (Sum.inr ()) => .psi
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance instFintypeGen (n : ℕ) : Fintype (Gen n) :=
  Fintype.ofEquiv _ (genEquivSum n).symm

def srcGen (n : ℕ) : Gen n → Fin 3
  | .phi0 _ => 0
  | .phi1 _ => 1
  | .psi => if n = 0 then 2 else if n % 2 = 0 then 0 else 1

def tgtGen (n : ℕ) : Gen n → Fin 3
  | .phi0 _ => if n % 2 = 0 then 0 else 1
  | .phi1 _ => if n % 2 = 0 then 1 else 0
  | .psi => 2

abbrev PMod (n : ℕ) : Type :=
  ∀ g : Gen n, Pij (srcGen n g) (tgtGen n g)

noncomputable instance instProjectivePMod (n : ℕ) : Module.Projective Ae (PMod n) := by
  let incl : PMod n →ₗ[Ae] (Gen n →₀ Ae) :=
    { toFun := fun x => Finsupp.equivFunOnFinite.symm (fun g => (x g).val)
      map_add' := fun x y => by ext g; rfl
      map_smul' := fun r x => by ext g; rfl }
  let retr : (Gen n →₀ Ae) →ₗ[Ae] PMod n :=
    { toFun := fun f g => ⟨f g * Eij (srcGen n g) (tgtGen n g), by rw [mul_assoc, Eij_mul_self]⟩
      map_add' := fun f₁ f₂ => by ext g; apply Pij.ext; exact add_mul _ _ _
      map_smul' := fun r f => by ext g; apply Pij.ext; exact mul_assoc _ _ _ }
  refine Module.Projective.of_split incl retr ?_
  apply LinearMap.ext
  intro x
  funext g
  exact Pij.ext (x g).mul_idem

noncomputable abbrev PObj (n : ℕ) : ModuleCat.{0} Ae :=
  ModuleCat.of Ae (PMod n)

noncomputable instance instProjectivePObj (n : ℕ) : Projective (PObj n) :=
  @ModuleCat.projective_of_categoryTheory_projective Ae _ (PObj n) (instProjectivePMod n)

lemma PMod_smul_smul {n : ℕ} (r s : Ae) (x : PMod n) : r • (s • x) = (r * s) • x := by
  funext g; exact Pij.ext (mul_assoc r s (x g).val).symm

lemma PMod_add_smul {n : ℕ} (r s : Ae) (x : PMod n) : (r + s) • x = r • x + s • x := by
  funext g; exact Pij.ext (add_mul r s (x g).val)

lemma PMod_sub_smul {n : ℕ} (r s : Ae) (x : PMod n) : (r - s) • x = r • x - s • x := by
  funext g; exact Pij.ext (sub_mul r s (x g).val)

lemma PMod_neg_smul {n : ℕ} (r : Ae) (x : PMod n) : (-r) • x = -(r • x) := by
  funext g; exact Pij.ext (neg_mul r (x g).val)

lemma PMod_zero_smul {n : ℕ} (x : PMod n) : (0 : Ae) • x = 0 := by
  funext g; exact Pij.ext (zero_mul (x g).val)

lemma PMod_q_smul_ae {n : ℕ} (q : ℚ) (r : Ae) (x : PMod n) : (q • r) • x = q • (r • x) := by
  funext g; exact Pij.ext (smul_mul_assoc q r (x g).val)

noncomputable def genP (n : ℕ) (g : Gen n) : PMod n :=
  Pi.single g (genPij (srcGen n g) (tgtGen n g))

noncomputable def pureP (n : ℕ) (g : Gen n) (a b : Alg) : PMod n :=
  (a ⊗ₜ[ℚ] MulOpposite.op b) • genP n g

lemma Eij_smul_genP (n : ℕ) (g : Gen n) :
    Eij (srcGen n g) (tgtGen n g) • genP n g = genP n g := by
  funext u
  by_cases h : u = g
  · subst h
    simp [genP, Eij_smul_genPij]
  · simp [genP, h]

lemma smul_pureP (n : ℕ) (g : Gen n) (l r a b : Alg) :
    (l ⊗ₜ[ℚ] MulOpposite.op r) • pureP n g a b = pureP n g (l * a) (b * r) := by
  dsimp [pureP]
  rw [PMod_smul_smul, Algebra.TensorProduct.tmul_mul_tmul]

lemma smul_one_pureP (n : ℕ) (g : Gen n) (l a b : Alg) :
    (l ⊗ₜ[ℚ] (1 : Algᵐᵒᵖ)) • pureP n g a b = pureP n g (l * a) b := by
  have h : (1 : Algᵐᵒᵖ) = MulOpposite.op (1 : Alg) := rfl
  rw [h, smul_pureP, mul_one]

lemma smul_left_smul_q {n : ℕ} (r : Ae) (q : ℚ) (x : PMod n) :
    r • (q • x) = q • (r • x) :=
  smul_comm r q x

lemma Eij_smul_pureP (n : ℕ) (g : Gen n) (i j : Fin 3) (a b : Alg) :
    Eij i j • pureP n g a b = pureP n g (vIdem i * a) (b * vIdem j) :=
  smul_pureP n g (vIdem i) (vIdem j) a b

lemma pureP_mul_vIdem_left (n : ℕ) (g : Gen n) (a b : Alg) :
    pureP n g (a * vIdem (srcGen n g)) b = pureP n g a b := by
  dsimp [pureP]
  have h : (a * vIdem (srcGen n g)) ⊗ₜ[ℚ] MulOpposite.op b =
      (a ⊗ₜ[ℚ] MulOpposite.op b) * (vIdem (srcGen n g) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, one_mul]
  have hg : (vIdem (srcGen n g) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • genP n g = genP n g := by
    conv_rhs => rw [← Eij_smul_genP n g]
    conv_lhs => rw [← Eij_smul_genP n g]
    rw [PMod_smul_smul]
    congr 1
    dsimp [Eij]
    rw [vIdem_mul_self, one_mul]
  rw [h, ← PMod_smul_smul, hg]

lemma pureP_vIdem_mul_right (n : ℕ) (g : Gen n) (a b : Alg) :
    pureP n g a (vIdem (tgtGen n g) * b) = pureP n g a b := by
  have h : a ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen n g) * b) =
      (a ⊗ₜ[ℚ] MulOpposite.op b) * ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen n g))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, mul_one]
  have hg : ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen n g))) • genP n g = genP n g := by
    conv_rhs => rw [← Eij_smul_genP n g]
    conv_lhs => rw [← Eij_smul_genP n g]
    rw [PMod_smul_smul]
    congr 1
    dsimp [Eij]
    rw [← MulOpposite.op_mul, one_mul, vIdem_mul_self]
  change (a ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen n g) * b)) • genP n g =
    (a ⊗ₜ[ℚ] MulOpposite.op b) • genP n g
  rw [h, ← PMod_smul_smul, hg]

lemma pureP_add_left (n : ℕ) (g : Gen n) (a₁ a₂ b : Alg) :
    pureP n g (a₁ + a₂) b = pureP n g a₁ b + pureP n g a₂ b := by
  dsimp [pureP]; rw [TensorProduct.add_tmul, PMod_add_smul]

lemma pureP_add_right (n : ℕ) (g : Gen n) (a b₁ b₂ : Alg) :
    pureP n g a (b₁ + b₂) = pureP n g a b₁ + pureP n g a b₂ := by
  dsimp [pureP]; rw [TensorProduct.tmul_add, PMod_add_smul]

lemma pureP_sub_left (n : ℕ) (g : Gen n) (a₁ a₂ b : Alg) :
    pureP n g (a₁ - a₂) b = pureP n g a₁ b - pureP n g a₂ b := by
  dsimp [pureP]; rw [TensorProduct.sub_tmul, PMod_sub_smul]

lemma pureP_sub_right (n : ℕ) (g : Gen n) (a b₁ b₂ : Alg) :
    pureP n g a (b₁ - b₂) = pureP n g a b₁ - pureP n g a b₂ := by
  dsimp [pureP]; rw [TensorProduct.tmul_sub, PMod_sub_smul]

lemma pureP_neg_left (n : ℕ) (g : Gen n) (a b : Alg) :
    pureP n g (-a) b = -pureP n g a b := by
  dsimp [pureP]; rw [TensorProduct.neg_tmul, PMod_neg_smul]

lemma pureP_neg_right (n : ℕ) (g : Gen n) (a b : Alg) :
    pureP n g a (-b) = -pureP n g a b := by
  dsimp [pureP]; rw [TensorProduct.tmul_neg, PMod_neg_smul]

lemma pureP_smul_left (n : ℕ) (g : Gen n) (r : ℚ) (a b : Alg) :
    pureP n g (r • a) b = r • pureP n g a b := by
  dsimp [pureP]; rw [← TensorProduct.smul_tmul', PMod_q_smul_ae]

lemma pureP_smul_right (n : ℕ) (g : Gen n) (r : ℚ) (a b : Alg) :
    pureP n g a (r • b) = r • pureP n g a b := by
  dsimp [pureP]; rw [TensorProduct.tmul_smul, PMod_q_smul_ae]

@[local simp] lemma pureP_zero_left (n : ℕ) (g : Gen n) (b : Alg) : pureP n g 0 b = 0 := by
  dsimp [pureP]; rw [TensorProduct.zero_tmul, PMod_zero_smul]

@[local simp] lemma pureP_zero_right (n : ℕ) (g : Gen n) (a : Alg) : pureP n g a 0 = 0 := by
  dsimp [pureP]; rw [TensorProduct.tmul_zero, PMod_zero_smul]

noncomputable def mkPModHom {n : ℕ} {M : Type} [AddCommGroup M] [Module Ae M]
    (vals : Gen n → M) : PMod n →ₗ[Ae] M where
  toFun x := ∑ g : Gen n, (x g).val • vals g
  map_add' x y := by
    simp only [Pi.add_apply, Pij.add_val, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    change (r * (x g).val) • vals g = r • ((x g).val • vals g)
    rw [mul_smul]

lemma mkPModHom_gen {n : ℕ} {M : Type} [AddCommGroup M] [Module Ae M]
    (vals : Gen n → M) (hvals : ∀ g, Eij (srcGen n g) (tgtGen n g) • vals g = vals g)
    (g : Gen n) :
    mkPModHom vals (genP n g) = vals g := by
  dsimp [mkPModHom, genP]
  rw [Finset.sum_eq_single g]
  · simp [genPij, hvals g]
  · intro u _ hug
    rw [Pi.single_eq_of_ne hug, Pij.zero_val]
    exact zero_smul Ae (vals u)
  · intro hg; exact absurd (Finset.mem_univ g) hg

lemma mkPModHom_pure {n : ℕ} {M : Type} [AddCommGroup M] [Module Ae M]
    (vals : Gen n → M) (hvals : ∀ g, Eij (srcGen n g) (tgtGen n g) • vals g = vals g)
    (g : Gen n) (a b : Alg) :
    mkPModHom vals (pureP n g a b) = (a ⊗ₜ[ℚ] MulOpposite.op b) • vals g := by
  dsimp [pureP]
  rw [map_smul, mkPModHom_gen vals hvals g]

lemma PMod_eq_sum_smul_gen {n : ℕ} (x : PMod n) :
    x = ∑ g : Gen n, (x g).val • genP n g := by
  funext u
  rw [Finset.sum_apply, Finset.sum_eq_single u]
  · simp only [genP, Pi.smul_apply, Pi.single_eq_same]
    exact Pij_eq_smul_gen (x u)
  · intro g _ hgu
    simp [genP, Pi.single_eq_of_ne (Ne.symm hgu)]
  · intro hu; exact absurd (Finset.mem_univ u) hu

lemma PMod_aeLinearMap_ext {n : ℕ} {M : Type} [AddCommGroup M] [Module Ae M]
    {f₁ f₂ : PMod n →ₗ[Ae] M} (h : ∀ g : Gen n, f₁ (genP n g) = f₂ (genP n g)) :
    f₁ = f₂ := by
  apply LinearMap.ext
  intro x
  have hx := PMod_eq_sum_smul_gen x
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, map_smul, h g]

lemma PMod_qLinearMap_ext {n : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    {f₁ f₂ : PMod n →ₗ[ℚ] M}
    (h : ∀ (g : Gen n) (a b : Alg), f₁ (pureP n g a b) = f₂ (pureP n g a b)) :
    f₁ = f₂ := by
  apply LinearMap.ext
  intro x
  have hx := PMod_eq_sum_smul_gen x
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  induction (x g).val using TensorProduct.induction_on with
  | zero => rw [PMod_zero_smul, map_zero, map_zero]
  | tmul a bop =>
    rcases bop with ⟨b⟩
    exact h g a b
  | add t₁ t₂ ht₁ ht₂ =>
    rw [PMod_add_smul, map_add, map_add, ht₁, ht₂]

lemma PMod_qLinearMap_ext_basis {n : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    {f₁ f₂ : PMod n →ₗ[ℚ] M}
    (h : ∀ (g : Gen n) (a : Alg) (j : Fin 11),
      f₁ (pureP n g a (algBasis j)) = f₂ (pureP n g a (algBasis j))) :
    f₁ = f₂ := by
  apply PMod_qLinearMap_ext
  intro g a b
  rw [alg_eq_sum_basis b]
  have hlin : pureP n g a (∑ j : Fin 11, (Alg.toFin11 b j) • algBasis j) =
      ∑ j : Fin 11, (Alg.toFin11 b j) • pureP n g a (algBasis j) := by
    dsimp [pureP]
    have hop : MulOpposite.op (∑ j : Fin 11, (Alg.toFin11 b j) • algBasis j) =
        ∑ j : Fin 11, MulOpposite.op ((Alg.toFin11 b j) • algBasis j) :=
      map_sum MulOpposite.opAddEquiv _ _
    rw [hop, TensorProduct.tmul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MulOpposite.op_smul, TensorProduct.tmul_smul, smul_assoc]
  rw [hlin, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, h g a j]

def fixedSub (i j : Fin 3) (M : Type) [AddCommGroup M] [Module Ae M]
    [Module ℚ M] [IsScalarTower ℚ Ae M] : Submodule ℚ M where
  carrier := { m : M | Eij i j • m = m }
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [smul_add, ha, hb]
  zero_mem' := by simp
  smul_mem' r m hm := by
    simp only [Set.mem_ofPred_eq] at hm ⊢
    calc Eij i j • (r • m)
        = Eij i j • ((algebraMap ℚ Ae r) • m) := by rw [algebraMap_smul]
      _ = (Eij i j * algebraMap ℚ Ae r) • m := by rw [smul_smul]
      _ = (algebraMap ℚ Ae r * Eij i j) • m := by rw [Algebra.commutes]
      _ = r • (Eij i j • m) := by rw [mul_smul, algebraMap_smul]
      _ = r • m := by rw [hm]

noncomputable def homPModEquiv (n : ℕ) (M : Type) [AddCommGroup M] [Module Ae M]
    [Module ℚ M] [IsScalarTower ℚ Ae M] :
    (PMod n →ₗ[Ae] M) ≃ₗ[ℚ] (∀ g : Gen n, fixedSub (srcGen n g) (tgtGen n g) M) where
  toFun f g := ⟨f (genP n g), by change Eij _ _ • f (genP n g) = f (genP n g); rw [← map_smul, Eij_smul_genP]⟩
  invFun v := mkPModHom (fun g => (v g).1)
  left_inv f := by
    apply PMod_aeLinearMap_ext
    intro g
    exact mkPModHom_gen (fun u => f (genP n u))
      (fun u => by rw [← map_smul, Eij_smul_genP]) g
  right_inv v := by
    funext g
    apply Subtype.ext
    exact mkPModHom_gen (fun u => (v u).1) (fun u => (v u).2) g
  map_add' f₁ f₂ := by funext g; rfl
  map_smul' r f := by funext g; rfl

/-! #### Binomial shift coefficients -/

def shiftC (n j k : ℕ) : ℚ :=
  if j ≤ k then (-1 : ℚ) ^ (k - j) * (Nat.choose (n - j) (k - j) : ℚ) else 0

lemma shiftC_zero_right (n j : ℕ) : shiftC n j 0 = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj; simp [shiftC]
  · have hle : ¬ j ≤ 0 := by omega
    simp [shiftC, hj, hle]

lemma shiftC_of_gt {n j k : ℕ} (hj : j ≤ n) (hk : n < k) : shiftC n j k = 0 := by
  have hle : j ≤ k := by omega
  have hlt : n - j < k - j := by omega
  simp [shiftC, hle, Nat.choose_eq_zero_of_lt hlt]

lemma shiftC_succ_succ (n j k : ℕ) : shiftC (n + 1) (j + 1) (k + 1) = shiftC n j k := by
  simp [shiftC]

lemma shiftC_pascal (n j k : ℕ) (hj : j ≤ n) :
    shiftC (n + 1) j (k + 1) = shiftC n j (k + 1) - shiftC n j k := by
  by_cases h1 : k + 1 < j
  · have h2 : ¬ j ≤ k + 1 := by omega
    have h3 : ¬ j ≤ k := by omega
    simp [shiftC, h2, h3]
  · by_cases h2 : j = k + 1
    · subst h2
      have h3 : ¬ k + 1 ≤ k := by omega
      simp [shiftC, h3]
    · have hjk : j ≤ k := by omega
      have hjk1 : j ≤ k + 1 := by omega
      have hsub1 : n + 1 - j = (n - j) + 1 := by omega
      have hsub2 : k + 1 - j = (k - j) + 1 := by omega
      simp only [shiftC, hjk, hjk1, ↓reduceIte, hsub1, hsub2, Nat.choose_succ_succ,
        Nat.cast_add, pow_succ]
      ring

lemma shiftC_cancel_dL (n r k : ℕ) (hr : r ≤ n) :
    shiftC (n + 1) r k + shiftC (n + 1) (r + 1) k - shiftC (n + 1) (r + 1) (k + 1) = 0 := by
  cases k with
  | zero =>
    rw [shiftC_zero_right, shiftC_zero_right, shiftC_succ_succ, shiftC_zero_right]
    simp
  | succ k' =>
    rw [shiftC_pascal n r k' hr, shiftC_succ_succ, shiftC_succ_succ]
    ring

lemma shiftC_cancel_mix0 (n j k : ℕ) (hj : j ≤ n) (hk : k ≤ n + 2) :
    (if k < n + 2 then (if 0 < k then shiftC n j (k - 1) else 0) else 0) -
      (if 0 < k then shiftC (n + 1) j (k - 1) else 0) -
      (if 0 < k then shiftC (n + 1) (j + 1) (k - 1) else 0) = 0 := by
  cases k with
  | zero => simp
  | succ k' =>
    cases k' with
    | zero =>
      have hlt : 1 < n + 2 := by omega
      simp [hlt, shiftC_zero_right]
    | succ k'' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      rw [shiftC_pascal n j k'' hj, shiftC_succ_succ]
      by_cases hlt : k'' + 2 < n + 2
      · simp only [hlt, ↓reduceIte]; ring
      · have hgt : n < k'' + 1 := by omega
        have hzero : shiftC n j (k'' + 1) = 0 := shiftC_of_gt hj hgt
        simp only [hlt, ↓reduceIte, hzero]; ring

lemma shiftC_cancel_mix1 (n j k : ℕ) (hj : j ≤ n) :
    (if k < n + 2 then (-shiftC n j k) else 0) - (-shiftC (n + 1) j k) -
      (-shiftC (n + 1) (j + 1) k) = 0 := by
  cases k with
  | zero =>
    have hlt : 0 < n + 2 := by omega
    simp only [hlt, ↓reduceIte, shiftC_zero_right, Nat.succ_ne_zero]
    ring
  | succ k' =>
    rw [shiftC_pascal n j k' hj, shiftC_succ_succ]
    by_cases hlt : k' + 1 < n + 2
    · simp only [hlt, ↓reduceIte]; ring
    · have hgt : n < k' + 1 := by omega
      have hzero : shiftC n j (k' + 1) = 0 := shiftC_of_gt hj hgt
      simp only [hlt, ↓reduceIte, hzero]; ring

/-! #### Augmentation `ε` and differential `d = dL + dR` -/

noncomputable def ε_hom :
    @LinearMap Ae Ae _ _ (RingHom.id Ae) (PMod 0) Alg _ _ _ (instModuleTensorProductMop ℚ Alg) :=
  let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
  mkPModHom (M := Alg) (fun g => vIdem (srcGen 0 g))

noncomputable def ε_mor : PObj 0 ⟶ OMA.S_mo_379199.diagBimodule ℚ Alg :=
  ModuleCat.ofHom (R := Ae) (X := PObj 0) (Y := OMA.S_mo_379199.diagBimodule ℚ Alg) ε_hom

lemma Eij_smul_vIdem_zero (g : Gen 0) :
    let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
    Eij (srcGen 0 g) (tgtGen 0 g) • vIdem (srcGen 0 g) = vIdem (srcGen 0 g) := by
  let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
  have hst : tgtGen 0 g = srcGen 0 g := by cases g <;> rfl
  rw [hst]
  dsimp [Eij]
  rw [TensorProduct.Algebra.smul_def]
  change vIdem (srcGen 0 g) * (vIdem (srcGen 0 g) * vIdem (srcGen 0 g)) = vIdem (srcGen 0 g)
  rw [vIdem_mul_self, vIdem_mul_self]

lemma ε_hom_pure (g : Gen 0) (a b : Alg) :
    ε_hom (pureP 0 g a b) = a * vIdem (srcGen 0 g) * b := by
  let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
  have h := mkPModHom_pure (M := Alg) (fun u => vIdem (srcGen 0 u)) Eij_smul_vIdem_zero g a b
  change ε_hom (pureP 0 g a b) = (a ⊗ₜ[ℚ] MulOpposite.op b) • vIdem (srcGen 0 g) at h
  rw [h, TensorProduct.Algebra.smul_def]
  change a * (vIdem (srcGen 0 g) * b) = a * vIdem (srcGen 0 g) * b
  rw [mul_assoc]

noncomputable def dL_gen (n : ℕ) : Gen (n + 1) → PMod n
  | .phi0 k =>
      (if h : k.1 < n + 1 then
        pureP n (.phi1 ⟨k.1, h⟩) Alg.bA0 (vIdem (tgtGen (n + 1) (.phi0 k))) else 0) +
      (if h : 0 < k.1 then
        pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 (vIdem (tgtGen (n + 1) (.phi0 k))) else 0)
  | .phi1 k =>
      ∑ j : Fin (n + 1),
        ((if 0 < k.1 then
          shiftC n j.1 (k.1 - 1) • pureP n (.phi0 j) Alg.bB0 (vIdem (tgtGen (n + 1) (.phi1 k)))
        else 0) +
        (-shiftC n j.1 k.1) • pureP n (.phi0 j) Alg.bB1 (vIdem (tgtGen (n + 1) (.phi1 k))))
  | .psi =>
      if n = 0 then pureP n .psi Alg.bC Alg.bE2
      else if n % 2 = 0 then pureP n .psi Alg.bB1 Alg.bE2
      else pureP n .psi Alg.bA0 Alg.bE2

noncomputable def dR_gen (n : ℕ) : Gen (n + 1) → PMod n
  | .phi0 k =>
      if n % 2 = 0 then
        (if h : k.1 < n + 1 then pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0) +
        (if h : 0 < k.1 then
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1)
        else 0)
      else
        (if h : k.1 < n + 1 then pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0) +
        (if h : 0 < k.1 then
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        else 0)
  | .phi1 k =>
      if n % 2 = 0 then
        (if h : k.1 < n + 1 then pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0) +
        (if h : 0 < k.1 then
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        else 0)
      else
        (if h : k.1 < n + 1 then pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0) +
        (if h : 0 < k.1 then
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1)
        else 0)
  | .psi =>
      if n % 2 = 0 then
        (-((-1 : ℚ) ^ (n / 2))) • pureP n (.phi1 ⟨0, Nat.succ_pos n⟩) Alg.bE1 Alg.bC
      else
        ((-1 : ℚ) ^ (n / 2)) • pureP n (.phi0 ⟨0, Nat.succ_pos n⟩) Alg.bE0 Alg.bC

lemma Eij_smul_dL_gen (n : ℕ) (g : Gen (n + 1)) :
    Eij (srcGen (n + 1) g) (tgtGen (n + 1) g) • dL_gen n g = dL_gen n g := by
  cases g with
  | phi0 k =>
    dsimp [dL_gen, srcGen]
    rw [smul_add]
    congr 1
    · split_ifs
      · rw [Eij_smul_pureP, vIdem_0, bE0_mul_bA0, vIdem_mul_self]
      · simp
    · split_ifs
      · rw [Eij_smul_pureP, vIdem_0, bE0_mul_bA1, vIdem_mul_self]
      · simp
  | phi1 k =>
    dsimp [dL_gen, srcGen]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_add]
    congr 1
    · split_ifs
      · rw [smul_comm, Eij_smul_pureP, vIdem_1, bE1_mul_bB0, vIdem_mul_self]
      · simp
    · rw [smul_comm, Eij_smul_pureP, vIdem_1, bE1_mul_bB1, vIdem_mul_self]
  | psi =>
    dsimp [dL_gen, srcGen, tgtGen]
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte]
      rw [Eij_smul_pureP]
      change pureP 0 .psi (Alg.bE1 * Alg.bC) (Alg.bE2 * Alg.bE2) = pureP 0 .psi Alg.bC Alg.bE2
      rw [bE1_mul_bC, bE2_mul_bE2]
    · by_cases he : n % 2 = 0
      · have hodd : (n + 1) % 2 ≠ 0 := by omega
        simp only [h0, he, hodd, ↓reduceIte]
        rw [Eij_smul_pureP, vIdem_1, vIdem_2, bE1_mul_bB1, bE2_mul_bE2]
      · have heven : (n + 1) % 2 = 0 := by omega
        simp only [h0, he, heven, ↓reduceIte]
        rw [Eij_smul_pureP, vIdem_0, vIdem_2, bE0_mul_bA0, bE2_mul_bE2]

lemma Eij_smul_dR_gen (n : ℕ) (g : Gen (n + 1)) :
    Eij (srcGen (n + 1) g) (tgtGen (n + 1) g) • dR_gen n g = dR_gen n g := by
  cases g with
  | phi0 k =>
    dsimp [dR_gen, srcGen, tgtGen]
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      simp only [he, hodd, ↓reduceIte]
      rw [smul_add]
      congr 1
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_0, vIdem_1, bE0_mul_bE0, neg_mul, bA0_mul_bE1]
        · simp
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_0, vIdem_1, bE0_mul_bE0, sub_mul, smul_mul_assoc,
            bA0_mul_bE1, bA1_mul_bE1]
        · simp
    · have heven : (n + 1) % 2 = 0 := by omega
      simp only [he, heven, ↓reduceIte]
      rw [smul_add]
      congr 1
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_0, bE0_mul_bE0, neg_mul, bB1_mul_bE0]
        · simp
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_0, bE0_mul_bE0, add_mul, smul_mul_assoc,
            bB0_mul_bE0, bB1_mul_bE0]
        · simp
  | phi1 k =>
    dsimp [dR_gen, srcGen, tgtGen]
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      simp only [he, hodd, ↓reduceIte]
      rw [smul_add]
      congr 1
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_1, vIdem_0, bE1_mul_bE1, bB1_mul_bE0]
        · simp
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_1, vIdem_0, bE1_mul_bE1, sub_mul, neg_mul,
            smul_mul_assoc, bB0_mul_bE0, bB1_mul_bE0]
        · simp
    · have heven : (n + 1) % 2 = 0 := by omega
      simp only [he, heven, ↓reduceIte]
      rw [smul_add]
      congr 1
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_1, bE1_mul_bE1, bA0_mul_bE1]
        · simp
      · split_ifs
        · rw [Eij_smul_pureP, vIdem_1, bE1_mul_bE1, add_mul, neg_mul,
            smul_mul_assoc, bA0_mul_bE1, bA1_mul_bE1]
        · simp
  | psi =>
    dsimp [dR_gen, srcGen, tgtGen]
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      simp only [he, hodd, ↓reduceIte]
      rw [smul_comm, Eij_smul_pureP, vIdem_1, vIdem_2, bE1_mul_bE1, bC_mul_bE2]
    · have heven : (n + 1) % 2 = 0 := by omega
      simp only [he, heven, ↓reduceIte]
      rw [smul_comm, Eij_smul_pureP, vIdem_0, vIdem_2, bE0_mul_bE0, bC_mul_bE2]

noncomputable def dL_hom (n : ℕ) : PMod (n + 1) →ₗ[Ae] PMod n :=
  mkPModHom (dL_gen n)

noncomputable def dR_hom (n : ℕ) : PMod (n + 1) →ₗ[Ae] PMod n :=
  mkPModHom (dR_gen n)

noncomputable def d_hom (n : ℕ) : PMod (n + 1) →ₗ[Ae] PMod n :=
  dL_hom n + dR_hom n

noncomputable def d_mor (n : ℕ) : PObj (n + 1) ⟶ PObj n :=
  ModuleCat.ofHom (d_hom n)

lemma dL_hom_gen (n : ℕ) (g : Gen (n + 1)) : dL_hom n (genP (n + 1) g) = dL_gen n g :=
  mkPModHom_gen (dL_gen n) (Eij_smul_dL_gen n) g

lemma dR_hom_gen (n : ℕ) (g : Gen (n + 1)) : dR_hom n (genP (n + 1) g) = dR_gen n g :=
  mkPModHom_gen (dR_gen n) (Eij_smul_dR_gen n) g

lemma dL_hom_pure (n : ℕ) (g : Gen (n + 1)) (a b : Alg) :
    dL_hom n (pureP (n + 1) g a b) = (a ⊗ₜ[ℚ] MulOpposite.op b) • dL_gen n g :=
  mkPModHom_pure (dL_gen n) (Eij_smul_dL_gen n) g a b

lemma dR_hom_pure (n : ℕ) (g : Gen (n + 1)) (a b : Alg) :
    dR_hom n (pureP (n + 1) g a b) = (a ⊗ₜ[ℚ] MulOpposite.op b) • dR_gen n g :=
  mkPModHom_pure (dR_gen n) (Eij_smul_dR_gen n) g a b

lemma ε_comp_d_zero :
    let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
    ε_hom.comp (d_hom 0) = 0 := by
  let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
  apply PMod_aeLinearMap_ext
  intro g
  change ε_hom (dL_hom 0 (genP 1 g) + dR_hom 0 (genP 1 g)) = 0
  rw [map_add, dL_hom_gen, dR_hom_gen]
  cases g with
  | phi0 k =>
    fin_cases k
    · dsimp [dL_gen, dR_gen, tgtGen]
      simp [ε_hom_pure, srcGen]
    · dsimp [dL_gen, dR_gen, tgtGen]
      simp [ε_hom_pure, srcGen]
  | phi1 k =>
    fin_cases k
    · dsimp [dL_gen, dR_gen, tgtGen]
      simp [shiftC_zero_right, ε_hom_pure, srcGen]
    · dsimp [dL_gen, dR_gen, tgtGen]
      simp [shiftC_zero_right, shiftC_of_gt (le_refl 0) Nat.zero_lt_one,
        ε_hom_pure, srcGen]
  | psi =>
    dsimp [dL_gen, dR_gen]
    simp [ε_hom_pure, srcGen]

lemma d_zero_comp_ε : d_mor 0 ≫ ε_mor = 0 :=
  ModuleCat.hom_ext ε_comp_d_zero

lemma dL_comp_dL (n : ℕ) : (dL_hom n).comp (dL_hom (n + 1)) = 0 := by
  apply PMod_aeLinearMap_ext
  intro g
  rw [LinearMap.comp_apply, LinearMap.zero_apply, dL_hom_gen]
  cases g with
  | phi0 k =>
    dsimp [dL_gen]
    rw [map_add]
    have h1 : dL_hom n (if h : k.1 < n + 2 then
          pureP (n + 1) (.phi1 ⟨k.1, h⟩) Alg.bA0 (vIdem (tgtGen (n + 2) (.phi0 k))) else 0) =
        ∑ j : Fin (n + 1), if 0 < k.1 ∧ k.1 < n + 2 then
          shiftC n j.1 (k.1 - 1) • pureP n (.phi0 j) Alg.bF0 (vIdem (tgtGen (n + 2) (.phi0 k)))
        else 0 := by
      by_cases hlt : k.1 < n + 2
      · simp only [hlt, ↓reduceDIte]
        rw [dL_hom_pure]
        dsimp [dL_gen]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have ht : tgtGen (n + 1) (.phi1 ⟨k.1, hlt⟩) = tgtGen (n + 2) (.phi0 k) := by
          dsimp [tgtGen]; split_ifs <;> first | rfl | omega
        rw [ht, smul_add]
        have hB1 : (Alg.bA0 ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen (n + 2) (.phi0 k)))) •
            ((-shiftC n j.1 k.1) • pureP n (.phi0 j) Alg.bB1 (vIdem (tgtGen (n + 2) (.phi0 k)))) = 0 := by
          rw [smul_comm, smul_pureP, bA0_mul_bB1, pureP_zero_left, smul_zero]
        rw [hB1, add_zero]
        by_cases hpos : 0 < k.1
        · simp only [hpos, and_self, ↓reduceIte]
          rw [smul_comm, smul_pureP, bA0_mul_bB0, vIdem_mul_self]
        · simp [hpos]
      · simp [hlt]
    have h2 : dL_hom n (if h : 0 < k.1 then
          pureP (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 (vIdem (tgtGen (n + 2) (.phi0 k))) else 0) =
        ∑ j : Fin (n + 1), if 0 < k.1 then
          (-shiftC n j.1 (k.1 - 1)) • pureP n (.phi0 j) Alg.bF0 (vIdem (tgtGen (n + 2) (.phi0 k)))
        else 0 := by
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte, ↓reduceIte]
        rw [dL_hom_pure]
        dsimp [dL_gen]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have ht : tgtGen (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) = tgtGen (n + 2) (.phi0 k) := by
          dsimp [tgtGen]; split_ifs <;> first | rfl | omega
        rw [ht, smul_add]
        have hB0 : (Alg.bA1 ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen (n + 2) (.phi0 k)))) •
            (if 0 < k.1 - 1 then
              shiftC n j.1 (k.1 - 1 - 1) • pureP n (.phi0 j) Alg.bB0 (vIdem (tgtGen (n + 2) (.phi0 k)))
            else 0) = 0 := by
          split_ifs
          · rw [smul_comm, smul_pureP, bA1_mul_bB0, pureP_zero_left, smul_zero]
          · simp
        rw [hB0, zero_add, smul_comm, smul_pureP, bA1_mul_bB1, vIdem_mul_self]
      · simp [hpos]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hpos : 0 < k.1
    · by_cases hlt : k.1 < n + 2
      · simp [hpos, hlt]
      · have hk : k.1 - 1 = n + 1 := by omega
        have hsc : shiftC n j.1 (k.1 - 1) = 0 := by
          rw [hk]; exact shiftC_of_gt (by omega) (by omega)
        simp [hpos, hlt, hsc]
    · simp [hpos]
  | phi1 k =>
    dsimp [dL_gen]
    rw [map_sum]
    have hterm : ∀ j : Fin (n + 2),
        dL_hom n ((if 0 < k.1 then
            shiftC (n + 1) j.1 (k.1 - 1) • pureP (n + 1) (.phi0 j) Alg.bB0 (vIdem (tgtGen (n + 2) (.phi1 k)))
          else 0) +
          (-shiftC (n + 1) j.1 k.1) • pureP (n + 1) (.phi0 j) Alg.bB1 (vIdem (tgtGen (n + 2) (.phi1 k)))) =
        (if h : j.1 < n + 1 then
          (if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0) •
            pureP n (.phi1 ⟨j.1, h⟩) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) else 0) +
        (if h : 0 < j.1 then
          ((if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0) - shiftC (n + 1) j.1 k.1) •
            pureP n (.phi1 ⟨j.1 - 1, by omega⟩) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) else 0) := by
      intro j
      have ht : tgtGen (n + 1) (.phi0 j) = tgtGen (n + 2) (.phi1 k) := by
        dsimp [tgtGen]; split_ifs <;> first | rfl | omega
      rw [map_add, LinearMap.map_smul_of_tower, dL_hom_pure]
      have hB1part : (Alg.bB1 ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen (n + 2) (.phi1 k)))) • dL_gen n (.phi0 j) =
          if h : 0 < j.1 then
            pureP n (.phi1 ⟨j.1 - 1, by omega⟩) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k)))
          else 0 := by
        dsimp [dL_gen]
        rw [ht, smul_add]
        have hz : (Alg.bB1 ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen (n + 2) (.phi1 k)))) •
            (if h : j.1 < n + 1 then
              pureP n (.phi1 ⟨j.1, h⟩) Alg.bA0 (vIdem (tgtGen (n + 2) (.phi1 k))) else 0) = 0 := by
          split_ifs
          · rw [smul_pureP, bB1_mul_bA0, pureP_zero_left]
          · simp
        rw [hz, zero_add]
        split_ifs
        · rw [smul_pureP, bB1_mul_bA1, vIdem_mul_self]
        · simp
      rw [hB1part]
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceIte, LinearMap.map_smul_of_tower, dL_hom_pure]
        have hB0part : (Alg.bB0 ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen (n + 2) (.phi1 k)))) • dL_gen n (.phi0 j) =
            (if h : j.1 < n + 1 then
              pureP n (.phi1 ⟨j.1, h⟩) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) else 0) +
            (if h : 0 < j.1 then
              pureP n (.phi1 ⟨j.1 - 1, by omega⟩) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) else 0) := by
          dsimp [dL_gen]
          rw [ht, smul_add]
          congr 1
          · split_ifs
            · rw [smul_pureP, bB0_mul_bA0, vIdem_mul_self]
            · simp
          · split_ifs
            · rw [smul_pureP, bB0_mul_bA1, vIdem_mul_self]
            · simp
        rw [hB0part, smul_add]
        split_ifs with hlt hjp
        · rw [add_assoc, ← add_smul]; congr 2; ring
        · simp
        · rw [smul_zero, zero_add, zero_add, ← add_smul]; congr 1; ring
        · simp
      · simp only [hpos, ↓reduceIte, map_zero, zero_add, zero_smul, zero_sub]
        split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hsum1 :
        (∑ j : Fin (n + 2), if h : j.1 < n + 1 then
          (if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0) •
            pureP n (.phi1 ⟨j.1, h⟩) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) else 0) =
        ∑ r : Fin (n + 1),
          (if 0 < k.1 then shiftC (n + 1) r.1 (k.1 - 1) else 0) •
            pureP n (.phi1 r) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl, add_zero]
    have hsum2 :
        (∑ j : Fin (n + 2), if h : 0 < j.1 then
          ((if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0) - shiftC (n + 1) j.1 k.1) •
            pureP n (.phi1 ⟨j.1 - 1, by omega⟩) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) else 0) =
        ∑ r : Fin (n + 1),
          ((if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0) - shiftC (n + 1) (r.1 + 1) k.1) •
            pureP n (.phi1 r) Alg.bF1 (vIdem (tgtGen (n + 2) (.phi1 k))) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_pos,
        Nat.add_sub_cancel]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← add_smul]
    have hcoeff : (if 0 < k.1 then shiftC (n + 1) r.1 (k.1 - 1) else 0) +
        ((if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0) -
          shiftC (n + 1) (r.1 + 1) k.1) = 0 := by
      cases hk : k.1 with
      | zero =>
        simp [shiftC_zero_right]
      | succ k' =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
        have := shiftC_cancel_dL n r.1 k' (by omega)
        linarith
    rw [hcoeff, zero_smul]
  | psi =>
    dsimp [dL_gen]
    by_cases h0 : n = 0
    · subst h0
      change dL_hom 0 (pureP 1 .psi Alg.bA0 Alg.bE2) = 0
      rw [dL_hom_pure]
      dsimp [dL_gen]
      rw [smul_pureP, bA0_mul_bC, pureP_zero_left]
    · by_cases he : n % 2 = 0
      · have hodd : (n + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, dL_hom_pure]
        dsimp [dL_gen]
        simp only [h0, he, ↓reduceIte, smul_pureP, bA0_mul_bB1, pureP_zero_left]
      · have heven : (n + 1) % 2 = 0 := by omega
        simp only [heven, ↓reduceIte, dL_hom_pure]
        dsimp [dL_gen]
        simp only [h0, he, ↓reduceIte, smul_pureP, bB1_mul_bA0, pureP_zero_left]

lemma twoTerm_right_comp_zero {n : ℕ} (f0 : Fin (n + 1) → Gen n) (f1 : Fin (n + 2) → Gen (n + 1))
    (e X₁ Y₁ X₂ Y₂ : Alg) (hX : X₁ * X₂ = 0) (hXY : Y₁ * X₂ + X₁ * Y₂ = 0) (hY : Y₁ * Y₂ = 0)
    (T : PMod (n + 1) →ₗ[Ae] PMod n)
    (hT : ∀ j : Fin (n + 2), T (genP (n + 1) (f1 j)) =
      (if h : j.1 < n + 1 then pureP n (f0 ⟨j.1, h⟩) e X₁ else 0) +
      (if h : 0 < j.1 then pureP n (f0 ⟨j.1 - 1, by omega⟩) e Y₁ else 0))
    (k : Fin (n + 3)) :
    T ((if h : k.1 < n + 2 then pureP (n + 1) (f1 ⟨k.1, h⟩) e X₂ else 0) +
       (if h : 0 < k.1 then pureP (n + 1) (f1 ⟨k.1 - 1, by omega⟩) e Y₂ else 0)) = 0 := by
  have hTp : ∀ (j : Fin (n + 2)) (R : Alg),
      T (pureP (n + 1) (f1 j) e R) =
      (if h : j.1 < n + 1 then pureP n (f0 ⟨j.1, h⟩) (e * e) (X₁ * R) else 0) +
      (if h : 0 < j.1 then pureP n (f0 ⟨j.1 - 1, by omega⟩) (e * e) (Y₁ * R) else 0) := by
    intro j R
    dsimp [pureP]
    rw [map_smul, hT j, smul_add]
    congr 1
    · split_ifs
      · exact smul_pureP n (f0 _) e R e X₁
      · simp
    · split_ifs
      · exact smul_pureP n (f0 _) e R e Y₁
      · simp
  rw [map_add]
  by_cases hlt : k.1 < n + 2
  · by_cases hpos : 0 < k.1
    · simp only [hlt, hpos, ↓reduceDIte, hTp]
      have h1 : (if h : k.1 < n + 1 then pureP n (f0 ⟨k.1, h⟩) (e * e) (X₁ * X₂) else 0) = 0 := by
        split_ifs
        · rw [hX, pureP_zero_right]
        · rfl
      have h2 : (if h : 0 < k.1 - 1 then pureP n (f0 ⟨k.1 - 1 - 1, by omega⟩) (e * e) (Y₁ * Y₂) else 0) = 0 := by
        split_ifs
        · rw [hY, pureP_zero_right]
        · rfl
      have hlt' : k.1 - 1 < n + 1 := by omega
      simp only [h1, h2, hlt', ↓reduceDIte, zero_add, add_zero]
      rw [← pureP_add_right, hXY, pureP_zero_right]
    · have hk0 : k.1 = 0 := by omega
      have hlt0 : k.1 < n + 1 := by omega
      simp only [hlt, hpos, hlt0, ↓reduceDIte, map_zero, add_zero, hTp, hX, pureP_zero_right]
  · have hpos : 0 < k.1 := by omega
    have hlt' : ¬ k.1 - 1 < n + 1 := by omega
    have hpos' : 0 < k.1 - 1 := by omega
    simp only [hlt, hpos, hlt', hpos', ↓reduceDIte, map_zero, zero_add, hTp, hY, pureP_zero_right]

lemma dR_comp_dR (n : ℕ) : (dR_hom n).comp (dR_hom (n + 1)) = 0 := by
  apply PMod_aeLinearMap_ext
  intro g
  rw [LinearMap.comp_apply, LinearMap.zero_apply, dR_hom_gen]
  cases g with
  | phi0 k =>
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      dsimp [dR_gen]
      simp only [hodd, ↓reduceIte, hdiv]
      refine twoTerm_right_comp_zero Gen.phi0 Gen.phi0 Alg.bE0
        (-Alg.bA0) (((n / 2 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1)
        (-Alg.bB1) (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) ?_ ?_ ?_ (dR_hom n) ?_ k
      · simp
      · simp [sub_mul, mul_add]
      · simp [sub_mul, mul_add]
      · intro j; rw [dR_hom_gen]; dsimp [dR_gen]; simp [he]
    · have heven : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      dsimp [dR_gen]
      simp only [heven, ↓reduceIte, hdiv]
      refine twoTerm_right_comp_zero Gen.phi0 Gen.phi0 Alg.bE0
        (-Alg.bB1) (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        (-Alg.bA0) (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) ?_ ?_ ?_ (dR_hom n) ?_ k
      · simp
      · simp [add_mul, mul_sub]
      · simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        simp [add_mul, mul_add, mul_sub]
        abel
      · intro j; rw [dR_hom_gen]; dsimp [dR_gen]; simp [he]
  | phi1 k =>
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      dsimp [dR_gen]
      simp only [hodd, ↓reduceIte, hdiv]
      refine twoTerm_right_comp_zero Gen.phi1 Gen.phi1 Alg.bE1
        Alg.bB1 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        Alg.bA0 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) ?_ ?_ ?_ (dR_hom n) ?_ k
      · simp
      · simp [sub_mul, mul_add]
      · simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        simp [sub_mul, mul_add, neg_mul, mul_neg]
      · intro j; rw [dR_hom_gen]; dsimp [dR_gen]; simp [he]
    · have heven : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      dsimp [dR_gen]
      simp only [heven, ↓reduceIte, hdiv]
      refine twoTerm_right_comp_zero Gen.phi1 Gen.phi1 Alg.bE1
        Alg.bA0 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1)
        Alg.bB1 (-Alg.bB0 - ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) ?_ ?_ ?_ (dR_hom n) ?_ k
      · simp
      · simp [add_mul, mul_sub]
      · simp [add_mul, mul_sub]
      · intro j; rw [dR_hom_gen]; dsimp [dR_gen]; simp [he]
  | psi =>
    dsimp [dR_gen]
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte, LinearMap.map_smul_of_tower, dR_hom_pure]
      dsimp [dR_gen]
      simp only [he, ↓reduceIte, add_zero, smul_pureP, bE0_mul_bE0, neg_mul, bA0_mul_bC,
        neg_zero, pureP_zero_right, smul_zero]
    · have heven : (n + 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte, LinearMap.map_smul_of_tower, dR_hom_pure]
      dsimp [dR_gen]
      simp only [he, ↓reduceIte, add_zero, smul_pureP, bE1_mul_bE1, bA0_mul_bC,
        pureP_zero_right, smul_zero]

lemma mix_phi0_zero {n : ℕ} (X Y : Alg) (k : Fin (n + 3))
    (hX_l : vIdem (tgtGen (n + 1) (.phi0 ⟨0, Nat.succ_pos _⟩)) * X = X)
    (hY_l : vIdem (tgtGen (n + 1) (.phi0 ⟨0, Nat.succ_pos _⟩)) * Y = Y)
    (hX_r : X * vIdem (tgtGen (n + 2) (.phi0 k)) = X)
    (hY_r : Y * vIdem (tgtGen (n + 2) (.phi0 k)) = Y)
    (hdR1 : dR_gen (n + 1) (.phi0 k) =
      (if h : k.1 < n + 2 then pureP (n + 1) (.phi0 ⟨k.1, h⟩) Alg.bE0 X else 0) +
      (if h : 0 < k.1 then pureP (n + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 Y else 0))
    (hdR0 : ∀ j : Fin (n + 2), dR_gen n (.phi1 j) =
      (if h : j.1 < n + 1 then pureP n (.phi1 ⟨j.1, h⟩) Alg.bE1 (-X) else 0) +
      (if h : 0 < j.1 then pureP n (.phi1 ⟨j.1 - 1, by omega⟩) Alg.bE1 (-Y) else 0)) :
    dL_hom n (dR_gen (n + 1) (.phi0 k)) + dR_hom n (dL_gen (n + 1) (.phi0 k)) = 0 := by
  have ht0 : ∀ j : Fin (n + 2),
      tgtGen (n + 1) (.phi0 j) = tgtGen (n + 1) (.phi0 ⟨0, Nat.succ_pos _⟩) := fun _ => rfl
  have hL : ∀ (j : Fin (n + 2)) (R : Alg),
      vIdem (tgtGen (n + 1) (.phi0 ⟨0, Nat.succ_pos _⟩)) * R = R →
      dL_hom n (pureP (n + 1) (.phi0 j) Alg.bE0 R) =
        (if h : j.1 < n + 1 then pureP n (.phi1 ⟨j.1, h⟩) Alg.bA0 R else 0) +
        (if h : 0 < j.1 then pureP n (.phi1 ⟨j.1 - 1, by omega⟩) Alg.bA1 R else 0) := by
    intro j R hR
    rw [dL_hom_pure]
    dsimp [dL_gen]
    rw [ht0 j, smul_add]
    congr 1
    · split_ifs
      · rw [smul_pureP, bE0_mul_bA0, hR]
      · simp
    · split_ifs
      · rw [smul_pureP, bE0_mul_bA1, hR]
      · simp
  have hR : ∀ (j : Fin (n + 2)) (L : Alg), L * Alg.bE1 = L →
      dR_hom n (pureP (n + 1) (.phi1 j) L (vIdem (tgtGen (n + 2) (.phi0 k)))) =
        (if h : j.1 < n + 1 then -pureP n (.phi1 ⟨j.1, h⟩) L X else 0) +
        (if h : 0 < j.1 then -pureP n (.phi1 ⟨j.1 - 1, by omega⟩) L Y else 0) := by
    intro j L hL_id
    rw [dR_hom_pure, hdR0 j, smul_add]
    congr 1
    · split_ifs
      · rw [smul_pureP, hL_id, neg_mul, hX_r, pureP_neg_right]
      · simp
    · split_ifs
      · rw [smul_pureP, hL_id, neg_mul, hY_r, pureP_neg_right]
      · simp
  rw [hdR1]
  dsimp [dL_gen]
  rw [map_add, map_add]
  by_cases h1 : k.1 < n + 2 <;> by_cases h2 : 0 < k.1
  · simp only [h1, h2, ↓reduceDIte, hL _ X hX_l, hL _ Y hY_l, hR _ Alg.bA0 bA0_mul_bE1,
      hR _ Alg.bA1 bA1_mul_bE1]
    have hlt' : k.1 - 1 < n + 1 := by omega
    simp only [hlt', ↓reduceDIte]
    by_cases h3 : k.1 < n + 1 <;> by_cases h4 : 0 < k.1 - 1 <;>
      simp only [h3, h4, ↓reduceDIte] <;> abel
  · have hlt0 : k.1 < n + 1 := by omega
    simp only [h1, h2, hlt0, ↓reduceDIte, map_zero, add_zero, hL _ X hX_l,
      hR _ Alg.bA0 bA0_mul_bE1]
    abel
  · have hlt' : ¬ k.1 - 1 < n + 1 := by omega
    have hpos' : 0 < k.1 - 1 := by omega
    simp only [h1, h2, hlt', hpos', ↓reduceDIte, map_zero, zero_add, hL _ Y hY_l,
      hR _ Alg.bA1 bA1_mul_bE1]
    abel
  · omega

lemma mix_phi1_zero {n : ℕ} (X' Y' : Alg) (k : Fin (n + 3))
    (hX'_l : vIdem (tgtGen (n + 1) (.phi1 ⟨0, Nat.succ_pos _⟩)) * X' = X')
    (hY'_l : vIdem (tgtGen (n + 1) (.phi1 ⟨0, Nat.succ_pos _⟩)) * Y' = Y')
    (hX'_r : X' * vIdem (tgtGen (n + 2) (.phi1 k)) = X')
    (hY'_r : Y' * vIdem (tgtGen (n + 2) (.phi1 k)) = Y')
    (hdR1 : dR_gen (n + 1) (.phi1 k) =
      (if h : k.1 < n + 2 then pureP (n + 1) (.phi1 ⟨k.1, h⟩) Alg.bE1 X' else 0) +
      (if h : 0 < k.1 then pureP (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 Y' else 0))
    (hdR0 : ∀ r : Fin (n + 2), dR_gen n (.phi0 r) =
      (if h : r.1 < n + 1 then pureP n (.phi0 ⟨r.1, h⟩) Alg.bE0 (-X') else 0) +
      (if h : 0 < r.1 then pureP n (.phi0 ⟨r.1 - 1, by omega⟩) Alg.bE0 (-Y' - X') else 0)) :
    dL_hom n (dR_gen (n + 1) (.phi1 k)) + dR_hom n (dL_gen (n + 1) (.phi1 k)) = 0 := by
  have ht1 : ∀ j : Fin (n + 2),
      tgtGen (n + 1) (.phi1 j) = tgtGen (n + 1) (.phi1 ⟨0, Nat.succ_pos _⟩) := fun _ => rfl
  have hL : ∀ (j : Fin (n + 2)) (R : Alg),
      vIdem (tgtGen (n + 1) (.phi1 ⟨0, Nat.succ_pos _⟩)) * R = R →
      dL_hom n (pureP (n + 1) (.phi1 j) Alg.bE1 R) =
        ∑ r : Fin (n + 1),
          ((if 0 < j.1 then shiftC n r.1 (j.1 - 1) else 0) • pureP n (.phi0 r) Alg.bB0 R +
           (-shiftC n r.1 j.1) • pureP n (.phi0 r) Alg.bB1 R) := by
    intro j R hR
    rw [dL_hom_pure]
    dsimp [dL_gen]
    rw [ht1 j, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_add]
    congr 1
    · split_ifs
      · rw [smul_comm, smul_pureP, bE1_mul_bB0, hR]
      · simp
    · rw [smul_comm, smul_pureP, bE1_mul_bB1, hR]
  have hpart1 : dL_hom n (dR_gen (n + 1) (.phi1 k)) =
      ∑ r : Fin (n + 1),
        (((if k.1 < n + 2 then (if 0 < k.1 then shiftC n r.1 (k.1 - 1) else 0) else 0) •
            pureP n (.phi0 r) Alg.bB0 X' +
          (if 0 < k.1 then (if 0 < k.1 - 1 then shiftC n r.1 (k.1 - 1 - 1) else 0) else 0) •
            pureP n (.phi0 r) Alg.bB0 Y') +
         ((if k.1 < n + 2 then (-shiftC n r.1 k.1) else 0) •
            pureP n (.phi0 r) Alg.bB1 X' +
          (if 0 < k.1 then (-shiftC n r.1 (k.1 - 1)) else 0) •
            pureP n (.phi0 r) Alg.bB1 Y')) := by
    rw [hdR1, map_add]
    have hA : dL_hom n (if h : k.1 < n + 2 then pureP (n + 1) (.phi1 ⟨k.1, h⟩) Alg.bE1 X' else 0) =
        ∑ r : Fin (n + 1),
          ((if k.1 < n + 2 then (if 0 < k.1 then shiftC n r.1 (k.1 - 1) else 0) else 0) •
              pureP n (.phi0 r) Alg.bB0 X' +
           (if k.1 < n + 2 then (-shiftC n r.1 k.1) else 0) •
              pureP n (.phi0 r) Alg.bB1 X') := by
      by_cases hlt : k.1 < n + 2
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
        rw [hL ⟨k.1, hlt⟩ X' hX'_l]
      · simp [hlt]
    have hB : dL_hom n (if h : 0 < k.1 then pureP (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 Y' else 0) =
        ∑ r : Fin (n + 1),
          ((if 0 < k.1 then (if 0 < k.1 - 1 then shiftC n r.1 (k.1 - 1 - 1) else 0) else 0) •
              pureP n (.phi0 r) Alg.bB0 Y' +
           (if 0 < k.1 then (-shiftC n r.1 (k.1 - 1)) else 0) •
              pureP n (.phi0 r) Alg.bB1 Y') := by
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte, ↓reduceIte]
        rw [hL ⟨k.1 - 1, by omega⟩ Y' hY'_l]
      · simp [hpos]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    abel
  have hpart2 : dR_hom n (dL_gen (n + 1) (.phi1 k)) =
      ∑ r : Fin (n + 1),
        (((-(if 0 < k.1 then shiftC (n + 1) r.1 (k.1 - 1) else 0) -
            (if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) •
            pureP n (.phi0 r) Alg.bB0 X' +
          (-(if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) •
            pureP n (.phi0 r) Alg.bB0 Y') +
         ((-(-shiftC (n + 1) r.1 k.1) - (-shiftC (n + 1) (r.1 + 1) k.1)) •
            pureP n (.phi0 r) Alg.bB1 X' +
          (-(-shiftC (n + 1) (r.1 + 1) k.1)) •
            pureP n (.phi0 r) Alg.bB1 Y')) := by
    dsimp [dL_gen]
    rw [map_sum]
    have hR : ∀ (j : Fin (n + 2)) (L : Alg), L * Alg.bE0 = L →
        dR_hom n (pureP (n + 1) (.phi0 j) L (vIdem (tgtGen (n + 2) (.phi1 k)))) =
          (if h : j.1 < n + 1 then -pureP n (.phi0 ⟨j.1, h⟩) L X' else 0) +
          (if h : 0 < j.1 then
            -pureP n (.phi0 ⟨j.1 - 1, by omega⟩) L Y' -
            pureP n (.phi0 ⟨j.1 - 1, by omega⟩) L X' else 0) := by
      intro j L hL_id
      rw [dR_hom_pure, hdR0 j, smul_add]
      congr 1
      · split_ifs
        · rw [smul_pureP, hL_id, neg_mul, hX'_r, pureP_neg_right]
        · simp
      · split_ifs
        · rw [smul_pureP, hL_id, sub_mul, neg_mul, hY'_r, hX'_r, pureP_sub_right, pureP_neg_right]
        · simp
    have hterm : ∀ j : Fin (n + 2),
        dR_hom n ((if 0 < k.1 then
            shiftC (n + 1) j.1 (k.1 - 1) • pureP (n + 1) (.phi0 j) Alg.bB0 (vIdem (tgtGen (n + 2) (.phi1 k)))
          else 0) +
          (-shiftC (n + 1) j.1 k.1) • pureP (n + 1) (.phi0 j) Alg.bB1 (vIdem (tgtGen (n + 2) (.phi1 k)))) =
        (if h : j.1 < n + 1 then
          (-(if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0)) • pureP n (.phi0 ⟨j.1, h⟩) Alg.bB0 X' +
          (-(-shiftC (n + 1) j.1 k.1)) • pureP n (.phi0 ⟨j.1, h⟩) Alg.bB1 X' else 0) +
        (if h : 0 < j.1 then
          (-(if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB0 X' +
          (-(if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB0 Y' +
          (-(-shiftC (n + 1) j.1 k.1)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB1 X' +
          (-(-shiftC (n + 1) j.1 k.1)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB1 Y' else 0) := by
      intro j
      rw [map_add, LinearMap.map_smul_of_tower, hR j Alg.bB1 bB1_mul_bE0]
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceIte, LinearMap.map_smul_of_tower, hR j Alg.bB0 bB0_mul_bE0, smul_add]
        split_ifs <;> simp only [smul_sub, smul_neg, smul_zero, add_zero, zero_add, neg_smul] <;> abel
      · simp only [hpos, ↓reduceIte, map_zero, zero_add, neg_zero, zero_smul, smul_add]
        split_ifs <;> simp only [smul_sub, smul_neg, smul_zero, add_zero, zero_add, neg_smul] <;> abel
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hsum1 :
        (∑ j : Fin (n + 2), if h : j.1 < n + 1 then
          (-(if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0)) • pureP n (.phi0 ⟨j.1, h⟩) Alg.bB0 X' +
          (-(-shiftC (n + 1) j.1 k.1)) • pureP n (.phi0 ⟨j.1, h⟩) Alg.bB1 X' else 0) =
        ∑ r : Fin (n + 1),
          ((-(if 0 < k.1 then shiftC (n + 1) r.1 (k.1 - 1) else 0)) • pureP n (.phi0 r) Alg.bB0 X' +
           (-(-shiftC (n + 1) r.1 k.1)) • pureP n (.phi0 r) Alg.bB1 X') := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl, add_zero]
    have hsum2 :
        (∑ j : Fin (n + 2), if h : 0 < j.1 then
          (-(if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB0 X' +
          (-(if 0 < k.1 then shiftC (n + 1) j.1 (k.1 - 1) else 0)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB0 Y' +
          (-(-shiftC (n + 1) j.1 k.1)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB1 X' +
          (-(-shiftC (n + 1) j.1 k.1)) • pureP n (.phi0 ⟨j.1 - 1, by omega⟩) Alg.bB1 Y' else 0) =
        ∑ r : Fin (n + 1),
          ((-(if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) • pureP n (.phi0 r) Alg.bB0 X' +
           (-(if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) • pureP n (.phi0 r) Alg.bB0 Y' +
           (-(-shiftC (n + 1) (r.1 + 1) k.1)) • pureP n (.phi0 r) Alg.bB1 X' +
           (-(-shiftC (n + 1) (r.1 + 1) k.1)) • pureP n (.phi0 r) Alg.bB1 Y') := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_pos,
        Nat.add_sub_cancel]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [sub_smul, neg_smul]
    abel
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  have h1 : (if k.1 < n + 2 then (if 0 < k.1 then shiftC n r.1 (k.1 - 1) else 0) else 0) +
      (-(if 0 < k.1 then shiftC (n + 1) r.1 (k.1 - 1) else 0) -
        (if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) = 0 := by
    have := shiftC_cancel_mix0 n r.1 k.1 (by omega) (by omega); linarith
  have h2 : (if 0 < k.1 then (if 0 < k.1 - 1 then shiftC n r.1 (k.1 - 1 - 1) else 0) else 0) +
      (-(if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) = 0 := by
    cases hk : k.1 with
    | zero => simp
    | succ k' =>
      cases k' with
      | zero => simp [shiftC_zero_right]
      | succ k'' =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, shiftC_succ_succ]
        ring
  have h3 : (if k.1 < n + 2 then (-shiftC n r.1 k.1) else 0) +
      (-(-shiftC (n + 1) r.1 k.1) - (-shiftC (n + 1) (r.1 + 1) k.1)) = 0 := by
    have := shiftC_cancel_mix1 n r.1 k.1 (by omega); linarith
  have h4 : (if 0 < k.1 then (-shiftC n r.1 (k.1 - 1)) else 0) +
      (-(-shiftC (n + 1) (r.1 + 1) k.1)) = 0 := by
    cases hk : k.1 with
    | zero => simp [shiftC_zero_right]
    | succ k' =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, shiftC_succ_succ]
      ring
  calc
    (((if k.1 < n + 2 then (if 0 < k.1 then shiftC n r.1 (k.1 - 1) else 0) else 0) •
        pureP n (.phi0 r) Alg.bB0 X' +
      (if 0 < k.1 then (if 0 < k.1 - 1 then shiftC n r.1 (k.1 - 1 - 1) else 0) else 0) •
        pureP n (.phi0 r) Alg.bB0 Y') +
     ((if k.1 < n + 2 then (-shiftC n r.1 k.1) else 0) •
        pureP n (.phi0 r) Alg.bB1 X' +
      (if 0 < k.1 then (-shiftC n r.1 (k.1 - 1)) else 0) •
        pureP n (.phi0 r) Alg.bB1 Y')) +
    (((-(if 0 < k.1 then shiftC (n + 1) r.1 (k.1 - 1) else 0) -
        (if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) •
        pureP n (.phi0 r) Alg.bB0 X' +
      (-(if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0)) •
        pureP n (.phi0 r) Alg.bB0 Y') +
     ((-(-shiftC (n + 1) r.1 k.1) - (-shiftC (n + 1) (r.1 + 1) k.1)) •
        pureP n (.phi0 r) Alg.bB1 X' +
      (-(-shiftC (n + 1) (r.1 + 1) k.1)) •
        pureP n (.phi0 r) Alg.bB1 Y'))
      = (((if k.1 < n + 2 then (if 0 < k.1 then shiftC n r.1 (k.1 - 1) else 0) else 0) +
          (-(if 0 < k.1 then shiftC (n + 1) r.1 (k.1 - 1) else 0) -
            (if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0))) •
          pureP n (.phi0 r) Alg.bB0 X' +
        ((if 0 < k.1 then (if 0 < k.1 - 1 then shiftC n r.1 (k.1 - 1 - 1) else 0) else 0) +
          (-(if 0 < k.1 then shiftC (n + 1) (r.1 + 1) (k.1 - 1) else 0))) •
          pureP n (.phi0 r) Alg.bB0 Y') +
        (((if k.1 < n + 2 then (-shiftC n r.1 k.1) else 0) +
          (-(-shiftC (n + 1) r.1 k.1) - (-shiftC (n + 1) (r.1 + 1) k.1))) •
          pureP n (.phi0 r) Alg.bB1 X' +
        ((if 0 < k.1 then (-shiftC n r.1 (k.1 - 1)) else 0) +
          (-(-shiftC (n + 1) (r.1 + 1) k.1))) •
          pureP n (.phi0 r) Alg.bB1 Y') := by simp only [add_smul]; abel
    _ = 0 := by rw [h1, h2, h3, h4]; simp

lemma dL_comp_dR_add_dR_comp_dL (n : ℕ) :
    (dL_hom n).comp (dR_hom (n + 1)) + (dR_hom n).comp (dL_hom (n + 1)) = 0 := by
  apply PMod_aeLinearMap_ext
  intro g
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    dR_hom_gen, dL_hom_gen]
  cases g with
  | phi0 k =>
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have he2 : (n + 2) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      refine mix_phi0_zero (-Alg.bB1) (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) k ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp [tgtGen]; simp [hodd]
      · dsimp [tgtGen]; simp [hodd, mul_add]
      · dsimp [tgtGen]; simp [he2]
      · dsimp [tgtGen]; simp [he2, add_mul]
      · dsimp [dR_gen]; simp only [hodd, ↓reduceIte, hdiv]
      · intro j; dsimp [dR_gen]; simp only [he, ↓reduceIte, neg_neg, neg_add_rev]
        congr 1; split_ifs <;> [congr 1; rfl]; abel
    · have heven : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      refine mix_phi0_zero (-Alg.bA0) (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) k ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp [tgtGen]; simp [heven]
      · dsimp [tgtGen]; simp [heven, mul_sub]
      · dsimp [tgtGen]; simp [he]
      · dsimp [tgtGen]; simp [he, sub_mul]
      · dsimp [dR_gen]; simp only [heven, ↓reduceIte, hdiv]
      · intro j; dsimp [dR_gen]; simp only [he, ↓reduceIte, neg_neg, neg_sub]
        congr 1; split_ifs <;> [congr 1; rfl]; abel
  | phi1 k =>
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have he2 : (n + 2) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      refine mix_phi1_zero Alg.bA0 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) k ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp [tgtGen]; simp [hodd]
      · dsimp [tgtGen]; simp [hodd, mul_add]
      · dsimp [tgtGen]; simp [he2]
      · dsimp [tgtGen]; simp [he2, add_mul]
      · dsimp [dR_gen]; simp only [hodd, ↓reduceIte, hdiv]
      · intro r; dsimp [dR_gen]; simp only [he, ↓reduceIte]
        congr 1; split_ifs <;> [congr 1; rfl]
        simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
    · have heven : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      refine mix_phi1_zero Alg.bB1 (-Alg.bB0 - ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) k ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp [tgtGen]; simp [heven]
      · dsimp [tgtGen]; simp [heven, mul_sub]
      · dsimp [tgtGen]; simp [he]
      · dsimp [tgtGen]; simp [he, sub_mul]
      · dsimp [dR_gen]; simp only [heven, ↓reduceIte, hdiv]
      · intro r; dsimp [dR_gen]; simp only [he, ↓reduceIte]
        congr 1; split_ifs <;> [congr 1; rfl]
        simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
  | psi =>
    by_cases he : n % 2 = 0
    · have hodd : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      dsimp [dL_gen, dR_gen]
      simp only [hodd, ↓reduceIte, hdiv, LinearMap.map_smul_of_tower, dL_hom_pure, dR_hom_pure]
      dsimp [dL_gen, dR_gen, tgtGen]
      simp only [he, hodd, ↓reduceIte, add_zero, vIdem_1, neg_smul, smul_neg]
      rw [smul_pureP, smul_comm, smul_pureP, bE0_mul_bA0, bE1_mul_bC, bA0_mul_bE1, bC_mul_bE2,
        add_neg_cancel]
    · have heven : (n + 1) % 2 = 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
      dsimp [dL_gen, dR_gen]
      simp only [heven, ↓reduceIte, hdiv, LinearMap.map_smul_of_tower, dL_hom_pure, dR_hom_pure]
      dsimp [dL_gen, dR_gen, tgtGen]
      simp only [he, heven, ↓reduceIte, zero_add, Finset.smul_sum]
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos n⟩]
      · simp only [shiftC_zero_right, ↓reduceIte, neg_smul, one_smul, pow_succ]
        rw [smul_neg, smul_pureP, smul_comm, smul_pureP, vIdem_1, bE1_mul_bB1, bE1_mul_bC,
          bB1_mul_bE0, bC_mul_bE2, smul_neg, neg_neg]
        change ((-1 : ℚ) ^ (n / 2) * (-1)) • pureP n (.phi0 0) Alg.bB1 Alg.bC +
            ((-1 : ℚ) ^ (n / 2)) • pureP n (.phi0 0) Alg.bB1 Alg.bC = 0
        rw [← add_smul]
        have : (-1 : ℚ) ^ (n / 2) * (-1) + (-1 : ℚ) ^ (n / 2) = 0 := by ring
        rw [this, zero_smul]
      · intro j _ hj0
        have hj : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
        simp [shiftC_zero_right, hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0

lemma d_comp_d_hom (n : ℕ) : (d_hom n).comp (d_hom (n + 1)) = 0 := by
  dsimp [d_hom]
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
  rw [dL_comp_dL, dR_comp_dR, zero_add, add_zero, dL_comp_dR_add_dR_comp_dL]

lemma d_comp_d (n : ℕ) : d_mor (n + 1) ≫ d_mor n = 0 :=
  ModuleCat.hom_ext (d_comp_d_hom n)

/-! #### Right-Koszul contracting homotopy, left-degree filtration, and exactness -/

def algJ : ℕ → Submodule ℚ Alg
  | 0 => ⊤
  | 1 =>
    { carrier := { x : Alg | x.e0 = 0 ∧ x.e1 = 0 ∧ x.e2 = 0 }
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        change _ + _ = 0 ∧ _ + _ = 0 ∧ _ + _ = 0
        exact ⟨by linarith, by linarith, by linarith⟩
      zero_mem' := by simp [Alg.zero_eq, Alg.zero]
      smul_mem' := fun r x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        change r * x.e0 = 0 ∧ r * x.e1 = 0 ∧ r * x.e2 = 0
        exact ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩ }
  | 2 =>
    { carrier := { x : Alg | x.e0 = 0 ∧ x.e1 = 0 ∧ x.e2 = 0 ∧
        x.a0 = 0 ∧ x.a1 = 0 ∧ x.b0 = 0 ∧ x.b1 = 0 ∧ x.c = 0 }
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        change _ + _ = 0 ∧ _ + _ = 0 ∧ _ + _ = 0 ∧ _ + _ = 0 ∧
          _ + _ = 0 ∧ _ + _ = 0 ∧ _ + _ = 0 ∧ _ + _ = 0
        exact ⟨by linarith, by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith, by linarith⟩
      zero_mem' := by simp [Alg.zero_eq, Alg.zero]
      smul_mem' := fun r x hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        change r * x.e0 = 0 ∧ r * x.e1 = 0 ∧ r * x.e2 = 0 ∧ r * x.a0 = 0 ∧
          r * x.a1 = 0 ∧ r * x.b0 = 0 ∧ r * x.b1 = 0 ∧ r * x.c = 0
        exact ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2.1],
          by simp [hx.2.2.2.2.1], by simp [hx.2.2.2.2.2.1], by simp [hx.2.2.2.2.2.2.1],
          by simp [hx.2.2.2.2.2.2.2]⟩ }
  | _ + 3 => ⊥

lemma mem_algJ1 {x : Alg} : x ∈ algJ 1 ↔ x.e0 = 0 ∧ x.e1 = 0 ∧ x.e2 = 0 := Iff.rfl

lemma mem_algJ2 {x : Alg} :
    x ∈ algJ 2 ↔ x.e0 = 0 ∧ x.e1 = 0 ∧ x.e2 = 0 ∧
      x.a0 = 0 ∧ x.a1 = 0 ∧ x.b0 = 0 ∧ x.b1 = 0 ∧ x.c = 0 := Iff.rfl

lemma mul_mem_algJ_succ {k : ℕ} {a l : Alg} (ha : a ∈ algJ k) (hl : l ∈ algJ 1) :
    a * l ∈ algJ (k + 1) := by
  rw [mem_algJ1] at hl
  rcases k with _ | _ | _ | k
  · rw [mem_algJ1]
    rcases a with ⟨ae0, ae1, ae2, aa0, aa1, ab0, ab1, ac, af0, af1, ag⟩
    rcases l with ⟨le0, le1, le2, la0, la1, lb0, lb1, lc, lf0, lf1, lg⟩
    dsimp at hl
    change ae0 * le0 = 0 ∧ ae1 * le1 = 0 ∧ ae2 * le2 = 0
    simp [hl.1, hl.2.1, hl.2.2]
  · rw [mem_algJ1] at ha
    rw [mem_algJ2]
    rcases a with ⟨ae0, ae1, ae2, aa0, aa1, ab0, ab1, ac, af0, af1, ag⟩
    rcases l with ⟨le0, le1, le2, la0, la1, lb0, lb1, lc, lf0, lf1, lg⟩
    dsimp at ha hl
    change ae0 * le0 = 0 ∧ ae1 * le1 = 0 ∧ ae2 * le2 = 0 ∧
      ae0 * la0 + aa0 * le1 = 0 ∧ ae0 * la1 + aa1 * le1 = 0 ∧
      ae1 * lb0 + ab0 * le0 = 0 ∧ ae1 * lb1 + ab1 * le0 = 0 ∧
      ae1 * lc + ac * le2 = 0
    simp [ha.1, ha.2.1, ha.2.2, hl.1, hl.2.1, hl.2.2]
  · rw [mem_algJ2] at ha
    simp only [algJ, Submodule.mem_bot]
    rcases a with ⟨ae0, ae1, ae2, aa0, aa1, ab0, ab1, ac, af0, af1, ag⟩
    rcases l with ⟨le0, le1, le2, la0, la1, lb0, lb1, lc, lf0, lf1, lg⟩
    dsimp at ha hl
    rcases ha with ⟨he0, he1, he2, ha0, ha1, hb0, hb1, hc⟩
    rcases hl with ⟨le0', le1', le2'⟩
    change Alg.mul _ _ = Alg.zero
    apply Alg.ext <;> dsimp [Alg.mul, Alg.zero] <;>
      simp [he0, he1, he2, ha0, ha1, hb0, hb1, hc, le0', le1', le2']
  · simp only [algJ, Submodule.mem_bot] at ha ⊢
    rw [ha, zero_mul]

lemma mul_vIdem_mem_algJ {k : ℕ} {a : Alg} (ha : a ∈ algJ k) (i : Fin 3) :
    a * vIdem i ∈ algJ k := by
  rcases k with _ | _ | _ | k
  · simp [algJ]
  · rw [mem_algJ1] at ha ⊢
    rcases a with ⟨ae0, ae1, ae2, aa0, aa1, ab0, ab1, ac, af0, af1, ag⟩
    dsimp at ha
    rcases ha with ⟨he0, he1, he2⟩
    fin_cases i <;>
      (dsimp [Alg.mul_eq, Alg.mul, vIdem, Alg.bE0, Alg.bE1, Alg.bE2];
       simp [he0, he1, he2])
  · rw [mem_algJ2] at ha ⊢
    rcases a with ⟨ae0, ae1, ae2, aa0, aa1, ab0, ab1, ac, af0, af1, ag⟩
    dsimp at ha
    rcases ha with ⟨he0, he1, he2, ha0, ha1, hb0, hb1, hc⟩
    fin_cases i <;>
      (dsimp [Alg.mul_eq, Alg.mul, vIdem, Alg.bE0, Alg.bE1, Alg.bE2];
       simp [he0, he1, he2, ha0, ha1, hb0, hb1, hc])
  · simp only [algJ, Submodule.mem_bot] at ha ⊢
    rw [ha, zero_mul]

lemma alg_mul_deg3_zero {x y : Alg} (hx : x ∈ algJ 1) (hy : y ∈ algJ 2) : x * y = 0 := by
  rw [mem_algJ1] at hx
  rw [mem_algJ2] at hy
  rcases x with ⟨xe0, xe1, xe2, xa0, xa1, xb0, xb1, xc, xf0, xf1, xg⟩
  rcases y with ⟨ye0, ye1, ye2, ya0, ya1, yb0, yb1, yc, yf0, yf1, yg⟩
  dsimp at hx hy
  rcases hx with ⟨hxe0, hxe1, hxe2⟩
  rcases hy with ⟨hye0, hye1, hye2, hya0, hya1, hyb0, hyb1, hyc⟩
  change Alg.mul _ _ = Alg.zero
  apply Alg.ext <;> dsimp [Alg.mul, Alg.zero] <;>
    simp [hxe0, hxe1, hxe2, hye0, hye1, hye2, hya0, hya1, hyb0, hyb1, hyc]

lemma bA0_mem_algJ1 : Alg.bA0 ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bA0]
lemma bA1_mem_algJ1 : Alg.bA1 ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bA1]
lemma bB0_mem_algJ1 : Alg.bB0 ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bB0]
lemma bB1_mem_algJ1 : Alg.bB1 ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bB1]
lemma bC_mem_algJ1  : Alg.bC  ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bC]
lemma bF0_mem_algJ1 : Alg.bF0 ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bF0]
lemma bF1_mem_algJ1 : Alg.bF1 ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bF1]
lemma bG_mem_algJ1  : Alg.bG  ∈ algJ 1 := by rw [mem_algJ1]; simp [Alg.bG]
lemma bF0_mem_algJ2 : Alg.bF0 ∈ algJ 2 := by rw [mem_algJ2]; simp [Alg.bF0]
lemma bF1_mem_algJ2 : Alg.bF1 ∈ algJ 2 := by rw [mem_algJ2]; simp [Alg.bF1]
lemma bG_mem_algJ2  : Alg.bG  ∈ algJ 2 := by rw [mem_algJ2]; simp [Alg.bG]

@[local simp] lemma bA0_mul_bF1 : Alg.bA0 * Alg.bF1 = 0 := alg_mul_deg3_zero bA0_mem_algJ1 bF1_mem_algJ2
@[local simp] lemma bA1_mul_bF1 : Alg.bA1 * Alg.bF1 = 0 := alg_mul_deg3_zero bA1_mem_algJ1 bF1_mem_algJ2
@[local simp] lemma bB0_mul_bF0 : Alg.bB0 * Alg.bF0 = 0 := alg_mul_deg3_zero bB0_mem_algJ1 bF0_mem_algJ2
@[local simp] lemma bB1_mul_bF0 : Alg.bB1 * Alg.bF0 = 0 := alg_mul_deg3_zero bB1_mem_algJ1 bF0_mem_algJ2
@[local simp] lemma bB0_mul_bG  : Alg.bB0 * Alg.bG  = 0 := alg_mul_deg3_zero bB0_mem_algJ1 bG_mem_algJ2
@[local simp] lemma bB1_mul_bG  : Alg.bB1 * Alg.bG  = 0 := alg_mul_deg3_zero bB1_mem_algJ1 bG_mem_algJ2
@[local simp] lemma bF0_mul_bA0 : Alg.bF0 * Alg.bA0 = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bF0, Alg.bA0] <;> ring
@[local simp] lemma bF0_mul_bA1 : Alg.bF0 * Alg.bA1 = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bF0, Alg.bA1] <;> ring
@[local simp] lemma bF1_mul_bB0 : Alg.bF1 * Alg.bB0 = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bF1, Alg.bB0] <;> ring
@[local simp] lemma bF1_mul_bB1 : Alg.bF1 * Alg.bB1 = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bF1, Alg.bB1] <;> ring
@[local simp] lemma bF1_mul_bC  : Alg.bF1 * Alg.bC  = 0 := by
  change Alg.mul _ _ = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bF1, Alg.bC] <;> ring
@[local simp] lemma bE0_mul_bE1 : Alg.bE0 * Alg.bE1 = 0 := vIdem_mul_ne (by decide : (0 : Fin 3) ≠ 1)
@[local simp] lemma bE0_mul_bE2 : Alg.bE0 * Alg.bE2 = 0 := vIdem_mul_ne (by decide : (0 : Fin 3) ≠ 2)
@[local simp] lemma bE1_mul_bE0 : Alg.bE1 * Alg.bE0 = 0 := vIdem_mul_ne (by decide : (1 : Fin 3) ≠ 0)
@[local simp] lemma bE1_mul_bE2 : Alg.bE1 * Alg.bE2 = 0 := vIdem_mul_ne (by decide : (1 : Fin 3) ≠ 2)
@[local simp] lemma bE2_mul_bE0 : Alg.bE2 * Alg.bE0 = 0 := vIdem_mul_ne (by decide : (2 : Fin 3) ≠ 0)
@[local simp] lemma bE2_mul_bE1 : Alg.bE2 * Alg.bE1 = 0 := vIdem_mul_ne (by decide : (2 : Fin 3) ≠ 1)

lemma pureP_eq_zero_of_vIdem_mul_right {n : ℕ} {g : Gen n} {a b : Alg}
    (h : vIdem (tgtGen n g) * b = 0) : pureP n g a b = 0 := by
  rw [← pureP_vIdem_mul_right, h, pureP_zero_right]

noncomputable def h_neg1 : Alg →ₗ[ℚ] PMod 0 where
  toFun x :=
    pureP 0 (.phi0 0) x Alg.bE0 +
    pureP 0 (.phi1 0) x Alg.bE1 +
    pureP 0 .psi x Alg.bE2
  map_add' x y := by simp only [pureP_add_left]; abel
  map_smul' r x := by simp only [RingHom.id_apply, pureP_smul_left, smul_add]

lemma ε_comp_h_neg1 (x : Alg) : ε_hom (h_neg1 x) = x := by
  dsimp [h_neg1]
  rw [map_add, map_add, ε_hom_pure, ε_hom_pure, ε_hom_pure]
  dsimp [srcGen]
  simp only [mul_assoc, bE0_mul_bE0, bE1_mul_bE1, bE2_mul_bE2, ← mul_add]
  have hsum : Alg.bE0 + Alg.bE1 + Alg.bE2 = 1 := vIdem_sum
  rw [hsum, mul_one]

instance instEpiε : Epi ε_mor :=
  (ModuleCat.epi_iff_surjective ε_mor).mpr (fun x => ⟨h_neg1 x, ε_comp_h_neg1 x⟩)

noncomputable def h_gen (n : ℕ) : Gen n → (Alg →ₗ[ℚ] PMod (n + 1))
  | .phi0 j =>
    if n % 2 = 0 then
      { toFun := fun b =>
          b.a0 • (-pureP (n + 1) (.phi0 ⟨j.1, by omega⟩) Alg.bE0 Alg.bE1) +
          b.a1 • (-(((n / 2 : ℕ) : ℚ) • pureP (n + 1) (.phi0 ⟨j.1, by omega⟩) Alg.bE0 Alg.bE1) +
            if j.1 = n then -pureP (n + 1) (.phi0 ⟨n + 1, by omega⟩) Alg.bE0 Alg.bE1 else 0) +
          b.f0 • pureP (n + 1) (.phi0 ⟨j.1, by omega⟩) Alg.bE0 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1) +
          b.g • (-pureP (n + 1) (.phi0 ⟨j.1 + 1, by omega⟩) Alg.bE0 Alg.bC)
        map_add' := fun x y => by simp only [Alg.add_eq, Alg.add, add_smul]; abel
        map_smul' := fun r x => by simp only [Alg.smul_eq, Alg.smul, RingHom.id_apply, mul_smul, smul_add] }
    else
      { toFun := fun b =>
          b.b1 • (-pureP (n + 1) (.phi0 ⟨j.1, by omega⟩) Alg.bE0 Alg.bE0) +
          b.b0 • (((n / 2 : ℕ) : ℚ) • pureP (n + 1) (.phi0 ⟨j.1, by omega⟩) Alg.bE0 Alg.bE0 +
            if j.1 = n then pureP (n + 1) (.phi0 ⟨n + 1, by omega⟩) Alg.bE0 Alg.bE0 else 0) +
          b.f1 • pureP (n + 1) (.phi0 ⟨j.1, by omega⟩) Alg.bE0 (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) +
          b.c • (if j.1 = 0 then ((-1 : ℚ) ^ (n / 2)) • pureP (n + 1) .psi Alg.bE0 Alg.bE2 else 0)
        map_add' := fun x y => by simp only [Alg.add_eq, Alg.add, add_smul]; abel
        map_smul' := fun r x => by simp only [Alg.smul_eq, Alg.smul, RingHom.id_apply, mul_smul, smul_add] }
  | .phi1 j =>
    if n % 2 = 0 then
      { toFun := fun b =>
          b.b1 • pureP (n + 1) (.phi1 ⟨j.1, by omega⟩) Alg.bE1 Alg.bE0 +
          b.b0 • (-(((n / 2 : ℕ) : ℚ) • pureP (n + 1) (.phi1 ⟨j.1, by omega⟩) Alg.bE1 Alg.bE0) +
            if j.1 = n then -pureP (n + 1) (.phi1 ⟨n + 1, by omega⟩) Alg.bE1 Alg.bE0 else 0) +
          b.f1 • pureP (n + 1) (.phi1 ⟨j.1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) +
          b.c • (if j.1 = 0 then (-((-1 : ℚ) ^ (n / 2))) • pureP (n + 1) .psi Alg.bE1 Alg.bE2 else 0)
        map_add' := fun x y => by simp only [Alg.add_eq, Alg.add, add_smul]; abel
        map_smul' := fun r x => by simp only [Alg.smul_eq, Alg.smul, RingHom.id_apply, mul_smul, smul_add] }
    else
      { toFun := fun b =>
          b.a0 • pureP (n + 1) (.phi1 ⟨j.1, by omega⟩) Alg.bE1 Alg.bE1 +
          b.a1 • (((n / 2 + 1 : ℕ) : ℚ) • pureP (n + 1) (.phi1 ⟨j.1, by omega⟩) Alg.bE1 Alg.bE1 +
            if j.1 = n then pureP (n + 1) (.phi1 ⟨n + 1, by omega⟩) Alg.bE1 Alg.bE1 else 0) +
          b.f0 • pureP (n + 1) (.phi1 ⟨j.1, by omega⟩) Alg.bE1 (Alg.bB0 + ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) +
          b.g • pureP (n + 1) (.phi1 ⟨j.1 + 1, by omega⟩) Alg.bE1 Alg.bC
        map_add' := fun x y => by simp only [Alg.add_eq, Alg.add, add_smul]; abel
        map_smul' := fun r x => by simp only [Alg.smul_eq, Alg.smul, RingHom.id_apply, mul_smul, smul_add] }
  | .psi => 0

lemma h_gen_vIdem_left (n : ℕ) (g : Gen n) (b : Alg) :
    (vIdem (srcGen n g) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g b = h_gen n g b := by
  cases g with
  | phi0 j =>
    dsimp [h_gen, srcGen]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_neg,
        smul_left_smul_q, smul_one_pureP, bE0_mul_bE0]
      split_ifs <;> simp [smul_neg, smul_one_pureP]
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_neg,
        smul_left_smul_q, smul_one_pureP, bE0_mul_bE0]
      split_ifs <;> simp [smul_left_smul_q, smul_one_pureP]
  | phi1 j =>
    dsimp [h_gen, srcGen]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_neg,
        smul_left_smul_q, smul_one_pureP, bE1_mul_bE1]
      split_ifs <;> simp [smul_neg, smul_left_smul_q, smul_one_pureP]
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add,
        smul_left_smul_q, smul_one_pureP, bE1_mul_bE1]
      split_ifs <;> simp [smul_one_pureP]
  | psi => simp [h_gen]

lemma h_gen_vIdem_right (n : ℕ) (g : Gen n) (b : Alg) :
    h_gen n g (vIdem (tgtGen n g) * b) = h_gen n g b := by
  rcases b with ⟨be0, be1, be2, ba0, ba1, bb0, bb1, bc, bf0, bf1, bg⟩
  cases g with
  | phi0 j =>
    dsimp [h_gen, tgtGen]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, vIdem_0]
      change (Alg.mul Alg.bE0 _).a0 • _ + (Alg.mul Alg.bE0 _).a1 • _ +
          (Alg.mul Alg.bE0 _).f0 • _ + (Alg.mul Alg.bE0 _).g • _ = _
      dsimp [Alg.mul, Alg.bE0]; simp
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, vIdem_1]
      change (Alg.mul Alg.bE1 _).b1 • _ + (Alg.mul Alg.bE1 _).b0 • _ +
          (Alg.mul Alg.bE1 _).f1 • _ + (Alg.mul Alg.bE1 _).c • _ = _
      dsimp [Alg.mul, Alg.bE1]; simp
  | phi1 j =>
    dsimp [h_gen, tgtGen]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, vIdem_1]
      change (Alg.mul Alg.bE1 _).b1 • _ + (Alg.mul Alg.bE1 _).b0 • _ +
          (Alg.mul Alg.bE1 _).f1 • _ + (Alg.mul Alg.bE1 _).c • _ = _
      dsimp [Alg.mul, Alg.bE1]; simp
    · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, vIdem_0]
      change (Alg.mul Alg.bE0 _).a0 • _ + (Alg.mul Alg.bE0 _).a1 • _ +
          (Alg.mul Alg.bE0 _).f0 • _ + (Alg.mul Alg.bE0 _).g • _ = _
      dsimp [Alg.mul, Alg.bE0]; simp
  | psi => simp [h_gen]

noncomputable def h_ae (n : ℕ) (g : Gen n) : Ae →ₗ[ℚ] PMod (n + 1) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun bop => (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g bop.unop
          map_add' := fun b₁ b₂ => by
            change (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g (b₁.unop + b₂.unop) = _
            rw [map_add, smul_add]
          map_smul' := fun r b => by
            change (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g (r • b.unop) =
              r • ((a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g b.unop)
            rw [map_smul, smul_left_smul_q] }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro bop
        change ((a₁ + a₂) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g bop.unop =
          (a₁ ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g bop.unop +
          (a₂ ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g bop.unop
        rw [TensorProduct.add_tmul, PMod_add_smul]
      map_smul' := fun r a => by
        apply LinearMap.ext; intro bop
        change ((r • a) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g bop.unop =
          r • ((a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g bop.unop)
        rw [← TensorProduct.smul_tmul', PMod_q_smul_ae] }

noncomputable def h_tilde (n : ℕ) : PMod n →ₗ[ℚ] PMod (n + 1) where
  toFun x := ∑ g : Gen n, h_ae n g (x g).val
  map_add' x y := by simp [Pij.add_val, map_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Pij.smul_q_val, map_smul, Finset.smul_sum]

lemma h_tilde_pure (n : ℕ) (g : Gen n) (a b : Alg) :
    h_tilde n (pureP n g a b) = (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g b := by
  dsimp [h_tilde]
  rw [Finset.sum_eq_single g]
  · have hval : (pureP n g a b g).val =
        (a * vIdem (srcGen n g)) ⊗ₜ[ℚ] MulOpposite.op (vIdem (tgtGen n g) * b) := by
      dsimp [pureP, genP, genPij, Eij]
      simp only [Pi.single_eq_same, Pij.smul_ae_val]
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
    rw [hval]
    change ((a * vIdem (srcGen n g)) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) •
        h_gen n g (vIdem (tgtGen n g) * b) =
      (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_gen n g b
    rw [h_gen_vIdem_right]
    have hmul : (a * vIdem (srcGen n g)) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg) =
        (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) * (vIdem (srcGen n g) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, one_mul]
    rw [hmul, ← PMod_smul_smul, h_gen_vIdem_left]
  · intro u _ hug
    have hv : (pureP n g a b u).val = 0 := by
      dsimp [pureP, genP]
      simp [Pi.single_eq_of_ne hug, Pij.zero_val]
    rw [hv, map_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

lemma h_tilde_smul_left (n : ℕ) (a : Alg) (x : PMod n) :
    h_tilde n ((a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • x) =
      (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_tilde n x := by
  let L : PMod n →ₗ[ℚ] PMod n :=
    { toFun := fun y => (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • y
      map_add' := fun y₁ y₂ => smul_add _ _ _
      map_smul' := fun r y => smul_comm _ _ _ }
  let L1 : PMod (n + 1) →ₗ[ℚ] PMod (n + 1) :=
    { toFun := fun y => (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • y
      map_add' := fun y₁ y₂ => smul_add _ _ _
      map_smul' := fun r y => smul_comm _ _ _ }
  have heq : h_tilde n ∘ₗ L = L1 ∘ₗ h_tilde n := by
    apply PMod_qLinearMap_ext
    intro g u b
    change h_tilde n ((a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • pureP n g u b) =
      (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • h_tilde n (pureP n g u b)
    rw [smul_pureP, mul_one, h_tilde_pure, h_tilde_pure, PMod_smul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, mul_one]
  exact congrArg (fun f => f x) heq

lemma dR_zero_h_zero_of_deg_pos (g : Gen 0) (a : Alg) (j : Fin 11) (hj : 3 ≤ j.1) :
    dR_hom 0 (h_tilde 0 (pureP 0 g a (algBasis j))) = pureP 0 g a (algBasis j) := by
  have h1 : dR_hom 0 (h_tilde 0 (pureP 0 g a (algBasis j))) =
      (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • dR_hom 0 (h_gen 0 g (algBasis j)) := by
    rw [h_tilde_pure, map_smul]
  rw [h1]
  have h0 : pureP 0 g a (algBasis j) = (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • pureP 0 g 1 (algBasis j) := by
    rw [smul_pureP, mul_one, mul_one]
  rw [h0]
  congr 1
  cases g with
  | phi0 k =>
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk
    rcases j with ⟨j, hj_lt⟩
    interval_cases j <;> try omega
    all_goals dsimp [algBasis]
    · -- bA0
      conv_lhs => dsimp [h_gen, Alg.bA0]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, map_neg, dR_hom_pure]
      rw [← pureP_mul_vIdem_left 0 (.phi0 0) 1 Alg.bA0]
      simp [dR_gen, pureP_neg_right, smul_pureP, srcGen]
    · -- bA1
      conv_lhs => dsimp [h_gen, Alg.bA1]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add,
        Nat.zero_div, Nat.cast_zero, neg_zero, map_neg, dR_hom_pure]
      rw [← pureP_mul_vIdem_left 0 (.phi0 0) 1 Alg.bA1]
      simp [dR_gen, pureP_neg_right, smul_pureP, srcGen]
    · -- bB0
      have hz : vIdem (tgtGen 0 (.phi0 0)) * Alg.bB0 = 0 := by
        change Alg.mul Alg.bE0 Alg.bB0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bB0] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bB0]
    · -- bB1
      have hz : vIdem (tgtGen 0 (.phi0 0)) * Alg.bB1 = 0 := by
        change Alg.mul Alg.bE0 Alg.bB1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bB1] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bB1]
    · -- bC
      have hz : vIdem (tgtGen 0 (.phi0 0)) * Alg.bC = 0 := by
        change Alg.mul Alg.bE0 Alg.bC = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bC] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bC]
    · -- bF0
      conv_lhs => dsimp [h_gen, Alg.bF0]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add,
        Nat.zero_div, Nat.cast_zero, sub_zero, pureP_neg_right, map_neg, dR_hom_pure]
      rw [← pureP_mul_vIdem_left 0 (.phi0 0) 1 Alg.bF0]
      simp [dR_gen, pureP_neg_right, smul_pureP, srcGen]
    · -- bF1
      have hz : vIdem (tgtGen 0 (.phi0 0)) * Alg.bF1 = 0 := by
        change Alg.mul Alg.bE0 Alg.bF1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bF1] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bF1]
    · -- bG
      conv_lhs => dsimp [h_gen, Alg.bG]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, zero_add, map_neg, dR_hom_pure]
      rw [← pureP_mul_vIdem_left 0 (.phi0 0) 1 Alg.bG]
      simp [dR_gen, pureP_neg_right, smul_pureP, srcGen]
  | phi1 k =>
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk
    rcases j with ⟨j, hj_lt⟩
    interval_cases j <;> try omega
    all_goals dsimp [algBasis]
    · -- bA0
      have hz : vIdem (tgtGen 0 (.phi1 0)) * Alg.bA0 = 0 := by
        change Alg.mul Alg.bE1 Alg.bA0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bA0] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bA0]
    · -- bA1
      have hz : vIdem (tgtGen 0 (.phi1 0)) * Alg.bA1 = 0 := by
        change Alg.mul Alg.bE1 Alg.bA1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bA1] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bA1]
    · -- bB0
      conv_lhs => dsimp [h_gen, Alg.bB0]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add,
        Nat.zero_div, Nat.cast_zero, neg_zero, map_neg, dR_hom_pure]
      rw [← pureP_mul_vIdem_left 0 (.phi1 0) 1 Alg.bB0]
      simp [dR_gen, pureP_neg_right, smul_pureP, srcGen]
    · -- bB1
      conv_lhs => dsimp [h_gen, Alg.bB1]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, dR_hom_pure]
      rw [← pureP_mul_vIdem_left 0 (.phi1 0) 1 Alg.bB1]
      simp [dR_gen, smul_pureP, srcGen]
    · -- bC
      conv_lhs => dsimp [h_gen, Alg.bC]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, zero_add,
        Nat.zero_div, pow_zero, neg_smul, map_neg, dR_hom_pure]
      conv_lhs => dsimp [dR_gen]
      simp only [↓reduceIte, Nat.zero_div, pow_zero, neg_smul, one_smul, smul_neg,
        smul_pureP, bE1_mul_bE1, bC_mul_bE2, neg_neg]
      rw [← pureP_mul_vIdem_left 0 (.phi1 0) 1 Alg.bC]; simp [srcGen]
    · -- bF0
      have hz : vIdem (tgtGen 0 (.phi1 0)) * Alg.bF0 = 0 := by
        change Alg.mul Alg.bE1 Alg.bF0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bF0] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bF0]
    · -- bF1
      conv_lhs => dsimp [h_gen, Alg.bF1]
      simp only [↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add,
        Nat.zero_div, Nat.cast_one, pureP_add_right, pureP_neg_right, map_add, map_neg, dR_hom_pure]
      conv_lhs => dsimp [dR_gen]
      simp only [↓reduceIte, Nat.zero_lt_one, lt_irrefl, add_zero,
        smul_pureP, bE1_mul_bE1, bB1_mul_bA0, bB1_mul_bA1, pureP_zero_right, neg_zero, zero_add]
      rw [← pureP_mul_vIdem_left 0 (.phi1 0) 1 Alg.bF1]; simp [srcGen]
    · -- bG
      have hz : vIdem (tgtGen 0 (.phi1 0)) * Alg.bG = 0 := by
        change Alg.mul Alg.bE1 Alg.bG = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bG] <;> ring
      rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen, Alg.bG]
  | psi =>
    have hz : vIdem (tgtGen 0 .psi) * algBasis j = 0 := by
      rcases j with ⟨j, hj_lt⟩
      interval_cases j <;> try omega
      all_goals
        dsimp [tgtGen, vIdem, algBasis]
        change Alg.mul Alg.bE2 _ = Alg.zero
        apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bA0, Alg.bA1, Alg.bB0, Alg.bB1,
          Alg.bC, Alg.bF0, Alg.bF1, Alg.bG] <;> ring
    rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp [h_gen]

lemma dR_h_zero_of_vIdem_mul (n : ℕ) (g : Gen (n + 1)) (b : Alg)
    (hz : vIdem (tgtGen (n + 1) g) * b = 0) :
    dR_hom (n + 1) (h_gen (n + 1) g b) + h_tilde n (dR_hom n (pureP (n + 1) g 1 b)) =
      pureP (n + 1) g 1 b := by
  have h1 : h_gen (n + 1) g b = 0 := by rw [← h_gen_vIdem_right, hz, map_zero]
  have h2 : pureP (n + 1) g 1 b = 0 := pureP_eq_zero_of_vIdem_mul_right hz
  rw [h1, h2, map_zero, map_zero, map_zero, add_zero]

lemma dR_h_phi0_even (n : ℕ) (he : n % 2 = 0) (k : Fin (n + 2)) (j : Fin 11) :
    dR_hom (n + 1) (h_gen (n + 1) (.phi0 k) (algBasis j)) +
      h_tilde n (dR_hom n (pureP (n + 1) (.phi0 k) 1 (algBasis j))) =
    pureP (n + 1) (.phi0 k) 1 (algBasis j) := by
  have hodd : (n + 1) % 2 ≠ 0 := by omega
  have hdiv : (n + 1) / 2 = n / 2 := by omega
  have hId : ∀ b : Alg, pureP (n + 1) (.phi0 k) Alg.bE0 b = pureP (n + 1) (.phi0 k) 1 b := by
    intro b; rw [← pureP_mul_vIdem_left (n + 1) (.phi0 k) 1 b]; simp [srcGen]
  rcases j with ⟨j, hj_lt⟩
  interval_cases j <;> dsimp [algBasis]
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [hodd]
  · -- bE1
    have hh : h_gen (n + 1) (.phi0 k) Alg.bE1 = 0 := by simp [h_gen, hodd, LinearMap.coe_mk, AddHom.coe_mk, Alg.bE1]
    rw [hh, map_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, ↓reduceIte, smul_add, smul_dite, smul_zero, map_add]
    have ht1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE1) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0) =
        if h : k.1 < n + 1 then pureP (n + 1) (.phi0 k) Alg.bE0 Alg.bE1 else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bA0_mul_bE1, pureP_neg_right, map_neg, h_tilde_pure]
        dsimp [h_gen, Alg.bA0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero]
        simp only [smul_neg, smul_one_pureP, bE0_mul_bE0, neg_neg]
      · simp
    have ht2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE1) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) else 0) =
        if k.1 = n + 1 then pureP (n + 1) (.phi0 ⟨n + 1, by omega⟩) Alg.bE0 Alg.bE1 else 0 := by
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte]
        rw [smul_pureP, one_mul, sub_mul, smul_mul_assoc, bA0_mul_bE1, bA1_mul_bE1,
          pureP_sub_right, pureP_smul_right, map_sub, map_smul, h_tilde_pure, h_tilde_pure]
        dsimp [h_gen, Alg.bA0, Alg.bA1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add]
        by_cases hlast : k.1 - 1 = n
        · have hk : k.1 = n + 1 := by omega
          rw [if_pos hlast, if_pos hk]
          simp only [smul_add, smul_neg, smul_left_smul_q, smul_one_pureP, bE0_mul_bE0]
          abel
        · have hk : k.1 ≠ n + 1 := by omega
          rw [if_neg hlast, if_neg hk]
          simp only [add_zero, smul_neg, smul_left_smul_q, smul_one_pureP, bE0_mul_bE0]
          abel
      · have hk : k.1 ≠ n + 1 := by omega
        simp [hpos, hk]
    rw [ht1, ht2]
    by_cases hlt : k.1 < n + 1
    · have hk : k.1 ≠ n + 1 := by omega
      rw [dif_pos hlt, if_neg hk, add_zero]; exact hId Alg.bE1
    · have hk : k.1 = n + 1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      rw [dif_neg hlt, if_pos hk, zero_add, hfin]; exact hId Alg.bE1
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [hodd]
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bA0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bA0] <;> ring
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bA1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bA1] <;> ring
  · -- bB0
    conv_lhs => lhs; dsimp [h_gen, Alg.bB0]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, map_add,
      LinearMap.map_smul_of_tower, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, hodd, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : dR_hom (n + 1) (if k.1 = n + 1 then
        pureP (n + 1 + 1) (.phi0 ⟨n + 1 + 1, by omega⟩) Alg.bE0 Alg.bE0 else 0) =
        if k.1 = n + 1 then
          pureP (n + 1) (.phi0 ⟨n + 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        else 0 := by
      split_ifs
      · rw [dR_hom_pure]; dsimp only [dR_gen]
        simp only [hodd, ↓reduceIte, hdiv, lt_irrefl, ↓reduceDIte, Nat.succ_pos, zero_add,
          Nat.add_sub_cancel, smul_pureP, bE0_mul_bE0, add_mul, smul_mul_assoc, bB0_mul_bE0, bB1_mul_bE0]
      · exact map_zero _
    rw [h1]
    have h2 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB0) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0) =
        if h : k.1 < n + 1 then
          pureP (n + 1) (.phi0 k) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bA0_mul_bB0, pureP_neg_right, map_neg, h_tilde_pure]
        dsimp [h_gen, Alg.bF0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE0_mul_bE0, ← pureP_neg_right]
        congr 1; abel
      · simp
    have h3 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB0) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) else 0) =
        if h : 0 < k.1 then
          ((n / 2 : ℕ) : ℚ) •
            pureP (n + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, sub_mul, smul_mul_assoc, bA0_mul_bB0, bA1_mul_bB0, sub_zero,
          pureP_smul_right, map_smul, h_tilde_pure]
        dsimp [h_gen, Alg.bF0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE0_mul_bE0]
      · simp
    rw [h2, h3]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE0_mul_bE0, neg_mul, bB1_mul_bE0, add_mul,
      smul_mul_assoc, bB0_mul_bE0]
    by_cases hlt : k.1 < n + 1
    · have hne : k.1 ≠ n + 1 := by omega
      simp only [hlt, hne, ↓reduceDIte, ↓reduceIte, add_zero]
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte, pureP_neg_right, pureP_add_right, pureP_sub_right,
          pureP_smul_right, smul_add, smul_sub, smul_neg]
        rw [← hId Alg.bB0]; abel
      · simp only [hpos, ↓reduceDIte, add_zero, pureP_neg_right, pureP_add_right,
          pureP_smul_right, smul_neg]
        rw [← hId Alg.bB0]; abel
    · have hk : k.1 = n + 1 := by omega
      have hpos : 0 < k.1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      simp only [dif_neg hlt, dif_pos hpos, if_pos hk, zero_add, hfin,
        pureP_neg_right, pureP_add_right, pureP_sub_right, pureP_smul_right,
        smul_add, smul_sub, smul_neg]
      rw [← hId Alg.bB0]; abel
  · -- bB1
    conv_lhs => lhs; dsimp [h_gen, Alg.bB1]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, map_neg, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, hodd, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB1) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bA0_mul_bB1, neg_zero, pureP_zero_right, map_zero]
      · simp
    have h2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB1) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) else 0) =
        if h : 0 < k.1 then
          pureP (n + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, sub_mul, smul_mul_assoc, bA0_mul_bB1, bA1_mul_bB1,
          smul_zero, zero_sub, pureP_neg_right, map_neg, h_tilde_pure]
        dsimp [h_gen, Alg.bF0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE0_mul_bE0, ← pureP_neg_right]
        congr 1; abel
      · simp
    rw [h1, h2, zero_add]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE0_mul_bE0, neg_mul, bB1_mul_bE0, add_mul,
      smul_mul_assoc, bB0_mul_bE0]
    simp only [pureP_neg_right, neg_add_rev, neg_neg]
    by_cases hpos : 0 < k.1
    · simp only [hpos, ↓reduceDIte]; rw [← hId Alg.bB1]; abel
    · simp only [hpos, ↓reduceDIte, neg_zero, zero_add, add_zero]; exact hId Alg.bB1
  · -- bC
    conv_lhs => lhs; dsimp [h_gen, Alg.bC]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, ↓reduceIte, smul_add, smul_dite, smul_zero, map_add]
    have h1 : dR_hom (n + 1) (if k.1 = 0 then
        ((-1 : ℚ) ^ (n / 2)) • pureP (n + 1 + 1) .psi Alg.bE0 Alg.bE2 else 0) =
        if k.1 = 0 then pureP (n + 1) (.phi0 ⟨0, Nat.succ_pos _⟩) Alg.bE0 Alg.bC else 0 := by
      split_ifs
      · rw [LinearMap.map_smul_of_tower, dR_hom_pure]
        dsimp only [dR_gen]
        simp only [hodd, ↓reduceIte, hdiv, smul_left_smul_q,
          smul_pureP, bE0_mul_bE0, bC_mul_bE2, smul_smul, ← mul_pow]
        simp
      · simp
    have h2 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bC) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bA0_mul_bC, neg_zero, pureP_zero_right, map_zero]
      · simp
    have h3 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bC) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) else 0) =
        if h : 0 < k.1 then pureP (n + 1) (.phi0 k) Alg.bE0 Alg.bC else 0 := by
      split_ifs with hpos
      · rw [smul_pureP, one_mul, sub_mul, smul_mul_assoc, bA0_mul_bC, bA1_mul_bC,
          smul_zero, zero_sub, pureP_neg_right, map_neg, h_tilde_pure]
        dsimp [h_gen, Alg.bG]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, zero_add]
        simp only [smul_neg, smul_one_pureP, bE0_mul_bE0, neg_neg]
        have hfin : (⟨k.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext (show k.1 - 1 + 1 = k.1 by omega)
        rw [hfin]
      · simp
    rw [h1, h2, h3, zero_add]
    by_cases hk0 : k.1 = 0
    · have hpos : ¬ 0 < k.1 := by omega
      have hfin : (⟨0, Nat.succ_pos _⟩ : Fin (n + 2)) = k := Fin.ext hk0.symm
      rw [if_pos hk0, dif_neg hpos, add_zero, hfin]; exact hId Alg.bC
    · have hpos : 0 < k.1 := by omega
      rw [if_neg hk0, dif_pos hpos, zero_add]; exact hId Alg.bC
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bF0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bF0] <;> ring
  · -- bF1
    conv_lhs => lhs; dsimp [h_gen, Alg.bF1]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, hodd, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have hzero1 : (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF1) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bA0_mul_bF1, neg_zero, pureP_zero_right]
      · rfl
    have hzero2 : (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF1) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, sub_mul, smul_mul_assoc, bA0_mul_bF1, bA1_mul_bF1,
          smul_zero, sub_self, pureP_zero_right]
      · rfl
    rw [hzero1, hzero2, map_zero, add_zero, add_zero]
    have hlt1 : k.1 < n + 2 := k.isLt
    have hcancel : (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) *
        (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) = 0 := by
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      simp [add_mul, mul_add, mul_sub]
      abel
    have hneg : (-Alg.bB1) * (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) = Alg.bF1 := by
      simp [mul_sub]
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE0_mul_bE0, hneg]
    split_ifs
    · rw [hcancel, pureP_zero_right, add_zero]; exact hId Alg.bF1
    · rw [add_zero]; exact hId Alg.bF1
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bG = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bG] <;> ring

lemma dR_h_phi0_odd (n : ℕ) (he : ¬ n % 2 = 0) (k : Fin (n + 2)) (j : Fin 11) :
    dR_hom (n + 1) (h_gen (n + 1) (.phi0 k) (algBasis j)) +
      h_tilde n (dR_hom n (pureP (n + 1) (.phi0 k) 1 (algBasis j))) =
    pureP (n + 1) (.phi0 k) 1 (algBasis j) := by
  have heven : (n + 1) % 2 = 0 := by omega
  have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
  have hId : ∀ b : Alg, pureP (n + 1) (.phi0 k) Alg.bE0 b = pureP (n + 1) (.phi0 k) 1 b := by
    intro b; rw [← pureP_mul_vIdem_left (n + 1) (.phi0 k) 1 b]; simp [srcGen]
  rcases j with ⟨j, hj_lt⟩
  interval_cases j <;> dsimp [algBasis]
  · -- bE0
    have hh : h_gen (n + 1) (.phi0 k) Alg.bE0 = 0 := by simp [h_gen, heven, LinearMap.coe_mk, AddHom.coe_mk, Alg.bE0]
    rw [hh, map_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, ↓reduceIte, smul_add, smul_dite, smul_zero, map_add]
    have ht1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE0) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0) =
        if h : k.1 < n + 1 then pureP (n + 1) (.phi0 k) Alg.bE0 Alg.bE0 else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bB1_mul_bE0, pureP_neg_right, map_neg, h_tilde_pure]
        dsimp [h_gen, Alg.bB1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero]
        simp only [smul_neg, smul_one_pureP, bE0_mul_bE0, neg_neg]
      · simp
    have ht2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE0) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) =
        if k.1 = n + 1 then pureP (n + 1) (.phi0 ⟨n + 1, by omega⟩) Alg.bE0 Alg.bE0 else 0 := by
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte]
        rw [smul_pureP, one_mul, add_mul, smul_mul_assoc, bB0_mul_bE0, bB1_mul_bE0,
          pureP_add_right, pureP_smul_right, map_add, map_smul, h_tilde_pure, h_tilde_pure]
        dsimp [h_gen, Alg.bB0, Alg.bB1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add]
        by_cases hlast : k.1 - 1 = n
        · have hk : k.1 = n + 1 := by omega
          rw [if_pos hlast, if_pos hk]
          simp only [smul_add, smul_neg, smul_left_smul_q, smul_one_pureP, bE0_mul_bE0]
          abel
        · have hk : k.1 ≠ n + 1 := by omega
          rw [if_neg hlast, if_neg hk]
          simp only [add_zero, smul_neg, smul_left_smul_q, smul_one_pureP, bE0_mul_bE0]
          abel
      · have hk : k.1 ≠ n + 1 := by omega
        simp [hpos, hk]
    rw [ht1, ht2]
    by_cases hlt : k.1 < n + 1
    · have hk : k.1 ≠ n + 1 := by omega
      rw [dif_pos hlt, if_neg hk, add_zero]; exact hId Alg.bE0
    · have hk : k.1 = n + 1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      rw [dif_neg hlt, if_pos hk, zero_add, hfin]; exact hId Alg.bE0
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [heven]
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [heven]
  · -- bA0
    conv_lhs => lhs; dsimp [h_gen, Alg.bA0]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, map_neg, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, heven, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA0) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bB1_mul_bA0, neg_zero, pureP_zero_right, map_zero]
      · simp
    have h2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA0) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) =
        if h : 0 < k.1 then
          pureP (n + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, add_mul, smul_mul_assoc, bB0_mul_bA0, bB1_mul_bA0,
          smul_zero, add_zero, h_tilde_pure]
        dsimp [h_gen, Alg.bF1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE0_mul_bE0]
      · simp
    rw [h1, h2, zero_add]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE0_mul_bE0, neg_mul, bA0_mul_bE1, sub_mul,
      smul_mul_assoc, bA1_mul_bE1]
    simp only [pureP_neg_right, neg_add_rev, neg_neg]
    by_cases hpos : 0 < k.1
    · simp only [hpos, ↓reduceDIte]; rw [← hId Alg.bA0]; abel
    · simp only [hpos, ↓reduceDIte, neg_zero, zero_add, add_zero]; exact hId Alg.bA0
  · -- bA1
    conv_lhs => lhs; dsimp [h_gen, Alg.bA1]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, map_add,
      map_neg, LinearMap.map_smul_of_tower, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, heven, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : dR_hom (n + 1) (if k.1 = n + 1 then
        -pureP (n + 1 + 1) (.phi0 ⟨n + 1 + 1, by omega⟩) Alg.bE0 Alg.bE1 else 0) =
        if k.1 = n + 1 then
          -pureP (n + 1) (.phi0 ⟨n + 1, by omega⟩) Alg.bE0 (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1)
        else 0 := by
      split_ifs
      · rw [map_neg, dR_hom_pure]; dsimp only [dR_gen]
        simp only [heven, ↓reduceIte, hdiv, lt_irrefl, ↓reduceDIte, Nat.succ_pos, zero_add,
          Nat.add_sub_cancel, smul_pureP, bE0_mul_bE0, sub_mul, smul_mul_assoc, bA0_mul_bE1, bA1_mul_bE1]
      · exact map_zero _
    rw [h1]
    have h2 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA1) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0) =
        if h : k.1 < n + 1 then
          -pureP (n + 1) (.phi0 k) Alg.bE0 (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bB1_mul_bA1, pureP_neg_right, map_neg, h_tilde_pure]
        dsimp [h_gen, Alg.bF1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE0_mul_bE0]
      · simp
    have h3 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA1) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) =
        if h : 0 < k.1 then
          ((n / 2 + 1 : ℕ) : ℚ) •
            pureP (n + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1)
        else 0 := by
      split_ifs
      · have hmul : (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) * Alg.bA1 =
            ((n / 2 + 1 : ℕ) : ℚ) • Alg.bF1 := by
          simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_mul, smul_mul_assoc,
            bB0_mul_bA1, bB1_mul_bA1]
          abel
        rw [smul_pureP, one_mul, hmul, pureP_smul_right, map_smul, h_tilde_pure]
        dsimp [h_gen, Alg.bF1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE0_mul_bE0]
      · simp
    rw [h2, h3]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE0_mul_bE0, neg_mul, bA0_mul_bE1, sub_mul,
      smul_mul_assoc, bA1_mul_bE1]
    by_cases hlt : k.1 < n + 1
    · have hne : k.1 ≠ n + 1 := by omega
      simp only [hlt, hne, ↓reduceDIte, ↓reduceIte, add_zero]
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte, pureP_neg_right, pureP_sub_right, pureP_smul_right,
          smul_sub, smul_neg, neg_add_rev, neg_neg]
        rw [← hId Alg.bA1]; abel
      · simp only [hpos, ↓reduceDIte, add_zero, pureP_neg_right, pureP_sub_right,
          pureP_smul_right, smul_neg, neg_neg]
        rw [← hId Alg.bA1]; abel
    · have hk : k.1 = n + 1 := by omega
      have hpos : 0 < k.1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      simp only [dif_neg hlt, dif_pos hpos, if_pos hk, zero_add, hfin,
        pureP_neg_right, pureP_sub_right, pureP_smul_right, smul_sub, smul_neg,
        neg_add_rev, neg_neg]
      rw [← hId Alg.bA1]; abel
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bB0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bB0] <;> ring
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bB1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bB1] <;> ring
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bC = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bC] <;> ring
  · -- bF0
    conv_lhs => lhs; dsimp [h_gen, Alg.bF0]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, heven, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have hzero1 : (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF0) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bB1_mul_bF0, neg_zero, pureP_zero_right]
      · rfl
    have hzero2 : (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF0) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, add_mul, smul_mul_assoc, bB0_mul_bF0, bB1_mul_bF0,
          smul_zero, add_zero, pureP_zero_right]
      · rfl
    rw [hzero1, hzero2, map_zero, add_zero, add_zero]
    have hlt1 : k.1 < n + 2 := k.isLt
    have hcancel : (((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) *
        (-Alg.bB0 - ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) = 0 := by
      simp [sub_mul, mul_sub]
    have hneg : (-Alg.bA0) * (-Alg.bB0 - ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) = Alg.bF0 := by
      simp [mul_sub]
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE0_mul_bE0, hneg]
    split_ifs
    · rw [hcancel, pureP_zero_right, add_zero]; exact hId Alg.bF0
    · rw [add_zero]; exact hId Alg.bF0
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bF1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bF1] <;> ring
  · -- bG
    conv_lhs => lhs; dsimp [h_gen, Alg.bG]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, zero_add, map_neg, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, heven, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have hzero1 : (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bG) • pureP n (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, neg_mul, bB1_mul_bG, neg_zero, pureP_zero_right]
      · rfl
    have hzero2 : (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bG) •
          pureP n (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, add_mul, smul_mul_assoc, bB0_mul_bG, bB1_mul_bG,
          smul_zero, add_zero, pureP_zero_right]
      · rfl
    rw [hzero1, hzero2, map_zero, add_zero, add_zero]
    have hpos : 0 < k.1 + 1 := Nat.succ_pos _
    simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, smul_pureP, bE0_mul_bE0, neg_mul, bA0_mul_bC,
      neg_zero, pureP_zero_right, dite_eq_ite, ite_self, zero_add, sub_mul, smul_mul_assoc,
      bA1_mul_bC, smul_zero, zero_sub]
    simp only [pureP_neg_right, neg_neg]
    exact hId Alg.bG

lemma dR_h_phi1_even (n : ℕ) (he : n % 2 = 0) (k : Fin (n + 2)) (j : Fin 11) :
    dR_hom (n + 1) (h_gen (n + 1) (.phi1 k) (algBasis j)) +
      h_tilde n (dR_hom n (pureP (n + 1) (.phi1 k) 1 (algBasis j))) =
    pureP (n + 1) (.phi1 k) 1 (algBasis j) := by
  have hodd : (n + 1) % 2 ≠ 0 := by omega
  have hdiv : (n + 1) / 2 = n / 2 := by omega
  have hId : ∀ b : Alg, pureP (n + 1) (.phi1 k) Alg.bE1 b = pureP (n + 1) (.phi1 k) 1 b := by
    intro b; rw [← pureP_mul_vIdem_left (n + 1) (.phi1 k) 1 b]; simp [srcGen]
  rcases j with ⟨j, hj_lt⟩
  interval_cases j <;> dsimp [algBasis]
  · -- bE0
    have hh : h_gen (n + 1) (.phi1 k) Alg.bE0 = 0 := by simp [h_gen, hodd, LinearMap.coe_mk, AddHom.coe_mk, Alg.bE0]
    rw [hh, map_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, ↓reduceIte, smul_add, smul_dite, smul_zero, map_add]
    have ht1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE0) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0) =
        if h : k.1 < n + 1 then pureP (n + 1) (.phi1 k) Alg.bE1 Alg.bE0 else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bB1_mul_bE0, h_tilde_pure]
        dsimp [h_gen, Alg.bB1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, smul_one_pureP, bE1_mul_bE1]
      · simp
    have ht2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE0) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) =
        if k.1 = n + 1 then pureP (n + 1) (.phi1 ⟨n + 1, by omega⟩) Alg.bE1 Alg.bE0 else 0 := by
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte]
        rw [smul_pureP, one_mul, sub_mul, neg_mul, smul_mul_assoc, bB0_mul_bE0, bB1_mul_bE0,
          pureP_sub_right, pureP_neg_right, pureP_smul_right, map_sub, map_neg, map_smul,
          h_tilde_pure, h_tilde_pure]
        dsimp [h_gen, Alg.bB0, Alg.bB1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add]
        by_cases hlast : k.1 - 1 = n
        · have hk : k.1 = n + 1 := by omega
          rw [if_pos hlast, if_pos hk]
          simp only [smul_add, smul_neg, smul_left_smul_q, smul_one_pureP, bE1_mul_bE1]
          abel
        · have hk : k.1 ≠ n + 1 := by omega
          rw [if_neg hlast, if_neg hk]
          simp only [add_zero, smul_neg, smul_left_smul_q, smul_one_pureP, bE1_mul_bE1]
          abel
      · have hk : k.1 ≠ n + 1 := by omega
        simp [hpos, hk]
    rw [ht1, ht2]
    by_cases hlt : k.1 < n + 1
    · have hk : k.1 ≠ n + 1 := by omega
      rw [dif_pos hlt, if_neg hk, add_zero]; exact hId Alg.bE0
    · have hk : k.1 = n + 1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      rw [dif_neg hlt, if_pos hk, zero_add, hfin]; exact hId Alg.bE0
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [hodd]
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [hodd]
  · -- bA0
    conv_lhs => lhs; dsimp [h_gen, Alg.bA0]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, hodd, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA0) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bB1_mul_bA0, pureP_zero_right, map_zero]
      · simp
    have h2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA0) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) =
        if h : 0 < k.1 then
          -pureP (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, sub_mul, neg_mul, smul_mul_assoc, bB0_mul_bA0, bB1_mul_bA0,
          smul_zero, sub_zero, pureP_neg_right, map_neg, h_tilde_pure]
        dsimp [h_gen, Alg.bF1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE1_mul_bE1]
      · simp
    rw [h1, h2, zero_add]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE1_mul_bE1, bA0_mul_bE1, add_mul, neg_mul,
      smul_mul_assoc, bA1_mul_bE1]
    by_cases hpos : 0 < k.1
    · simp only [hpos, ↓reduceDIte]; rw [← hId Alg.bA0]; abel
    · simp only [hpos, ↓reduceDIte, add_zero]; exact hId Alg.bA0
  · -- bA1
    conv_lhs => lhs; dsimp [h_gen, Alg.bA1]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, map_add,
      LinearMap.map_smul_of_tower, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, hodd, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : dR_hom (n + 1) (if k.1 = n + 1 then
        pureP (n + 1 + 1) (.phi1 ⟨n + 1 + 1, by omega⟩) Alg.bE1 Alg.bE1 else 0) =
        if k.1 = n + 1 then
          pureP (n + 1) (.phi1 ⟨n + 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1)
        else 0 := by
      split_ifs
      · rw [dR_hom_pure]; dsimp only [dR_gen]
        simp only [hodd, ↓reduceIte, hdiv, lt_irrefl, ↓reduceDIte, Nat.succ_pos, zero_add,
          Nat.add_sub_cancel, smul_pureP, bE1_mul_bE1, add_mul, neg_mul, smul_mul_assoc,
          bA0_mul_bE1, bA1_mul_bE1]
      · exact map_zero _
    rw [h1]
    have h2 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA1) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0) =
        if h : k.1 < n + 1 then
          pureP (n + 1) (.phi1 k) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bB1_mul_bA1, h_tilde_pure]
        dsimp [h_gen, Alg.bF1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE1_mul_bE1]
      · simp
    have h3 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bA1) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) =
        if h : 0 < k.1 then
          -(((n / 2 + 1 : ℕ) : ℚ) •
            pureP (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1))
        else 0 := by
      split_ifs
      · have hmul : (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1) * Alg.bA1 =
            -(((n / 2 + 1 : ℕ) : ℚ) • Alg.bF1) := by
          simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_mul, neg_mul,
            smul_mul_assoc, bB0_mul_bA1, bB1_mul_bA1]
          abel
        rw [smul_pureP, one_mul, hmul, pureP_neg_right, pureP_smul_right, map_neg, map_smul,
          h_tilde_pure]
        dsimp [h_gen, Alg.bF1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE1_mul_bE1]
      · simp
    rw [h2, h3]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE1_mul_bE1, bA0_mul_bE1, add_mul, neg_mul,
      smul_mul_assoc, bA1_mul_bE1]
    by_cases hlt : k.1 < n + 1
    · have hne : k.1 ≠ n + 1 := by omega
      simp only [hlt, hne, ↓reduceDIte, ↓reduceIte, add_zero]
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte, pureP_add_right, pureP_neg_right, pureP_smul_right,
          smul_add, smul_neg]
        rw [← hId Alg.bA1]; abel
      · simp only [hpos, ↓reduceDIte, add_zero, pureP_add_right, pureP_neg_right,
          pureP_smul_right]
        rw [← hId Alg.bA1]; abel
    · have hk : k.1 = n + 1 := by omega
      have hpos : 0 < k.1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      simp only [dif_neg hlt, dif_pos hpos, if_pos hk, zero_add, hfin,
        smul_add, pureP_add_right, pureP_neg_right, pureP_smul_right, smul_neg]
      rw [← hId Alg.bA1]; abel
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bB0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bB0] <;> ring
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bB1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bB1] <;> ring
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bC = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bC] <;> ring
  · -- bF0
    conv_lhs => lhs; dsimp [h_gen, Alg.bF0]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, hodd, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have hzero1 : (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF0) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bB1_mul_bF0, pureP_zero_right]
      · rfl
    have hzero2 : (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF0) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, sub_mul, neg_mul, smul_mul_assoc, bB0_mul_bF0, bB1_mul_bF0,
          neg_zero, smul_zero, sub_self, pureP_zero_right]
      · rfl
    rw [hzero1, hzero2, map_zero, add_zero, add_zero]
    have hlt1 : k.1 < n + 2 := k.isLt
    have hcancel : (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) *
        (Alg.bB0 + ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) = 0 := by
      simp [add_mul, mul_add]
    have hpos_f0 : Alg.bA0 * (Alg.bB0 + ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) = Alg.bF0 := by
      simp [mul_add]
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE1_mul_bE1, hpos_f0]
    split_ifs
    · rw [hcancel, pureP_zero_right, add_zero]; exact hId Alg.bF0
    · rw [add_zero]; exact hId Alg.bF0
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [hodd, ↓reduceIte, vIdem_0]; change Alg.mul Alg.bE0 Alg.bF1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE0, Alg.bF1] <;> ring
  · -- bG
    conv_lhs => lhs; dsimp [h_gen, Alg.bG]
    simp only [hodd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, hodd, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have hzero1 : (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bG) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bB1_mul_bG, pureP_zero_right]
      · rfl
    have hzero2 : (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bG) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((n / 2 : ℕ) : ℚ) • Alg.bB1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, sub_mul, neg_mul, smul_mul_assoc, bB0_mul_bG, bB1_mul_bG,
          neg_zero, smul_zero, sub_self, pureP_zero_right]
      · rfl
    rw [hzero1, hzero2, map_zero, add_zero, add_zero]
    have hpos : 0 < k.1 + 1 := Nat.succ_pos _
    simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel, smul_pureP, bE1_mul_bE1, bA0_mul_bC,
      pureP_zero_right, dite_eq_ite, ite_self, zero_add, add_mul, neg_mul, smul_mul_assoc,
      bA1_mul_bC, smul_zero, neg_zero]
    exact hId Alg.bG

lemma dR_h_phi1_odd (n : ℕ) (he : ¬ n % 2 = 0) (k : Fin (n + 2)) (j : Fin 11) :
    dR_hom (n + 1) (h_gen (n + 1) (.phi1 k) (algBasis j)) +
      h_tilde n (dR_hom n (pureP (n + 1) (.phi1 k) 1 (algBasis j))) =
    pureP (n + 1) (.phi1 k) 1 (algBasis j) := by
  have heven : (n + 1) % 2 = 0 := by omega
  have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
  have hId : ∀ b : Alg, pureP (n + 1) (.phi1 k) Alg.bE1 b = pureP (n + 1) (.phi1 k) 1 b := by
    intro b; rw [← pureP_mul_vIdem_left (n + 1) (.phi1 k) 1 b]; simp [srcGen]
  rcases j with ⟨j, hj_lt⟩
  interval_cases j <;> dsimp [algBasis]
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [heven]
  · -- bE1
    have hh : h_gen (n + 1) (.phi1 k) Alg.bE1 = 0 := by simp [h_gen, heven, LinearMap.coe_mk, AddHom.coe_mk, Alg.bE1]
    rw [hh, map_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, ↓reduceIte, smul_add, smul_dite, smul_zero, map_add]
    have ht1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE1) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0) =
        if h : k.1 < n + 1 then pureP (n + 1) (.phi1 k) Alg.bE1 Alg.bE1 else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bA0_mul_bE1, h_tilde_pure]
        dsimp [h_gen, Alg.bA0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, smul_one_pureP, bE1_mul_bE1]
      · simp
    have ht2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bE1) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0) =
        if k.1 = n + 1 then pureP (n + 1) (.phi1 ⟨n + 1, by omega⟩) Alg.bE1 Alg.bE1 else 0 := by
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte]
        rw [smul_pureP, one_mul, add_mul, neg_mul, smul_mul_assoc, bA0_mul_bE1, bA1_mul_bE1,
          pureP_add_right, pureP_neg_right, pureP_smul_right, map_add, map_neg, map_smul,
          h_tilde_pure, h_tilde_pure]
        dsimp [h_gen, Alg.bA0, Alg.bA1]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add]
        by_cases hlast : k.1 - 1 = n
        · have hk : k.1 = n + 1 := by omega
          rw [if_pos hlast, if_pos hk]
          simp only [smul_add, smul_left_smul_q, smul_one_pureP, bE1_mul_bE1]
          abel
        · have hk : k.1 ≠ n + 1 := by omega
          rw [if_neg hlast, if_neg hk]
          simp only [add_zero, smul_left_smul_q, smul_one_pureP, bE1_mul_bE1]
          abel
      · have hk : k.1 ≠ n + 1 := by omega
        simp [hpos, hk]
    rw [ht1, ht2]
    by_cases hlt : k.1 < n + 1
    · have hk : k.1 ≠ n + 1 := by omega
      rw [dif_pos hlt, if_neg hk, add_zero]; exact hId Alg.bE1
    · have hk : k.1 = n + 1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      rw [dif_neg hlt, if_pos hk, zero_add, hfin]; exact hId Alg.bE1
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp [heven]
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bA0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bA0] <;> ring
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bA1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bA1] <;> ring
  · -- bB0
    conv_lhs => lhs; dsimp [h_gen, Alg.bB0]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, map_add,
      map_neg, LinearMap.map_smul_of_tower, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, heven, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : dR_hom (n + 1) (if k.1 = n + 1 then
        -pureP (n + 1 + 1) (.phi1 ⟨n + 1 + 1, by omega⟩) Alg.bE1 Alg.bE0 else 0) =
        if k.1 = n + 1 then
          -pureP (n + 1) (.phi1 ⟨n + 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1)
        else 0 := by
      split_ifs
      · rw [map_neg, dR_hom_pure]; dsimp only [dR_gen]
        simp only [heven, ↓reduceIte, hdiv, lt_irrefl, ↓reduceDIte, Nat.succ_pos, zero_add,
          Nat.add_sub_cancel, smul_pureP, bE1_mul_bE1, sub_mul, neg_mul, smul_mul_assoc,
          bB0_mul_bE0, bB1_mul_bE0]
      · exact map_zero _
    rw [h1]
    have h2 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB0) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0) =
        if h : k.1 < n + 1 then
          pureP (n + 1) (.phi1 k) Alg.bE1 (Alg.bB0 + ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bA0_mul_bB0, h_tilde_pure]
        dsimp [h_gen, Alg.bF0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE1_mul_bE1]
      · simp
    have h3 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB0) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0) =
        if h : 0 < k.1 then
          -(((n / 2 + 1 : ℕ) : ℚ) •
            pureP (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (Alg.bB0 + ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1))
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, add_mul, neg_mul, smul_mul_assoc, bA0_mul_bB0, bA1_mul_bB0,
          add_zero, pureP_neg_right, pureP_smul_right, map_neg, map_smul, h_tilde_pure]
        dsimp [h_gen, Alg.bF0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE1_mul_bE1]
      · simp
    rw [h2, h3]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE1_mul_bE1, bB1_mul_bE0, sub_mul, neg_mul,
      smul_mul_assoc, bB0_mul_bE0]
    by_cases hlt : k.1 < n + 1
    · have hne : k.1 ≠ n + 1 := by omega
      simp only [hlt, hne, ↓reduceDIte, ↓reduceIte, add_zero]
      by_cases hpos : 0 < k.1
      · simp only [hpos, ↓reduceDIte, pureP_add_right, pureP_sub_right, pureP_neg_right,
          pureP_smul_right, smul_add, smul_sub, smul_neg, neg_add_rev]
        rw [← hId Alg.bB0]; abel
      · simp only [hpos, ↓reduceDIte, add_zero, pureP_add_right, pureP_smul_right]
        rw [← hId Alg.bB0]; abel
    · have hk : k.1 = n + 1 := by omega
      have hpos : 0 < k.1 := by omega
      have hfin : (⟨n + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext hk.symm
      simp only [dif_neg hlt, dif_pos hpos, if_pos hk, zero_add, hfin,
        smul_add, pureP_add_right, pureP_sub_right, pureP_neg_right, pureP_smul_right,
        smul_sub, smul_neg, neg_add_rev]
      rw [← hId Alg.bB0]; abel
  · -- bB1
    conv_lhs => lhs; dsimp [h_gen, Alg.bB1]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, heven, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have h1 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB1) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bA0_mul_bB1, pureP_zero_right, map_zero]
      · simp
    have h2 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bB1) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0) =
        if h : 0 < k.1 then
          pureP (n + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (Alg.bB0 + ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1)
        else 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, add_mul, neg_mul, smul_mul_assoc, bA0_mul_bB1, bA1_mul_bB1,
          smul_zero, neg_zero, zero_add, h_tilde_pure]
        dsimp [h_gen, Alg.bF0]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, add_zero, zero_add, smul_one_pureP,
          bE1_mul_bE1]
      · simp
    rw [h1, h2, zero_add]
    have hlt1 : k.1 < n + 2 := k.isLt
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE1_mul_bE1, bB1_mul_bE0, sub_mul, neg_mul,
      smul_mul_assoc, bB0_mul_bE0]
    by_cases hpos : 0 < k.1
    · simp only [hpos, ↓reduceDIte, pureP_add_right, pureP_sub_right, pureP_neg_right,
        pureP_smul_right]
      rw [← hId Alg.bB1]; abel
    · simp only [hpos, ↓reduceDIte, add_zero]; exact hId Alg.bB1
  · -- bC
    conv_lhs => lhs; dsimp [h_gen, Alg.bC]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, ↓reduceIte, smul_add, smul_dite, smul_zero, map_add]
    have h1 : dR_hom (n + 1) (if k.1 = 0 then
        (-((-1 : ℚ) ^ (n / 2 + 1))) • pureP (n + 1 + 1) .psi Alg.bE1 Alg.bE2 else 0) =
        if k.1 = 0 then pureP (n + 1) (.phi1 ⟨0, Nat.succ_pos _⟩) Alg.bE1 Alg.bC else 0 := by
      split_ifs
      · rw [LinearMap.map_smul_of_tower, dR_hom_pure]
        dsimp only [dR_gen]
        simp only [heven, ↓reduceIte, hdiv, smul_left_smul_q,
          smul_pureP, bE1_mul_bE1, bC_mul_bE2, smul_smul, neg_mul_neg, ← mul_pow]
        simp
      · simp
    have h2 : h_tilde n (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bC) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bA0_mul_bC, pureP_zero_right, map_zero]
      · simp
    have h3 : h_tilde n (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bC) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0) =
        if h : 0 < k.1 then pureP (n + 1) (.phi1 k) Alg.bE1 Alg.bC else 0 := by
      split_ifs with hpos
      · rw [smul_pureP, one_mul, add_mul, neg_mul, smul_mul_assoc, bA0_mul_bC, bA1_mul_bC,
          smul_zero, neg_zero, zero_add, h_tilde_pure]
        dsimp [h_gen, Alg.bG]
        simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, one_smul, zero_add]
        simp only [smul_one_pureP, bE1_mul_bE1]
        have hfin : (⟨k.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = k := Fin.ext (show k.1 - 1 + 1 = k.1 by omega)
        rw [hfin]
      · simp
    rw [h1, h2, h3, zero_add]
    by_cases hk0 : k.1 = 0
    · have hpos : ¬ 0 < k.1 := by omega
      have hfin : (⟨0, Nat.succ_pos _⟩ : Fin (n + 2)) = k := Fin.ext hk0.symm
      rw [if_pos hk0, dif_neg hpos, add_zero, hfin]; exact hId Alg.bC
    · have hpos : 0 < k.1 := by omega
      rw [if_neg hk0, dif_pos hpos, zero_add]; exact hId Alg.bC
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bF0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bF0] <;> ring
  · -- bF1
    conv_lhs => lhs; dsimp [h_gen, Alg.bF1]
    simp only [heven, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, hdiv, zero_smul, one_smul, add_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    simp only [he, heven, ↓reduceIte, hdiv, smul_add, smul_dite, smul_zero, map_add]
    have hzero1 : (if h : k.1 < n + 1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF1) • pureP n (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, bA0_mul_bF1, pureP_zero_right]
      · rfl
    have hzero2 : (if h : 0 < k.1 then
        ((1 : Alg) ⊗ₜ[ℚ] MulOpposite.op Alg.bF1) •
          pureP n (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((n / 2 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0) = 0 := by
      split_ifs
      · rw [smul_pureP, one_mul, add_mul, neg_mul, smul_mul_assoc, bA0_mul_bF1, bA1_mul_bF1,
          smul_zero, neg_zero, add_zero, pureP_zero_right]
      · rfl
    rw [hzero1, hzero2, map_zero, add_zero, add_zero]
    have hlt1 : k.1 < n + 2 := k.isLt
    have hcancel : (-Alg.bB0 - ((n / 2 + 1 : ℕ) : ℚ) • Alg.bB1) *
        (-(((n / 2 + 1 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) = 0 := by
      simp only [sub_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
        bB0_mul_bA0, bB0_mul_bA1, bB1_mul_bA0, bB1_mul_bA1, smul_zero,
        Nat.cast_add, Nat.cast_one]
      module
    have hpos_f1 : Alg.bB1 * (-(((n / 2 + 1 + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) = Alg.bF1 := by
      simp [mul_add]
    simp only [hlt1, ↓reduceDIte, smul_pureP, bE1_mul_bE1, hpos_f1]
    split_ifs
    · rw [hcancel, pureP_zero_right, add_zero]; exact hId Alg.bF1
    · rw [add_zero]; exact hId Alg.bF1
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp only [heven, ↓reduceIte, vIdem_1]; change Alg.mul Alg.bE1 Alg.bG = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE1, Alg.bG] <;> ring

lemma dR_h_psi (n : ℕ) (j : Fin 11) :
    dR_hom (n + 1) (h_gen (n + 1) .psi (algBasis j)) +
      h_tilde n (dR_hom n (pureP (n + 1) .psi 1 (algBasis j))) =
    pureP (n + 1) .psi 1 (algBasis j) := by
  have hsq : ((-1 : ℚ) ^ (n / 2)) * ((-1 : ℚ) ^ (n / 2)) = 1 := by
    rw [← mul_pow]; norm_num
  rcases j with ⟨j, hj_lt⟩
  interval_cases j <;> dsimp [algBasis]
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp
  · apply dR_h_zero_of_vIdem_mul; dsimp [tgtGen]; simp
  · -- bE2
    simp only [h_gen, LinearMap.zero_apply, map_zero, zero_add, dR_hom_pure]
    dsimp only [dR_gen]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte, smul_left_smul_q,
        smul_pureP, one_mul, bC_mul_bE2, map_smul, h_tilde_pure]
      dsimp [h_gen, Alg.bC]
      simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, zero_add,
        smul_left_smul_q, smul_one_pureP, bE1_mul_bE1, smul_smul, one_mul, neg_mul_neg]
      rw [hsq, one_smul]
      rw [← pureP_mul_vIdem_left (n + 1) .psi 1 Alg.bE2]
      have hodd : (n + 1) % 2 ≠ 0 := by omega
      simp [srcGen, hodd]
    · simp only [he, ↓reduceIte, smul_left_smul_q,
        smul_pureP, one_mul, bC_mul_bE2, map_smul, h_tilde_pure]
      dsimp [h_gen, Alg.bC]
      simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, zero_smul, zero_add,
        smul_left_smul_q, smul_one_pureP, bE0_mul_bE0, smul_smul, one_mul]
      rw [hsq, one_smul]
      rw [← pureP_mul_vIdem_left (n + 1) .psi 1 Alg.bE2]
      have heven : (n + 1) % 2 = 0 := by omega
      simp [srcGen, heven]
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bA0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bA0] <;> ring
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bA1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bA1] <;> ring
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bB0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bB0] <;> ring
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bB1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bB1] <;> ring
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bC = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bC] <;> ring
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bF0 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bF0] <;> ring
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bF1 = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bF1] <;> ring
  · apply dR_h_zero_of_vIdem_mul; change Alg.mul Alg.bE2 Alg.bG = Alg.zero; apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bG] <;> ring


lemma dR_h_add_h_dR (n : ℕ) :
    (dR_hom (n + 1)).restrictScalars ℚ ∘ₗ h_tilde (n + 1) +
    h_tilde n ∘ₗ (dR_hom n).restrictScalars ℚ = LinearMap.id := by
  apply PMod_qLinearMap_ext_basis
  intro g a j
  change dR_hom (n + 1) (h_tilde (n + 1) (pureP (n + 1) g a (algBasis j))) +
      h_tilde n (dR_hom n (pureP (n + 1) g a (algBasis j))) =
    pureP (n + 1) g a (algBasis j)
  have h_pull : ∀ b : Alg,
      dR_hom (n + 1) (h_tilde (n + 1) (pureP (n + 1) g a b)) +
        h_tilde n (dR_hom n (pureP (n + 1) g a b)) =
      (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) •
        (dR_hom (n + 1) (h_gen (n + 1) g b) +
          h_tilde n (dR_hom n (pureP (n + 1) g 1 b))) := by
    intro b
    rw [h_tilde_pure, map_smul, smul_add]
    congr 1
    have hp : pureP (n + 1) g a b = (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • pureP (n + 1) g 1 b := by
      rw [smul_pureP, mul_one, mul_one]
    rw [hp, map_smul, h_tilde_smul_left]
  rw [h_pull (algBasis j)]
  have h_rhs : pureP (n + 1) g a (algBasis j) =
      (a ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • pureP (n + 1) g 1 (algBasis j) := by
    rw [smul_pureP, mul_one, mul_one]
  rw [h_rhs]
  congr 1
  cases g with
  | phi0 k =>
    by_cases he : n % 2 = 0
    · exact dR_h_phi0_even n he k j
    · exact dR_h_phi0_odd n he k j
  | phi1 k =>
    by_cases he : n % 2 = 0
    · exact dR_h_phi1_even n he k j
    · exact dR_h_phi1_odd n he k j
  | psi =>
    exact dR_h_psi n j

noncomputable def filtP (n k : ℕ) : Submodule ℚ (PMod n) :=
  Submodule.span ℚ { x : PMod n | ∃ (g : Gen n) (a b : Alg), a ∈ algJ k ∧ x = pureP n g a b }

lemma pureP_mem_filtP {n k : ℕ} (g : Gen n) {a : Alg} (ha : a ∈ algJ k) (b : Alg) :
    pureP n g a b ∈ filtP n k :=
  Submodule.subset_span ⟨g, a, b, ha, rfl⟩

lemma filtP_zero (n : ℕ) : filtP n 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [PMod_eq_sum_smul_gen x]
  refine Submodule.sum_mem _ fun g _ => ?_
  induction (x g).val using TensorProduct.induction_on with
  | zero => rw [PMod_zero_smul]; exact Submodule.zero_mem _
  | tmul a bop =>
    rcases bop with ⟨b⟩
    exact pureP_mem_filtP g (by simp [algJ]) b
  | add t₁ t₂ ht₁ ht₂ =>
    rw [PMod_add_smul]; exact Submodule.add_mem _ ht₁ ht₂

lemma filtP_three (n : ℕ) : filtP n 3 = ⊥ := by
  rw [filtP, Submodule.span_eq_bot]
  rintro x ⟨g, a, b, ha, rfl⟩
  simp only [algJ, Submodule.mem_bot] at ha
  rw [ha, pureP_zero_left]

lemma dL_maps_filtP (n k : ℕ) {x : PMod (n + 1)} (hx : x ∈ filtP (n + 1) k) :
    dL_hom n x ∈ filtP n (k + 1) := by
  refine Submodule.span_induction (p := fun y _ => dL_hom n y ∈ filtP n (k + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, a, b, ha, rfl⟩
    rw [dL_hom_pure]
    cases g with
    | phi0 j =>
      dsimp [dL_gen]
      rw [smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · split_ifs
        · rw [smul_pureP]; exact pureP_mem_filtP _ (mul_mem_algJ_succ ha bA0_mem_algJ1) _
        · rw [smul_zero]; exact Submodule.zero_mem _
      · split_ifs
        · rw [smul_pureP]; exact pureP_mem_filtP _ (mul_mem_algJ_succ ha bA1_mem_algJ1) _
        · rw [smul_zero]; exact Submodule.zero_mem _
    | phi1 j =>
      dsimp [dL_gen]
      rw [Finset.smul_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [smul_add]
      refine Submodule.add_mem _ ?_ ?_
      · split_ifs
        · rw [smul_comm, smul_pureP]
          exact Submodule.smul_mem _ _ (pureP_mem_filtP _ (mul_mem_algJ_succ ha bB0_mem_algJ1) _)
        · rw [smul_zero]; exact Submodule.zero_mem _
      · rw [smul_comm, smul_pureP]
        exact Submodule.smul_mem _ _ (pureP_mem_filtP _ (mul_mem_algJ_succ ha bB1_mem_algJ1) _)
    | psi =>
      dsimp [dL_gen]
      split_ifs
      · rw [smul_pureP]; exact pureP_mem_filtP _ (mul_mem_algJ_succ ha bC_mem_algJ1) _
      · rw [smul_pureP]; exact pureP_mem_filtP _ (mul_mem_algJ_succ ha bB1_mem_algJ1) _
      · rw [smul_pureP]; exact pureP_mem_filtP _ (mul_mem_algJ_succ ha bA0_mem_algJ1) _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro r y _ hy; rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ r hy

lemma h_tilde_maps_filtP (n k : ℕ) {x : PMod n} (hx : x ∈ filtP n k) :
    h_tilde n x ∈ filtP (n + 1) k := by
  refine Submodule.span_induction (p := fun y _ => h_tilde n y ∈ filtP (n + 1) k) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, a, b, ha, rfl⟩
    rw [h_tilde_pure]
    have ha0 : a * Alg.bE0 ∈ algJ k := mul_vIdem_mem_algJ ha 0
    have ha1 : a * Alg.bE1 ∈ algJ k := mul_vIdem_mem_algJ ha 1
    cases g with
    | phi0 j =>
      dsimp [h_gen]
      by_cases he : n % 2 = 0
      · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_neg,
          smul_left_smul_q, smul_one_pureP]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _))
        · refine Submodule.add_mem _ ?_ ?_
          · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _)))
          · split_ifs
            · rw [smul_neg, smul_one_pureP]
              exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (pureP_mem_filtP _ ha0 _))
            · rw [smul_zero, smul_zero]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _)
        · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _))
      · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_neg,
          smul_left_smul_q, smul_one_pureP]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _))
        · refine Submodule.add_mem _ ?_ ?_
          · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _))
          · split_ifs
            · rw [smul_one_pureP]; exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _)
            · rw [smul_zero, smul_zero]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _)
        · split_ifs
          · rw [smul_left_smul_q, smul_one_pureP]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha0 _))
          · rw [smul_zero, smul_zero]; exact Submodule.zero_mem _
    | phi1 j =>
      dsimp [h_gen]
      by_cases he : n % 2 = 0
      · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add, smul_neg,
          smul_left_smul_q, smul_one_pureP]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _)
        · refine Submodule.add_mem _ ?_ ?_
          · exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _)))
          · split_ifs
            · rw [smul_neg, smul_one_pureP]
              exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (pureP_mem_filtP _ ha1 _))
            · rw [smul_zero, smul_zero]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _)
        · split_ifs
          · rw [smul_left_smul_q, smul_one_pureP]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _))
          · rw [smul_zero, smul_zero]; exact Submodule.zero_mem _
      · simp only [he, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, smul_add,
          smul_left_smul_q, smul_one_pureP]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
        · exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _)
        · refine Submodule.add_mem _ ?_ ?_
          · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _))
          · split_ifs
            · rw [smul_one_pureP]; exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _)
            · rw [smul_zero, smul_zero]; exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _)
        · exact Submodule.smul_mem _ _ (pureP_mem_filtP _ ha1 _)
    | psi => simp [h_gen]
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro r y _ hy; rw [map_smul]; exact Submodule.smul_mem _ r hy

noncomputable def ε_q : PMod 0 →ₗ[ℚ] Alg where
  toFun x := ε_hom x
  map_add' x y := by
    let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
    exact ε_hom.map_add x y
  map_smul' r x := by
    let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
    have hx : r • x = ((r • (1 : Alg)) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg)) • x := by
      rw [← TensorProduct.smul_tmul', PMod_q_smul_ae,
        show (1 : Alg) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg) = (1 : Ae) from rfl, one_smul]
    rw [hx, ε_hom.map_smul, TensorProduct.Algebra.smul_def]
    change (r • (1 : Alg)) * (ε_hom x * 1) = r • ε_hom x
    rw [smul_mul_assoc, one_mul, mul_one]

noncomputable def N0 : PMod 0 →ₗ[ℚ] PMod 0 :=
  (d_hom 0).restrictScalars ℚ ∘ₗ h_tilde 0 + h_neg1 ∘ₗ ε_q - LinearMap.id

noncomputable def N_succ (n : ℕ) : PMod (n + 1) →ₗ[ℚ] PMod (n + 1) :=
  (d_hom (n + 1)).restrictScalars ℚ ∘ₗ h_tilde (n + 1) +
    h_tilde n ∘ₗ (d_hom n).restrictScalars ℚ - LinearMap.id

lemma N_succ_eq_dL (n : ℕ) :
    N_succ n =
      (dL_hom (n + 1)).restrictScalars ℚ ∘ₗ h_tilde (n + 1) +
        h_tilde n ∘ₗ (dL_hom n).restrictScalars ℚ := by
  apply LinearMap.ext
  intro x
  have hdR := congrArg (fun f => f x) (dR_h_add_h_dR n)
  dsimp [N_succ, d_hom] at hdR ⊢
  rw [map_add]
  have : dR_hom (n + 1) (h_tilde (n + 1) x) + h_tilde n (dR_hom n x) = x := hdR
  calc
    (dL_hom (n + 1) (h_tilde (n + 1) x) + dR_hom (n + 1) (h_tilde (n + 1) x)) +
        (h_tilde n (dL_hom n x) + h_tilde n (dR_hom n x)) - x
      = (dL_hom (n + 1) (h_tilde (n + 1) x) + h_tilde n (dL_hom n x)) +
          ((dR_hom (n + 1) (h_tilde (n + 1) x) + h_tilde n (dR_hom n x)) - x) := by abel
    _ = dL_hom (n + 1) (h_tilde (n + 1) x) + h_tilde n (dL_hom n x) := by rw [this, sub_self, add_zero]

lemma N_succ_maps_filtP (n k : ℕ) {x : PMod (n + 1)} (hx : x ∈ filtP (n + 1) k) :
    N_succ n x ∈ filtP (n + 1) (k + 1) := by
  rw [N_succ_eq_dL n]
  exact Submodule.add_mem _ (dL_maps_filtP (n + 1) k (h_tilde_maps_filtP (n + 1) k hx))
    (h_tilde_maps_filtP n (k + 1) (dL_maps_filtP n k hx))

lemma N0_maps_filtP (k : ℕ) {x : PMod 0} (hx : x ∈ filtP 0 k) :
    N0 x ∈ filtP 0 (k + 1) := by
  refine Submodule.span_induction (p := fun y _ => N0 y ∈ filtP 0 (k + 1)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, a, b, ha, rfl⟩
    rw [alg_eq_sum_basis b]
    have hlin : pureP 0 g a (∑ j : Fin 11, (Alg.toFin11 b j) • algBasis j) =
        ∑ j : Fin 11, (Alg.toFin11 b j) • pureP 0 g a (algBasis j) := by
      dsimp [pureP]
      have hop : MulOpposite.op (∑ j : Fin 11, (Alg.toFin11 b j) • algBasis j) =
          ∑ j : Fin 11, MulOpposite.op ((Alg.toFin11 b j) • algBasis j) :=
        map_sum MulOpposite.opAddEquiv _ _
      rw [hop, TensorProduct.tmul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MulOpposite.op_smul, TensorProduct.tmul_smul, PMod_q_smul_ae]
    rw [hlin, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    change dL_hom 0 (h_tilde 0 (pureP 0 g a (algBasis j))) +
        dR_hom 0 (h_tilde 0 (pureP 0 g a (algBasis j))) +
        h_neg1 (ε_hom (pureP 0 g a (algBasis j))) - pureP 0 g a (algBasis j) ∈ filtP 0 (k + 1)
    by_cases hj : 3 ≤ j.1
    · rw [dR_zero_h_zero_of_deg_pos g a j hj]
      have hsub : dL_hom 0 (h_tilde 0 (pureP 0 g a (algBasis j))) +
          pureP 0 g a (algBasis j) + h_neg1 (ε_hom (pureP 0 g a (algBasis j))) -
          pureP 0 g a (algBasis j) =
          dL_hom 0 (h_tilde 0 (pureP 0 g a (algBasis j))) +
          h_neg1 (ε_hom (pureP 0 g a (algBasis j))) := by abel
      rw [hsub]
      refine Submodule.add_mem _
        (dL_maps_filtP 0 k (h_tilde_maps_filtP 0 k (pureP_mem_filtP g ha _))) ?_
      rw [ε_hom_pure]
      have hbj : algBasis j ∈ algJ 1 := by
        rcases j with ⟨j, hj_lt⟩
        interval_cases j
        · exact bA0_mem_algJ1
        · exact bA1_mem_algJ1
        · exact bB0_mem_algJ1
        · exact bB1_mem_algJ1
        · exact bC_mem_algJ1
        · exact bF0_mem_algJ1
        · exact bF1_mem_algJ1
        · exact bG_mem_algJ1
      have ham : a * vIdem (srcGen 0 g) * algBasis j ∈ algJ (k + 1) :=
        mul_mem_algJ_succ (mul_vIdem_mem_algJ ha (srcGen 0 g)) hbj
      dsimp [h_neg1]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (pureP_mem_filtP _ ham _) (pureP_mem_filtP _ ham _)) (pureP_mem_filtP _ ham _)
    · -- j.1 < 3: deg 0 basis element bE0, bE1, or bE2
      have hh0 : h_tilde 0 (pureP 0 g a (algBasis j)) = 0 := by
        rw [h_tilde_pure]
        have hg0 : h_gen 0 g (algBasis j) = 0 := by
          rcases j with ⟨j, hj_lt⟩
          cases g <;> interval_cases j <;> first | omega | simp [h_gen, algBasis, Alg.bE0, Alg.bE1, Alg.bE2]
        rw [hg0, smul_zero]
      have heps : h_neg1 (ε_hom (pureP 0 g a (algBasis j))) = pureP 0 g a (algBasis j) := by
        rw [ε_hom_pure]
        dsimp [h_neg1]
        rcases j with ⟨j, hj_lt⟩
        cases g with
        | phi0 r =>
          have hr : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
          subst hr
          interval_cases j
          all_goals first | omega | dsimp [srcGen, vIdem, algBasis]
          · -- bE0
            rw [mul_assoc, bE0_mul_bE0]
            have hz1 : pureP 0 (.phi1 0) (a * Alg.bE0) Alg.bE1 = 0 := by
              rw [← pureP_mul_vIdem_left]; dsimp [srcGen, vIdem]; rw [mul_assoc, bE0_mul_bE1, mul_zero, pureP_zero_left]
            have hz2 : pureP 0 .psi (a * Alg.bE0) Alg.bE2 = 0 := by
              rw [← pureP_mul_vIdem_left]; dsimp [srcGen, vIdem]; rw [mul_assoc, bE0_mul_bE2, mul_zero, pureP_zero_left]
            rw [hz1, hz2, add_zero, add_zero]
            exact pureP_mul_vIdem_left 0 (.phi0 0) a Alg.bE0
          · -- bE1
            rw [mul_assoc, bE0_mul_bE1, mul_zero]
            have hz : vIdem (tgtGen 0 (.phi0 0)) * Alg.bE1 = 0 := by simp [tgtGen]
            rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp
          · -- bE2
            rw [mul_assoc, bE0_mul_bE2, mul_zero]
            have hz : vIdem (tgtGen 0 (.phi0 0)) * Alg.bE2 = 0 := by simp [tgtGen]
            rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp
        | phi1 r =>
          have hr : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
          subst hr
          interval_cases j
          all_goals first | omega | dsimp [srcGen, vIdem, algBasis]
          · rw [mul_assoc, bE1_mul_bE0, mul_zero]
            have hz : vIdem (tgtGen 0 (.phi1 0)) * Alg.bE0 = 0 := by simp [tgtGen]
            rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp
          · rw [mul_assoc, bE1_mul_bE1]
            have hz0 : pureP 0 (.phi0 0) (a * Alg.bE1) Alg.bE0 = 0 := by
              rw [← pureP_mul_vIdem_left]; dsimp [srcGen, vIdem]; rw [mul_assoc, bE1_mul_bE0, mul_zero, pureP_zero_left]
            have hz2 : pureP 0 .psi (a * Alg.bE1) Alg.bE2 = 0 := by
              rw [← pureP_mul_vIdem_left]; dsimp [srcGen, vIdem]; rw [mul_assoc, bE1_mul_bE2, mul_zero, pureP_zero_left]
            rw [hz0, hz2, zero_add, add_zero]
            exact pureP_mul_vIdem_left 0 (.phi1 0) a Alg.bE1
          · rw [mul_assoc, bE1_mul_bE2, mul_zero]
            have hz : vIdem (tgtGen 0 (.phi1 0)) * Alg.bE2 = 0 := by simp [tgtGen]
            rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp
        | psi =>
          interval_cases j
          all_goals first | omega | dsimp [srcGen, vIdem, algBasis]
          · rw [mul_assoc, bE2_mul_bE0, mul_zero]
            have hz : vIdem (tgtGen 0 .psi) * Alg.bE0 = 0 := by simp [tgtGen]
            rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp
          · rw [mul_assoc, bE2_mul_bE1, mul_zero]
            have hz : vIdem (tgtGen 0 .psi) * Alg.bE1 = 0 := by simp [tgtGen]
            rw [pureP_eq_zero_of_vIdem_mul_right hz]; simp
          · rw [mul_assoc, bE2_mul_bE2]
            have hz0 : pureP 0 (.phi0 0) (a * Alg.bE2) Alg.bE0 = 0 := by
              rw [← pureP_mul_vIdem_left]; dsimp [srcGen, vIdem]; rw [mul_assoc, bE2_mul_bE0, mul_zero, pureP_zero_left]
            have hz1 : pureP 0 (.phi1 0) (a * Alg.bE2) Alg.bE1 = 0 := by
              rw [← pureP_mul_vIdem_left]; dsimp [srcGen, vIdem]; rw [mul_assoc, bE2_mul_bE1, mul_zero, pureP_zero_left]
            rw [hz0, hz1, zero_add, zero_add]
            exact pureP_mul_vIdem_left 0 .psi a Alg.bE2
      rw [hh0, map_zero, map_zero, zero_add, zero_add, heps, sub_self]
      exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro r y _ hy; rw [map_smul]; exact Submodule.smul_mem _ r hy

lemma N0_cube_zero (x : PMod 0) : N0 (N0 (N0 x)) = 0 := by
  have h0 : x ∈ filtP 0 0 := by rw [filtP_zero]; trivial
  have h3 : N0 (N0 (N0 x)) ∈ filtP 0 3 := N0_maps_filtP 2 (N0_maps_filtP 1 (N0_maps_filtP 0 h0))
  rw [filtP_three, Submodule.mem_bot] at h3
  exact h3

lemma N_succ_cube_zero (n : ℕ) (x : PMod (n + 1)) :
    N_succ n (N_succ n (N_succ n x)) = 0 := by
  have h0 : x ∈ filtP (n + 1) 0 := by rw [filtP_zero]; trivial
  have h3 : N_succ n (N_succ n (N_succ n x)) ∈ filtP (n + 1) 3 :=
    N_succ_maps_filtP n 2 (N_succ_maps_filtP n 1 (N_succ_maps_filtP n 0 h0))
  rw [filtP_three, Submodule.mem_bot] at h3
  exact h3

lemma ε_comp_N0 (x : PMod 0) : ε_hom (N0 x) = 0 := by
  dsimp [N0, ε_q]
  rw [map_sub, map_add]
  have hd : ε_hom (d_hom 0 (h_tilde 0 x)) = 0 :=
    congrArg (fun f => f (h_tilde 0 x)) ε_comp_d_zero
  rw [hd, zero_add, ε_comp_h_neg1, sub_self]

lemma d_comp_N_succ_zero (x : PMod 1) : d_hom 0 (N_succ 0 x) = N0 (d_hom 0 x) := by
  dsimp [N_succ, N0, ε_q]
  rw [map_sub, map_add]
  have hdd : d_hom 0 (d_hom 1 (h_tilde 1 x)) = 0 :=
    congrArg (fun f => f (h_tilde 1 x)) (d_comp_d_hom 0)
  have hed : ε_hom (d_hom 0 x) = 0 := congrArg (fun f => f x) ε_comp_d_zero
  rw [hdd, zero_add, hed, map_zero, add_zero]

lemma d_comp_N_succ_succ (n : ℕ) (x : PMod (n + 2)) :
    d_hom (n + 1) (N_succ (n + 1) x) = N_succ n (d_hom (n + 1) x) := by
  dsimp [N_succ]
  rw [map_sub, map_add]
  have hdd1 : d_hom (n + 1) (d_hom (n + 2) (h_tilde (n + 2) x)) = 0 :=
    congrArg (fun f => f (h_tilde (n + 2) x)) (d_comp_d_hom (n + 1))
  have hdd2 : d_hom n (d_hom (n + 1) x) = 0 :=
    congrArg (fun f => f x) (d_comp_d_hom n)
  rw [hdd1, zero_add, hdd2, map_zero, add_zero]

lemma exact_d0_ε : (ShortComplex.mk (d_mor 0) ε_mor d_zero_comp_ε).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  let x' : PMod 0 := x
  have hεx : ε_hom x' = 0 := hx
  let y : PMod 0 := x' - N0 x' + N0 (N0 x')
  have hεy : ε_hom y = 0 := by
    dsimp [y]; rw [map_add, map_sub, hεx, ε_comp_N0, ε_comp_N0]; simp
  refine ⟨h_tilde 0 y, ?_⟩
  change d_hom 0 (h_tilde 0 y) = x'
  have hN : d_hom 0 (h_tilde 0 y) = y + N0 y := by
    have hdef : N0 y = d_hom 0 (h_tilde 0 y) + h_neg1 (ε_hom y) - y := by dsimp [N0, ε_q]
    rw [hεy, map_zero, add_zero] at hdef
    calc d_hom 0 (h_tilde 0 y) = y + (d_hom 0 (h_tilde 0 y) - y) := by abel
      _ = y + N0 y := by rw [← hdef]
  rw [hN]
  dsimp [y]
  rw [map_add, map_sub]
  have hcube : N0 (N0 (N0 x')) = 0 := N0_cube_zero x'
  calc
    x' - N0 x' + N0 (N0 x') + (N0 x' - N0 (N0 x') + N0 (N0 (N0 x')))
      = x' + N0 (N0 (N0 x')) := by abel
    _ = x' := by rw [hcube, add_zero]

lemma exact_d_d (n : ℕ) : (ShortComplex.mk (d_mor (n + 1)) (d_mor n) (d_comp_d n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  let x' : PMod (n + 1) := x
  have hdx : d_hom n x' = 0 := hx
  have hdN : ∀ z : PMod (n + 1), d_hom n z = 0 → d_hom n (N_succ n z) = 0 := by
    intro z hz
    cases n with
    | zero => rw [d_comp_N_succ_zero, hz, map_zero]
    | succ m => rw [d_comp_N_succ_succ, hz, map_zero]
  let y : PMod (n + 1) := x' - N_succ n x' + N_succ n (N_succ n x')
  have hdy : d_hom n y = 0 := by
    dsimp [y]
    rw [map_add, map_sub, hdx, hdN x' hdx, hdN (N_succ n x') (hdN x' hdx)]
    simp
  refine ⟨h_tilde (n + 1) y, ?_⟩
  change d_hom (n + 1) (h_tilde (n + 1) y) = x'
  have hN : d_hom (n + 1) (h_tilde (n + 1) y) = y + N_succ n y := by
    have hdef : N_succ n y = d_hom (n + 1) (h_tilde (n + 1) y) + h_tilde n (d_hom n y) - y := by
      dsimp [N_succ]
    rw [hdy, map_zero, add_zero] at hdef
    calc d_hom (n + 1) (h_tilde (n + 1) y) = y + (d_hom (n + 1) (h_tilde (n + 1) y) - y) := by abel
      _ = y + N_succ n y := by rw [← hdef]
  rw [hN]
  dsimp [y]
  rw [map_add, map_sub]
  have hcube : N_succ n (N_succ n (N_succ n x')) = 0 := N_succ_cube_zero n x'
  calc
    x' - N_succ n x' + N_succ n (N_succ n x') +
        (N_succ n x' - N_succ n (N_succ n x') + N_succ n (N_succ n (N_succ n x')))
      = x' + N_succ n (N_succ n (N_succ n x')) := by abel
    _ = x' := by rw [hcube, add_zero]

end Resolution

/-! ### Part 4: Shared shift/difference operators and Hochschild cohomology `Ext^n(Alg, Alg)` -/

section RankTools

open CategoryTheory MulOpposite TensorProduct

lemma bE0_mul_x_mul_bE0 (x : Alg) : Alg.bE0 * x * Alg.bE0 = x.e0 • Alg.bE0 + x.f0 • Alg.bF0 := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE0 _) Alg.bE0 = Alg.add (Alg.smul _ Alg.bE0) (Alg.smul _ Alg.bF0)
  apply Alg.ext <;> dsimp [Alg.mul, Alg.add, Alg.smul, Alg.bE0, Alg.bF0] <;> ring

lemma bE1_mul_x_mul_bE1 (x : Alg) : Alg.bE1 * x * Alg.bE1 = x.e1 • Alg.bE1 + x.f1 • Alg.bF1 := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE1 _) Alg.bE1 = Alg.add (Alg.smul _ Alg.bE1) (Alg.smul _ Alg.bF1)
  apply Alg.ext <;> dsimp [Alg.mul, Alg.add, Alg.smul, Alg.bE1, Alg.bF1] <;> ring

lemma bE2_mul_x_mul_bE2 (x : Alg) : Alg.bE2 * x * Alg.bE2 = x.e2 • Alg.bE2 := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE2 _) Alg.bE2 = Alg.smul _ Alg.bE2
  apply Alg.ext <;> dsimp [Alg.mul, Alg.smul, Alg.bE2] <;> ring

lemma bE0_mul_x_mul_bE1 (x : Alg) : Alg.bE0 * x * Alg.bE1 = x.a0 • Alg.bA0 + x.a1 • Alg.bA1 := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE0 _) Alg.bE1 = Alg.add (Alg.smul _ Alg.bA0) (Alg.smul _ Alg.bA1)
  apply Alg.ext <;> dsimp [Alg.mul, Alg.add, Alg.smul, Alg.bE0, Alg.bE1, Alg.bA0, Alg.bA1] <;> ring

lemma bE1_mul_x_mul_bE0 (x : Alg) : Alg.bE1 * x * Alg.bE0 = x.b0 • Alg.bB0 + x.b1 • Alg.bB1 := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE1 _) Alg.bE0 = Alg.add (Alg.smul _ Alg.bB0) (Alg.smul _ Alg.bB1)
  apply Alg.ext <;> dsimp [Alg.mul, Alg.add, Alg.smul, Alg.bE1, Alg.bE0, Alg.bB0, Alg.bB1] <;> ring

lemma bE1_mul_x_mul_bE2 (x : Alg) : Alg.bE1 * x * Alg.bE2 = x.c • Alg.bC := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE1 _) Alg.bE2 = Alg.smul _ Alg.bC
  apply Alg.ext <;> dsimp [Alg.mul, Alg.smul, Alg.bE1, Alg.bE2, Alg.bC] <;> ring

lemma bE0_mul_x_mul_bE2 (x : Alg) : Alg.bE0 * x * Alg.bE2 = x.g • Alg.bG := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE0 _) Alg.bE2 = Alg.smul _ Alg.bG
  apply Alg.ext <;> dsimp [Alg.mul, Alg.smul, Alg.bE0, Alg.bE2, Alg.bG] <;> ring

lemma bE2_mul_x_mul_bE0 (x : Alg) : Alg.bE2 * x * Alg.bE0 = 0 := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE2 _) Alg.bE0 = Alg.zero
  apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bE0] <;> ring

lemma bE2_mul_x_mul_bE1 (x : Alg) : Alg.bE2 * x * Alg.bE1 = 0 := by
  rcases x with ⟨e0, e1, e2, a0, a1, b0, b1, c, f0, f1, g⟩
  change Alg.mul (Alg.mul Alg.bE2 _) Alg.bE1 = Alg.zero
  apply Alg.ext <;> dsimp [Alg.mul, Alg.zero, Alg.bE2, Alg.bE1] <;> ring

def shiftOp (d : ℕ) : (Fin (d + 1) → ℚ) →ₗ[ℚ] (Fin (d + 1) → ℚ) where
  toFun p k := ∑ j : Fin (d + 1), shiftC d j.1 k.1 * p j
  map_add' p q := by
    funext k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma shiftOp_zero (d : ℕ) (p : Fin (d + 1) → ℚ) : shiftOp d p 0 = p 0 := by
  dsimp [shiftOp]
  rw [Finset.sum_eq_single (0 : Fin (d + 1))]
  · simp [shiftC_zero_right]
  · intro j _ hj
    have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
    simp [shiftC_zero_right, hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shiftOp_one (d : ℕ) (hd : 1 ≤ d) (p : Fin (d + 1) → ℚ) :
    shiftOp d p ⟨1, by omega⟩ = p ⟨1, by omega⟩ - (d : ℚ) * p 0 := by
  cases d with
  | zero => omega
  | succ d' =>
    change ∑ j : Fin (d' + 2), shiftC (d' + 1) j.1 1 * p j = p ⟨1, by omega⟩ - ((d' + 1 : ℕ) : ℚ) * p 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest :
        ∑ x : Fin d', shiftC (d' + 1) (x.succ.succ : Fin (d' + 2)).1 1 * p x.succ.succ = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hle : ¬ x.1 + 2 ≤ 1 := by omega
      simp [shiftC, hle]
    rw [hrest, add_zero]
    have hc0 : shiftC (d' + 1) 0 1 = -((d' + 1 : ℕ) : ℚ) := by simp [shiftC]
    have hc1 : shiftC (d' + 1) 1 1 = 1 := by simp [shiftC]
    change shiftC (d' + 1) 0 1 * p 0 + shiftC (d' + 1) 1 1 * p ⟨1, by omega⟩ = _
    rw [hc0, hc1]; ring

lemma sum_shiftC_eq (n : ℕ) (p : Fin (n + 1) → ℚ) (k : Fin (n + 2)) :
    ∑ j : Fin (n + 1), shiftC n j.1 k.1 * p j =
      if h : k.1 < n + 1 then shiftOp n p ⟨k.1, h⟩ else 0 := by
  split_ifs with h
  · rfl
  · refine Finset.sum_eq_zero fun j _ => ?_
    have hj : j.1 ≤ n := by omega
    have hk : n < k.1 := by omega
    rw [shiftC_of_gt hj hk, zero_mul]

def diffOp (d : ℕ) : (Fin (d + 1) → ℚ) →ₗ[ℚ] (Fin d → ℚ) where
  toFun p r := p r.succ - shiftOp d p r.succ
  map_add' p q := by funext r; simp only [map_add, Pi.add_apply]; ring
  map_smul' c p := by funext r; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma diffOp_apply (d : ℕ) (p : Fin (d + 1) → ℚ) (r : Fin d) :
    diffOp d p r = p r.succ - shiftOp d p r.succ := rfl

def diffSolAux (d : ℕ) (q : Fin d → ℚ) : ℕ → ℚ
  | r =>
    if h : r < d then
      (q ⟨r, h⟩ + ∑ j ∈ (Finset.range r).attach, shiftC d j.1 (r + 1) * diffSolAux d q j.1) /
        ((d - r : ℕ) : ℚ)
    else 0
termination_by r => r
decreasing_by exact Finset.mem_range.mp j.2

lemma diffSolAux_eq (d : ℕ) (q : Fin d → ℚ) {r : ℕ} (hr : r < d) :
    diffSolAux d q r =
      (q ⟨r, hr⟩ + ∑ j ∈ Finset.range r, shiftC d j (r + 1) * diffSolAux d q j) /
        ((d - r : ℕ) : ℚ) := by
  rw [diffSolAux, dif_pos hr,
    Finset.sum_attach (Finset.range r) (fun j => shiftC d j (r + 1) * diffSolAux d q j)]

lemma diffOp_surjective (d : ℕ) : Function.Surjective (diffOp d) := by
  intro q
  let p : Fin (d + 1) → ℚ := fun j => diffSolAux d q j.1
  refine ⟨p, ?_⟩
  funext r
  rw [diffOp_apply]
  change diffSolAux d q (r.1 + 1) - ∑ j : Fin (d + 1), shiftC d j.1 (r.1 + 1) * diffSolAux d q j.1 = q r
  have hsum :
      ∑ j : Fin (d + 1), shiftC d j.1 (r.1 + 1) * diffSolAux d q j.1 =
        ∑ j ∈ Finset.range (d + 1), shiftC d j (r.1 + 1) * diffSolAux d q j :=
    Fin.sum_univ_eq_sum_range (fun j => shiftC d j (r.1 + 1) * diffSolAux d q j) (d + 1)
  rw [hsum]
  have hsub : Finset.range (r.1 + 2) ⊆ Finset.range (d + 1) := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have htrim :
      ∑ j ∈ Finset.range (d + 1), shiftC d j (r.1 + 1) * diffSolAux d q j =
        ∑ j ∈ Finset.range (r.1 + 2), shiftC d j (r.1 + 1) * diffSolAux d q j := by
    symm
    refine Finset.sum_subset hsub fun j _ hnot => ?_
    simp only [Finset.mem_range] at hnot
    have hle : ¬ j ≤ r.1 + 1 := by omega
    simp [shiftC, hle]
  rw [htrim, Finset.sum_range_succ, Finset.sum_range_succ]
  have hc1 : shiftC d (r.1 + 1) (r.1 + 1) = 1 := by simp [shiftC]
  have hc0 : shiftC d r.1 (r.1 + 1) = -((d - r.1 : ℕ) : ℚ) := by
    have hle : r.1 ≤ r.1 + 1 := Nat.le_succ r.1
    have hsub1 : r.1 + 1 - r.1 = 1 := by omega
    simp [shiftC, hle, hsub1]
  rw [hc1, hc0, one_mul, diffSolAux_eq d q r.isLt]
  have hne : ((d - r.1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul :
      ((d - r.1 : ℕ) : ℚ) *
        ((q r + ∑ j ∈ Finset.range r.1, shiftC d j (r.1 + 1) * diffSolAux d q j) /
          ((d - r.1 : ℕ) : ℚ)) =
      q r + ∑ j ∈ Finset.range r.1, shiftC d j (r.1 + 1) * diffSolAux d q j :=
    mul_div_cancel₀ _ hne
  change diffSolAux d q (r.1 + 1) -
      ((∑ j ∈ Finset.range r.1, shiftC d j (r.1 + 1) * diffSolAux d q j +
        -((d - r.1 : ℕ) : ℚ) *
          ((q r + ∑ j ∈ Finset.range r.1, shiftC d j (r.1 + 1) * diffSolAux d q j) /
            ((d - r.1 : ℕ) : ℚ))) +
        diffSolAux d q (r.1 + 1)) = q r
  rw [neg_mul, hmul]; ring

lemma finrank_range_conj {V₁ V₂ W₁ W₂ : Type}
    [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]
    (e₁ : V₁ ≃ₗ[ℚ] W₁) (e₂ : V₂ ≃ₗ[ℚ] W₂) (f : V₁ →ₗ[ℚ] V₂) (T : W₁ →ₗ[ℚ] W₂)
    (h : ∀ x, e₂ (f x) = T (e₁ x)) :
    Module.finrank ℚ (LinearMap.range f) = Module.finrank ℚ (LinearMap.range T) := by
  have hmap : Submodule.map e₂.toLinearMap (LinearMap.range f) = LinearMap.range T := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e₁ x, (h x).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨f (e₁.symm u), ⟨e₁.symm u, rfl⟩, ?_⟩
      rw [h, e₁.apply_symm_apply]
  rw [← hmap]
  exact (Submodule.equivMapOfInjective e₂.toLinearMap e₂.injective (LinearMap.range f)).finrank_eq

lemma finrank_range_of_injective {V W : Type}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (T : V →ₗ[ℚ] W) (hT : Function.Injective T) :
    Module.finrank ℚ (LinearMap.range T) = Module.finrank ℚ V :=
  (LinearEquiv.ofInjective T hT).symm.finrank_eq

lemma finrank_range_of_eq_ker {V W K : Type}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [AddCommGroup K] [Module ℚ K]
    (T : V →ₗ[ℚ] W) (L : W →ₗ[ℚ] K)
    (hrange : LinearMap.range T = LinearMap.ker L)
    (hL : Function.Surjective L) :
    Module.finrank ℚ (LinearMap.range T) + Module.finrank ℚ K = Module.finrank ℚ W := by
  have htop : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  rw [htop, finrank_top, ← hrange] at h1
  omega

lemma finrank_range_fst_zero {V A B : Type}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (T : V →ₗ[ℚ] A × B) (T2 : V →ₗ[ℚ] B) (h : ∀ x, T x = (0, T2 x)) :
    Module.finrank ℚ (LinearMap.range T) = Module.finrank ℚ (LinearMap.range T2) := by
  have hmap : Submodule.map (LinearMap.inr ℚ A B) (LinearMap.range T2) = LinearMap.range T := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inr_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, h x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨T2 x, ⟨x, rfl⟩, (h x).symm⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective (LinearMap.inr ℚ A B)
    (LinearMap.inr_injective (R := ℚ) (M := A) (M₂ := B)) (LinearMap.range T2)).symm.finrank_eq

lemma finrank_range_snd_zero {V A B : Type}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (T : V →ₗ[ℚ] A × B) (T1 : V →ₗ[ℚ] A) (h : ∀ x, T x = (T1 x, 0)) :
    Module.finrank ℚ (LinearMap.range T) = Module.finrank ℚ (LinearMap.range T1) := by
  have hmap : Submodule.map (LinearMap.inl ℚ A B) (LinearMap.range T1) = LinearMap.range T := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inl_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, h x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨T1 x, ⟨x, rfl⟩, (h x).symm⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective (LinearMap.inl ℚ A B)
    (LinearMap.inl_injective (R := ℚ) (M := A) (M₂ := B)) (LinearMap.range T1)).symm.finrank_eq

lemma finrank_range_of_comp_fst {A B W : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    (T : A × B →ₗ[ℚ] W) (T1 : A →ₗ[ℚ] W) (h : ∀ a b, T (a, b) = T1 a) :
    Module.finrank ℚ (LinearMap.range T) = Module.finrank ℚ (LinearMap.range T1) := by
  have heq : LinearMap.range T = LinearMap.range T1 := by
    ext w
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, (h a b).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨(a, 0), h a 0⟩
  rw [heq]

lemma finrank_range_of_comp_snd {A B W : Type}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    (T : A × B →ₗ[ℚ] W) (T2 : B →ₗ[ℚ] W) (h : ∀ a b, T (a, b) = T2 b) :
    Module.finrank ℚ (LinearMap.range T) = Module.finrank ℚ (LinearMap.range T2) := by
  have heq : LinearMap.range T = LinearMap.range T2 := by
    ext w
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨b, (h a b).symm⟩
    · rintro ⟨b, rfl⟩; exact ⟨(0, b), h 0 b⟩
  rw [heq]

noncomputable abbrev DiagObj : ModuleCat.{0} Ae := OMA.S_mo_379199.diagBimodule ℚ Alg

noncomputable abbrev DualObj : ModuleCat.{0} Ae := OMA.S_mo_379199.dualBimodule ℚ Alg

def diagToAlg (x : DiagObj) : Alg := x

lemma diagToAlg_zero : diagToAlg 0 = 0 := rfl

lemma diagToAlg_add (x y : DiagObj) : diagToAlg (x + y) = diagToAlg x + diagToAlg y := rfl

lemma diagToAlg_neg (x : DiagObj) : diagToAlg (-x) = -diagToAlg x := rfl

lemma diagToAlg_sum {ι : Type*} (s : Finset ι) (g : ι → DiagObj) :
    diagToAlg (∑ i ∈ s, g i) = ∑ i ∈ s, diagToAlg (g i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => simp only [Finset.sum_cons, diagToAlg_add, ih]

lemma diagToAlg_eq_iff {x y : DiagObj} : x = y ↔ diagToAlg x = diagToAlg y := Iff.rfl

lemma toDual_zero (a : Alg) : (0 : DualObj).toDual a = 0 := rfl

lemma toDual_add (φ ψ : DualObj) (a : Alg) :
    (φ + ψ).toDual a = φ.toDual a + ψ.toDual a := rfl

lemma toDual_sum {ι : Type*} (s : Finset ι) (g : ι → DualObj) (a : Alg) :
    (∑ i ∈ s, g i).toDual a = ∑ i ∈ s, (g i).toDual a := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons x s hx ih => simp only [Finset.sum_cons, toDual_add, ih]

lemma d_hom_gen (n : ℕ) (g : Gen (n + 1)) :
    d_hom n (genP (n + 1) g) = dL_gen n g + dR_gen n g := by
  dsimp [d_hom, dL_hom, dR_hom]
  rw [mkPModHom_gen _ (Eij_smul_dL_gen n), mkPModHom_gen _ (Eij_smul_dR_gen n)]

lemma precomp_d_mor_gen {n : ℕ} {Y : ModuleCat.{0} Ae} (f : PObj n ⟶ Y) (g : Gen (n + 1)) :
    (precompHom (R := ℚ) (Y := Y) (d_mor n) f).hom (genP (n + 1) g) =
      f.hom (dL_gen n g) + f.hom (dR_gen n g) := by
  rw [precompHom_apply]
  change f.hom (d_hom n (genP (n + 1) g)) = _
  rw [d_hom_gen, map_add]

lemma hom_pureP {n : ℕ} {Y : ModuleCat.{0} Ae} (f : PObj n ⟶ Y) (g : Gen n) (a b : Alg) :
    f.hom (pureP n g a b) = (a ⊗ₜ[ℚ] MulOpposite.op b : Ae) • f.hom (genP n g) := by
  dsimp [pureP]
  exact f.hom.map_smul (a ⊗ₜ[ℚ] MulOpposite.op b) (genP n g)

lemma diag_ae_smul_apply (a b : Alg) (x : DiagObj) :
    diagToAlg ((a ⊗ₜ[ℚ] MulOpposite.op b : Ae) • x) = a * diagToAlg x * b := by
  let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
  change (a ⊗ₜ[ℚ] MulOpposite.op b : Ae) • diagToAlg x = a * diagToAlg x * b
  rw [TensorProduct.Algebra.smul_def]
  change a * (diagToAlg x * b) = a * diagToAlg x * b
  rw [mul_assoc]

lemma dual_ae_smul_apply (a b : Alg) (φ : OMA.S_mo_379199.DualBimodule ℚ Alg) (x : Alg) :
    (((a ⊗ₜ[ℚ] MulOpposite.op b : Ae) • φ).toDual) x = φ.toDual (b * x * a) := by
  rw [TensorProduct.Algebra.smul_def]
  change φ.toDual (b * (x * a)) = φ.toDual (b * x * a)
  rw [mul_assoc]

lemma Eij_smul_hom_gen_diag {n : ℕ} (f : PObj n ⟶ DiagObj) (g : Gen n) :
    vIdem (srcGen n g) * diagToAlg (f.hom (genP n g)) * vIdem (tgtGen n g) =
      diagToAlg (f.hom (genP n g)) := by
  have h1 : Eij (srcGen n g) (tgtGen n g) • f.hom (genP n g) =
      f.hom (Eij (srcGen n g) (tgtGen n g) • genP n g) :=
    (f.hom.map_smul (Eij (srcGen n g) (tgtGen n g)) (genP n g)).symm
  rw [Eij_smul_genP] at h1
  rw [← diag_ae_smul_apply]
  exact congrArg diagToAlg h1

lemma Eij_smul_hom_gen_dual {n : ℕ} (f : PObj n ⟶ DualObj) (g : Gen n) :
    Eij (srcGen n g) (tgtGen n g) • (f.hom (genP n g) : OMA.S_mo_379199.DualBimodule ℚ Alg) =
      (f.hom (genP n g) : OMA.S_mo_379199.DualBimodule ℚ Alg) := by
  have h1 : Eij (srcGen n g) (tgtGen n g) • f.hom (genP n g) =
      f.hom (Eij (srcGen n g) (tgtGen n g) • genP n g) :=
    (f.hom.map_smul (Eij (srcGen n g) (tgtGen n g)) (genP n g)).symm
  rw [Eij_smul_genP] at h1
  exact h1

lemma hom_pureP_diag {n : ℕ} (f : PObj n ⟶ DiagObj) (g : Gen n) (a b : Alg) :
    diagToAlg (f.hom (pureP n g a b)) = a * diagToAlg (f.hom (genP n g)) * b := by
  rw [hom_pureP, diag_ae_smul_apply]

lemma hom_pureP_dual {n : ℕ} (f : PObj n ⟶ DualObj) (g : Gen n) (a b x : Alg) :
    (f.hom (pureP n g a b)).toDual x = (f.hom (genP n g)).toDual (b * x * a) := by
  rw [hom_pureP]
  exact dual_ae_smul_apply a b (f.hom (genP n g)) x

lemma smul_hom_diag {n : ℕ} (r : ℚ) (f : PObj n ⟶ DiagObj) (x : PMod n) :
    diagToAlg ((r • f).hom x) = r • diagToAlg (f.hom x) := by
  have h1 : (r • f).hom x = (algebraMap ℚ Ae r) • f.hom x := rfl
  have halg : algebraMap ℚ Ae r = (r • (1 : Alg)) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    rfl
  rw [h1, halg, diag_ae_smul_apply, smul_mul_assoc, one_mul, mul_one]

lemma smul_hom_dual {n : ℕ} (r : ℚ) (f : PObj n ⟶ DualObj) (x : PMod n) (a : Alg) :
    ((r • f).hom x).toDual a = r * (f.hom x).toDual a := by
  have h1 : (r • f).hom x = (algebraMap ℚ Ae r) • f.hom x := rfl
  have halg : algebraMap ℚ Ae r = (r • (1 : Alg)) ⊗ₜ[ℚ] MulOpposite.op (1 : Alg) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    rfl
  rw [h1, halg]
  exact (dual_ae_smul_apply (r • 1) 1 (f.hom x) a).trans
    (by rw [one_mul, mul_smul_comm, mul_one, map_smul, smul_eq_mul])

lemma hom_q_smul_diag {n : ℕ} (f : PObj n ⟶ DiagObj) (r : ℚ) (x : PMod n) :
    diagToAlg (f.hom (r • x)) = r • diagToAlg (f.hom x) := by
  have hq : r • x = (algebraMap ℚ Ae r) • x := by
    rw [Algebra.algebraMap_eq_smul_one, PMod_q_smul_ae, one_smul]
  rw [hq, f.hom.map_smul]
  exact smul_hom_diag r f x

lemma hom_q_smul_dual {n : ℕ} (f : PObj n ⟶ DualObj) (r : ℚ) (x : PMod n) (a : Alg) :
    (f.hom (r • x)).toDual a = r * (f.hom x).toDual a := by
  have hq : r • x = (algebraMap ℚ Ae r) • x := by
    rw [Algebra.algebraMap_eq_smul_one, PMod_q_smul_ae, one_smul]
  rw [hq, f.hom.map_smul]
  exact smul_hom_dual r f x a

noncomputable def mkDiagHom {n : ℕ} (vals : Gen n → Alg) : PObj n ⟶ DiagObj :=
  let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
  ModuleCat.ofHom (X := PObj n) (Y := DiagObj) (mkPModHom (M := Alg) vals)

lemma mkDiagHom_gen {n : ℕ} (vals : Gen n → Alg)
    (hvals : ∀ g : Gen n, vIdem (srcGen n g) * vals g * vIdem (tgtGen n g) = vals g) (g : Gen n) :
    diagToAlg ((mkDiagHom vals).hom (genP n g)) = vals g := by
  let _ : Module Ae Alg := instModuleTensorProductMop ℚ Alg
  exact mkPModHom_gen (M := Alg) vals (fun u => by
    have hu := hvals u
    dsimp [Eij]
    rw [TensorProduct.Algebra.smul_def]
    change vIdem (srcGen n u) * (vals u * vIdem (tgtGen n u)) = vals u
    rw [← mul_assoc]
    exact hu) g

noncomputable def mkDualHom {n : ℕ} (vals : Gen n → OMA.S_mo_379199.DualBimodule ℚ Alg) :
    PObj n ⟶ DualObj :=
  ModuleCat.ofHom (X := PObj n) (Y := DualObj)
    (mkPModHom (M := OMA.S_mo_379199.DualBimodule ℚ Alg) vals)

lemma mkDualHom_gen {n : ℕ} (vals : Gen n → OMA.S_mo_379199.DualBimodule ℚ Alg)
    (hvals : ∀ g : Gen n, Eij (srcGen n g) (tgtGen n g) • vals g = vals g) (g : Gen n) :
    (mkDualHom vals).hom (genP n g) = vals g :=
  mkPModHom_gen vals hvals g

end RankTools

section HochschildCohom

open CategoryTheory MulOpposite TensorProduct

abbrev AlgV0 : Type := (ℚ × ℚ × ℚ) × (ℚ × ℚ)

abbrev AlgVOdd (m : ℕ) : Type :=
  ((Fin (2 * m + 2) → ℚ) × (Fin (2 * m + 2) → ℚ) ×
   (Fin (2 * m + 2) → ℚ) × (Fin (2 * m + 2) → ℚ)) × ℚ

abbrev AlgVEven (m : ℕ) : Type :=
  ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) ×
  (((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) × ℚ)

noncomputable def homAlgEquiv0 : (PObj 0 ⟶ DiagObj) ≃ₗ[ℚ] AlgV0 where
  toFun f :=
    (((diagToAlg (f.hom (genP 0 (.phi0 0)))).e0, (diagToAlg (f.hom (genP 0 (.phi1 0)))).e1,
      (diagToAlg (f.hom (genP 0 .psi))).e2),
     ((diagToAlg (f.hom (genP 0 (.phi0 0)))).f0, (diagToAlg (f.hom (genP 0 (.phi1 0)))).f1))
  invFun v :=
    mkDiagHom fun
      | .phi0 _ => v.1.1 • Alg.bE0 + v.2.1 • Alg.bF0
      | .phi1 _ => v.1.2.1 • Alg.bE1 + v.2.2 • Alg.bF1
      | .psi => v.1.2.2 • Alg.bE2
  left_inv f := by
    apply ModuleCat.hom_ext
    apply PMod_aeLinearMap_ext
    intro g
    apply diagToAlg_eq_iff.mpr
    have hfix := Eij_smul_hom_gen_diag f g
    have hval : ∀ u : Gen 0, vIdem (srcGen 0 u) *
        (match u with
         | .phi0 _ => (diagToAlg (f.hom (genP 0 (.phi0 0)))).e0 • Alg.bE0 +
             (diagToAlg (f.hom (genP 0 (.phi0 0)))).f0 • Alg.bF0
         | .phi1 _ => (diagToAlg (f.hom (genP 0 (.phi1 0)))).e1 • Alg.bE1 +
             (diagToAlg (f.hom (genP 0 (.phi1 0)))).f1 • Alg.bF1
         | .psi => (diagToAlg (f.hom (genP 0 .psi))).e2 • Alg.bE2) * vIdem (tgtGen 0 u) =
        (match u with
         | .phi0 _ => (diagToAlg (f.hom (genP 0 (.phi0 0)))).e0 • Alg.bE0 +
             (diagToAlg (f.hom (genP 0 (.phi0 0)))).f0 • Alg.bF0
         | .phi1 _ => (diagToAlg (f.hom (genP 0 (.phi1 0)))).e1 • Alg.bE1 +
             (diagToAlg (f.hom (genP 0 (.phi1 0)))).f1 • Alg.bF1
         | .psi => (diagToAlg (f.hom (genP 0 .psi))).e2 • Alg.bE2) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen, vIdem]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bE0_mul_bE0, bE0_mul_bF0, bF0_mul_bE0]
      · dsimp [srcGen, tgtGen, vIdem]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bE1_mul_bE1, bE1_mul_bF1, bF1_mul_bE1]
      · dsimp [srcGen, tgtGen, vIdem]
        simp only [mul_smul_comm, smul_mul_assoc, bE2_mul_bE2]
    rw [mkDiagHom_gen _ hval g]
    cases g with
    | phi0 k =>
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk
      dsimp [srcGen, tgtGen, vIdem] at hfix
      exact (hfix.symm.trans (bE0_mul_x_mul_bE0 _)).symm
    | phi1 k =>
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk
      dsimp [srcGen, tgtGen, vIdem] at hfix
      exact (hfix.symm.trans (bE1_mul_x_mul_bE1 _)).symm
    | psi =>
      dsimp [srcGen, tgtGen, vIdem] at hfix
      exact (hfix.symm.trans (bE2_mul_x_mul_bE2 _)).symm
  right_inv v := by
    rcases v with ⟨⟨p0, p1, ppsi⟩, ⟨f0, f1⟩⟩
    have hval : ∀ u : Gen 0, vIdem (srcGen 0 u) *
        (match u with
         | .phi0 _ => p0 • Alg.bE0 + f0 • Alg.bF0
         | .phi1 _ => p1 • Alg.bE1 + f1 • Alg.bF1
         | .psi => ppsi • Alg.bE2) * vIdem (tgtGen 0 u) =
        (match u with
         | .phi0 _ => p0 • Alg.bE0 + f0 • Alg.bF0
         | .phi1 _ => p1 • Alg.bE1 + f1 • Alg.bF1
         | .psi => ppsi • Alg.bE2) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen, vIdem]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bE0_mul_bE0, bE0_mul_bF0, bF0_mul_bE0]
      · dsimp [srcGen, tgtGen, vIdem]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bE1_mul_bE1, bE1_mul_bF1, bF1_mul_bE1]
      · dsimp [srcGen, tgtGen, vIdem]
        simp only [mul_smul_comm, smul_mul_assoc, bE2_mul_bE2]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
    · dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE0) (Alg.smul _ Alg.bF0)).e0 = _; dsimp [Alg.add, Alg.smul, Alg.bE0, Alg.bF0]; ring
    · dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE1) (Alg.smul _ Alg.bF1)).e1 = _; dsimp [Alg.add, Alg.smul, Alg.bE1, Alg.bF1]; ring
    · dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.smul _ Alg.bE2).e2 = _; dsimp [Alg.smul, Alg.bE2]; ring
    · dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE0) (Alg.smul _ Alg.bF0)).f0 = _; dsimp [Alg.add, Alg.smul, Alg.bE0, Alg.bF0]; ring
    · dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE1) (Alg.smul _ Alg.bF1)).f1 = _; dsimp [Alg.add, Alg.smul, Alg.bE1, Alg.bF1]; ring
  map_add' f₁ f₂ := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> dsimp [Alg.add_eq, Alg.add] <;> rfl
  map_smul' r f := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;>
      (dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; rw [smul_hom_diag]; rfl)

noncomputable def homAlgEquivOdd (m : ℕ) :
    (PObj (2 * m + 1) ⟶ DiagObj) ≃ₗ[ℚ] AlgVOdd m where
  toFun f :=
    ((fun k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 k)))).a0,
      fun k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 k)))).a1,
      fun k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 k)))).b0,
      fun k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 k)))).b1),
     (diagToAlg (f.hom (genP (2 * m + 1) .psi))).c)
  invFun v :=
    mkDiagHom fun
      | .phi0 k => v.1.1 k • Alg.bA0 + v.1.2.1 k • Alg.bA1
      | .phi1 k => v.1.2.2.1 k • Alg.bB0 + v.1.2.2.2 k • Alg.bB1
      | .psi => v.2 • Alg.bC
  left_inv f := by
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    apply ModuleCat.hom_ext
    apply PMod_aeLinearMap_ext
    intro g
    apply diagToAlg_eq_iff.mpr
    have hfix := Eij_smul_hom_gen_diag f g
    have hval : ∀ u : Gen (2 * m + 1), vIdem (srcGen (2 * m + 1) u) *
        (match u with
         | .phi0 k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 k)))).a0 • Alg.bA0 +
             (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 k)))).a1 • Alg.bA1
         | .phi1 k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 k)))).b0 • Alg.bB0 +
             (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 k)))).b1 • Alg.bB1
         | .psi => (diagToAlg (f.hom (genP (2 * m + 1) .psi))).c • Alg.bC) * vIdem (tgtGen (2 * m + 1) u) =
        (match u with
         | .phi0 k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 k)))).a0 • Alg.bA0 +
             (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 k)))).a1 • Alg.bA1
         | .phi1 k => (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 k)))).b0 • Alg.bB0 +
             (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 k)))).b1 • Alg.bB1
         | .psi => (diagToAlg (f.hom (genP (2 * m + 1) .psi))).c • Alg.bC) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]
        simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE0_mul_bA0, bE0_mul_bA1, bA0_mul_bE1, bA1_mul_bE1]
      · dsimp [srcGen, tgtGen]
        simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bB0, bE1_mul_bB1, bB0_mul_bE0, bB1_mul_bE0]
      · dsimp [srcGen, tgtGen]
        simp only [hodd, ↓reduceIte, vIdem_1, vIdem_2, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bC, bC_mul_bE2]
    rw [mkDiagHom_gen _ hval g]
    cases g with
    | phi0 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1] at hfix
      exact (hfix.symm.trans (bE0_mul_x_mul_bE1 _)).symm
    | phi1 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1] at hfix
      exact (hfix.symm.trans (bE1_mul_x_mul_bE0 _)).symm
    | psi =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte, vIdem_1, vIdem_2] at hfix
      exact (hfix.symm.trans (bE1_mul_x_mul_bE2 _)).symm
  right_inv v := by
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    rcases v with ⟨⟨u0, u1, v0, v1⟩, γ⟩
    have hval : ∀ u : Gen (2 * m + 1), vIdem (srcGen (2 * m + 1) u) *
        (match u with
         | .phi0 k => u0 k • Alg.bA0 + u1 k • Alg.bA1
         | .phi1 k => v0 k • Alg.bB0 + v1 k • Alg.bB1
         | .psi => γ • Alg.bC) * vIdem (tgtGen (2 * m + 1) u) =
        (match u with
         | .phi0 k => u0 k • Alg.bA0 + u1 k • Alg.bA1
         | .phi1 k => v0 k • Alg.bB0 + v1 k • Alg.bB1
         | .psi => γ • Alg.bC) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]
        simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE0_mul_bA0, bE0_mul_bA1, bA0_mul_bE1, bA1_mul_bE1]
      · dsimp [srcGen, tgtGen]
        simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bB0, bE1_mul_bB1, bB0_mul_bE0, bB1_mul_bE0]
      · dsimp [srcGen, tgtGen]
        simp only [hodd, ↓reduceIte, vIdem_1, vIdem_2, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bC, bC_mul_bE2]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bA0) (Alg.smul _ Alg.bA1)).a0 = _; dsimp [Alg.add, Alg.smul, Alg.bA0, Alg.bA1]; ring
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bA0) (Alg.smul _ Alg.bA1)).a1 = _; dsimp [Alg.add, Alg.smul, Alg.bA0, Alg.bA1]; ring
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bB0) (Alg.smul _ Alg.bB1)).b0 = _; dsimp [Alg.add, Alg.smul, Alg.bB0, Alg.bB1]; ring
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bB0) (Alg.smul _ Alg.bB1)).b1 = _; dsimp [Alg.add, Alg.smul, Alg.bB0, Alg.bB1]; ring
    · dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.smul _ Alg.bC).c = _; dsimp [Alg.smul, Alg.bC]; ring
  map_add' f₁ f₂ := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
      (try funext k) <;> dsimp [Alg.add_eq, Alg.add] <;> rfl
  map_smul' r f := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
      (try funext k) <;>
      (dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply];
       rw [smul_hom_diag]; rfl)

noncomputable def homAlgEquivEven (m : ℕ) :
    (PObj (2 * m + 2) ⟶ DiagObj) ≃ₗ[ℚ] AlgVEven m where
  toFun f :=
    ((fun k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 k)))).e0,
      fun k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 k)))).e1),
     ((fun k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 k)))).f0,
       fun k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 k)))).f1),
      (diagToAlg (f.hom (genP (2 * m + 2) .psi))).g))
  invFun v :=
    mkDiagHom fun
      | .phi0 k => v.1.1 k • Alg.bE0 + v.2.1.1 k • Alg.bF0
      | .phi1 k => v.1.2 k • Alg.bE1 + v.2.1.2 k • Alg.bF1
      | .psi => v.2.2 • Alg.bG
  left_inv f := by
    have hev : (2 * m + 2) % 2 = 0 := by omega
    apply ModuleCat.hom_ext
    apply PMod_aeLinearMap_ext
    intro g
    apply diagToAlg_eq_iff.mpr
    have hfix := Eij_smul_hom_gen_diag f g
    have hval : ∀ u : Gen (2 * m + 2), vIdem (srcGen (2 * m + 2) u) *
        (match u with
         | .phi0 k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 k)))).e0 • Alg.bE0 +
             (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 k)))).f0 • Alg.bF0
         | .phi1 k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 k)))).e1 • Alg.bE1 +
             (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 k)))).f1 • Alg.bF1
         | .psi => (diagToAlg (f.hom (genP (2 * m + 2) .psi))).g • Alg.bG) * vIdem (tgtGen (2 * m + 2) u) =
        (match u with
         | .phi0 k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 k)))).e0 • Alg.bE0 +
             (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 k)))).f0 • Alg.bF0
         | .phi1 k => (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 k)))).e1 • Alg.bE1 +
             (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 k)))).f1 • Alg.bF1
         | .psi => (diagToAlg (f.hom (genP (2 * m + 2) .psi))).g • Alg.bG) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]
        simp only [hev, ↓reduceIte, vIdem_0, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE0_mul_bE0, bE0_mul_bF0, bF0_mul_bE0]
      · dsimp [srcGen, tgtGen]
        simp only [hev, ↓reduceIte, vIdem_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bE1, bE1_mul_bF1, bF1_mul_bE1]
      · dsimp [srcGen, tgtGen]
        simp only [hev, ↓reduceIte, vIdem_0, vIdem_2, mul_smul_comm, smul_mul_assoc,
          bE0_mul_bG, bG_mul_bE2]
    rw [mkDiagHom_gen _ hval g]
    cases g with
    | phi0 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte, vIdem_0] at hfix
      exact (hfix.symm.trans (bE0_mul_x_mul_bE0 _)).symm
    | phi1 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte, vIdem_1] at hfix
      exact (hfix.symm.trans (bE1_mul_x_mul_bE1 _)).symm
    | psi =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte, vIdem_0, vIdem_2] at hfix
      exact (hfix.symm.trans (bE0_mul_x_mul_bE2 _)).symm
  right_inv v := by
    have hev : (2 * m + 2) % 2 = 0 := by omega
    rcases v with ⟨⟨p0, p1⟩, ⟨⟨f0, f1⟩, gp⟩⟩
    have hval : ∀ u : Gen (2 * m + 2), vIdem (srcGen (2 * m + 2) u) *
        (match u with
         | .phi0 k => p0 k • Alg.bE0 + f0 k • Alg.bF0
         | .phi1 k => p1 k • Alg.bE1 + f1 k • Alg.bF1
         | .psi => gp • Alg.bG) * vIdem (tgtGen (2 * m + 2) u) =
        (match u with
         | .phi0 k => p0 k • Alg.bE0 + f0 k • Alg.bF0
         | .phi1 k => p1 k • Alg.bE1 + f1 k • Alg.bF1
         | .psi => gp • Alg.bG) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]
        simp only [hev, ↓reduceIte, vIdem_0, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE0_mul_bE0, bE0_mul_bF0, bF0_mul_bE0]
      · dsimp [srcGen, tgtGen]
        simp only [hev, ↓reduceIte, vIdem_1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bE1, bE1_mul_bF1, bF1_mul_bE1]
      · dsimp [srcGen, tgtGen]
        simp only [hev, ↓reduceIte, vIdem_0, vIdem_2, mul_smul_comm, smul_mul_assoc,
          bE0_mul_bG, bG_mul_bE2]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE0) (Alg.smul _ Alg.bF0)).e0 = _; dsimp [Alg.add, Alg.smul, Alg.bE0, Alg.bF0]; ring
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE1) (Alg.smul _ Alg.bF1)).e1 = _; dsimp [Alg.add, Alg.smul, Alg.bE1, Alg.bF1]; ring
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE0) (Alg.smul _ Alg.bF0)).f0 = _; dsimp [Alg.add, Alg.smul, Alg.bE0, Alg.bF0]; ring
    · funext k; dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.add (Alg.smul _ Alg.bE1) (Alg.smul _ Alg.bF1)).f1 = _; dsimp [Alg.add, Alg.smul, Alg.bE1, Alg.bF1]; ring
    · dsimp only; rw [mkDiagHom_gen _ hval]; change (Alg.smul _ Alg.bG).g = _; dsimp [Alg.smul, Alg.bG]; ring
  map_add' f₁ f₂ := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      (try funext k) <;> dsimp [Alg.add_eq, Alg.add] <;> rfl
  map_smul' r f := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      (try funext k) <;>
      (dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply];
       rw [smul_hom_diag]; rfl)

lemma finiteDimensional_homAlg (n : ℕ) : FiniteDimensional ℚ (PObj n ⟶ DiagObj) := by
  cases n with
  | zero => exact homAlgEquiv0.symm.finiteDimensional
  | succ k =>
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h : m + m + 1 = 2 * m + 1 := by omega
      rw [h]; exact (homAlgEquivOdd m).symm.finiteDimensional
    · have h : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [h]; exact (homAlgEquivEven m).symm.finiteDimensional

lemma finrank_homAlg_0 : Module.finrank ℚ (PObj 0 ⟶ DiagObj) = 5 := by
  rw [homAlgEquiv0.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

lemma finrank_homAlg_odd (m : ℕ) : Module.finrank ℚ (PObj (2 * m + 1) ⟶ DiagObj) = 8 * m + 9 := by
  rw [(homAlgEquivOdd m).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  omega

lemma finrank_homAlg_even (m : ℕ) : Module.finrank ℚ (PObj (2 * m + 2) ⟶ DiagObj) = 8 * m + 13 := by
  rw [(homAlgEquivEven m).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  omega

/-! #### Rank of `d^0 : Hom(P_0, A) → Hom(P_1, A)` -/

def algDiff0 : AlgV0 →ₗ[ℚ] AlgVOdd 0 where
  toFun v :=
    ((fun k => if k.1 = 0 then v.1.2.1 - v.1.1 else 0,
      fun k => if k.1 = 1 then v.1.2.1 - v.1.1 else 0,
      fun k => if k.1 = 1 then v.1.1 - v.1.2.1 else 0,
      fun k => if k.1 = 0 then v.1.2.1 - v.1.1 else 0),
     v.1.2.2 - v.1.2.1)
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
      (try funext k) <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> (try split_ifs) <;> ring
  map_smul' r x := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
      (try funext k) <;>
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
      (try split_ifs) <;> ring

lemma homAlg_precomp_0 (f : PObj 0 ⟶ DiagObj) :
    homAlgEquivOdd 0 (precompHom (R := ℚ) (Y := DiagObj) (d_mor 0) f) =
      algDiff0 (homAlgEquiv0 f) := by
  have hf0 := Eij_smul_hom_gen_diag f (.phi0 0)
  have hf1 := Eij_smul_hom_gen_diag f (.phi1 0)
  have hfp := Eij_smul_hom_gen_diag f .psi
  dsimp [srcGen, tgtGen, vIdem] at hf0 hf1 hfp
  have hx0 : ∀ j : Fin 1, diagToAlg (f.hom (genP 0 (.phi0 j))) =
      (diagToAlg (f.hom (genP 0 (.phi0 0)))).e0 • Alg.bE0 +
      (diagToAlg (f.hom (genP 0 (.phi0 0)))).f0 • Alg.bF0 := by
    intro j; have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    exact hf0.symm.trans (bE0_mul_x_mul_bE0 _)
  have hx1 : ∀ j : Fin 1, diagToAlg (f.hom (genP 0 (.phi1 j))) =
      (diagToAlg (f.hom (genP 0 (.phi1 0)))).e1 • Alg.bE1 +
      (diagToAlg (f.hom (genP 0 (.phi1 0)))).f1 • Alg.bF1 := by
    intro j; have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj
    exact hf1.symm.trans (bE1_mul_x_mul_bE1 _)
  have hxp : diagToAlg (f.hom (genP 0 .psi)) =
      (diagToAlg (f.hom (genP 0 .psi))).e2 • Alg.bE2 :=
    hfp.symm.trans (bE2_mul_x_mul_bE2 _)
  have hphi0_0 : diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor 0) f).hom
      (genP 1 (.phi0 ⟨0, by decide⟩))) =
      ((diagToAlg (f.hom (genP 0 (.phi1 0)))).e1 - (diagToAlg (f.hom (genP 0 (.phi0 0)))).e0) • Alg.bA0 := by
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    conv_lhs =>
      simp only [Nat.zero_lt_one, ↓reduceDIte, lt_irrefl, add_zero, vIdem_1]
    rw [hom_pureP_diag, hom_pureP_diag]
    conv_lhs => rw [hx1 _, hx0 _]
    conv_lhs =>
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg,
        bA0_mul_bE1, bA0_mul_bF1, bE0_mul_bE0, bE0_mul_bF0, bE0_mul_bA0, bF0_mul_bA0, zero_mul]
    module
  have hphi0_1 : diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor 0) f).hom
      (genP 1 (.phi0 ⟨1, by decide⟩))) =
      ((diagToAlg (f.hom (genP 0 (.phi1 0)))).e1 - (diagToAlg (f.hom (genP 0 (.phi0 0)))).e0) • Alg.bA1 := by
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    conv_lhs =>
      simp only [lt_irrefl, ↓reduceDIte, Nat.zero_lt_one, zero_add, Nat.zero_div, Nat.cast_zero,
        zero_smul, zero_sub, vIdem_1]
    rw [hom_pureP_diag, hom_pureP_diag]
    conv_lhs => rw [hx1 _, hx0 _]
    conv_lhs =>
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg,
        bA1_mul_bE1, bA1_mul_bF1, bE0_mul_bE0, bE0_mul_bF0, bE0_mul_bA1, bF0_mul_bA1, zero_mul]
    module
  have hphi1_0 : diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor 0) f).hom
      (genP 1 (.phi1 ⟨0, by decide⟩))) =
      ((diagToAlg (f.hom (genP 0 (.phi1 0)))).e1 - (diagToAlg (f.hom (genP 0 (.phi0 0)))).e0) • Alg.bB1 := by
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    conv_lhs =>
      simp only [Fin.sum_univ_one, Fin.val_zero, lt_irrefl, ↓reduceIte, zero_add, shiftC_zero_right,
        Nat.zero_lt_one, ↓reduceDIte, add_zero, vIdem_0]
    rw [hom_q_smul_diag, hom_pureP_diag, hom_pureP_diag]
    conv_lhs => rw [hx0 _, hx1 _]
    conv_lhs =>
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bB1_mul_bE0, bB1_mul_bF0,
        bE1_mul_bE1, bE1_mul_bF1, bE1_mul_bB1, bF1_mul_bB1, zero_mul]
    module
  have hphi1_1 : diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor 0) f).hom
      (genP 1 (.phi1 ⟨1, by decide⟩))) =
      ((diagToAlg (f.hom (genP 0 (.phi0 0)))).e0 - (diagToAlg (f.hom (genP 0 (.phi1 0)))).e1) • Alg.bB0 := by
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    conv_lhs =>
      simp only [Fin.sum_univ_one, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte, Nat.sub_self,
        shiftC_zero_right, shiftC_of_gt (le_refl 0) Nat.zero_lt_one, neg_zero, zero_smul, add_zero,
        lt_irrefl, ↓reduceDIte, zero_add, Nat.zero_div, Nat.cast_zero, sub_zero, vIdem_0]
    rw [hom_q_smul_diag, hom_pureP_diag, hom_pureP_diag]
    conv_lhs => rw [hx0 _, hx1 _]
    conv_lhs =>
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg, bB0_mul_bE0, bB0_mul_bF0,
        bE1_mul_bE1, bE1_mul_bF1, bE1_mul_bB0, bF1_mul_bB0, zero_mul]
    module
  have hpsi : diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor 0) f).hom
      (genP 1 .psi)) =
      ((diagToAlg (f.hom (genP 0 .psi))).e2 - (diagToAlg (f.hom (genP 0 (.phi1 0)))).e1) • Alg.bC := by
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen]
    conv_lhs =>
      simp only [↓reduceIte, Nat.zero_div, pow_zero]
    rw [hom_pureP_diag, hom_q_smul_diag, hom_pureP_diag]
    conv_lhs => rw [hxp, hx1 _]
    conv_lhs =>
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        bC_mul_bE2, bE1_mul_bE1, bE1_mul_bF1, bE1_mul_bC, bF1_mul_bC]
    module
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
  · funext k; rcases k with ⟨k, hk⟩; interval_cases k
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi0_0]; change (Alg.smul _ Alg.bA0).a0 = _; dsimp [Alg.smul, Alg.bA0]; ring
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi0_1]; change (Alg.smul _ Alg.bA1).a0 = _; dsimp [Alg.smul, Alg.bA1]; ring
  · funext k; rcases k with ⟨k, hk⟩; interval_cases k
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi0_0]; change (Alg.smul _ Alg.bA0).a1 = _; dsimp [Alg.smul, Alg.bA0]; ring
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi0_1]; change (Alg.smul _ Alg.bA1).a1 = _; dsimp [Alg.smul, Alg.bA1]; ring
  · funext k; rcases k with ⟨k, hk⟩; interval_cases k
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi1_0]; change (Alg.smul _ Alg.bB1).b0 = _; dsimp [Alg.smul, Alg.bB1]; ring
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi1_1]; change (Alg.smul _ Alg.bB0).b0 = _; dsimp [Alg.smul, Alg.bB0]; ring
  · funext k; rcases k with ⟨k, hk⟩; interval_cases k
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi1_0]; change (Alg.smul _ Alg.bB1).b1 = _; dsimp [Alg.smul, Alg.bB1]; ring
    · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hphi1_1]; change (Alg.smul _ Alg.bB0).b1 = _; dsimp [Alg.smul, Alg.bB0]; ring
  · dsimp only [homAlgEquivOdd, homAlgEquiv0, algDiff0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hpsi]; change (Alg.smul _ Alg.bC).c = _; dsimp [Alg.smul, Alg.bC]; ring

lemma finrank_range_alg_0 :
    Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor 0))) = 2 := by
  rw [finrank_range_conj homAlgEquiv0 (homAlgEquivOdd 0) _ algDiff0 homAlg_precomp_0]
  let S : AlgV0 →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun v => (v.1.2.1 - v.1.1, v.1.2.2 - v.1.2.1)
      map_add' := fun x y => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun r x => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring }
  let J : (ℚ × ℚ) →ₗ[ℚ] AlgVOdd 0 :=
    { toFun := fun w =>
        ((fun k => if k.1 = 0 then w.1 else 0,
          fun k => if k.1 = 1 then w.1 else 0,
          fun k => if k.1 = 1 then -w.1 else 0,
          fun k => if k.1 = 0 then w.1 else 0),
         w.2)
      map_add' := fun x y => by
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
          (try funext k) <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> (try split_ifs) <;> ring
      map_smul' := fun r x => by
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
          (try funext k) <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;>
          (try split_ifs) <;> ring }
  have hfac : LinearMap.range algDiff0 = LinearMap.range J := by
    ext y
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨S v, ?_⟩
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
      · rfl
      · rfl
      · funext k; dsimp [J, S, algDiff0]; split_ifs <;> ring
      · rfl
      · rfl
    · rintro ⟨⟨a, b⟩, rfl⟩
      refine ⟨((0, a, a + b), (0, 0)), ?_⟩
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
      · funext k; dsimp [J, algDiff0]; split_ifs <;> ring
      · funext k; dsimp [J, algDiff0]; split_ifs <;> ring
      · funext k; dsimp [J, algDiff0]; split_ifs <;> ring
      · funext k; dsimp [J, algDiff0]; split_ifs <;> ring
      · dsimp [J, algDiff0]; ring
  rw [hfac, finrank_range_of_injective J]
  · simp only [Module.finrank_prod, Module.finrank_self]
  · intro x y hxy
    have h1 := congrFun (congrArg (fun p => p.1.1) hxy) 0
    have h2 := congrArg Prod.snd hxy
    dsimp [J] at h1 h2
    exact Prod.ext h1 h2

/-! #### Rank of `d^{2m+1} : Hom(P_{2m+1}, A) → Hom(P_{2m+2}, A)` -/

def algDiffOddSub (m : ℕ) :
    AlgVOdd m →ₗ[ℚ] (((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) × ℚ) where
  toFun v :=
    let U0 := v.1.1
    let U1 := v.1.2.1
    let V0 := v.1.2.2.1
    let V1 := v.1.2.2.2
    let G0 : Fin (2 * m + 3) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 2 then V0 ⟨k.1, h⟩ - U1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then V1 ⟨k.1 - 1, by omega⟩ + U0 ⟨k.1 - 1, by omega⟩ +
        (m : ℚ) * U1 ⟨k.1 - 1, by omega⟩ else 0)
    let G1 : Fin (2 * m + 3) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 2 then V0 ⟨k.1, h⟩ - shiftOp (2 * m + 1) U1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then V1 ⟨k.1 - 1, by omega⟩ - (m : ℚ) * V0 ⟨k.1 - 1, by omega⟩ +
        shiftOp (2 * m + 1) U0 ⟨k.1 - 1, by omega⟩ + shiftOp (2 * m + 1) U1 ⟨k.1 - 1, by omega⟩ else 0)
    ((G0, G1), (-1 : ℚ) ^ m * U1 0)
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext k; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring
    · funext k; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; split_ifs <;> ring
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' r x := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext k; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
    · funext k; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; split_ifs <;> ring
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma algDiffOddSub_apply_G0 (m : ℕ) (v : AlgVOdd m) (k : Fin (2 * m + 3)) :
    (algDiffOddSub m v).1.1 k =
      (if h : k.1 < 2 * m + 2 then v.1.2.2.1 ⟨k.1, h⟩ - v.1.2.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then v.1.2.2.2 ⟨k.1 - 1, by omega⟩ + v.1.1 ⟨k.1 - 1, by omega⟩ +
        (m : ℚ) * v.1.2.1 ⟨k.1 - 1, by omega⟩ else 0) := rfl

lemma algDiffOddSub_apply_G1 (m : ℕ) (v : AlgVOdd m) (k : Fin (2 * m + 3)) :
    (algDiffOddSub m v).1.2 k =
      (if h : k.1 < 2 * m + 2 then v.1.2.2.1 ⟨k.1, h⟩ - shiftOp (2 * m + 1) v.1.2.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then v.1.2.2.2 ⟨k.1 - 1, by omega⟩ - (m : ℚ) * v.1.2.2.1 ⟨k.1 - 1, by omega⟩ +
        shiftOp (2 * m + 1) v.1.1 ⟨k.1 - 1, by omega⟩ + shiftOp (2 * m + 1) v.1.2.1 ⟨k.1 - 1, by omega⟩ else 0) := rfl

lemma algDiffOddSub_apply_Gpsi (m : ℕ) (v : AlgVOdd m) :
    (algDiffOddSub m v).2 = (-1 : ℚ) ^ m * v.1.2.1 0 := rfl

def algDiffOdd (m : ℕ) : AlgVOdd m →ₗ[ℚ] AlgVEven m where
  toFun v := (0, algDiffOddSub m v)
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

lemma homAlg_precomp_odd (m : ℕ) (f : PObj (2 * m + 1) ⟶ DiagObj) :
    homAlgEquivEven m (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 1)) f) =
      algDiffOdd m (homAlgEquivOdd m f) := by
  have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
  have hev : (2 * m + 2) % 2 = 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hx0 : ∀ j : Fin (2 * m + 2), diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j))) =
      (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a0 • Alg.bA0 +
      (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a1 • Alg.bA1 := by
    intro j
    have hfix := Eij_smul_hom_gen_diag f (.phi0 j)
    dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1] at hfix
    exact hfix.symm.trans (bE0_mul_x_mul_bE1 _)
  have hx1 : ∀ j : Fin (2 * m + 2), diagToAlg (f.hom (genP (2 * m + 1) (.phi1 j))) =
      (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 j)))).b0 • Alg.bB0 +
      (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 j)))).b1 • Alg.bB1 := by
    intro j
    have hfix := Eij_smul_hom_gen_diag f (.phi1 j)
    dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte, vIdem_0, vIdem_1] at hfix
    exact hfix.symm.trans (bE1_mul_x_mul_bE0 _)
  have hxp : diagToAlg (f.hom (genP (2 * m + 1) .psi)) =
      (diagToAlg (f.hom (genP (2 * m + 1) .psi))).c • Alg.bC := by
    have hfix := Eij_smul_hom_gen_diag f .psi
    dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte, vIdem_1, vIdem_2] at hfix
    exact hfix.symm.trans (bE1_mul_x_mul_bE2 _)
  have hphi0_val : ∀ k : Fin (2 * m + 3),
      diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 1)) f).hom
        (genP (2 * m + 2) (.phi0 k))) =
      ((algDiffOddSub m (homAlgEquivOdd m f)).1.1 k) • Alg.bF0 := by
    intro k
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hodd, hev, hdiv, ↓reduceIte, map_add, diagToAlg_add, vIdem_0]
    have ht1 : diagToAlg (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi1 ⟨k.1, h⟩) Alg.bA0 Alg.bE0 else 0)) =
        (if h : k.1 < 2 * m + 2 then (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1, h⟩)))).b0 else 0) • Alg.bF0 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bA0_mul_bB0, bA0_mul_bB1, bF0_mul_bE0, zero_mul]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have ht2 : diagToAlg (f.hom (if h : 0 < k.1 then pureP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 Alg.bE0 else 0)) =
        (if h : 0 < k.1 then (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩)))).b1 else 0) • Alg.bF0 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bA1_mul_bB0, bA1_mul_bB1, bF0_mul_bE0, zero_mul]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have ht3 : diagToAlg (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0)) =
        (if h : k.1 < 2 * m + 2 then -(diagToAlg (f.hom (genP (2 * m + 1) (.phi0 ⟨k.1, h⟩)))).a1 else 0) • Alg.bF0 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx0]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg,
          bE0_mul_bA0, bE0_mul_bA1, bA0_mul_bB1, bA1_mul_bB1]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have ht4 : diagToAlg (f.hom (if h : 0 < k.1 then
          pureP (2 * m + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + (m : ℚ) • Alg.bB1) else 0)) =
        (if h : 0 < k.1 then (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 ⟨k.1 - 1, by omega⟩)))).a0 +
          (m : ℚ) * (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 ⟨k.1 - 1, by omega⟩)))).a1 else 0) • Alg.bF0 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx0]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bE0_mul_bA0, bE0_mul_bA1,
          bA0_mul_bB0, bA0_mul_bB1, bA1_mul_bB0, bA1_mul_bB1]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    rw [ht1, ht2, ht3, ht4, algDiffOddSub_apply_G0]
    dsimp only [homAlgEquivOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> module
  have hphi1_val : ∀ k : Fin (2 * m + 3),
      diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 1)) f).hom
        (genP (2 * m + 2) (.phi1 k))) =
      ((algDiffOddSub m (homAlgEquivOdd m f)).1.2 k) • Alg.bF1 := by
    intro k
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hodd, hev, hdiv, ↓reduceIte, map_add, map_sum, diagToAlg_add, diagToAlg_sum, vIdem_1]
    have hsumL :
        ∑ j : Fin (2 * m + 2),
          (diagToAlg (f.hom (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) •
              pureP (2 * m + 1) (.phi0 j) Alg.bB0 Alg.bE1 else 0)) +
           diagToAlg (f.hom ((-shiftC (2 * m + 1) j.1 k.1) • pureP (2 * m + 1) (.phi0 j) Alg.bB1 Alg.bE1))) =
        ((if h : 0 < k.1 then
            shiftOp (2 * m + 1) (fun j => (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a0) ⟨k.1 - 1, by omega⟩ +
            shiftOp (2 * m + 1) (fun j => (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a1) ⟨k.1 - 1, by omega⟩
          else 0) +
         (if h : k.1 < 2 * m + 2 then
            -shiftOp (2 * m + 1) (fun j => (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a1) ⟨k.1, h⟩
          else 0)) • Alg.bF1 := by
      have hterm : ∀ j : Fin (2 * m + 2),
          diagToAlg (f.hom (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) •
              pureP (2 * m + 1) (.phi0 j) Alg.bB0 Alg.bE1 else 0)) +
          diagToAlg (f.hom ((-shiftC (2 * m + 1) j.1 k.1) • pureP (2 * m + 1) (.phi0 j) Alg.bB1 Alg.bE1)) =
          ((if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) *
              ((diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a0 +
               (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a1) else 0) +
           (-shiftC (2 * m + 1) j.1 k.1 * (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a1)) • Alg.bF1 := by
        intro j
        have h1 : diagToAlg (f.hom (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) •
              pureP (2 * m + 1) (.phi0 j) Alg.bB0 Alg.bE1 else 0)) =
            (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) *
              ((diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a0 +
               (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a1) else 0) • Alg.bF1 := by
          split_ifs with h
          · rw [hom_q_smul_diag, hom_pureP_diag]; conv_lhs => rw [hx0]
            conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
              bB0_mul_bA0, bB0_mul_bA1, bF1_mul_bE1]
            module
          · rw [map_zero, diagToAlg_zero, zero_smul]
        have h2 : diagToAlg (f.hom ((-shiftC (2 * m + 1) j.1 k.1) • pureP (2 * m + 1) (.phi0 j) Alg.bB1 Alg.bE1)) =
            (-shiftC (2 * m + 1) j.1 k.1 * (diagToAlg (f.hom (genP (2 * m + 1) (.phi0 j)))).a1) • Alg.bF1 := by
          rw [hom_q_smul_diag, hom_pureP_diag]; conv_lhs => rw [hx0]
          conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
            bB1_mul_bA0, bB1_mul_bA1, bF1_mul_bE1, zero_mul]
          module
        rw [h1, h2, ← add_smul]
      simp_rw [hterm, ← Finset.sum_smul]
      congr 1
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases h : 0 < k.1
        · simp only [h, ↓reduceIte, ↓reduceDIte, mul_add, Finset.sum_add_distrib]; rfl
        · simp [h]
      · simp_rw [neg_mul, Finset.sum_neg_distrib]
        rw [sum_shiftC_eq]
        split_ifs <;> ring
    have hr1 : diagToAlg (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0)) =
        (if h : k.1 < 2 * m + 2 then (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1, h⟩)))).b0 else 0) • Alg.bF1 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bB0, bE1_mul_bB1, bB0_mul_bA0, bB1_mul_bA0]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have hr2 : diagToAlg (f.hom (if h : 0 < k.1 then
          pureP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((m + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0)) =
        (if h : 0 < k.1 then (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩)))).b1 -
          (m : ℚ) * (diagToAlg (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩)))).b0 else 0) • Alg.bF1 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_neg, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bB0, bE1_mul_bB1, bB0_mul_bA0, bB0_mul_bA1, bB1_mul_bA0, bB1_mul_bA1,
          Nat.cast_add, Nat.cast_one]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    rw [hsumL, hr1, hr2, algDiffOddSub_apply_G1]
    dsimp only [homAlgEquivOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> module
  have hpsi_val :
      diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 1)) f).hom
        (genP (2 * m + 2) .psi)) =
      ((algDiffOddSub m (homAlgEquivOdd m f)).2) • Alg.bG := by
    rw [precomp_d_mor_gen, diagToAlg_add]
    dsimp [dL_gen, dR_gen]
    simp only [hodd, hdiv, ↓reduceIte]
    rw [hom_pureP_diag]; conv_lhs => rw [hxp]
    rw [hom_q_smul_diag, hom_pureP_diag]; conv_lhs => rw [hx0]
    conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bA0_mul_bC, bE0_mul_bA0,
      bE0_mul_bA1, bA1_mul_bC, zero_mul]
    rw [algDiffOddSub_apply_Gpsi]
    dsimp only [homAlgEquivOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    module
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) ?_)
  · funext k; dsimp only [homAlgEquivEven, algDiffOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi0_val]; change (Alg.smul _ Alg.bF0).e0 = 0; dsimp [Alg.smul, Alg.bF0]; ring
  · funext k; dsimp only [homAlgEquivEven, algDiffOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi1_val]; change (Alg.smul _ Alg.bF1).e1 = 0; dsimp [Alg.smul, Alg.bF1]; ring
  · funext k; dsimp only [homAlgEquivEven, algDiffOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi0_val]; change (Alg.smul _ Alg.bF0).f0 = _; dsimp [Alg.smul, Alg.bF0]; ring
  · funext k; dsimp only [homAlgEquivEven, algDiffOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi1_val]; change (Alg.smul _ Alg.bF1).f1 = _; dsimp [Alg.smul, Alg.bF1]; ring
  · dsimp only [homAlgEquivEven, algDiffOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hpsi_val]; change (Alg.smul _ Alg.bG).g = _; dsimp [Alg.smul, Alg.bG]; ring

def algObsOdd (m : ℕ) :
    (((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun y :=
    let G0 := y.1.1
    let G1 := y.1.2
    let Gpsi := y.2
    (G0 0 - G1 0,
     (G0 ⟨1, by omega⟩ - G1 ⟨1, by omega⟩) - (m : ℚ) * G0 0 + 2 * (-1 : ℚ) ^ m * Gpsi)
  map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
  map_smul' r x := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

lemma algObsOdd_fst (m : ℕ) (y : ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) × ℚ) :
    (algObsOdd m y).1 = y.1.1 0 - y.1.2 0 := rfl

lemma algObsOdd_snd (m : ℕ) (y : ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) × ℚ) :
    (algObsOdd m y).2 = (y.1.1 ⟨1, by omega⟩ - y.1.2 ⟨1, by omega⟩) - (m : ℚ) * y.1.1 0 +
      2 * (-1 : ℚ) ^ m * y.2 := rfl

lemma algObsOdd_comp_sub (m : ℕ) (v : AlgVOdd m) :
    algObsOdd m (algDiffOddSub m v) = 0 := by
  have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hlt0 : (0 : ℕ) < 2 * m + 2 := by omega
  have hlt1 : (1 : ℕ) < 2 * m + 2 := by omega
  have hpos1 : (0 : ℕ) < 1 := Nat.zero_lt_one
  have hd1 : 1 ≤ 2 * m + 1 := by omega
  have hs0_u1 := shiftOp_zero (2 * m + 1) v.1.2.1
  have hs0_u0 := shiftOp_zero (2 * m + 1) v.1.1
  have hs1_u1 := shiftOp_one (2 * m + 1) hd1 v.1.2.1
  apply Prod.ext
  · rw [algObsOdd_fst, algDiffOddSub_apply_G0, algDiffOddSub_apply_G1]
    simp only [Fin.val_zero, hlt0, ↓reduceDIte, lt_irrefl, add_zero]
    change (v.1.2.2.1 0 - v.1.2.1 0) - (v.1.2.2.1 0 - shiftOp (2 * m + 1) v.1.2.1 0) = 0
    rw [hs0_u1]; ring
  · rw [algObsOdd_snd, algDiffOddSub_apply_G0, algDiffOddSub_apply_G1, algDiffOddSub_apply_G0,
      algDiffOddSub_apply_Gpsi]
    simp only [Fin.val_zero, hlt0, hlt1, hpos1, ↓reduceDIte, lt_irrefl, add_zero, Nat.sub_self]
    change ((v.1.2.2.1 ⟨1, hlt1⟩ - v.1.2.1 ⟨1, hlt1⟩ +
        (v.1.2.2.2 0 + v.1.1 0 + (m : ℚ) * v.1.2.1 0)) -
      (v.1.2.2.1 ⟨1, hlt1⟩ - shiftOp (2 * m + 1) v.1.2.1 ⟨1, hlt1⟩ +
        (v.1.2.2.2 0 - (m : ℚ) * v.1.2.2.1 0 + shiftOp (2 * m + 1) v.1.1 0 +
          shiftOp (2 * m + 1) v.1.2.1 0))) -
      (m : ℚ) * (v.1.2.2.1 0 - v.1.2.1 0) +
      2 * (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * v.1.2.1 0) = 0
    rw [hs0_u0, hs0_u1, hs1_u1]
    push_cast
    have h2 : 2 * (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * v.1.2.1 0) = 2 * v.1.2.1 0 := by
      calc 2 * (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * v.1.2.1 0)
          = 2 * ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * v.1.2.1 0 := by ring
        _ = 2 * v.1.2.1 0 := by rw [hsq]; ring
    rw [h2]; ring

lemma algDiffOddSub_range_eq_ker (m : ℕ) :
    LinearMap.range (algDiffOddSub m) = LinearMap.ker (algObsOdd m) := by
  ext ⟨⟨G0, G1⟩, Gpsi⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, hv⟩; rw [← hv]; exact algObsOdd_comp_sub m v
  · intro hker
    have hobs1 : G0 0 - G1 0 = 0 := congrArg Prod.fst hker
    have hobs2 : (G0 ⟨1, by omega⟩ - G1 ⟨1, by omega⟩) - (m : ℚ) * G0 0 +
        2 * (-1 : ℚ) ^ m * Gpsi = 0 := congrArg Prod.snd hker
    have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
    let U1 : Fin (2 * m + 2) → ℚ := fun j => if j.1 = 0 then (-1 : ℚ) ^ m * Gpsi else 0
    let V0 : Fin (2 * m + 2) → ℚ := fun j => if j.1 = 0 then G0 0 + U1 0 else 0
    let target : Fin (2 * m + 1) → ℚ := fun s =>
      (G0 s.succ.succ - G1 s.succ.succ) -
      (if h : s.1 + 2 < 2 * m + 2 then shiftOp (2 * m + 1) U1 ⟨s.1 + 2, h⟩ else 0) +
      shiftOp (2 * m + 1) U1 s.succ
    obtain ⟨U0, hU0⟩ := diffOp_surjective (2 * m + 1) target
    let V1 : Fin (2 * m + 2) → ℚ := fun r => G0 r.succ - U0 r - (m : ℚ) * U1 r
    refine ⟨((U0, U1, V0, V1), 0), ?_⟩
    have hGpsi : (algDiffOddSub m ((U0, U1, V0, V1), 0)).2 = Gpsi := by
      rw [algDiffOddSub_apply_Gpsi]
      change (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * Gpsi) = Gpsi
      calc (-1 : ℚ) ^ m * ((-1 : ℚ) ^ m * Gpsi)
          = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * Gpsi := by ring
        _ = Gpsi := by rw [hsq, one_mul]
    have hG0 : (algDiffOddSub m ((U0, U1, V0, V1), 0)).1.1 = G0 := by
      funext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · rw [algDiffOddSub_apply_G0]
        have hlt0 : (0 : ℕ) < 2 * m + 2 := by omega
        simp only [Fin.val_zero, hlt0, ↓reduceDIte, lt_irrefl, add_zero]
        change (G0 0 + U1 0 - U1 0) = G0 0; ring
      · rw [algDiffOddSub_apply_G0]
        have hpos : (0 : ℕ) < r.1 + 1 := Nat.succ_pos _
        simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        have hz : (if h : r.1 + 1 < 2 * m + 2 then V0 ⟨r.1 + 1, h⟩ - U1 ⟨r.1 + 1, h⟩ else 0) = 0 := by
          split_ifs <;> simp [V0, U1]
        rw [hz, zero_add]
        change (G0 r.succ - U0 r - (m : ℚ) * U1 r) + U0 r + (m : ℚ) * U1 r = G0 r.succ; ring
    have hG1 : (algDiffOddSub m ((U0, U1, V0, V1), 0)).1.2 = G1 := by
      funext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · have hzero := congrArg Prod.fst (algObsOdd_comp_sub m ((U0, U1, V0, V1), 0))
        rw [algObsOdd_fst, hG0, Prod.fst_zero] at hzero
        linarith
      · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
        · have hzero := congrArg Prod.snd (algObsOdd_comp_sub m ((U0, U1, V0, V1), 0))
          rw [algObsOdd_snd, hG0, hGpsi, Prod.snd_zero] at hzero
          change (algDiffOddSub m ((U0, U1, V0, V1), 0)).1.2 ⟨1, by omega⟩ = G1 ⟨1, by omega⟩
          linarith
        · have hdiff : U0 s.succ - shiftOp (2 * m + 1) U0 s.succ = target s := congrFun hU0 s
          have hG0s : (algDiffOddSub m ((U0, U1, V0, V1), 0)).1.1 s.succ.succ = G0 s.succ.succ :=
            congrFun hG0 s.succ.succ
          have hpos : (0 : ℕ) < s.1 + 1 + 1 := Nat.succ_pos _
          have hV0s : V0 s.succ = 0 := by simp [V0]
          have hU1s : U1 s.succ = 0 := by simp [U1]
          have hV0ss : ∀ h : s.1 + 2 < 2 * m + 2, V0 ⟨s.1 + 2, h⟩ = 0 := fun h => by simp [V0]
          have hU1ss : ∀ h : s.1 + 2 < 2 * m + 2, U1 ⟨s.1 + 2, h⟩ = 0 := fun h => by simp [U1]
          have hsub : (algDiffOddSub m ((U0, U1, V0, V1), 0)).1.1 s.succ.succ -
              (algDiffOddSub m ((U0, U1, V0, V1), 0)).1.2 s.succ.succ =
              G0 s.succ.succ - G1 s.succ.succ := by
            rw [algDiffOddSub_apply_G0, algDiffOddSub_apply_G1]
            simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel]
            have hfin : (⟨s.1 + 1, by omega⟩ : Fin (2 * m + 2)) = s.succ := rfl
            rw [hfin, hV0s, hU1s]
            by_cases hlt : s.1 + 2 < 2 * m + 2
            · simp only [hlt, ↓reduceDIte, hV0ss hlt, hU1ss hlt]
              dsimp [target] at hdiff
              simp only [hlt, ↓reduceDIte] at hdiff
              linarith
            · simp only [hlt, ↓reduceDIte]
              dsimp [target] at hdiff
              simp only [hlt, ↓reduceDIte] at hdiff
              linarith
          rw [hG0s] at hsub
          linarith
    exact Prod.ext (Prod.ext hG0 hG1) hGpsi

lemma algObsOdd_surjective (m : ℕ) : Function.Surjective (algObsOdd m) := by
  intro ⟨a, b⟩
  let G1 : Fin (2 * m + 3) → ℚ := fun k => if k.1 = 0 then -a else 0
  let Gpsi : ℚ := ((-1 : ℚ) ^ m * b) / 2
  refine ⟨((0, G1), Gpsi), ?_⟩
  have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
  apply Prod.ext
  · rw [algObsOdd_fst]; change 0 - G1 0 = a; dsimp [G1]; ring
  · rw [algObsOdd_snd]; change (0 - G1 ⟨1, by omega⟩) - (m : ℚ) * 0 + 2 * (-1 : ℚ) ^ m * Gpsi = b
    dsimp [G1, Gpsi]
    have h2 : 2 * (-1 : ℚ) ^ m * (((-1 : ℚ) ^ m * b) / 2) = b := by
      calc 2 * (-1 : ℚ) ^ m * (((-1 : ℚ) ^ m * b) / 2)
          = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * b := by ring
        _ = b := by rw [hsq, one_mul]
    rw [h2]; ring

lemma finrank_range_alg_odd (m : ℕ) :
    Module.finrank ℚ
      (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 1)))) =
      4 * m + 5 := by
  rw [finrank_range_conj (homAlgEquivOdd m) (homAlgEquivEven m) _ (algDiffOdd m) (homAlg_precomp_odd m)]
  rw [finrank_range_fst_zero (algDiffOdd m) (algDiffOddSub m) (fun _ => rfl)]
  have h := finrank_range_of_eq_ker (algDiffOddSub m) (algObsOdd m)
    (algDiffOddSub_range_eq_ker m) (algObsOdd_surjective m)
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h
  omega

/-! #### Rank of `d^{2m+2} : Hom(P_{2m+2}, A) → Hom(P_{2m+3}, A)` -/

def algDiffEvenSub (m : ℕ) :
    ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) →ₗ[ℚ] AlgVOdd (m + 1) where
  toFun p :=
    let P0 := p.1
    let P1 := p.2
    let U0 : Fin (2 * (m + 1) + 2) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 3 then P1 ⟨k.1, h⟩ - P0 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then ((m + 1 : ℕ) : ℚ) * P0 ⟨k.1 - 1, by omega⟩ else 0)
    let U1 : Fin (2 * (m + 1) + 2) → ℚ := fun k =>
      if h : 0 < k.1 then P1 ⟨k.1 - 1, by omega⟩ - P0 ⟨k.1 - 1, by omega⟩ else 0
    let V0 : Fin (2 * (m + 1) + 2) → ℚ := fun k =>
      if h : 0 < k.1 then shiftOp (2 * m + 2) P0 ⟨k.1 - 1, by omega⟩ - P1 ⟨k.1 - 1, by omega⟩ else 0
    let V1 : Fin (2 * (m + 1) + 2) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 3 then P1 ⟨k.1, h⟩ - shiftOp (2 * m + 2) P0 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then -((m + 1 : ℕ) : ℚ) * P1 ⟨k.1 - 1, by omega⟩ else 0)
    ((U0, U1, V0, V1), -((-1 : ℚ) ^ (m + 1)) * P1 0)
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
      (try funext k) <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add] <;>
      (try split_ifs) <;> ring
  map_smul' r x := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_ <;>
      (try funext k) <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, map_smul] <;>
      (try split_ifs) <;> ring

lemma algDiffEvenSub_apply_U0 (m : ℕ) (p : (Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ))
    (k : Fin (2 * (m + 1) + 2)) :
    (algDiffEvenSub m p).1.1 k =
      (if h : k.1 < 2 * m + 3 then p.2 ⟨k.1, h⟩ - p.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then ((m + 1 : ℕ) : ℚ) * p.1 ⟨k.1 - 1, by omega⟩ else 0) := rfl

lemma algDiffEvenSub_apply_U1 (m : ℕ) (p : (Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ))
    (k : Fin (2 * (m + 1) + 2)) :
    (algDiffEvenSub m p).1.2.1 k =
      if h : 0 < k.1 then p.2 ⟨k.1 - 1, by omega⟩ - p.1 ⟨k.1 - 1, by omega⟩ else 0 := rfl

lemma algDiffEvenSub_apply_V0 (m : ℕ) (p : (Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ))
    (k : Fin (2 * (m + 1) + 2)) :
    (algDiffEvenSub m p).1.2.2.1 k =
      if h : 0 < k.1 then shiftOp (2 * m + 2) p.1 ⟨k.1 - 1, by omega⟩ - p.2 ⟨k.1 - 1, by omega⟩ else 0 := rfl

lemma algDiffEvenSub_apply_V1 (m : ℕ) (p : (Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ))
    (k : Fin (2 * (m + 1) + 2)) :
    (algDiffEvenSub m p).1.2.2.2 k =
      (if h : k.1 < 2 * m + 3 then p.2 ⟨k.1, h⟩ - shiftOp (2 * m + 2) p.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then -((m + 1 : ℕ) : ℚ) * p.2 ⟨k.1 - 1, by omega⟩ else 0) := rfl

lemma algDiffEvenSub_apply_γ (m : ℕ) (p : (Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) :
    (algDiffEvenSub m p).2 = -((-1 : ℚ) ^ (m + 1)) * p.2 0 := rfl

def algDiffEven (m : ℕ) : AlgVEven m →ₗ[ℚ] AlgVOdd (m + 1) where
  toFun v := algDiffEvenSub m v.1
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

lemma homAlg_precomp_even (m : ℕ) (f : PObj (2 * m + 2) ⟶ DiagObj) :
    homAlgEquivOdd (m + 1)
      (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)) f) =
      algDiffEven m (homAlgEquivEven m f) := by
  have hev : (2 * m + 2) % 2 = 0 := by omega
  have hodd : (2 * m + 3) % 2 ≠ 0 := by omega
  have hdiv : (2 * m + 2) / 2 = m + 1 := by omega
  have hx0 : ∀ j : Fin (2 * m + 3), diagToAlg (f.hom (genP (2 * m + 2) (.phi0 j))) =
      (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 j)))).e0 • Alg.bE0 +
      (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 j)))).f0 • Alg.bF0 := by
    intro j
    have hfix := Eij_smul_hom_gen_diag f (.phi0 j)
    dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte, vIdem_0] at hfix
    exact hfix.symm.trans (bE0_mul_x_mul_bE0 _)
  have hx1 : ∀ j : Fin (2 * m + 3), diagToAlg (f.hom (genP (2 * m + 2) (.phi1 j))) =
      (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 j)))).e1 • Alg.bE1 +
      (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 j)))).f1 • Alg.bF1 := by
    intro j
    have hfix := Eij_smul_hom_gen_diag f (.phi1 j)
    dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte, vIdem_1] at hfix
    exact hfix.symm.trans (bE1_mul_x_mul_bE1 _)
  have hxp : diagToAlg (f.hom (genP (2 * m + 2) .psi)) =
      (diagToAlg (f.hom (genP (2 * m + 2) .psi))).g • Alg.bG := by
    have hfix := Eij_smul_hom_gen_diag f .psi
    dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte, vIdem_0, vIdem_2] at hfix
    exact hfix.symm.trans (bE0_mul_x_mul_bE2 _)
  have hphi0_val : ∀ k : Fin (2 * (m + 1) + 2),
      diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)) f).hom
        (genP (2 * (m + 1) + 1) (.phi0 k))) =
      ((algDiffEvenSub m (homAlgEquivEven m f).1).1.1 k) • Alg.bA0 +
      ((algDiffEvenSub m (homAlgEquivEven m f).1).1.2.1 k) • Alg.bA1 := by
    intro k
    rw [show (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)) f).hom
        (genP (2 * (m + 1) + 1) (.phi0 k)) =
        f.hom (dL_gen (2 * m + 2) (.phi0 k)) + f.hom (dR_gen (2 * m + 2) (.phi0 k)) from
      precomp_d_mor_gen f (.phi0 k), diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hev, hodd, hdiv, ↓reduceIte, map_add, diagToAlg_add, vIdem_1]
    have ht1 : diagToAlg (f.hom (if h : k.1 < 2 * m + 3 then pureP (2 * m + 2) (.phi1 ⟨k.1, h⟩) Alg.bA0 Alg.bE1 else 0)) =
        (if h : k.1 < 2 * m + 3 then (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 ⟨k.1, h⟩)))).e1 else 0) • Alg.bA0 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bA0_mul_bE1, bA0_mul_bF1, zero_mul]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have ht2 : diagToAlg (f.hom (if h : 0 < k.1 then pureP (2 * m + 2) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 Alg.bE1 else 0)) =
        (if h : 0 < k.1 then (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 ⟨k.1 - 1, by omega⟩)))).e1 else 0) • Alg.bA1 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bA1_mul_bE1, bA1_mul_bF1, zero_mul]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have ht3 : diagToAlg (f.hom (if h : k.1 < 2 * m + 3 then pureP (2 * m + 2) (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0)) =
        (if h : k.1 < 2 * m + 3 then -(diagToAlg (f.hom (genP (2 * m + 2) (.phi0 ⟨k.1, h⟩)))).e0 else 0) • Alg.bA0 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx0]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg,
          bE0_mul_bE0, bE0_mul_bF0, bE0_mul_bA0, bF0_mul_bA0]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have ht4 : diagToAlg (f.hom (if h : 0 < k.1 then
          pureP (2 * m + 2) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (((m + 1 : ℕ) : ℚ) • Alg.bA0 - Alg.bA1) else 0)) =
        (if h : 0 < k.1 then ((m + 1 : ℕ) : ℚ) * (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 ⟨k.1 - 1, by omega⟩)))).e0 else 0) • Alg.bA0 +
        (if h : 0 < k.1 then -(diagToAlg (f.hom (genP (2 * m + 2) (.phi0 ⟨k.1 - 1, by omega⟩)))).e0 else 0) • Alg.bA1 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx0]
        conv_lhs => simp only [mul_add, add_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
          bE0_mul_bE0, bE0_mul_bF0, bE0_mul_bA0, bE0_mul_bA1, bF0_mul_bA0, bF0_mul_bA1]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul, zero_smul, add_zero]
    rw [ht1, ht2, ht3, ht4, algDiffEvenSub_apply_U0, algDiffEvenSub_apply_U1]
    dsimp only [homAlgEquivEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> module
  have hphi1_val : ∀ k : Fin (2 * (m + 1) + 2),
      diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)) f).hom
        (genP (2 * (m + 1) + 1) (.phi1 k))) =
      ((algDiffEvenSub m (homAlgEquivEven m f).1).1.2.2.1 k) • Alg.bB0 +
      ((algDiffEvenSub m (homAlgEquivEven m f).1).1.2.2.2 k) • Alg.bB1 := by
    intro k
    rw [show (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)) f).hom
        (genP (2 * (m + 1) + 1) (.phi1 k)) =
        f.hom (dL_gen (2 * m + 2) (.phi1 k)) + f.hom (dR_gen (2 * m + 2) (.phi1 k)) from
      precomp_d_mor_gen f (.phi1 k), diagToAlg_add]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hev, hodd, hdiv, ↓reduceIte, map_add, map_sum, diagToAlg_add, diagToAlg_sum, vIdem_0]
    have hsumL :
        ∑ j : Fin (2 * m + 3),
          (diagToAlg (f.hom (if 0 < k.1 then shiftC (2 * m + 2) j.1 (k.1 - 1) •
              pureP (2 * m + 2) (.phi0 j) Alg.bB0 Alg.bE0 else 0)) +
           diagToAlg (f.hom ((-shiftC (2 * m + 2) j.1 k.1) • pureP (2 * m + 2) (.phi0 j) Alg.bB1 Alg.bE0))) =
        (if h : 0 < k.1 then
            shiftOp (2 * m + 2) (fun j => (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 j)))).e0) ⟨k.1 - 1, by omega⟩
          else 0) • Alg.bB0 +
        (if h : k.1 < 2 * m + 3 then
            -shiftOp (2 * m + 2) (fun j => (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 j)))).e0) ⟨k.1, h⟩
          else 0) • Alg.bB1 := by
      rw [Finset.sum_add_distrib]
      congr 1
      · have ht : ∀ j : Fin (2 * m + 3),
            diagToAlg (f.hom (if 0 < k.1 then shiftC (2 * m + 2) j.1 (k.1 - 1) •
                pureP (2 * m + 2) (.phi0 j) Alg.bB0 Alg.bE0 else 0)) =
            (if 0 < k.1 then shiftC (2 * m + 2) j.1 (k.1 - 1) *
              (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 j)))).e0 else 0) • Alg.bB0 := by
          intro j; split_ifs with h
          · rw [hom_q_smul_diag, hom_pureP_diag]; conv_lhs => rw [hx0]
            conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
              bB0_mul_bE0, bB0_mul_bF0, zero_mul]
            module
          · rw [map_zero, diagToAlg_zero, zero_smul]
        simp_rw [ht, ← Finset.sum_smul]
        congr 1
        by_cases h : 0 < k.1
        · simp only [h, ↓reduceIte, ↓reduceDIte]; rfl
        · simp [h]
      · have ht : ∀ j : Fin (2 * m + 3),
            diagToAlg (f.hom ((-shiftC (2 * m + 2) j.1 k.1) • pureP (2 * m + 2) (.phi0 j) Alg.bB1 Alg.bE0)) =
            (-shiftC (2 * m + 2) j.1 k.1 * (diagToAlg (f.hom (genP (2 * m + 2) (.phi0 j)))).e0) • Alg.bB1 := by
          intro j
          rw [hom_q_smul_diag, hom_pureP_diag]; conv_lhs => rw [hx0]
          conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
            bB1_mul_bE0, bB1_mul_bF0, zero_mul]
          module
        simp_rw [ht, ← Finset.sum_smul]
        congr 1
        simp_rw [neg_mul, Finset.sum_neg_distrib]
        rw [sum_shiftC_eq]
        split_ifs <;> ring
    have hr1 : diagToAlg (f.hom (if h : k.1 < 2 * m + 3 then pureP (2 * m + 2) (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0)) =
        (if h : k.1 < 2 * m + 3 then (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 ⟨k.1, h⟩)))).e1 else 0) • Alg.bB1 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bE1, bE1_mul_bF1, bE1_mul_bB1, bF1_mul_bB1]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul]
    have hr2 : diagToAlg (f.hom (if h : 0 < k.1 then
          pureP (2 * m + 2) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - ((m + 1 : ℕ) : ℚ) • Alg.bB1) else 0)) =
        (if h : 0 < k.1 then -(diagToAlg (f.hom (genP (2 * m + 2) (.phi1 ⟨k.1 - 1, by omega⟩)))).e1 else 0) • Alg.bB0 +
        (if h : 0 < k.1 then -((m + 1 : ℕ) : ℚ) * (diagToAlg (f.hom (genP (2 * m + 2) (.phi1 ⟨k.1 - 1, by omega⟩)))).e1 else 0) • Alg.bB1 := by
      split_ifs with h
      · rw [hom_pureP_diag]; conv_lhs => rw [hx1]
        conv_lhs => simp only [mul_add, add_mul, mul_sub, mul_neg, mul_smul_comm, smul_mul_assoc,
          bE1_mul_bE1, bE1_mul_bF1, bE1_mul_bB0, bE1_mul_bB1, bF1_mul_bB0, bF1_mul_bB1]
        module
      · rw [map_zero, diagToAlg_zero, zero_smul, zero_smul, add_zero]
    rw [hsumL, hr1, hr2, algDiffEvenSub_apply_V0, algDiffEvenSub_apply_V1]
    dsimp only [homAlgEquivEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> module
  have hpsi_val :
      diagToAlg ((precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)) f).hom
        (genP (2 * (m + 1) + 1) .psi)) =
      ((algDiffEvenSub m (homAlgEquivEven m f).1).2) • Alg.bC := by
    rw [show (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)) f).hom
        (genP (2 * (m + 1) + 1) .psi) =
        f.hom (dL_gen (2 * m + 2) .psi) + f.hom (dR_gen (2 * m + 2) .psi) from
      precomp_d_mor_gen f .psi, diagToAlg_add]
    dsimp [dL_gen, dR_gen]
    simp only [hev, hdiv, ↓reduceIte]
    rw [hom_pureP_diag]; conv_lhs => rw [hxp]
    rw [hom_q_smul_diag, hom_pureP_diag]; conv_lhs => rw [hx1]
    conv_lhs => simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, bB1_mul_bG, bE1_mul_bE1,
      bE1_mul_bF1, bE1_mul_bC, bF1_mul_bC, zero_mul]
    rw [algDiffEvenSub_apply_γ]
    dsimp only [homAlgEquivEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    module
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
  · funext k; dsimp only [homAlgEquivOdd, algDiffEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi0_val]; change (Alg.add (Alg.smul _ Alg.bA0) (Alg.smul _ Alg.bA1)).a0 = _
    dsimp [Alg.add, Alg.smul, Alg.bA0, Alg.bA1]; ring
  · funext k; dsimp only [homAlgEquivOdd, algDiffEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi0_val]; change (Alg.add (Alg.smul _ Alg.bA0) (Alg.smul _ Alg.bA1)).a1 = _
    dsimp [Alg.add, Alg.smul, Alg.bA0, Alg.bA1]; ring
  · funext k; dsimp only [homAlgEquivOdd, algDiffEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi1_val]; change (Alg.add (Alg.smul _ Alg.bB0) (Alg.smul _ Alg.bB1)).b0 = _
    dsimp [Alg.add, Alg.smul, Alg.bB0, Alg.bB1]; ring
  · funext k; dsimp only [homAlgEquivOdd, algDiffEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hphi1_val]; change (Alg.add (Alg.smul _ Alg.bB0) (Alg.smul _ Alg.bB1)).b1 = _
    dsimp [Alg.add, Alg.smul, Alg.bB0, Alg.bB1]; ring
  · dsimp only [homAlgEquivOdd, algDiffEven, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hpsi_val]; change (Alg.smul _ Alg.bC).c = _; dsimp [Alg.smul, Alg.bC]; ring

lemma algDiffEvenSub_injective (m : ℕ) : Function.Injective (algDiffEvenSub m) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨P0, P1⟩ hzero
  have hU0 := congrArg (fun v => v.1.1) hzero
  have hU1 := congrArg (fun v => v.1.2.1) hzero
  have heq : ∀ r : Fin (2 * m + 3), P1 r = P0 r := by
    intro r
    have h1 := congrFun hU1 r.succ
    rw [algDiffEvenSub_apply_U1] at h1
    have hpos : 0 < r.1 + 1 := Nat.succ_pos _
    simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1
    linarith
  have hP0 : P0 = 0 := by
    funext r
    have h0 := congrFun hU0 r.succ
    rw [algDiffEvenSub_apply_U0] at h0
    have hpos : 0 < r.1 + 1 := Nat.succ_pos _
    simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
      Prod.fst_zero, Pi.zero_apply] at h0
    have hfst : (if h : r.1 + 1 < 2 * m + 3 then P1 ⟨r.1 + 1, h⟩ - P0 ⟨r.1 + 1, h⟩ else 0) = 0 := by
      split_ifs with h
      · rw [heq ⟨r.1 + 1, h⟩, sub_self]
      · rfl
    rw [hfst, zero_add] at h0
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hP1 : P1 = 0 := by funext r; rw [heq r, hP0]
  exact Prod.ext hP0 hP1

lemma finrank_range_alg_even (m : ℕ) :
    Module.finrank ℚ
      (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)))) =
      4 * m + 6 := by
  trans Module.finrank ℚ (LinearMap.range (algDiffEven m))
  · exact finrank_range_conj (homAlgEquivEven m) (homAlgEquivOdd (m + 1)) _ (algDiffEven m) (homAlg_precomp_even m)
  rw [finrank_range_of_comp_fst (algDiffEven m) (algDiffEvenSub m) (fun _ _ => rfl)]
  rw [finrank_range_of_injective (algDiffEvenSub m) (algDiffEvenSub_injective m)]
  simp only [Module.finrank_prod, Module.finrank_fin_fun]
  omega

lemma finrank_ext_alg (n : ℕ) :
    Module.finrank ℚ (Abelian.Ext DiagObj DiagObj n) = if n = 0 then 3 else 2 := by
  have _ : ∀ k, FiniteDimensional ℚ (PObj k ⟶ DiagObj) := finiteDimensional_homAlg
  cases n with
  | zero =>
    have h := finrank_ext_zero (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε DiagObj
    change Module.finrank ℚ (Abelian.Ext DiagObj DiagObj 0) +
      Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor 0))) =
      Module.finrank ℚ (PObj 0 ⟶ DiagObj) at h
    rw [finrank_range_alg_0, finrank_homAlg_0] at h
    simp only [↓reduceIte]; omega
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    cases k with
    | zero =>
      have h := finrank_ext_succ (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
        d_comp_d exact_d_d DiagObj 0
      change Module.finrank ℚ (Abelian.Ext DiagObj DiagObj (0 + 1)) +
        Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor 0))) +
        Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * 0 + 1)))) =
        Module.finrank ℚ (PObj (2 * 0 + 1) ⟶ DiagObj) at h
      rw [finrank_range_alg_0, finrank_range_alg_odd 0, finrank_homAlg_odd 0] at h
      omega
    | succ r =>
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hn : m + m + 1 + 1 = (2 * m + 1) + 1 := by omega
        rw [hn]
        have h := finrank_ext_succ (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
          d_comp_d exact_d_d DiagObj (2 * m + 1)
        change Module.finrank ℚ (Abelian.Ext DiagObj DiagObj ((2 * m + 1) + 1)) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 1)))) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)))) =
          Module.finrank ℚ (PObj (2 * m + 2) ⟶ DiagObj) at h
        rw [finrank_range_alg_odd m, finrank_range_alg_even m, finrank_homAlg_even m] at h
        omega
      · have hn : 2 * m + 1 + 1 + 1 = (2 * m + 2) + 1 := by omega
        rw [hn]
        have h := finrank_ext_succ (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
          d_comp_d exact_d_d DiagObj (2 * m + 2)
        change Module.finrank ℚ (Abelian.Ext DiagObj DiagObj ((2 * m + 2) + 1)) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * m + 2)))) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DiagObj) (d_mor (2 * (m + 1) + 1)))) =
          Module.finrank ℚ (PObj (2 * (m + 1) + 1) ⟶ DiagObj) at h
        rw [finrank_range_alg_even m, finrank_range_alg_odd (m + 1), finrank_homAlg_odd (m + 1)] at h
        omega

lemma finiteDimensional_ext_alg (n : ℕ) : FiniteDimensional ℚ (Abelian.Ext DiagObj DiagObj n) := by
  have _ : ∀ k, FiniteDimensional ℚ (PObj k ⟶ DiagObj) := finiteDimensional_homAlg
  cases n with
  | zero =>
    exact (extZeroEquivKer (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε DiagObj).symm.finiteDimensional
  | succ k =>
    exact (extSuccEquivCohom (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
      d_comp_d exact_d_d DiagObj k).symm.finiteDimensional

end HochschildCohom

/-! ### Part 5: Hochschild homology dual `Ext^n(Alg, DualBimodule ℚ Alg)` -/

section HochschildHom

open CategoryTheory MulOpposite TensorProduct

abbrev DualV0 : Type := (ℚ × ℚ × ℚ) × (ℚ × ℚ)

abbrev DualVOdd (m : ℕ) : Type :=
  (Fin (2 * m + 2) → ℚ) × (Fin (2 * m + 2) → ℚ) ×
  (Fin (2 * m + 2) → ℚ) × (Fin (2 * m + 2) → ℚ)

abbrev DualVEven (m : ℕ) : Type :=
  ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) ×
  ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ))

def mkDual00 (p f : ℚ) : OMA.S_mo_379199.DualBimodule ℚ Alg :=
  OMA.S_mo_379199.DualBimodule.ofDual
    { toFun := fun x => p * x.e0 + f * x.f0
      map_add' := fun x y => by dsimp [Alg.add_eq, Alg.add]; ring
      map_smul' := fun r x => by dsimp [Alg.smul_eq, Alg.smul]; ring }

def mkDual11 (p f : ℚ) : OMA.S_mo_379199.DualBimodule ℚ Alg :=
  OMA.S_mo_379199.DualBimodule.ofDual
    { toFun := fun x => p * x.e1 + f * x.f1
      map_add' := fun x y => by dsimp [Alg.add_eq, Alg.add]; ring
      map_smul' := fun r x => by dsimp [Alg.smul_eq, Alg.smul]; ring }

def mkDual22 (p : ℚ) : OMA.S_mo_379199.DualBimodule ℚ Alg :=
  OMA.S_mo_379199.DualBimodule.ofDual
    { toFun := fun x => p * x.e2
      map_add' := fun x y => by dsimp [Alg.add_eq, Alg.add]; ring
      map_smul' := fun r x => by dsimp [Alg.smul_eq, Alg.smul]; ring }

def mkDual01 (w0 w1 : ℚ) : OMA.S_mo_379199.DualBimodule ℚ Alg :=
  OMA.S_mo_379199.DualBimodule.ofDual
    { toFun := fun x => w0 * x.b0 + w1 * x.b1
      map_add' := fun x y => by dsimp [Alg.add_eq, Alg.add]; ring
      map_smul' := fun r x => by dsimp [Alg.smul_eq, Alg.smul]; ring }

def mkDual10 (z0 z1 : ℚ) : OMA.S_mo_379199.DualBimodule ℚ Alg :=
  OMA.S_mo_379199.DualBimodule.ofDual
    { toFun := fun x => z0 * x.a0 + z1 * x.a1
      map_add' := fun x y => by dsimp [Alg.add_eq, Alg.add]; ring
      map_smul' := fun r x => by dsimp [Alg.smul_eq, Alg.smul]; ring }

lemma Eij_smul_mkDual00 (p f : ℚ) : Eij 0 0 • mkDual00 p f = mkDual00 p f := by
  change (Eij 0 0 • mkDual00 p f).toDual = (mkDual00 p f).toDual
  apply LinearMap.ext; intro x
  rw [Eij, vIdem_0, dual_ae_smul_apply, bE0_mul_x_mul_bE0]
  change p * (Alg.add (Alg.smul _ Alg.bE0) (Alg.smul _ Alg.bF0)).e0 +
    f * (Alg.add (Alg.smul _ Alg.bE0) (Alg.smul _ Alg.bF0)).f0 = p * x.e0 + f * x.f0
  dsimp [Alg.add, Alg.smul, Alg.bE0, Alg.bF0]; ring

lemma Eij_smul_mkDual11 (p f : ℚ) : Eij 1 1 • mkDual11 p f = mkDual11 p f := by
  change (Eij 1 1 • mkDual11 p f).toDual = (mkDual11 p f).toDual
  apply LinearMap.ext; intro x
  rw [Eij, vIdem_1, dual_ae_smul_apply, bE1_mul_x_mul_bE1]
  change p * (Alg.add (Alg.smul _ Alg.bE1) (Alg.smul _ Alg.bF1)).e1 +
    f * (Alg.add (Alg.smul _ Alg.bE1) (Alg.smul _ Alg.bF1)).f1 = p * x.e1 + f * x.f1
  dsimp [Alg.add, Alg.smul, Alg.bE1, Alg.bF1]; ring

lemma Eij_smul_mkDual22 (p : ℚ) : Eij 2 2 • mkDual22 p = mkDual22 p := by
  change (Eij 2 2 • mkDual22 p).toDual = (mkDual22 p).toDual
  apply LinearMap.ext; intro x
  rw [Eij, vIdem_2, dual_ae_smul_apply, bE2_mul_x_mul_bE2]
  change p * (Alg.smul _ Alg.bE2).e2 = p * x.e2
  dsimp [Alg.smul, Alg.bE2]; ring

lemma Eij_smul_mkDual01 (w0 w1 : ℚ) : Eij 0 1 • mkDual01 w0 w1 = mkDual01 w0 w1 := by
  change (Eij 0 1 • mkDual01 w0 w1).toDual = (mkDual01 w0 w1).toDual
  apply LinearMap.ext; intro x
  rw [Eij, vIdem_0, vIdem_1, dual_ae_smul_apply, bE1_mul_x_mul_bE0]
  change w0 * (Alg.add (Alg.smul _ Alg.bB0) (Alg.smul _ Alg.bB1)).b0 +
    w1 * (Alg.add (Alg.smul _ Alg.bB0) (Alg.smul _ Alg.bB1)).b1 = w0 * x.b0 + w1 * x.b1
  dsimp [Alg.add, Alg.smul, Alg.bB0, Alg.bB1]; ring

lemma Eij_smul_mkDual10 (z0 z1 : ℚ) : Eij 1 0 • mkDual10 z0 z1 = mkDual10 z0 z1 := by
  change (Eij 1 0 • mkDual10 z0 z1).toDual = (mkDual10 z0 z1).toDual
  apply LinearMap.ext; intro x
  rw [Eij, vIdem_0, vIdem_1, dual_ae_smul_apply, bE0_mul_x_mul_bE1]
  change z0 * (Alg.add (Alg.smul _ Alg.bA0) (Alg.smul _ Alg.bA1)).a0 +
    z1 * (Alg.add (Alg.smul _ Alg.bA0) (Alg.smul _ Alg.bA1)).a1 = z0 * x.a0 + z1 * x.a1
  dsimp [Alg.add, Alg.smul, Alg.bA0, Alg.bA1]; ring

lemma dual_fixed_00 {φ : OMA.S_mo_379199.DualBimodule ℚ Alg} (h : Eij 0 0 • φ = φ) :
    φ = mkDual00 (φ.toDual Alg.bE0) (φ.toDual Alg.bF0) := by
  change φ.toDual = (mkDual00 _ _).toDual
  apply LinearMap.ext; intro x
  have hx := congrArg (fun ψ => ψ.toDual x) h
  rw [Eij, vIdem_0, dual_ae_smul_apply, bE0_mul_x_mul_bE0, map_add, map_smul, map_smul] at hx
  change φ.toDual x = φ.toDual Alg.bE0 * x.e0 + φ.toDual Alg.bF0 * x.f0
  rw [← hx]; simp only [smul_eq_mul]; ring

lemma dual_fixed_11 {φ : OMA.S_mo_379199.DualBimodule ℚ Alg} (h : Eij 1 1 • φ = φ) :
    φ = mkDual11 (φ.toDual Alg.bE1) (φ.toDual Alg.bF1) := by
  change φ.toDual = (mkDual11 _ _).toDual
  apply LinearMap.ext; intro x
  have hx := congrArg (fun ψ => ψ.toDual x) h
  rw [Eij, vIdem_1, dual_ae_smul_apply, bE1_mul_x_mul_bE1, map_add, map_smul, map_smul] at hx
  change φ.toDual x = φ.toDual Alg.bE1 * x.e1 + φ.toDual Alg.bF1 * x.f1
  rw [← hx]; simp only [smul_eq_mul]; ring

lemma dual_fixed_22 {φ : OMA.S_mo_379199.DualBimodule ℚ Alg} (h : Eij 2 2 • φ = φ) :
    φ = mkDual22 (φ.toDual Alg.bE2) := by
  change φ.toDual = (mkDual22 _).toDual
  apply LinearMap.ext; intro x
  have hx := congrArg (fun ψ => ψ.toDual x) h
  rw [Eij, vIdem_2, dual_ae_smul_apply, bE2_mul_x_mul_bE2, map_smul] at hx
  change φ.toDual x = φ.toDual Alg.bE2 * x.e2
  rw [← hx]; simp only [smul_eq_mul]; ring

lemma dual_fixed_01 {φ : OMA.S_mo_379199.DualBimodule ℚ Alg} (h : Eij 0 1 • φ = φ) :
    φ = mkDual01 (φ.toDual Alg.bB0) (φ.toDual Alg.bB1) := by
  change φ.toDual = (mkDual01 _ _).toDual
  apply LinearMap.ext; intro x
  have hx := congrArg (fun ψ => ψ.toDual x) h
  rw [Eij, vIdem_0, vIdem_1, dual_ae_smul_apply, bE1_mul_x_mul_bE0, map_add, map_smul, map_smul] at hx
  change φ.toDual x = φ.toDual Alg.bB0 * x.b0 + φ.toDual Alg.bB1 * x.b1
  rw [← hx]; simp only [smul_eq_mul]; ring

lemma dual_fixed_10 {φ : OMA.S_mo_379199.DualBimodule ℚ Alg} (h : Eij 1 0 • φ = φ) :
    φ = mkDual10 (φ.toDual Alg.bA0) (φ.toDual Alg.bA1) := by
  change φ.toDual = (mkDual10 _ _).toDual
  apply LinearMap.ext; intro x
  have hx := congrArg (fun ψ => ψ.toDual x) h
  rw [Eij, vIdem_0, vIdem_1, dual_ae_smul_apply, bE0_mul_x_mul_bE1, map_add, map_smul, map_smul] at hx
  change φ.toDual x = φ.toDual Alg.bA0 * x.a0 + φ.toDual Alg.bA1 * x.a1
  rw [← hx]; simp only [smul_eq_mul]; ring

lemma dual_fixed_02 {φ : OMA.S_mo_379199.DualBimodule ℚ Alg} (h : Eij 0 2 • φ = φ) : φ = 0 := by
  change φ.toDual = 0
  apply LinearMap.ext; intro x
  have hx := congrArg (fun ψ => ψ.toDual x) h
  rw [Eij, vIdem_0, vIdem_2, dual_ae_smul_apply, bE2_mul_x_mul_bE0, map_zero] at hx
  exact hx.symm

lemma dual_fixed_12 {φ : OMA.S_mo_379199.DualBimodule ℚ Alg} (h : Eij 1 2 • φ = φ) : φ = 0 := by
  change φ.toDual = 0
  apply LinearMap.ext; intro x
  have hx := congrArg (fun ψ => ψ.toDual x) h
  rw [Eij, vIdem_1, vIdem_2, dual_ae_smul_apply, bE2_mul_x_mul_bE1, map_zero] at hx
  exact hx.symm

noncomputable def homDualEquiv0 : (PObj 0 ⟶ DualObj) ≃ₗ[ℚ] DualV0 where
  toFun f :=
    (((f.hom (genP 0 (.phi0 0))).toDual Alg.bE0,
      (f.hom (genP 0 (.phi1 0))).toDual Alg.bE1,
      (f.hom (genP 0 .psi)).toDual Alg.bE2),
     ((f.hom (genP 0 (.phi0 0))).toDual Alg.bF0,
      (f.hom (genP 0 (.phi1 0))).toDual Alg.bF1))
  invFun v :=
    mkDualHom fun
      | .phi0 _ => mkDual00 v.1.1 v.2.1
      | .phi1 _ => mkDual11 v.1.2.1 v.2.2
      | .psi => mkDual22 v.1.2.2
  left_inv f := by
    apply ModuleCat.hom_ext
    apply PMod_aeLinearMap_ext
    intro g
    have hfix := Eij_smul_hom_gen_dual f g
    have hval : ∀ u : Gen 0, Eij (srcGen 0 u) (tgtGen 0 u) •
        (match u with
         | .phi0 _ => mkDual00 ((f.hom (genP 0 (.phi0 0))).toDual Alg.bE0) ((f.hom (genP 0 (.phi0 0))).toDual Alg.bF0)
         | .phi1 _ => mkDual11 ((f.hom (genP 0 (.phi1 0))).toDual Alg.bE1) ((f.hom (genP 0 (.phi1 0))).toDual Alg.bF1)
         | .psi => mkDual22 ((f.hom (genP 0 .psi)).toDual Alg.bE2)) =
        (match u with
         | .phi0 _ => mkDual00 ((f.hom (genP 0 (.phi0 0))).toDual Alg.bE0) ((f.hom (genP 0 (.phi0 0))).toDual Alg.bF0)
         | .phi1 _ => mkDual11 ((f.hom (genP 0 (.phi1 0))).toDual Alg.bE1) ((f.hom (genP 0 (.phi1 0))).toDual Alg.bF1)
         | .psi => mkDual22 ((f.hom (genP 0 .psi)).toDual Alg.bE2)) := by
      intro u; cases u
      · exact Eij_smul_mkDual00 _ _
      · exact Eij_smul_mkDual11 _ _
      · exact Eij_smul_mkDual22 _
    rw [mkDualHom_gen _ hval g]
    cases g with
    | phi0 k =>
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk
      exact (dual_fixed_00 hfix).symm
    | phi1 k =>
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt); subst hk
      exact (dual_fixed_11 hfix).symm
    | psi => exact (dual_fixed_22 hfix).symm
  right_inv v := by
    rcases v with ⟨⟨p0, p1, pp⟩, ⟨r0, r1⟩⟩
    have hval : ∀ u : Gen 0, Eij (srcGen 0 u) (tgtGen 0 u) •
        (match u with
         | .phi0 _ => mkDual00 p0 r0
         | .phi1 _ => mkDual11 p1 r1
         | .psi => mkDual22 pp) =
        (match u with
         | .phi0 _ => mkDual00 p0 r0
         | .phi1 _ => mkDual11 p1 r1
         | .psi => mkDual22 pp) := by
      intro u; cases u
      · exact Eij_smul_mkDual00 _ _
      · exact Eij_smul_mkDual11 _ _
      · exact Eij_smul_mkDual22 _
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;>
      (dsimp only; rw [mkDualHom_gen _ hval];
       dsimp [mkDual00, mkDual11, mkDual22, OMA.S_mo_379199.DualBimodule.ofDual,
         OMA.S_mo_379199.DualBimodule.toDual, Alg.bE0, Alg.bE1, Alg.bE2, Alg.bF0, Alg.bF1]; ring)
  map_add' f₁ f₂ := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> rfl
  map_smul' r f := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;>
      (dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; rw [smul_hom_dual])

noncomputable def homDualEquivOdd (m : ℕ) :
    (PObj (2 * m + 1) ⟶ DualObj) ≃ₗ[ℚ] DualVOdd m where
  toFun f :=
    (fun k => (f.hom (genP (2 * m + 1) (.phi0 k))).toDual Alg.bB0,
     fun k => (f.hom (genP (2 * m + 1) (.phi0 k))).toDual Alg.bB1,
     fun k => (f.hom (genP (2 * m + 1) (.phi1 k))).toDual Alg.bA0,
     fun k => (f.hom (genP (2 * m + 1) (.phi1 k))).toDual Alg.bA1)
  invFun v :=
    mkDualHom fun
      | .phi0 k => mkDual01 (v.1 k) (v.2.1 k)
      | .phi1 k => mkDual10 (v.2.2.1 k) (v.2.2.2 k)
      | .psi => 0
  left_inv f := by
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    apply ModuleCat.hom_ext
    apply PMod_aeLinearMap_ext
    intro g
    have hfix := Eij_smul_hom_gen_dual f g
    have hval : ∀ u : Gen (2 * m + 1), Eij (srcGen (2 * m + 1) u) (tgtGen (2 * m + 1) u) •
        (match u with
         | .phi0 k => mkDual01 ((f.hom (genP (2 * m + 1) (.phi0 k))).toDual Alg.bB0)
             ((f.hom (genP (2 * m + 1) (.phi0 k))).toDual Alg.bB1)
         | .phi1 k => mkDual10 ((f.hom (genP (2 * m + 1) (.phi1 k))).toDual Alg.bA0)
             ((f.hom (genP (2 * m + 1) (.phi1 k))).toDual Alg.bA1)
         | .psi => 0) =
        (match u with
         | .phi0 k => mkDual01 ((f.hom (genP (2 * m + 1) (.phi0 k))).toDual Alg.bB0)
             ((f.hom (genP (2 * m + 1) (.phi0 k))).toDual Alg.bB1)
         | .phi1 k => mkDual10 ((f.hom (genP (2 * m + 1) (.phi1 k))).toDual Alg.bA0)
             ((f.hom (genP (2 * m + 1) (.phi1 k))).toDual Alg.bA1)
         | .psi => 0) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]; simp only [hodd, ↓reduceIte]; exact Eij_smul_mkDual01 _ _
      · dsimp [srcGen, tgtGen]; simp only [hodd, ↓reduceIte]; exact Eij_smul_mkDual10 _ _
      · simp
    rw [mkDualHom_gen _ hval g]
    cases g with
    | phi0 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte] at hfix
      exact (dual_fixed_01 hfix).symm
    | phi1 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte] at hfix
      exact (dual_fixed_10 hfix).symm
    | psi =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hodd, ↓reduceIte] at hfix
      exact (dual_fixed_12 hfix).symm
  right_inv v := by
    have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
    rcases v with ⟨w0, w1, z0, z1⟩
    have hval : ∀ u : Gen (2 * m + 1), Eij (srcGen (2 * m + 1) u) (tgtGen (2 * m + 1) u) •
        (match u with
         | .phi0 k => mkDual01 (w0 k) (w1 k)
         | .phi1 k => mkDual10 (z0 k) (z1 k)
         | .psi => 0) =
        (match u with
         | .phi0 k => mkDual01 (w0 k) (w1 k)
         | .phi1 k => mkDual10 (z0 k) (z1 k)
         | .psi => 0) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]; simp only [hodd, ↓reduceIte]; exact Eij_smul_mkDual01 _ _
      · dsimp [srcGen, tgtGen]; simp only [hodd, ↓reduceIte]; exact Eij_smul_mkDual10 _ _
      · simp
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (funext k; dsimp only; rw [mkDualHom_gen _ hval];
       dsimp [mkDual01, mkDual10, OMA.S_mo_379199.DualBimodule.ofDual,
         OMA.S_mo_379199.DualBimodule.toDual, Alg.bB0, Alg.bB1, Alg.bA0, Alg.bA1]; ring)
  map_add' f₁ f₂ := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (funext k; rfl)
  map_smul' r f := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (funext k; dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply];
       rw [smul_hom_dual])

noncomputable def homDualEquivEven (m : ℕ) :
    (PObj (2 * m + 2) ⟶ DualObj) ≃ₗ[ℚ] DualVEven m where
  toFun f :=
    ((fun k => (f.hom (genP (2 * m + 2) (.phi0 k))).toDual Alg.bE0,
      fun k => (f.hom (genP (2 * m + 2) (.phi1 k))).toDual Alg.bE1),
     (fun k => (f.hom (genP (2 * m + 2) (.phi0 k))).toDual Alg.bF0,
      fun k => (f.hom (genP (2 * m + 2) (.phi1 k))).toDual Alg.bF1))
  invFun v :=
    mkDualHom fun
      | .phi0 k => mkDual00 (v.1.1 k) (v.2.1 k)
      | .phi1 k => mkDual11 (v.1.2 k) (v.2.2 k)
      | .psi => 0
  left_inv f := by
    have hev : (2 * m + 2) % 2 = 0 := by omega
    apply ModuleCat.hom_ext
    apply PMod_aeLinearMap_ext
    intro g
    have hfix := Eij_smul_hom_gen_dual f g
    have hval : ∀ u : Gen (2 * m + 2), Eij (srcGen (2 * m + 2) u) (tgtGen (2 * m + 2) u) •
        (match u with
         | .phi0 k => mkDual00 ((f.hom (genP (2 * m + 2) (.phi0 k))).toDual Alg.bE0)
             ((f.hom (genP (2 * m + 2) (.phi0 k))).toDual Alg.bF0)
         | .phi1 k => mkDual11 ((f.hom (genP (2 * m + 2) (.phi1 k))).toDual Alg.bE1)
             ((f.hom (genP (2 * m + 2) (.phi1 k))).toDual Alg.bF1)
         | .psi => 0) =
        (match u with
         | .phi0 k => mkDual00 ((f.hom (genP (2 * m + 2) (.phi0 k))).toDual Alg.bE0)
             ((f.hom (genP (2 * m + 2) (.phi0 k))).toDual Alg.bF0)
         | .phi1 k => mkDual11 ((f.hom (genP (2 * m + 2) (.phi1 k))).toDual Alg.bE1)
             ((f.hom (genP (2 * m + 2) (.phi1 k))).toDual Alg.bF1)
         | .psi => 0) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]; simp only [hev, ↓reduceIte]; exact Eij_smul_mkDual00 _ _
      · dsimp [srcGen, tgtGen]; simp only [hev, ↓reduceIte]; exact Eij_smul_mkDual11 _ _
      · simp
    rw [mkDualHom_gen _ hval g]
    cases g with
    | phi0 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte] at hfix
      exact (dual_fixed_00 hfix).symm
    | phi1 k =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte] at hfix
      exact (dual_fixed_11 hfix).symm
    | psi =>
      dsimp [srcGen, tgtGen] at hfix; simp only [hev, ↓reduceIte] at hfix
      exact (dual_fixed_02 hfix).symm
  right_inv v := by
    have hev : (2 * m + 2) % 2 = 0 := by omega
    rcases v with ⟨⟨h0, h1⟩, ⟨s0, s1⟩⟩
    have hval : ∀ u : Gen (2 * m + 2), Eij (srcGen (2 * m + 2) u) (tgtGen (2 * m + 2) u) •
        (match u with
         | .phi0 k => mkDual00 (h0 k) (s0 k)
         | .phi1 k => mkDual11 (h1 k) (s1 k)
         | .psi => 0) =
        (match u with
         | .phi0 k => mkDual00 (h0 k) (s0 k)
         | .phi1 k => mkDual11 (h1 k) (s1 k)
         | .psi => 0) := by
      intro u; cases u
      · dsimp [srcGen, tgtGen]; simp only [hev, ↓reduceIte]; exact Eij_smul_mkDual00 _ _
      · dsimp [srcGen, tgtGen]; simp only [hev, ↓reduceIte]; exact Eij_smul_mkDual11 _ _
      · simp
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      (funext k; dsimp only; rw [mkDualHom_gen _ hval];
       dsimp [mkDual00, mkDual11, OMA.S_mo_379199.DualBimodule.ofDual,
         OMA.S_mo_379199.DualBimodule.toDual, Alg.bE0, Alg.bE1, Alg.bF0, Alg.bF1]; ring)
  map_add' f₁ f₂ := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (funext k; rfl)
  map_smul' r f := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      (funext k; dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply];
       rw [smul_hom_dual])

lemma finiteDimensional_homDual (n : ℕ) : FiniteDimensional ℚ (PObj n ⟶ DualObj) := by
  cases n with
  | zero => exact homDualEquiv0.symm.finiteDimensional
  | succ k =>
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h : m + m + 1 = 2 * m + 1 := by omega
      rw [h]; exact (homDualEquivOdd m).symm.finiteDimensional
    · have h : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [h]; exact (homDualEquivEven m).symm.finiteDimensional

lemma finrank_homDual_0 : Module.finrank ℚ (PObj 0 ⟶ DualObj) = 5 := by
  rw [homDualEquiv0.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

lemma finrank_homDual_odd (m : ℕ) : Module.finrank ℚ (PObj (2 * m + 1) ⟶ DualObj) = 8 * m + 8 := by
  rw [(homDualEquivOdd m).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_fin_fun]
  omega

lemma finrank_homDual_even (m : ℕ) : Module.finrank ℚ (PObj (2 * m + 2) ⟶ DualObj) = 8 * m + 12 := by
  rw [(homDualEquivEven m).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_fin_fun]
  omega

/-! #### Unified even-degree dual differential `d_dual^{2m}` (`m ≥ 0`, including `n = 0`) -/

def dualDiffEvenSub (m : ℕ) :
    ((Fin (2 * m + 1) → ℚ) × (Fin (2 * m + 1) → ℚ)) →ₗ[ℚ] DualVOdd m where
  toFun r :=
    let R0 := r.1
    let R1 := r.2
    let W0 : Fin (2 * m + 2) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 1 then R1 ⟨k.1, h⟩ - R0 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then R1 ⟨k.1 - 1, by omega⟩ + (m : ℚ) * R0 ⟨k.1 - 1, by omega⟩ else 0)
    let W1 : Fin (2 * m + 2) → ℚ := fun k =>
      if h : 0 < k.1 then R1 ⟨k.1 - 1, by omega⟩ - R0 ⟨k.1 - 1, by omega⟩ else 0
    let Z0 : Fin (2 * m + 2) → ℚ := fun k =>
      if h : 0 < k.1 then shiftOp (2 * m) R0 ⟨k.1 - 1, by omega⟩ - R1 ⟨k.1 - 1, by omega⟩ else 0
    let Z1 : Fin (2 * m + 2) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 1 then R1 ⟨k.1, h⟩ - shiftOp (2 * m) R0 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then -((m + 1 : ℕ) : ℚ) * R1 ⟨k.1 - 1, by omega⟩ else 0)
    (W0, W1, Z0, Z1)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (funext k; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; split_ifs <;> ring)
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      (funext k; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, map_smul]; split_ifs <;> ring)

lemma dualDiffEvenSub_apply_W0 (m : ℕ) (r : (Fin (2 * m + 1) → ℚ) × (Fin (2 * m + 1) → ℚ))
    (k : Fin (2 * m + 2)) :
    (dualDiffEvenSub m r).1 k =
      (if h : k.1 < 2 * m + 1 then r.2 ⟨k.1, h⟩ - r.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then r.2 ⟨k.1 - 1, by omega⟩ + (m : ℚ) * r.1 ⟨k.1 - 1, by omega⟩ else 0) := rfl

lemma dualDiffEvenSub_apply_W1 (m : ℕ) (r : (Fin (2 * m + 1) → ℚ) × (Fin (2 * m + 1) → ℚ))
    (k : Fin (2 * m + 2)) :
    (dualDiffEvenSub m r).2.1 k =
      if h : 0 < k.1 then r.2 ⟨k.1 - 1, by omega⟩ - r.1 ⟨k.1 - 1, by omega⟩ else 0 := rfl

lemma dualDiffEvenSub_apply_Z0 (m : ℕ) (r : (Fin (2 * m + 1) → ℚ) × (Fin (2 * m + 1) → ℚ))
    (k : Fin (2 * m + 2)) :
    (dualDiffEvenSub m r).2.2.1 k =
      if h : 0 < k.1 then shiftOp (2 * m) r.1 ⟨k.1 - 1, by omega⟩ - r.2 ⟨k.1 - 1, by omega⟩ else 0 := rfl

lemma dualDiffEvenSub_apply_Z1 (m : ℕ) (r : (Fin (2 * m + 1) → ℚ) × (Fin (2 * m + 1) → ℚ))
    (k : Fin (2 * m + 2)) :
    (dualDiffEvenSub m r).2.2.2 k =
      (if h : k.1 < 2 * m + 1 then r.2 ⟨k.1, h⟩ - shiftOp (2 * m) r.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then -((m + 1 : ℕ) : ℚ) * r.2 ⟨k.1 - 1, by omega⟩ else 0) := rfl

lemma dualDiffEvenSub_injective (m : ℕ) : Function.Injective (dualDiffEvenSub m) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨R0, R1⟩ hzero
  have hW0 := congrArg (fun v => v.1) hzero
  have hW1 := congrArg (fun v => v.2.1) hzero
  have heq : ∀ r : Fin (2 * m + 1), R1 r = R0 r := by
    intro r
    have h1 := congrFun hW1 r.succ
    rw [dualDiffEvenSub_apply_W1] at h1
    have hpos : 0 < r.1 + 1 := Nat.succ_pos _
    simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at h1
    linarith
  have hR0 : R0 = 0 := by
    funext r
    have h0 := congrFun hW0 r.succ
    rw [dualDiffEvenSub_apply_W0] at h0
    have hpos : 0 < r.1 + 1 := Nat.succ_pos _
    simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
      Prod.fst_zero, Pi.zero_apply] at h0
    have hfst : (if h : r.1 + 1 < 2 * m + 1 then R1 ⟨r.1 + 1, h⟩ - R0 ⟨r.1 + 1, h⟩ else 0) = 0 := by
      split_ifs with h
      · rw [heq ⟨r.1 + 1, h⟩, sub_self]
      · rfl
    rw [hfst, zero_add, heq r] at h0
    have hmul : ((m + 1 : ℕ) : ℚ) * R0 r = 0 := by
      push_cast; linarith
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hR1 : R1 = 0 := by funext r; rw [heq r, hR0]
  exact Prod.ext hR0 hR1

lemma homDual_precomp_even_formula (m : ℕ) (f : PObj (2 * m) ⟶ DualObj) :
    homDualEquivOdd m (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m)) f) =
      dualDiffEvenSub m
        (fun j => (f.hom (genP (2 * m) (.phi0 j))).toDual Alg.bF0,
         fun j => (f.hom (genP (2 * m) (.phi1 j))).toDual Alg.bF1) := by
  have hev : (2 * m) % 2 = 0 := by omega
  have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · -- W0: eval at bB0
    funext k
    dsimp only [homDualEquivOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dualDiffEvenSub_apply_W0, precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hev, hodd, hdiv, ↓reduceIte, map_add, toDual_add, vIdem_1]
    have ht1 : (f.hom (if h : k.1 < 2 * m + 1 then pureP (2 * m) (.phi1 ⟨k.1, h⟩) Alg.bA0 Alg.bE1 else 0)).toDual Alg.bB0 =
        if h : k.1 < 2 * m + 1 then (f.hom (genP (2 * m) (.phi1 ⟨k.1, h⟩))).toDual Alg.bF1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE1_mul_bB0, bB0_mul_bA0]
      · rw [map_zero, toDual_zero]
    have ht2 : (f.hom (if h : 0 < k.1 then pureP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 Alg.bE1 else 0)).toDual Alg.bB0 =
        if h : 0 < k.1 then (f.hom (genP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩))).toDual Alg.bF1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE1_mul_bB0, bB0_mul_bA1]
      · rw [map_zero, toDual_zero]
    have ht3 : (f.hom (if h : k.1 < 2 * m + 1 then pureP (2 * m) (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0)).toDual Alg.bB0 =
        if h : k.1 < 2 * m + 1 then -(f.hom (genP (2 * m) (.phi0 ⟨k.1, h⟩))).toDual Alg.bF0 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, neg_mul, bA0_mul_bB0, neg_mul, bF0_mul_bE0, map_neg]
      · rw [map_zero, toDual_zero]
    have ht4 : (f.hom (if h : 0 < k.1 then pureP (2 * m) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 ((m : ℚ) • Alg.bA0 - Alg.bA1) else 0)).toDual Alg.bB0 =
        if h : 0 < k.1 then (m : ℚ) * (f.hom (genP (2 * m) (.phi0 ⟨k.1 - 1, by omega⟩))).toDual Alg.bF0 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [sub_mul, smul_mul_assoc, bA0_mul_bB0, bA1_mul_bB0, sub_zero, bF0_mul_bE0, map_smul, smul_eq_mul]
      · rw [map_zero, toDual_zero]
    rw [ht1, ht2, ht3, ht4]; split_ifs <;> ring
  · -- W1: eval at bB1
    funext k
    dsimp only [homDualEquivOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dualDiffEvenSub_apply_W1, precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hev, hodd, hdiv, ↓reduceIte, map_add, toDual_add, vIdem_1]
    have ht1 : (f.hom (if h : k.1 < 2 * m + 1 then pureP (2 * m) (.phi1 ⟨k.1, h⟩) Alg.bA0 Alg.bE1 else 0)).toDual Alg.bB1 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE1_mul_bB1, bB1_mul_bA0, map_zero]
      · rw [map_zero, toDual_zero]
    have ht2 : (f.hom (if h : 0 < k.1 then pureP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 Alg.bE1 else 0)).toDual Alg.bB1 =
        if h : 0 < k.1 then (f.hom (genP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩))).toDual Alg.bF1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE1_mul_bB1, bB1_mul_bA1]
      · rw [map_zero, toDual_zero]
    have ht3 : (f.hom (if h : k.1 < 2 * m + 1 then pureP (2 * m) (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bA0) else 0)).toDual Alg.bB1 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, neg_mul, bA0_mul_bB1, neg_zero, zero_mul, map_zero]
      · rw [map_zero, toDual_zero]
    have ht4 : (f.hom (if h : 0 < k.1 then pureP (2 * m) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 ((m : ℚ) • Alg.bA0 - Alg.bA1) else 0)).toDual Alg.bB1 =
        if h : 0 < k.1 then -(f.hom (genP (2 * m) (.phi0 ⟨k.1 - 1, by omega⟩))).toDual Alg.bF0 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [sub_mul, smul_mul_assoc, bA0_mul_bB1, bA1_mul_bB1, smul_zero, zero_sub,
          neg_mul, bF0_mul_bE0, map_neg]
      · rw [map_zero, toDual_zero]
    rw [ht1, ht2, ht3, ht4]; split_ifs <;> ring
  · -- Z0: eval at bA0
    funext k
    dsimp only [homDualEquivOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dualDiffEvenSub_apply_Z0, precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hev, hodd, hdiv, ↓reduceIte, map_add, map_sum, toDual_add, toDual_sum, vIdem_0]
    have hsumL :
        ∑ j : Fin (2 * m + 1),
          ((f.hom (if 0 < k.1 then shiftC (2 * m) j.1 (k.1 - 1) • pureP (2 * m) (.phi0 j) Alg.bB0 Alg.bE0 else 0)).toDual Alg.bA0 +
           (f.hom ((-shiftC (2 * m) j.1 k.1) • pureP (2 * m) (.phi0 j) Alg.bB1 Alg.bE0)).toDual Alg.bA0) =
        if h : 0 < k.1 then
          shiftOp (2 * m) (fun j => (f.hom (genP (2 * m) (.phi0 j))).toDual Alg.bF0) ⟨k.1 - 1, by omega⟩
        else 0 := by
      have ht : ∀ j : Fin (2 * m + 1),
          (f.hom (if 0 < k.1 then shiftC (2 * m) j.1 (k.1 - 1) • pureP (2 * m) (.phi0 j) Alg.bB0 Alg.bE0 else 0)).toDual Alg.bA0 +
          (f.hom ((-shiftC (2 * m) j.1 k.1) • pureP (2 * m) (.phi0 j) Alg.bB1 Alg.bE0)).toDual Alg.bA0 =
          if 0 < k.1 then shiftC (2 * m) j.1 (k.1 - 1) * (f.hom (genP (2 * m) (.phi0 j))).toDual Alg.bF0 else 0 := by
        intro j
        have h2 : (f.hom ((-shiftC (2 * m) j.1 k.1) • pureP (2 * m) (.phi0 j) Alg.bB1 Alg.bE0)).toDual Alg.bA0 = 0 := by
          rw [hom_q_smul_dual, hom_pureP_dual, bE0_mul_bA0, bA0_mul_bB1, map_zero, mul_zero]
        rw [h2, add_zero]
        split_ifs with h
        · rw [hom_q_smul_dual, hom_pureP_dual, bE0_mul_bA0, bA0_mul_bB0]
        · rw [map_zero, toDual_zero]
      simp_rw [ht]
      by_cases h : 0 < k.1
      · simp only [h, ↓reduceIte, ↓reduceDIte]; rfl
      · simp [h]
    have hr1 : (f.hom (if h : k.1 < 2 * m + 1 then pureP (2 * m) (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0)).toDual Alg.bA0 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bB1_mul_bA0, zero_mul, map_zero]
      · rw [map_zero, toDual_zero]
    have hr2 : (f.hom (if h : 0 < k.1 then pureP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - (m : ℚ) • Alg.bB1) else 0)).toDual Alg.bA0 =
        if h : 0 < k.1 then -(f.hom (genP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩))).toDual Alg.bF1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [sub_mul, neg_mul, smul_mul_assoc, bB0_mul_bA0, bB1_mul_bA0, smul_zero, sub_zero,
          bF1_mul_bE1, map_neg]
      · rw [map_zero, toDual_zero]
    rw [hsumL, hr1, hr2]; split_ifs <;> ring
  · -- Z1: eval at bA1
    funext k
    dsimp only [homDualEquivOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dualDiffEvenSub_apply_Z1, precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hev, hodd, hdiv, ↓reduceIte, map_add, map_sum, toDual_add, toDual_sum, vIdem_0]
    have hsumL :
        ∑ j : Fin (2 * m + 1),
          ((f.hom (if 0 < k.1 then shiftC (2 * m) j.1 (k.1 - 1) • pureP (2 * m) (.phi0 j) Alg.bB0 Alg.bE0 else 0)).toDual Alg.bA1 +
           (f.hom ((-shiftC (2 * m) j.1 k.1) • pureP (2 * m) (.phi0 j) Alg.bB1 Alg.bE0)).toDual Alg.bA1) =
        if h : k.1 < 2 * m + 1 then
          -shiftOp (2 * m) (fun j => (f.hom (genP (2 * m) (.phi0 j))).toDual Alg.bF0) ⟨k.1, h⟩
        else 0 := by
      have ht : ∀ j : Fin (2 * m + 1),
          (f.hom (if 0 < k.1 then shiftC (2 * m) j.1 (k.1 - 1) • pureP (2 * m) (.phi0 j) Alg.bB0 Alg.bE0 else 0)).toDual Alg.bA1 +
          (f.hom ((-shiftC (2 * m) j.1 k.1) • pureP (2 * m) (.phi0 j) Alg.bB1 Alg.bE0)).toDual Alg.bA1 =
          -(shiftC (2 * m) j.1 k.1 * (f.hom (genP (2 * m) (.phi0 j))).toDual Alg.bF0) := by
        intro j
        have h1 : (f.hom (if 0 < k.1 then shiftC (2 * m) j.1 (k.1 - 1) • pureP (2 * m) (.phi0 j) Alg.bB0 Alg.bE0 else 0)).toDual Alg.bA1 = 0 := by
          split_ifs with h
          · rw [hom_q_smul_dual, hom_pureP_dual, bE0_mul_bA1, bA1_mul_bB0, map_zero, mul_zero]
          · rw [map_zero, toDual_zero]
        rw [h1, zero_add, hom_q_smul_dual, hom_pureP_dual, bE0_mul_bA1, bA1_mul_bB1, neg_mul]
      simp_rw [ht, Finset.sum_neg_distrib]
      rw [sum_shiftC_eq]
      split_ifs <;> ring
    have hr1 : (f.hom (if h : k.1 < 2 * m + 1 then pureP (2 * m) (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bB1 else 0)).toDual Alg.bA1 =
        if h : k.1 < 2 * m + 1 then (f.hom (genP (2 * m) (.phi1 ⟨k.1, h⟩))).toDual Alg.bF1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bB1_mul_bA1, bF1_mul_bE1]
      · rw [map_zero, toDual_zero]
    have hr2 : (f.hom (if h : 0 < k.1 then pureP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-Alg.bB0 - (m : ℚ) • Alg.bB1) else 0)).toDual Alg.bA1 =
        if h : 0 < k.1 then -((m + 1 : ℕ) : ℚ) * (f.hom (genP (2 * m) (.phi1 ⟨k.1 - 1, by omega⟩))).toDual Alg.bF1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [sub_mul, neg_mul, smul_mul_assoc, bB0_mul_bA1, bB1_mul_bA1, bF1_mul_bE1,
          map_sub, map_neg, map_smul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      · rw [map_zero, toDual_zero]
    rw [hsumL, hr1, hr2]; split_ifs <;> ring

def dualDiff0 : DualV0 →ₗ[ℚ] DualVOdd 0 where
  toFun v := dualDiffEvenSub 0 (fun _ => v.2.1, fun _ => v.2.2)
  map_add' x y := by
    change dualDiffEvenSub 0 ((fun _ => x.2.1, fun _ => x.2.2) + (fun _ => y.2.1, fun _ => y.2.2)) = _
    rw [map_add]
  map_smul' r x := by
    change dualDiffEvenSub 0 (r • (fun _ => x.2.1, fun _ => x.2.2)) = _
    rw [map_smul]; rfl

lemma finrank_range_dual_0 :
    Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor 0))) = 2 := by
  have hconj : ∀ f : PObj 0 ⟶ DualObj,
      homDualEquivOdd 0 (precompHom (R := ℚ) (Y := DualObj) (d_mor 0) f) =
        dualDiff0 (homDualEquiv0 f) := by
    intro f
    rw [homDual_precomp_even_formula 0 f]
    dsimp [dualDiff0, homDualEquiv0]
    congr 1; apply Prod.ext <;> (funext j; have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj; rfl)
  rw [finrank_range_conj homDualEquiv0 (homDualEquivOdd 0) _ dualDiff0 hconj]
  let E : (ℚ × ℚ) ≃ₗ[ℚ] ((Fin 1 → ℚ) × (Fin 1 → ℚ)) :=
    { toFun := fun p => (fun _ => p.1, fun _ => p.2)
      invFun := fun q => (q.1 0, q.2 0)
      left_inv := fun _ => rfl
      right_inv := fun q => by
        apply Prod.ext <;> (funext j; have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj; rfl)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [finrank_range_of_comp_snd dualDiff0 (dualDiffEvenSub 0 ∘ₗ E.toLinearMap) (fun _ _ => rfl)]
  rw [finrank_range_of_injective (dualDiffEvenSub 0 ∘ₗ E.toLinearMap)
    ((dualDiffEvenSub_injective 0).comp E.injective)]
  simp only [Module.finrank_prod, Module.finrank_self]

def dualDiffEven (m : ℕ) : DualVEven m →ₗ[ℚ] DualVOdd (m + 1) where
  toFun v := dualDiffEvenSub (m + 1) v.2
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

lemma finrank_range_dual_even (m : ℕ) :
    Module.finrank ℚ
      (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m + 2)))) =
      4 * m + 6 := by
  have hconj : ∀ f : PObj (2 * m + 2) ⟶ DualObj,
      homDualEquivOdd (m + 1)
        (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m + 2)) f) =
        dualDiffEven m (homDualEquivEven m f) := by
    intro f
    exact homDual_precomp_even_formula (m + 1) f
  trans Module.finrank ℚ (LinearMap.range (dualDiffEven m))
  · exact finrank_range_conj (homDualEquivEven m) (homDualEquivOdd (m + 1)) _ (dualDiffEven m) hconj
  rw [finrank_range_of_comp_snd (dualDiffEven m) (dualDiffEvenSub (m + 1)) (fun _ _ => rfl)]
  rw [finrank_range_of_injective (dualDiffEvenSub (m + 1)) (dualDiffEvenSub_injective (m + 1))]
  simp only [Module.finrank_prod, Module.finrank_fin_fun]
  omega

/-! #### Rank of `d_dual^{2m+1} : Hom(P_{2m+1}, D(A)) → Hom(P_{2m+2}, D(A))` -/

def dualDiffOddSub (m : ℕ) :
    DualVOdd m →ₗ[ℚ] ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) where
  toFun v :=
    let W0 := v.1
    let W1 := v.2.1
    let Z0 := v.2.2.1
    let Z1 := v.2.2.2
    let H0 : Fin (2 * m + 3) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 2 then Z0 ⟨k.1, h⟩ - W1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then Z1 ⟨k.1 - 1, by omega⟩ + W0 ⟨k.1 - 1, by omega⟩ +
        (m : ℚ) * W1 ⟨k.1 - 1, by omega⟩ else 0)
    let H1 : Fin (2 * m + 3) → ℚ := fun k =>
      (if h : k.1 < 2 * m + 2 then Z0 ⟨k.1, h⟩ - shiftOp (2 * m + 1) W1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then Z1 ⟨k.1 - 1, by omega⟩ - ((m + 1 : ℕ) : ℚ) * Z0 ⟨k.1 - 1, by omega⟩ +
        shiftOp (2 * m + 1) W0 ⟨k.1 - 1, by omega⟩ else 0)
    (H0, H1)
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;>
      (funext k; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; split_ifs <;> ring)
  map_smul' r x := by
    refine Prod.ext ?_ ?_ <;>
      (funext k; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, map_smul]; split_ifs <;> ring)

lemma dualDiffOddSub_apply_H0 (m : ℕ) (v : DualVOdd m) (k : Fin (2 * m + 3)) :
    (dualDiffOddSub m v).1 k =
      (if h : k.1 < 2 * m + 2 then v.2.2.1 ⟨k.1, h⟩ - v.2.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then v.2.2.2 ⟨k.1 - 1, by omega⟩ + v.1 ⟨k.1 - 1, by omega⟩ +
        (m : ℚ) * v.2.1 ⟨k.1 - 1, by omega⟩ else 0) := rfl

lemma dualDiffOddSub_apply_H1 (m : ℕ) (v : DualVOdd m) (k : Fin (2 * m + 3)) :
    (dualDiffOddSub m v).2 k =
      (if h : k.1 < 2 * m + 2 then v.2.2.1 ⟨k.1, h⟩ - shiftOp (2 * m + 1) v.2.1 ⟨k.1, h⟩ else 0) +
      (if h : 0 < k.1 then v.2.2.2 ⟨k.1 - 1, by omega⟩ - ((m + 1 : ℕ) : ℚ) * v.2.2.1 ⟨k.1 - 1, by omega⟩ +
        shiftOp (2 * m + 1) v.1 ⟨k.1 - 1, by omega⟩ else 0) := rfl

def dualDiffOdd (m : ℕ) : DualVOdd m →ₗ[ℚ] DualVEven m where
  toFun v := (dualDiffOddSub m v, 0)
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

lemma homDual_precomp_odd (m : ℕ) (f : PObj (2 * m + 1) ⟶ DualObj) :
    homDualEquivEven m
      (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m + 1)) f) =
      dualDiffOdd m (homDualEquivOdd m f) := by
  have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
  have hev : (2 * m + 2) % 2 = 0 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · -- H0: eval at bE0
    funext k
    dsimp only [homDualEquivEven, homDualEquivOdd, dualDiffOdd,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dualDiffOddSub_apply_H0, precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hodd, hev, hdiv, ↓reduceIte, map_add, toDual_add, vIdem_0]
    have ht1 : (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi1 ⟨k.1, h⟩) Alg.bA0 Alg.bE0 else 0)).toDual Alg.bE0 =
        if h : k.1 < 2 * m + 2 then (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1, h⟩))).toDual Alg.bA0 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE0_mul_bE0, bE0_mul_bA0]
      · rw [map_zero, toDual_zero]
    have ht2 : (f.hom (if h : 0 < k.1 then pureP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 Alg.bE0 else 0)).toDual Alg.bE0 =
        if h : 0 < k.1 then (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩))).toDual Alg.bA1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE0_mul_bE0, bE0_mul_bA1]
      · rw [map_zero, toDual_zero]
    have ht3 : (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0)).toDual Alg.bE0 =
        if h : k.1 < 2 * m + 2 then -(f.hom (genP (2 * m + 1) (.phi0 ⟨k.1, h⟩))).toDual Alg.bB1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, neg_mul, bB1_mul_bE0, neg_mul, bB1_mul_bE0, map_neg]
      · rw [map_zero, toDual_zero]
    have ht4 : (f.hom (if h : 0 < k.1 then pureP (2 * m + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + (m : ℚ) • Alg.bB1) else 0)).toDual Alg.bE0 =
        if h : 0 < k.1 then (f.hom (genP (2 * m + 1) (.phi0 ⟨k.1 - 1, by omega⟩))).toDual Alg.bB0 +
          (m : ℚ) * (f.hom (genP (2 * m + 1) (.phi0 ⟨k.1 - 1, by omega⟩))).toDual Alg.bB1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [add_mul, smul_mul_assoc, bB0_mul_bE0, bB1_mul_bE0, map_add, map_smul, smul_eq_mul]
      · rw [map_zero, toDual_zero]
    rw [ht1, ht2, ht3, ht4]; split_ifs <;> ring
  · -- H1: eval at bE1
    funext k
    dsimp only [homDualEquivEven, homDualEquivOdd, dualDiffOdd,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dualDiffOddSub_apply_H1, precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hodd, hev, hdiv, ↓reduceIte, map_add, map_sum, toDual_add, toDual_sum, vIdem_1]
    have hsumL :
        ∑ j : Fin (2 * m + 2),
          ((f.hom (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) • pureP (2 * m + 1) (.phi0 j) Alg.bB0 Alg.bE1 else 0)).toDual Alg.bE1 +
           (f.hom ((-shiftC (2 * m + 1) j.1 k.1) • pureP (2 * m + 1) (.phi0 j) Alg.bB1 Alg.bE1)).toDual Alg.bE1) =
        (if h : 0 < k.1 then
          shiftOp (2 * m + 1) (fun j => (f.hom (genP (2 * m + 1) (.phi0 j))).toDual Alg.bB0) ⟨k.1 - 1, by omega⟩
        else 0) +
        (if h : k.1 < 2 * m + 2 then
          -shiftOp (2 * m + 1) (fun j => (f.hom (genP (2 * m + 1) (.phi0 j))).toDual Alg.bB1) ⟨k.1, h⟩
        else 0) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · have ht : ∀ j : Fin (2 * m + 2),
            (f.hom (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) • pureP (2 * m + 1) (.phi0 j) Alg.bB0 Alg.bE1 else 0)).toDual Alg.bE1 =
            if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) * (f.hom (genP (2 * m + 1) (.phi0 j))).toDual Alg.bB0 else 0 := by
          intro j; split_ifs with h
          · rw [hom_q_smul_dual, hom_pureP_dual, bE1_mul_bE1, bE1_mul_bB0]
          · rw [map_zero, toDual_zero]
        simp_rw [ht]
        by_cases h : 0 < k.1
        · simp only [h, ↓reduceIte, ↓reduceDIte]; rfl
        · simp [h]
      · have ht : ∀ j : Fin (2 * m + 2),
            (f.hom ((-shiftC (2 * m + 1) j.1 k.1) • pureP (2 * m + 1) (.phi0 j) Alg.bB1 Alg.bE1)).toDual Alg.bE1 =
            -(shiftC (2 * m + 1) j.1 k.1 * (f.hom (genP (2 * m + 1) (.phi0 j))).toDual Alg.bB1) := by
          intro j
          rw [hom_q_smul_dual, hom_pureP_dual, bE1_mul_bE1, bE1_mul_bB1, neg_mul]
        simp_rw [ht, Finset.sum_neg_distrib]
        rw [sum_shiftC_eq]
        split_ifs <;> ring
    have hr1 : (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0)).toDual Alg.bE1 =
        if h : k.1 < 2 * m + 2 then (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1, h⟩))).toDual Alg.bA0 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bA0_mul_bE1, bA0_mul_bE1]
      · rw [map_zero, toDual_zero]
    have hr2 : (f.hom (if h : 0 < k.1 then pureP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((m + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0)).toDual Alg.bE1 =
        if h : 0 < k.1 then -((m + 1 : ℕ) : ℚ) * (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩))).toDual Alg.bA0 +
          (f.hom (genP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩))).toDual Alg.bA1 else 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [add_mul, neg_mul, smul_mul_assoc, bA0_mul_bE1, bA1_mul_bE1, map_add, map_neg,
          map_smul, smul_eq_mul]
      · rw [map_zero, toDual_zero]
    rw [hsumL, hr1, hr2]; split_ifs <;> ring
  · -- S0: eval at bF0 is 0
    funext k
    dsimp only [homDualEquivEven, dualDiffOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hodd, hev, hdiv, ↓reduceIte, map_add, toDual_add, vIdem_0]
    have h1 : (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi1 ⟨k.1, h⟩) Alg.bA0 Alg.bE0 else 0)).toDual Alg.bF0 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE0_mul_bF0, bF0_mul_bA0, map_zero]
      · rw [map_zero, toDual_zero]
    have h2 : (f.hom (if h : 0 < k.1 then pureP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bA1 Alg.bE0 else 0)).toDual Alg.bF0 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bE0_mul_bF0, bF0_mul_bA1, map_zero]
      · rw [map_zero, toDual_zero]
    have h3 : (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi0 ⟨k.1, h⟩) Alg.bE0 (-Alg.bB1) else 0)).toDual Alg.bF0 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, neg_mul, bB1_mul_bF0, neg_zero, zero_mul, map_zero]
      · rw [map_zero, toDual_zero]
    have h4 : (f.hom (if h : 0 < k.1 then pureP (2 * m + 1) (.phi0 ⟨k.1 - 1, by omega⟩) Alg.bE0 (Alg.bB0 + (m : ℚ) • Alg.bB1) else 0)).toDual Alg.bF0 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [add_mul, smul_mul_assoc, bB0_mul_bF0, bB1_mul_bF0, smul_zero, add_zero, zero_mul, map_zero]
      · rw [map_zero, toDual_zero]
    rw [h1, h2, h3, h4]; ring
  · -- S1: eval at bF1 is 0
    funext k
    dsimp only [homDualEquivEven, dualDiffOdd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [precomp_d_mor_gen]
    dsimp [dL_gen, dR_gen, tgtGen]
    simp only [hodd, hev, hdiv, ↓reduceIte, map_add, map_sum, toDual_add, toDual_sum, vIdem_1]
    have hL :
        ∑ j : Fin (2 * m + 2),
          ((f.hom (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) • pureP (2 * m + 1) (.phi0 j) Alg.bB0 Alg.bE1 else 0)).toDual Alg.bF1 +
           (f.hom ((-shiftC (2 * m + 1) j.1 k.1) • pureP (2 * m + 1) (.phi0 j) Alg.bB1 Alg.bE1)).toDual Alg.bF1) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : (f.hom (if 0 < k.1 then shiftC (2 * m + 1) j.1 (k.1 - 1) • pureP (2 * m + 1) (.phi0 j) Alg.bB0 Alg.bE1 else 0)).toDual Alg.bF1 = 0 := by
        split_ifs with h
        · rw [hom_q_smul_dual, hom_pureP_dual, bE1_mul_bF1, bF1_mul_bB0, map_zero, mul_zero]
        · rw [map_zero, toDual_zero]
      have h2 : (f.hom ((-shiftC (2 * m + 1) j.1 k.1) • pureP (2 * m + 1) (.phi0 j) Alg.bB1 Alg.bE1)).toDual Alg.bF1 = 0 := by
        rw [hom_q_smul_dual, hom_pureP_dual, bE1_mul_bF1, bF1_mul_bB1, map_zero, mul_zero]
      rw [h1, h2, add_zero]
    have hr1 : (f.hom (if h : k.1 < 2 * m + 2 then pureP (2 * m + 1) (.phi1 ⟨k.1, h⟩) Alg.bE1 Alg.bA0 else 0)).toDual Alg.bF1 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual, bA0_mul_bF1, zero_mul, map_zero]
      · rw [map_zero, toDual_zero]
    have hr2 : (f.hom (if h : 0 < k.1 then pureP (2 * m + 1) (.phi1 ⟨k.1 - 1, by omega⟩) Alg.bE1 (-(((m + 1 : ℕ) : ℚ) • Alg.bA0) + Alg.bA1) else 0)).toDual Alg.bF1 = 0 := by
      split_ifs with h
      · rw [hom_pureP_dual]
        simp only [add_mul, neg_mul, smul_mul_assoc, bA0_mul_bF1, bA1_mul_bF1, smul_zero, neg_zero, add_zero, zero_mul, map_zero]
      · rw [map_zero, toDual_zero]
    rw [hL, hr1, hr2]; ring

def dualObsOdd (m : ℕ) :
    ((Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) →ₗ[ℚ] (ℚ × ℚ) where
  toFun y :=
    let H0 := y.1
    let H1 := y.2
    (H0 0 - H1 0,
     (H0 ⟨1, by omega⟩ - H1 ⟨1, by omega⟩) - ((m + 1 : ℕ) : ℚ) * H0 0)
  map_add' x y := by ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> ring
  map_smul' r x := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

lemma dualObsOdd_fst (m : ℕ) (y : (Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) :
    (dualObsOdd m y).1 = y.1 0 - y.2 0 := rfl

lemma dualObsOdd_snd (m : ℕ) (y : (Fin (2 * m + 3) → ℚ) × (Fin (2 * m + 3) → ℚ)) :
    (dualObsOdd m y).2 = (y.1 ⟨1, by omega⟩ - y.2 ⟨1, by omega⟩) - ((m + 1 : ℕ) : ℚ) * y.1 0 := rfl

lemma dualObsOdd_comp_sub (m : ℕ) (v : DualVOdd m) :
    dualObsOdd m (dualDiffOddSub m v) = 0 := by
  have hlt0 : (0 : ℕ) < 2 * m + 2 := by omega
  have hlt1 : (1 : ℕ) < 2 * m + 2 := by omega
  have hpos1 : (0 : ℕ) < 1 := Nat.zero_lt_one
  have hd1 : 1 ≤ 2 * m + 1 := by omega
  have hs0_w1 := shiftOp_zero (2 * m + 1) v.2.1
  have hs0_w0 := shiftOp_zero (2 * m + 1) v.1
  have hs1_w1 := shiftOp_one (2 * m + 1) hd1 v.2.1
  apply Prod.ext
  · rw [dualObsOdd_fst, dualDiffOddSub_apply_H0, dualDiffOddSub_apply_H1]
    simp only [Fin.val_zero, hlt0, ↓reduceDIte, lt_irrefl, add_zero]
    change (v.2.2.1 0 - v.2.1 0) - (v.2.2.1 0 - shiftOp (2 * m + 1) v.2.1 0) = 0
    rw [hs0_w1]; ring
  · rw [dualObsOdd_snd, dualDiffOddSub_apply_H0, dualDiffOddSub_apply_H1, dualDiffOddSub_apply_H0]
    simp only [Fin.val_zero, hlt0, hlt1, hpos1, ↓reduceDIte, lt_irrefl, add_zero, Nat.sub_self]
    change ((v.2.2.1 ⟨1, hlt1⟩ - v.2.1 ⟨1, hlt1⟩ +
        (v.2.2.2 0 + v.1 0 + (m : ℚ) * v.2.1 0)) -
      (v.2.2.1 ⟨1, hlt1⟩ - shiftOp (2 * m + 1) v.2.1 ⟨1, hlt1⟩ +
        (v.2.2.2 0 - ((m + 1 : ℕ) : ℚ) * v.2.2.1 0 + shiftOp (2 * m + 1) v.1 0))) -
      ((m + 1 : ℕ) : ℚ) * (v.2.2.1 0 - v.2.1 0) = 0
    rw [hs0_w0, hs1_w1]; push_cast; ring

lemma dualDiffOddSub_range_eq_ker (m : ℕ) :
    LinearMap.range (dualDiffOddSub m) = LinearMap.ker (dualObsOdd m) := by
  ext ⟨H0, H1⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, hv⟩; rw [← hv]; exact dualObsOdd_comp_sub m v
  · intro hker
    have hobs1 : H0 0 - H1 0 = 0 := congrArg Prod.fst hker
    have hobs2 : (H0 ⟨1, by omega⟩ - H1 ⟨1, by omega⟩) - ((m + 1 : ℕ) : ℚ) * H0 0 = 0 :=
      congrArg Prod.snd hker
    let Z0 : Fin (2 * m + 2) → ℚ := fun j => if j.1 = 0 then H0 0 else 0
    let target : Fin (2 * m + 1) → ℚ := fun s => H0 s.succ.succ - H1 s.succ.succ
    obtain ⟨W0, hW0⟩ := diffOp_surjective (2 * m + 1) target
    let Z1 : Fin (2 * m + 2) → ℚ := fun r => H0 r.succ - W0 r
    refine ⟨(W0, 0, Z0, Z1), ?_⟩
    have hH0 : (dualDiffOddSub m (W0, 0, Z0, Z1)).1 = H0 := by
      funext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · rw [dualDiffOddSub_apply_H0]
        have hlt0 : (0 : ℕ) < 2 * m + 2 := by omega
        simp only [Fin.val_zero, hlt0, ↓reduceDIte, lt_irrefl, add_zero]
        change H0 0 - 0 = H0 0; ring
      · rw [dualDiffOddSub_apply_H0]
        have hpos : (0 : ℕ) < r.1 + 1 := Nat.succ_pos _
        simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel, Pi.zero_apply, sub_zero,
          mul_zero, add_zero, Fin.eta]
        have hz : (if h : r.1 + 1 < 2 * m + 2 then Z0 ⟨r.1 + 1, h⟩ else 0) = 0 := by
          split_ifs <;> simp [Z0]
        rw [hz, zero_add]
        change (H0 r.succ - W0 r) + W0 r = H0 r.succ; ring
    have hH1 : (dualDiffOddSub m (W0, 0, Z0, Z1)).2 = H1 := by
      funext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨r, rfl⟩
      · have hzero := congrArg Prod.fst (dualObsOdd_comp_sub m (W0, 0, Z0, Z1))
        rw [dualObsOdd_fst, hH0, Prod.fst_zero] at hzero
        linarith
      · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨s, rfl⟩
        · have hzero := congrArg Prod.snd (dualObsOdd_comp_sub m (W0, 0, Z0, Z1))
          rw [dualObsOdd_snd, hH0, Prod.snd_zero] at hzero
          change (dualDiffOddSub m (W0, 0, Z0, Z1)).2 ⟨1, by omega⟩ = H1 ⟨1, by omega⟩
          linarith
        · have hdiff : W0 s.succ - shiftOp (2 * m + 1) W0 s.succ = H0 s.succ.succ - H1 s.succ.succ :=
            congrFun hW0 s
          have hH0s : (dualDiffOddSub m (W0, 0, Z0, Z1)).1 s.succ.succ = H0 s.succ.succ :=
            congrFun hH0 s.succ.succ
          have hpos : (0 : ℕ) < s.1 + 1 + 1 := Nat.succ_pos _
          have hZ0s : Z0 s.succ = 0 := by simp [Z0]
          have hsub : (dualDiffOddSub m (W0, 0, Z0, Z1)).1 s.succ.succ -
              (dualDiffOddSub m (W0, 0, Z0, Z1)).2 s.succ.succ =
              H0 s.succ.succ - H1 s.succ.succ := by
            rw [dualDiffOddSub_apply_H0, dualDiffOddSub_apply_H1]
            simp only [Fin.val_succ, hpos, ↓reduceDIte, Nat.add_sub_cancel, map_zero, Pi.zero_apply]
            have hfin : (⟨s.1 + 1, by omega⟩ : Fin (2 * m + 2)) = s.succ := rfl
            rw [hfin, hZ0s]
            by_cases hlt : s.1 + 2 < 2 * m + 2
            · simp only [hlt, ↓reduceDIte]
              have hZ0ss : Z0 ⟨s.1 + 2, hlt⟩ = 0 := by simp [Z0]
              rw [hZ0ss]; linarith
            · simp only [hlt, ↓reduceDIte]; linarith
          rw [hH0s] at hsub
          linarith
    exact Prod.ext hH0 hH1

lemma dualObsOdd_surjective (m : ℕ) : Function.Surjective (dualObsOdd m) := by
  intro ⟨a, b⟩
  let H1 : Fin (2 * m + 3) → ℚ := fun k =>
    if k.1 = 0 then -a else if k.1 = 1 then -b else 0
  refine ⟨(0, H1), ?_⟩
  apply Prod.ext
  · rw [dualObsOdd_fst]; change 0 - H1 0 = a; dsimp [H1]; ring
  · rw [dualObsOdd_snd]; change (0 - H1 ⟨1, by omega⟩) - ((m + 1 : ℕ) : ℚ) * 0 = b; dsimp [H1]; ring

lemma finrank_range_dual_odd (m : ℕ) :
    Module.finrank ℚ
      (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m + 1)))) =
      4 * m + 4 := by
  rw [finrank_range_conj (homDualEquivOdd m) (homDualEquivEven m) _ (dualDiffOdd m) (homDual_precomp_odd m)]
  rw [finrank_range_snd_zero (dualDiffOdd m) (dualDiffOddSub m) (fun _ => rfl)]
  have h := finrank_range_of_eq_ker (dualDiffOddSub m) (dualObsOdd m)
    (dualDiffOddSub_range_eq_ker m) (dualObsOdd_surjective m)
  simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at h
  omega

lemma finrank_ext_dual (n : ℕ) :
    Module.finrank ℚ (Abelian.Ext DiagObj DualObj n) = if n = 0 then 3 else 2 := by
  have _ : ∀ k, FiniteDimensional ℚ (PObj k ⟶ DualObj) := finiteDimensional_homDual
  cases n with
  | zero =>
    have h := finrank_ext_zero (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε DualObj
    change Module.finrank ℚ (Abelian.Ext DiagObj DualObj 0) +
      Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor 0))) =
      Module.finrank ℚ (PObj 0 ⟶ DualObj) at h
    rw [finrank_range_dual_0, finrank_homDual_0] at h
    simp only [↓reduceIte]; omega
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    cases k with
    | zero =>
      have h := finrank_ext_succ (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
        d_comp_d exact_d_d DualObj 0
      change Module.finrank ℚ (Abelian.Ext DiagObj DualObj (0 + 1)) +
        Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor 0))) +
        Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * 0 + 1)))) =
        Module.finrank ℚ (PObj (2 * 0 + 1) ⟶ DualObj) at h
      rw [finrank_range_dual_0, finrank_range_dual_odd 0, finrank_homDual_odd 0] at h
      omega
    | succ r =>
      rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hn : m + m + 1 + 1 = (2 * m + 1) + 1 := by omega
        rw [hn]
        have h := finrank_ext_succ (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
          d_comp_d exact_d_d DualObj (2 * m + 1)
        change Module.finrank ℚ (Abelian.Ext DiagObj DualObj ((2 * m + 1) + 1)) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m + 1)))) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m + 2)))) =
          Module.finrank ℚ (PObj (2 * m + 2) ⟶ DualObj) at h
        rw [finrank_range_dual_odd m, finrank_range_dual_even m, finrank_homDual_even m] at h
        omega
      · have hn : 2 * m + 1 + 1 + 1 = (2 * m + 2) + 1 := by omega
        rw [hn]
        have h := finrank_ext_succ (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
          d_comp_d exact_d_d DualObj (2 * m + 2)
        change Module.finrank ℚ (Abelian.Ext DiagObj DualObj ((2 * m + 2) + 1)) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * m + 2)))) +
          Module.finrank ℚ (LinearMap.range (precompHom (R := ℚ) (Y := DualObj) (d_mor (2 * (m + 1) + 1)))) =
          Module.finrank ℚ (PObj (2 * (m + 1) + 1) ⟶ DualObj) at h
        rw [finrank_range_dual_even m, finrank_range_dual_odd (m + 1), finrank_homDual_odd (m + 1)] at h
        omega

lemma finiteDimensional_ext_dual (n : ℕ) : FiniteDimensional ℚ (Abelian.Ext DiagObj DualObj n) := by
  have _ : ∀ k, FiniteDimensional ℚ (PObj k ⟶ DualObj) := finiteDimensional_homDual
  cases n with
  | zero =>
    exact (extZeroEquivKer (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε DualObj).symm.finiteDimensional
  | succ k =>
    exact (extSuccEquivCohom (R := ℚ) PObj d_mor ε_mor d_zero_comp_ε exact_d0_ε
      d_comp_d exact_d_d DualObj k).symm.finiteDimensional

end HochschildHom

end OMA.MO379199

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379199.main) := by
  intro h
  have _ : ∀ n : ℕ, FiniteDimensional ℚ
      (CategoryTheory.Abelian.Ext (OMA.S_mo_379199.diagBimodule ℚ OMA.MO379199.Alg)
        (OMA.S_mo_379199.diagBimodule ℚ OMA.MO379199.Alg) n) :=
    OMA.MO379199.finiteDimensional_ext_alg
  have _ : ∀ n : ℕ, FiniteDimensional ℚ
      (CategoryTheory.Abelian.Ext (OMA.S_mo_379199.diagBimodule ℚ OMA.MO379199.Alg)
        (OMA.S_mo_379199.dualBimodule ℚ OMA.MO379199.Alg) n) :=
    OMA.MO379199.finiteDimensional_ext_dual
  have hiso : Nonempty (OMA.S_mo_379199.diagBimodule ℚ OMA.MO379199.Alg ≅
      OMA.S_mo_379199.dualBimodule ℚ OMA.MO379199.Alg) :=
    h ℚ OMA.MO379199.Alg OMA.MO379199.Alg.connected (fun n =>
      ⟨LinearEquiv.ofFinrankEq _ _ (by
        rw [OMA.MO379199.finrank_ext_alg n, OMA.MO379199.finrank_ext_dual n])⟩)
  exact OMA.MO379199.Alg.not_symmetric hiso
