/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Abomination81 (upstream commit 6c5a6d8638fa800f34c7c315c5e466de2dc9bfde).
Proof from @shubhamphal (PR #183818, commit a8db1b29f14f6f6d19b383f0c59be3d377b1c09b).
Source: https://github.com/shubhamphal/open-math-agents/blob/a8db1b29f14f6f6d19b383f0c59be3d377b1c09b/proofs/mo-289825.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_289825

/-!
# Disproof of MathOverflow 289825: Lifting Flat Modules over Ring Quotients

We disprove `OMA.S_mo_289825.main` across all universe pairs `(u, v)` by establishing an exact
lifting criterion for two-step syzygy differential modules along `A[x]/(x^3) ↠ A[x]/(x^2)` and
instantiating it over the countable-product Boolean ring `ℕ → ZMod 2`, where every module is flat
yet no maximal ideal containing the finitely supported sequences is projective.
-/

namespace Mathoverflow289825

open TensorProduct

universe u v w

/-- Extension of scalars from some flat module over the original ring gives the
prescribed module, up to linear isomorphism over the quotient ring. -/
def HasFlatLift (R : Type u) [CommRing R] (I : Ideal R)
    (N : Type v) [AddCommGroup N] [Module (R ⧸ I) N] : Prop :=
  ∃ (F : Type (max u v)) (_ : AddCommGroup F) (_ : Module R F),
    Module.Flat R F ∧ Nonempty (((R ⧸ I) ⊗[R] F) ≃ₗ[R ⧸ I] N)

/-! ### Part 1: Dual numbers `A[x]/(x^2)` and differential flat modules -/

/-- The dual-number ring `A[x]/(x^2)` on pairs `(c0, c1)` of elements of `A`. -/
structure DualRing (A : Type u) where
  c0 : A
  c1 : A

lemma DualRing.ext {A : Type u} {x y : DualRing A} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) :
    x = y := by
  cases x; cases y; cases h0; cases h1; rfl

namespace DualRing

variable {A : Type u} [CommRing A]

instance : Zero (DualRing A) := ⟨⟨0, 0⟩⟩
instance : One (DualRing A) := ⟨⟨1, 0⟩⟩
instance : Add (DualRing A) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance : Neg (DualRing A) := ⟨fun x => ⟨-x.c0, -x.c1⟩⟩
instance : Sub (DualRing A) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩
instance : Mul (DualRing A) :=
  ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0⟩⟩
instance : SMul ℕ (DualRing A) := ⟨fun n x => ⟨n • x.c0, n • x.c1⟩⟩
instance : SMul ℤ (DualRing A) := ⟨fun n x => ⟨n • x.c0, n • x.c1⟩⟩

@[simp] lemma zero_c0 : (0 : DualRing A).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : DualRing A).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : DualRing A).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : DualRing A).c1 = 0 := rfl
@[simp] lemma add_c0 (x y : DualRing A) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : DualRing A) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma neg_c0 (x : DualRing A) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : DualRing A) : (-x).c1 = -x.c1 := rfl
@[simp] lemma sub_c0 (x y : DualRing A) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : DualRing A) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma mul_c0 (x y : DualRing A) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : DualRing A) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl

instance : AddCommGroup (DualRing A) where
  add_assoc x y z := by apply ext <;> apply add_assoc
  zero_add x := by apply ext <;> apply zero_add
  add_zero x := by apply ext <;> apply add_zero
  add_comm x y := by apply ext <;> apply add_comm
  neg_add_cancel x := by apply ext <;> apply neg_add_cancel
  sub_eq_add_neg x y := by apply ext <;> apply sub_eq_add_neg
  nsmul n x := n • x
  nsmul_zero x := by apply ext <;> apply zero_nsmul
  nsmul_succ n x := by apply ext <;> apply succ_nsmul
  zsmul n x := n • x
  zsmul_zero' x := by apply ext <;> apply zero_zsmul
  zsmul_succ' n x := by apply ext <;> apply SubNegMonoid.zsmul_succ'
  zsmul_neg' n x := by apply ext <;> apply SubNegMonoid.zsmul_neg'

instance : CommRing (DualRing A) where
  __ := (inferInstance : AddCommGroup (DualRing A))
  left_distrib x y z := by
    apply DualRing.ext
    · exact mul_add x.c0 y.c0 z.c0
    · simp only [mul_c1, add_c0, add_c1, mul_add]
      abel
  right_distrib x y z := by
    apply DualRing.ext
    · exact add_mul x.c0 y.c0 z.c0
    · simp only [mul_c1, add_c0, add_c1, add_mul]
      abel
  zero_mul x := by apply ext <;> simp
  mul_zero x := by apply ext <;> simp
  mul_assoc x y z := by
    apply DualRing.ext
    · exact mul_assoc x.c0 y.c0 z.c0
    · simp only [mul_c0, mul_c1, mul_add, add_mul, mul_assoc]
      abel
  one_mul x := by apply ext <;> simp
  mul_one x := by apply ext <;> simp
  mul_comm x y := by
    apply DualRing.ext
    · exact mul_comm x.c0 y.c0
    · simp only [mul_c1, mul_comm, add_comm]

/-- Constant embedding `A →+* DualRing A`. -/
def ofConst : A →+* DualRing A where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by apply ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply ext <;> simp

/-- Augmentation `DualRing A →+* A` sending the dual generator to `0`. -/
def fstHom : DualRing A →+* A where
  toFun s := s.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The square-zero generator `eps = (0, 1)`. -/
def eps (A : Type u) [CommRing A] : DualRing A := ⟨0, 1⟩

@[simp] lemma eps_c0 : (eps A).c0 = 0 := rfl
@[simp] lemma eps_c1 : (eps A).c1 = 1 := rfl

/-- Equip an `A`-module `N` carrying a square-zero endomorphism `D` with the induced
`DualRing A`-module structure `s • n = s.c0 • n + s.c1 • D n`. -/
abbrev mkModule {N : Type v} [AddCommGroup N] [Module A N]
    (D : N →ₗ[A] N) (hD : ∀ n, D (D n) = 0) : Module (DualRing A) N where
  smul s n := s.c0 • n + s.c1 • D n
  one_smul n := by
    change (1 : A) • n + (0 : A) • D n = n
    rw [one_smul, zero_smul, add_zero]
  mul_smul s t n := by
    change (s.c0 * t.c0) • n + (s.c0 * t.c1 + s.c1 * t.c0) • D n =
      s.c0 • (t.c0 • n + t.c1 • D n) + s.c1 • D (t.c0 • n + t.c1 • D n)
    simp only [map_add, map_smul, hD, smul_zero, add_zero, smul_add, add_smul, mul_smul]
    abel
  smul_zero s := by
    change s.c0 • (0 : N) + s.c1 • D 0 = 0
    rw [map_zero, smul_zero, smul_zero, add_zero]
  smul_add s m n := by
    change s.c0 • (m + n) + s.c1 • D (m + n) =
      (s.c0 • m + s.c1 • D m) + (s.c0 • n + s.c1 • D n)
    simp only [map_add, smul_add]
    abel
  add_smul s t n := by
    change (s.c0 + t.c0) • n + (s.c1 + t.c1) • D n =
      (s.c0 • n + s.c1 • D n) + (t.c0 • n + t.c1 • D n)
    simp only [add_smul]
    abel
  zero_smul n := by
    change (0 : A) • n + (0 : A) • D n = 0
    rw [zero_smul, zero_smul, add_zero]

/-- For an ideal `J` of `A` viewed as a `DualRing A`-module via `fstHom`, the canonical reduction
map `J ⊗[DualRing A] N →+ J ⊗[A] (N ⧸ range D)` is injective. -/
private lemma augTensor_injective {N : Type v} [AddCommGroup N] [Module A N]
    (D : N →ₗ[A] N) (hD : ∀ n, D (D n) = 0) (J : Ideal A) :
    letI : Module (DualRing A) N := mkModule D hD
    letI : Module (DualRing A) J := Module.compHom J (fstHom (A := A))
    ∃ fwd : (J ⊗[DualRing A] N) →+ (J ⊗[A] (N ⧸ LinearMap.range D)),
      (∀ (x : J) (n : N), fwd (x ⊗ₜ[DualRing A] n) = x ⊗ₜ[A] (LinearMap.range D).mkQ n) ∧
      Function.Injective fwd := by
  let _ : Module (DualRing A) N := mkModule D hD
  let _ : Module (DualRing A) J := Module.compHom J (fstHom (A := A))
  let Nim : Submodule A N := LinearMap.range D
  let Q := N ⧸ Nim
  let _ : Module (DualRing A) (J ⊗[A] Q) := Module.compHom (J ⊗[A] Q) (fstHom (A := A))
  let fwdBil : J →ₗ[DualRing A] N →ₗ[DualRing A] (J ⊗[A] Q) :=
    { toFun := fun x =>
        { toFun := fun n => x ⊗ₜ[A] Nim.mkQ n
          map_add' := fun n₁ n₂ => by rw [map_add, tmul_add]
          map_smul' := fun s n => by
            change x ⊗ₜ[A] Nim.mkQ (s.c0 • n + s.c1 • D n) = s.c0 • (x ⊗ₜ[A] Nim.mkQ n)
            have hmem : Nim.mkQ (D n) = 0 :=
              (Submodule.Quotient.mk_eq_zero Nim).mpr ⟨n, rfl⟩
            rw [map_add, map_smul, map_smul, hmem, smul_zero, add_zero, tmul_smul] }
      map_add' := fun x₁ x₂ => LinearMap.ext fun n => by simp [add_tmul]
      map_smul' := fun s x => LinearMap.ext fun n => by
        change (s.c0 • x) ⊗ₜ[A] Nim.mkQ n = s.c0 • (x ⊗ₜ[A] Nim.mkQ n)
        rw [smul_tmul, tmul_smul] }
  let fwd : (J ⊗[DualRing A] N) →+ (J ⊗[A] Q) := (TensorProduct.lift fwdBil).toAddMonoidHom
  let _ : Module A (J ⊗[DualRing A] N) :=
    Module.compHom (J ⊗[DualRing A] N) (ofConst (A := A))
  let bwdRow : J →ₗ[A] Q →ₗ[A] (J ⊗[DualRing A] N) :=
    { toFun := fun x =>
        Nim.liftQ
          { toFun := fun n => x ⊗ₜ[DualRing A] n
            map_add' := fun n₁ n₂ => tmul_add x n₁ n₂
            map_smul' := fun a n => by
              have hn : a • n = (ofConst a : DualRing A) • n := by
                change a • n = a • n + (0 : A) • D n
                simp
              change x ⊗ₜ[DualRing A] (a • n) = (ofConst a : DualRing A) • (x ⊗ₜ[DualRing A] n)
              rw [hn, tmul_smul] }
          (fun n hn => by
            rcases hn with ⟨m, rfl⟩
            have hm : D m = (eps A) • m := by
              change D m = (0 : A) • m + (1 : A) • D m
              simp
            change x ⊗ₜ[DualRing A] D m = 0
            rw [hm, ← smul_tmul (eps A) x m]
            have hx : (eps A) • x = 0 := by
              change (0 : A) • x = 0
              simp
            rw [hx, zero_tmul])
      map_add' := fun x₁ x₂ => by
        refine LinearMap.ext fun q => ?_
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective Nim q
        exact add_tmul x₁ x₂ n
      map_smul' := fun a x => by
        refine LinearMap.ext fun q => ?_
        obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective Nim q
        exact smul_tmul' (ofConst a) x n }
  let bwd : (J ⊗[A] Q) →+ (J ⊗[DualRing A] N) := (TensorProduct.lift bwdRow).toAddMonoidHom
  refine ⟨fwd, fun _ _ => rfl, ?_⟩
  have hret : ∀ z, bwd (fwd z) = z := fun z =>
    TensorProduct.induction_on z (by simp) (fun _ _ => rfl)
      (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  exact Function.LeftInverse.injective hret

/-- Flatness criterion over `DualRing A`: if `D^2 = 0`, `ker D ⊆ range D`, and `N ⧸ range D` is
flat over `A`, then `N` is flat over `DualRing A`. -/
theorem flat_mkModule {N : Type v} [AddCommGroup N] [Module A N]
    (D : N →ₗ[A] N) (hD : ∀ n, D (D n) = 0)
    (hexact : ∀ n, D n = 0 → n ∈ LinearMap.range D)
    (hflat : Module.Flat A (N ⧸ LinearMap.range D)) :
    @Module.Flat (DualRing A) N _ _ (mkModule D hD) := by
  let _ : Module (DualRing A) N := mkModule D hD
  let Nim : Submodule A N := LinearMap.range D
  let Q := N ⧸ Nim
  refine Module.Flat.iff_rTensor_injective'.mpr fun L => ?_
  let L0 : Ideal A :=
    { carrier := {a | ∃ b, (⟨a, b⟩ : DualRing A) ∈ L}
      add_mem' := by
        rintro a₁ a₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
        exact ⟨b₁ + b₂, L.add_mem h₁ h₂⟩
      zero_mem' := ⟨0, L.zero_mem⟩
      smul_mem' := by
        rintro c a ⟨b, h⟩
        have hm := L.mul_mem_left (ofConst c) h
        have heq : ofConst c * (⟨a, b⟩ : DualRing A) = ⟨c * a, c * b⟩ := by
          apply DualRing.ext <;> simp [ofConst]
        exact ⟨c * b, heq ▸ hm⟩ }
  let L1 : Ideal A :=
    { carrier := {b | (⟨0, b⟩ : DualRing A) ∈ L}
      add_mem' := fun {b₁ b₂} h₁ h₂ => by
        have ha := L.add_mem h₁ h₂
        have heq : (⟨0, b₁⟩ : DualRing A) + ⟨0, b₂⟩ = ⟨0, b₁ + b₂⟩ := by apply ext <;> simp
        change (⟨0, b₁ + b₂⟩ : DualRing A) ∈ L
        exact heq ▸ ha
      zero_mem' := L.zero_mem
      smul_mem' := fun c {b} h => by
        have hm := L.mul_mem_left (ofConst c) h
        have heq : ofConst c * (⟨0, b⟩ : DualRing A) = ⟨0, c * b⟩ := by
          apply DualRing.ext <;> simp [ofConst]
        change (⟨0, c * b⟩ : DualRing A) ∈ L
        exact heq ▸ hm }
  let _ : Module (DualRing A) L0 := Module.compHom L0 (fstHom (A := A))
  let _ : Module (DualRing A) L1 := Module.compHom L1 (fstHom (A := A))
  let f : L →ₗ[DualRing A] L0 :=
    { toFun := fun x => ⟨x.1.c0, x.1.c1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : L1 →ₗ[DualRing A] L :=
    { toFun := fun y => ⟨⟨0, y.1⟩, y.2⟩
      map_add' := fun _ _ => by apply Subtype.ext; apply DualRing.ext <;> simp
      map_smul' := fun s y => by
        apply Subtype.ext
        apply DualRing.ext
        · change (0 : A) = s.c0 * 0
          simp
        · change s.c0 * y.1 = s.c0 * y.1 + s.c1 * 0
          simp }
  have hf_surj : Function.Surjective f := by
    rintro ⟨a, b, h⟩
    exact ⟨⟨⟨a, b⟩, h⟩, rfl⟩
  have hgf_exact : Function.Exact g f := by
    rintro ⟨⟨a, b⟩, h⟩
    constructor
    · intro hfa
      have ha : a = 0 := congr_arg Subtype.val hfa
      subst ha
      exact ⟨⟨b, h⟩, rfl⟩
    · rintro ⟨⟨b', hb'⟩, heq⟩
      have ha : a = 0 := congr_arg (fun z : L => z.1.c0) heq.symm
      exact Subtype.ext ha
  have hrExact : Function.Exact (g.rTensor N) (f.rTensor N) :=
    rTensor_exact N hgf_exact hf_surj
  obtain ⟨fwd0, hfwd0, hfwd0_inj⟩ := augTensor_injective D hD L0
  obtain ⟨fwd1, hfwd1, hfwd1_inj⟩ := augTensor_injective D hD L1
  let barD : Q →ₗ[A] N :=
    Nim.liftQ D (fun n hn => by rcases hn with ⟨m, rfl⟩; exact hD m)
  have hbarD_inj : Function.Injective barD := by
    intro q₁ q₂ hq
    rw [← sub_eq_zero]
    have hq' : barD (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective Nim (q₁ - q₂)
    rw [← hn] at hq' ⊢
    exact (Submodule.Quotient.mk_eq_zero Nim).mpr (hexact n hq')
  let muL : (L ⊗[DualRing A] N) →+ N :=
    (TensorProduct.lid (DualRing A) N).toAddMonoidHom.comp (L.subtype.rTensor N).toAddMonoidHom
  have hcomp0 : ∀ z : L ⊗[DualRing A] N,
      Nim.mkQ (muL z) =
        (TensorProduct.lid A Q) ((L0.subtype.rTensor Q) (fwd0 (f.rTensor N z))) := fun z =>
    TensorProduct.induction_on z (by simp)
      (fun x n => by
        have hfx : fwd0 (f.rTensor N (x ⊗ₜ[DualRing A] n)) = (f x) ⊗ₜ[A] Nim.mkQ n :=
          hfwd0 (f x) n
        change Nim.mkQ ((TensorProduct.lid (DualRing A) N) (x.1 ⊗ₜ[DualRing A] n)) =
          (TensorProduct.lid A Q) ((L0.subtype.rTensor Q) (fwd0 (f.rTensor N (x ⊗ₜ[DualRing A] n))))
        rw [hfx, TensorProduct.lid_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype,
          TensorProduct.lid_tmul]
        change Nim.mkQ (x.1.c0 • n + x.1.c1 • D n) = x.1.c0 • Nim.mkQ n
        have hmem : Nim.mkQ (D n) = 0 := (Submodule.Quotient.mk_eq_zero Nim).mpr ⟨n, rfl⟩
        rw [map_add, map_smul, map_smul, hmem, smul_zero, add_zero])
      (fun z₁ z₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
  have hcomp1 : ∀ w : L1 ⊗[DualRing A] N,
      muL (g.rTensor N w) =
        barD ((TensorProduct.lid A Q) ((L1.subtype.rTensor Q) (fwd1 w))) := fun w =>
    TensorProduct.induction_on w (by simp)
      (fun y n => by
        change (TensorProduct.lid (DualRing A) N) ((g y).1 ⊗ₜ[DualRing A] n) =
          barD ((TensorProduct.lid A Q) ((L1.subtype.rTensor Q) (fwd1 (y ⊗ₜ[DualRing A] n))))
        rw [hfwd1 y n, TensorProduct.lid_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype,
          TensorProduct.lid_tmul]
        change (0 : A) • n + y.1 • D n = barD (y.1 • Nim.mkQ n)
        rw [zero_smul, zero_add, map_smul]
        rfl)
      (fun w₁ w₂ h₁ h₂ => by simp only [map_add, h₁, h₂])
  refine (injective_iff_map_eq_zero (L.subtype.rTensor N)).mpr fun u hu => ?_
  have hmu : muL u = 0 := by simp [muL, hu]
  have h0 : (TensorProduct.lid A Q) ((L0.subtype.rTensor Q) (fwd0 (f.rTensor N u))) = 0 := by
    rw [← hcomp0 u, hmu, map_zero]
  have hL0_inj : Function.Injective (L0.subtype.rTensor Q) :=
    Module.Flat.iff_rTensor_injective'.mp hflat L0
  have hfu : f.rTensor N u = 0 :=
    hfwd0_inj (by
      rw [map_zero]
      exact hL0_inj (by
        rw [map_zero]
        exact (TensorProduct.lid A Q).injective (by simpa using h0)))
  obtain ⟨v, rfl⟩ := (hrExact u).mp hfu
  have h1 : barD ((TensorProduct.lid A Q) ((L1.subtype.rTensor Q) (fwd1 v))) = 0 := by
    rw [← hcomp1 v, hmu]
  have hL1_inj : Function.Injective (L1.subtype.rTensor Q) :=
    Module.Flat.iff_rTensor_injective'.mp hflat L1
  have hv : v = 0 :=
    hfwd1_inj (by
      rw [map_zero]
      exact hL1_inj (by
        rw [map_zero]
        exact (TensorProduct.lid A Q).injective (by
          rw [map_zero]
          exact hbarD_inj (by simpa using h1))))
  rw [hv, map_zero]

end DualRing

/-! ### Part 2: Cubic truncated polynomials `A[x]/(x^3)` and the lifting obstruction -/

/-- The truncated polynomial ring `A[x]/(x^3)` on triples `(c0, c1, c2)` of elements of `A`. -/
structure TruncCubic (A : Type u) where
  c0 : A
  c1 : A
  c2 : A

lemma TruncCubic.ext {A : Type u} {x y : TruncCubic A}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; rfl

namespace TruncCubic

variable {A : Type u} [CommRing A]

instance : Zero (TruncCubic A) := ⟨⟨0, 0, 0⟩⟩
instance : One (TruncCubic A) := ⟨⟨1, 0, 0⟩⟩
instance : Add (TruncCubic A) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Neg (TruncCubic A) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance : Sub (TruncCubic A) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance : Mul (TruncCubic A) :=
  ⟨fun x y =>
    ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩⟩
instance : SMul ℕ (TruncCubic A) := ⟨fun n x => ⟨n • x.c0, n • x.c1, n • x.c2⟩⟩
instance : SMul ℤ (TruncCubic A) := ⟨fun n x => ⟨n • x.c0, n • x.c1, n • x.c2⟩⟩

@[simp] lemma zero_c0 : (0 : TruncCubic A).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : TruncCubic A).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : TruncCubic A).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : TruncCubic A).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : TruncCubic A).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : TruncCubic A).c2 = 0 := rfl
@[simp] lemma add_c0 (x y : TruncCubic A) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : TruncCubic A) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : TruncCubic A) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma neg_c0 (x : TruncCubic A) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : TruncCubic A) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : TruncCubic A) : (-x).c2 = -x.c2 := rfl
@[simp] lemma sub_c0 (x y : TruncCubic A) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : TruncCubic A) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : TruncCubic A) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma mul_c0 (x y : TruncCubic A) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : TruncCubic A) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] lemma mul_c2 (x y : TruncCubic A) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl

instance : AddCommGroup (TruncCubic A) where
  add_assoc x y z := by apply ext <;> apply add_assoc
  zero_add x := by apply ext <;> apply zero_add
  add_zero x := by apply ext <;> apply add_zero
  add_comm x y := by apply ext <;> apply add_comm
  neg_add_cancel x := by apply ext <;> apply neg_add_cancel
  sub_eq_add_neg x y := by apply ext <;> apply sub_eq_add_neg
  nsmul n x := n • x
  nsmul_zero x := by apply ext <;> apply zero_nsmul
  nsmul_succ n x := by apply ext <;> apply succ_nsmul
  zsmul n x := n • x
  zsmul_zero' x := by apply ext <;> apply zero_zsmul
  zsmul_succ' n x := by apply ext <;> apply SubNegMonoid.zsmul_succ'
  zsmul_neg' n x := by apply ext <;> apply SubNegMonoid.zsmul_neg'

instance : CommRing (TruncCubic A) where
  __ := (inferInstance : AddCommGroup (TruncCubic A))
  left_distrib x y z := by
    apply TruncCubic.ext
    · exact mul_add x.c0 y.c0 z.c0
    · simp only [mul_c1, add_c0, add_c1, mul_add]
      abel
    · simp only [mul_c2, add_c0, add_c1, add_c2, mul_add]
      abel
  right_distrib x y z := by
    apply TruncCubic.ext
    · exact add_mul x.c0 y.c0 z.c0
    · simp only [mul_c1, add_c0, add_c1, add_mul]
      abel
    · simp only [mul_c2, add_c0, add_c1, add_c2, add_mul]
      abel
  zero_mul x := by apply ext <;> simp
  mul_zero x := by apply ext <;> simp
  mul_assoc x y z := by
    apply TruncCubic.ext
    · exact mul_assoc x.c0 y.c0 z.c0
    · simp only [mul_c0, mul_c1, mul_add, add_mul, mul_assoc]
      abel
    · simp only [mul_c0, mul_c1, mul_c2, mul_add, add_mul, mul_assoc]
      abel
  one_mul x := by apply ext <;> simp
  mul_one x := by apply ext <;> simp
  mul_comm x y := by
    apply TruncCubic.ext
    · exact mul_comm x.c0 y.c0
    · simp only [mul_c1, mul_comm, add_comm]
    · simp only [mul_c2, mul_comm]
      abel

/-- Constant embedding `A →+* TruncCubic A`. -/
def ofConst : A →+* TruncCubic A where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply ext <;> simp

/-- Augmentation `TruncCubic A →+* A`. -/
def fstHom : TruncCubic A →+* A where
  toFun r := r.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The truncated variable `x = (0, 1, 0)`. -/
def genX (A : Type u) [CommRing A] : TruncCubic A := ⟨0, 1, 0⟩

/-- Its square `x^2 = (0, 0, 1)`. -/
def genX2 (A : Type u) [CommRing A] : TruncCubic A := ⟨0, 0, 1⟩

lemma genX_mul_genX : genX A * genX A = genX2 A := by apply ext <;> simp [genX, genX2]
lemma genX_mul_genX2 : genX A * genX2 A = 0 := by apply ext <;> simp [genX, genX2]
lemma genX2_mul_genX : genX2 A * genX A = 0 := by apply ext <;> simp [genX, genX2]
lemma genX2_mul_genX2 : genX2 A * genX2 A = 0 := by apply ext <;> simp [genX2]

/-- The square-zero principal ideal `I = (x^2)` of `TruncCubic A`. -/
def sqIdeal (A : Type u) [CommRing A] : Ideal (TruncCubic A) :=
  Ideal.span {genX2 A}

/-- Truncation `A[x]/(x^3) →+* A[x]/(x^2)` modulo `x^2`. -/
def toDual : TruncCubic A →+* DualRing A where
  toFun r := ⟨r.c0, r.c1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma toDual_surjective : Function.Surjective (toDual (A := A)) := fun s =>
  ⟨⟨s.c0, s.c1, 0⟩, rfl⟩

lemma ker_toDual : RingHom.ker (toDual (A := A)) = sqIdeal A := by
  ext r
  rw [RingHom.mem_ker, sqIdeal, Ideal.mem_span_singleton]
  constructor
  · intro hr
    have h0 : r.c0 = 0 := congr_arg DualRing.c0 hr
    have h1 : r.c1 = 0 := congr_arg DualRing.c1 hr
    refine ⟨⟨r.c2, 0, 0⟩, ?_⟩
    apply TruncCubic.ext <;> simp [genX2, h0, h1]
  · rintro ⟨s, rfl⟩
    apply DualRing.ext <;> simp [toDual, genX2]

/-- Canonical ring isomorphism `(TruncCubic A ⧸ sqIdeal A) ≃+* DualRing A`. -/
noncomputable def quotEquivDual : (TruncCubic A ⧸ sqIdeal A) ≃+* DualRing A :=
  (Ideal.quotEquivOfEq (ker_toDual (A := A)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (toDual_surjective (A := A)))

@[simp] lemma quotEquivDual_mk (r : TruncCubic A) :
    quotEquivDual (Ideal.Quotient.mk (sqIdeal A) r) = toDual r := rfl

/-- For any principal ideal `(t)` of a commutative ring `R` and any `R`-module `F`, an element
`z : F` vanishes in `(R ⧸ (t)) ⊗[R] F` iff `z ∈ t • F`. -/
lemma one_tmul_quot_eq_zero_iff {R : Type u} [CommRing R] {F : Type w}
    [AddCommGroup F] [Module R F] (t : R) (z : F) :
    (1 : R ⧸ Ideal.span {t}) ⊗ₜ[R] z = 0 ↔ ∃ y : F, t • y = z := by
  constructor
  · intro hz
    let tF : Submodule R F := LinearMap.range (DistribSMul.toLinearMap R F t)
    let bil : (R ⧸ Ideal.span {t}) →ₗ[R] F →ₗ[R] (F ⧸ tF) :=
      (Ideal.span {t}).liftQ
        { toFun := fun r => r • tF.mkQ
          map_add' := fun r₁ r₂ => by ext y; simp [add_smul]
          map_smul' := fun s r => by ext y; simp [mul_smul] }
        (fun r hr => by
          rw [Ideal.mem_span_singleton] at hr
          rcases hr with ⟨s, rfl⟩
          ext y
          change tF.mkQ ((t * s) • y) = 0
          rw [mul_smul]
          exact (Submodule.Quotient.mk_eq_zero tF).mpr ⟨s • y, rfl⟩)
    have h0 : tF.mkQ z = 0 := by
      have hlift : TensorProduct.lift bil ((1 : R ⧸ Ideal.span {t}) ⊗ₜ[R] z) = 0 := by
        rw [hz, map_zero]
      change ((1 : R) • tF.mkQ) z = 0 at hlift
      simpa using hlift
    exact (Submodule.Quotient.mk_eq_zero tF).mp h0
  · rintro ⟨y, rfl⟩
    have ht : t • (1 : R ⧸ Ideal.span {t}) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [← smul_tmul, ht, zero_tmul]

/-- In any flat `(TruncCubic A)`-module `F`, `ker(x^2 • ·) ⊆ x • F`. -/
lemma exists_genX_smul_of_genX2_smul_eq_zero {F : Type w}
    [AddCommGroup F] [Module (TruncCubic A) F] [Module.Flat (TruncCubic A) F]
    {z : F} (hz : genX2 A • z = 0) : ∃ y : F, genX A • y = z := by
  let K : Ideal (TruncCubic A) := Ideal.span {genX A}
  have hmemK : ∀ r : TruncCubic A, r ∈ K ↔ r.c0 = 0 := fun r => by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨s, rfl⟩
      simp [genX]
    · intro h0
      refine ⟨⟨r.c1, r.c2, 0⟩, ?_⟩
      apply TruncCubic.ext <;> simp [genX, h0]
  let mulX2 : TruncCubic A →ₗ[TruncCubic A] TruncCubic A :=
    LinearMap.mul (TruncCubic A) (TruncCubic A) (genX2 A)
  let mu : (TruncCubic A ⧸ K) →ₗ[TruncCubic A] TruncCubic A :=
    K.liftQ mulX2 (fun r hr => by
      have h0 : r.c0 = 0 := (hmemK r).mp hr
      apply TruncCubic.ext <;> simp [mulX2, genX2, h0])
  have hmu_inj : Function.Injective mu := by
    refine (injective_iff_map_eq_zero mu).mpr fun q hq => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h0 : r.c0 = 0 := by
      have hmr : genX2 A * r = 0 := hq
      have := congr_arg TruncCubic.c2 hmr
      simpa [genX2] using this
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hmemK r).mpr h0)
  have hrInj : Function.Injective (mu.rTensor F) :=
    Module.Flat.rTensor_preserves_injective_linearMap mu hmu_inj
  have hmap : mu.rTensor F ((1 : TruncCubic A ⧸ K) ⊗ₜ[TruncCubic A] z) = 0 := by
    have h1 : mu (1 : TruncCubic A ⧸ K) = genX2 A • (1 : TruncCubic A) := by
      change genX2 A * 1 = genX2 A * 1
      rfl
    change mu (1 : TruncCubic A ⧸ K) ⊗ₜ[TruncCubic A] z = 0
    rw [h1, smul_tmul, hz, tmul_zero]
  have hzero : (1 : TruncCubic A ⧸ K) ⊗ₜ[TruncCubic A] z = 0 :=
    hrInj (by rw [hmap, map_zero])
  exact (one_tmul_quot_eq_zero_iff (genX A) z).mp hzero

end TruncCubic

/-! ### Part 3: General two-step syzygy differential module and lifting obstruction -/

section SyzygyObstruction

variable {A : Type u} [CommRing A]
variable {M0 P1 P0 M2 : Type v}
variable [AddCommGroup M0] [Module A M0]
variable [AddCommGroup P1] [Module A P1]
variable [AddCommGroup P0] [Module A P0]
variable [AddCommGroup M2] [Module A M2]

/-- The differential `D(m0, p1, p0, m2) = (0, i0 m0, d1 p1, eps p0)` on `M0 × P1 × P0 × M2`. -/
def syzygyDiff (i0 : M0 →ₗ[A] P1) (d1 : P1 →ₗ[A] P0) (eps : P0 →ₗ[A] M2) :
    (M0 × P1 × P0 × M2) →ₗ[A] (M0 × P1 × P0 × M2) where
  toFun n := (0, i0 n.1, d1 n.2.1, eps n.2.2.1)
  map_add' x y := by simp
  map_smul' a x := by simp

lemma syzygyDiff_sq_zero {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0} {eps : P0 →ₗ[A] M2}
    (h1 : Function.Exact i0 d1) (h2 : Function.Exact d1 eps)
    (n : M0 × P1 × P0 × M2) :
    syzygyDiff i0 d1 eps (syzygyDiff i0 d1 eps n) = 0 := by
  have hd1 : d1 (i0 n.1) = 0 := h1.apply_apply_eq_zero n.1
  have heps : eps (d1 n.2.1) = 0 := h2.apply_apply_eq_zero n.2.1
  simp [syzygyDiff, hd1, heps]

lemma syzygyDiff_exact {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0} {eps : P0 →ₗ[A] M2}
    (hi0 : Function.Injective i0) (h1 : Function.Exact i0 d1)
    (h2 : Function.Exact d1 eps) (heps : Function.Surjective eps)
    (n : M0 × P1 × P0 × M2) (hn : syzygyDiff i0 d1 eps n = 0) :
    n ∈ LinearMap.range (syzygyDiff i0 d1 eps) := by
  rcases n with ⟨m0, p1, p0, m2⟩
  have hm0 : m0 = 0 := hi0 (by simpa [syzygyDiff] using congr_arg (fun z => z.2.1) hn)
  have hp1 : d1 p1 = 0 := by simpa [syzygyDiff] using congr_arg (fun z => z.2.2.1) hn
  have hp0 : eps p0 = 0 := by simpa [syzygyDiff] using congr_arg (fun z => z.2.2.2) hn
  obtain ⟨a, rfl⟩ := (h1 p1).mp hp1
  obtain ⟨b, rfl⟩ := (h2 p0).mp hp0
  obtain ⟨c, rfl⟩ := heps m2
  subst hm0
  exact ⟨(a, b, c, 0), rfl⟩

/-- `N ⧸ range D` is canonically `A`-linearly isomorphic to `M0 × (P1 ⧸ range i0) × M2`. -/
noncomputable def syzygyDiffQuotEquiv {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0}
    {eps : P0 →ₗ[A] M2} (h1 : Function.Exact i0 d1) (h2 : Function.Exact d1 eps)
    (heps : Function.Surjective eps) :
    ((M0 × P1 × P0 × M2) ⧸ LinearMap.range (syzygyDiff i0 d1 eps)) ≃ₗ[A]
      (M0 × (P1 ⧸ LinearMap.range i0) × M2) := by
  let D := syzygyDiff i0 d1 eps
  let phi : (M0 × P1 × P0 × M2) →ₗ[A] (M0 × (P1 ⧸ LinearMap.range i0) × M2) :=
    { toFun := fun n => (n.1, (LinearMap.range i0).mkQ n.2.1, eps n.2.2.1)
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have hker : LinearMap.ker phi = LinearMap.range D := by
    ext ⟨m0, p1, p0, m2⟩
    constructor
    · intro h
      have hm0 : m0 = 0 := congr_arg Prod.fst h
      have hp1 : p1 ∈ LinearMap.range i0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range i0)).mp
          (congr_arg (fun z => z.2.1) h)
      have hp0 : eps p0 = 0 := congr_arg (fun z => z.2.2) h
      rcases hp1 with ⟨a, rfl⟩
      obtain ⟨b, rfl⟩ := (h2 p0).mp hp0
      obtain ⟨c, rfl⟩ := heps m2
      subst hm0
      exact ⟨(a, b, c, 0), rfl⟩
    · rintro ⟨⟨a, b, c, d⟩, heq⟩
      rw [← heq]
      refine Prod.ext rfl (Prod.ext ?_ (h2.apply_apply_eq_zero b))
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range i0)).mpr ⟨a, rfl⟩
  have hsurj : Function.Surjective phi := by
    rintro ⟨m0, q1, m2⟩
    obtain ⟨p1, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range i0) q1
    obtain ⟨p0, rfl⟩ := heps m2
    exact ⟨(m0, p1, p0, 0), rfl⟩
  let _ := h1
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (phi.quotKerEquivOfSurjective hsurj)

/-- The `(TruncCubic A ⧸ sqIdeal A)`-module structure on `M0 × P1 × P0 × M2`. -/
noncomputable abbrev syzygyQuotModule {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0}
    {eps : P0 →ₗ[A] M2} (h1 : Function.Exact i0 d1) (h2 : Function.Exact d1 eps) :
    Module (TruncCubic A ⧸ TruncCubic.sqIdeal A) (M0 × P1 × P0 × M2) := by
  letI : Module (DualRing A) (M0 × P1 × P0 × M2) :=
    DualRing.mkModule (syzygyDiff i0 d1 eps) (syzygyDiff_sq_zero h1 h2)
  exact Module.compHom (M0 × P1 × P0 × M2) TruncCubic.quotEquivDual.toRingHom

/-- Flatness transport along a ring equivalence `e : R ≃+* S` for `Module.compHom N e.toRingHom`. -/
lemma flat_compHom_of_ringEquiv {R : Type u} {S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (N : Type v) [AddCommGroup N] [Module S N] [hflat : Module.Flat S N] :
    @Module.Flat R N _ _ (Module.compHom N e.toRingHom) := by
  let _ : Module R N := Module.compHom N e.toRingHom
  refine Module.Flat.iff_rTensor_injective'.mpr fun L => ?_
  let LS : Ideal S := L.map e.toRingHom
  have hmemLS : ∀ s : S, s ∈ LS ↔ e.symm s ∈ L := fun s => by
    constructor
    · intro hs
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact L.add_mem hx hy)
        (fun c x _ hx => by rw [smul_eq_mul, map_mul]; exact L.mul_mem_left (e.symm c) hx) hs
      rintro _ ⟨r, hr, rfl⟩
      simpa using hr
    · intro hs
      have hm := Ideal.mem_map_of_mem e.toRingHom hs
      change s ∈ L.map e.toRingHom
      simpa using hm
  let _ : Module R (LS ⊗[S] N) := Module.compHom (LS ⊗[S] N) e.toRingHom
  have _ : SMulCommClass R R (LS ⊗[S] N) :=
    ⟨fun r₁ r₂ t => by
      change e r₁ • (e r₂ • t) = e r₂ • (e r₁ • t)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  let toSBil : L →ₗ[R] N →ₗ[R] (LS ⊗[S] N) :=
    { toFun := fun x =>
        { toFun := fun n => (⟨e x.1, Ideal.mem_map_of_mem e.toRingHom x.2⟩ : LS) ⊗ₜ[S] n
          map_add' := fun n₁ n₂ => tmul_add _ n₁ n₂
          map_smul' := fun r n => by
            change _ ⊗ₜ[S] (e r • n) = e r • (_ ⊗ₜ[S] n)
            exact tmul_smul (e r) _ n }
      map_add' := fun x₁ x₂ => LinearMap.ext fun n => by
        have hx : (⟨e (x₁ + x₂).1, Ideal.mem_map_of_mem e.toRingHom (x₁ + x₂).2⟩ : LS) =
            ⟨e x₁.1, Ideal.mem_map_of_mem e.toRingHom x₁.2⟩ +
            ⟨e x₂.1, Ideal.mem_map_of_mem e.toRingHom x₂.2⟩ :=
          Subtype.ext (map_add e x₁.1 x₂.1)
        change (⟨e (x₁ + x₂).1, _⟩ : LS) ⊗ₜ[S] n = _
        rw [hx, add_tmul]
        rfl
      map_smul' := fun r x => LinearMap.ext fun n => by
        have hx : (⟨e (r • x).1, Ideal.mem_map_of_mem e.toRingHom (r • x).2⟩ : LS) =
            e r • ⟨e x.1, Ideal.mem_map_of_mem e.toRingHom x.2⟩ :=
          Subtype.ext (map_mul e r x.1)
        change (⟨e (r • x).1, _⟩ : LS) ⊗ₜ[S] n = e r • (_ ⊗ₜ[S] n)
        rw [hx, smul_tmul'] }
  let toS : (L ⊗[R] N) →+ (LS ⊗[S] N) := (TensorProduct.lift toSBil).toAddMonoidHom
  let _ : Module S (L ⊗[R] N) := Module.compHom (L ⊗[R] N) e.symm.toRingHom
  have _ : SMulCommClass S S (L ⊗[R] N) :=
    ⟨fun s₁ s₂ t => by
      change e.symm s₁ • (e.symm s₂ • t) = e.symm s₂ • (e.symm s₁ • t)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  let fromSBil : LS →ₗ[S] N →ₗ[S] (L ⊗[R] N) :=
    { toFun := fun y =>
        { toFun := fun n => (⟨e.symm y.1, (hmemLS y.1).mp y.2⟩ : L) ⊗ₜ[R] n
          map_add' := fun n₁ n₂ => tmul_add _ n₁ n₂
          map_smul' := fun s n => by
            have hsn : s • n = (e.symm s : R) • n := by
              change s • n = e (e.symm s) • n
              simp
            change _ ⊗ₜ[R] (s • n) = (e.symm s) • (_ ⊗ₜ[R] n)
            rw [hsn, tmul_smul] }
      map_add' := fun y₁ y₂ => LinearMap.ext fun n => by
        have hy : (⟨e.symm (y₁ + y₂).1, (hmemLS (y₁ + y₂).1).mp (y₁ + y₂).2⟩ : L) =
            ⟨e.symm y₁.1, (hmemLS y₁.1).mp y₁.2⟩ +
            ⟨e.symm y₂.1, (hmemLS y₂.1).mp y₂.2⟩ :=
          Subtype.ext (map_add e.symm y₁.1 y₂.1)
        change (⟨e.symm (y₁ + y₂).1, _⟩ : L) ⊗ₜ[R] n = _
        rw [hy, add_tmul]
        rfl
      map_smul' := fun s y => LinearMap.ext fun n => by
        have hy : (⟨e.symm (s • y).1, (hmemLS (s • y).1).mp (s • y).2⟩ : L) =
            e.symm s • ⟨e.symm y.1, (hmemLS y.1).mp y.2⟩ :=
          Subtype.ext (map_mul e.symm s y.1)
        change (⟨e.symm (s • y).1, _⟩ : L) ⊗ₜ[R] n = e.symm s • (_ ⊗ₜ[R] n)
        rw [hy, smul_tmul'] }
  let fromS : (LS ⊗[S] N) →+ (L ⊗[R] N) := (TensorProduct.lift fromSBil).toAddMonoidHom
  have hret : ∀ z : L ⊗[R] N, fromS (toS z) = z := fun z =>
    TensorProduct.induction_on z (by rw [map_zero, map_zero])
      (fun x n => by
        have hx : (⟨e.symm (e x.1),
            (hmemLS (e x.1)).mp (Ideal.mem_map_of_mem e.toRingHom x.2)⟩ : L) = x :=
          Subtype.ext (e.symm_apply_apply x.1)
        change (⟨e.symm (e x.1), _⟩ : L) ⊗ₜ[R] n = x ⊗ₜ[R] n
        rw [hx])
      (fun u v hu hv => by rw [map_add, map_add, hu, hv])
  have htoS_inj : Function.Injective toS := Function.LeftInverse.injective hret
  have hcomm : ∀ z : L ⊗[R] N,
      (TensorProduct.lid S N) ((LS.subtype.rTensor N) (toS z)) =
        (TensorProduct.lid R N) ((L.subtype.rTensor N) z) := fun z =>
    TensorProduct.induction_on z (by simp) (fun _ _ => rfl)
      (fun u v hu hv => by simp only [map_add, hu, hv])
  have hLS_inj : Function.Injective (LS.subtype.rTensor N) :=
    Module.Flat.iff_rTensor_injective'.mp hflat LS
  refine (injective_iff_map_eq_zero (L.subtype.rTensor N)).mpr fun u hu => ?_
  have h0 : (TensorProduct.lid S N) ((LS.subtype.rTensor N) (toS u)) = 0 := by
    rw [hcomm u, hu, map_zero]
  exact htoS_inj (by
    rw [map_zero]
    exact hLS_inj (by
      rw [map_zero]
      exact (TensorProduct.lid S N).injective (by simpa using h0)))

/-- Binary products of flat modules are flat. -/
lemma flat_prod {R : Type u} [CommRing R] {X Y : Type v}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [hX : Module.Flat R X] [hY : Module.Flat R Y] : Module.Flat R (X × Y) := by
  refine Module.Flat.iff_rTensor_injective'.mpr fun L => ?_
  have hdecomp : ∀ u : L ⊗[R] (X × Y),
      u = (LinearMap.inl R X Y).lTensor L ((LinearMap.fst R X Y).lTensor L u) +
        (LinearMap.inr R X Y).lTensor L ((LinearMap.snd R X Y).lTensor L u) := fun u =>
    TensorProduct.induction_on u (by simp)
      (fun l p => by
        change l ⊗ₜ[R] p = l ⊗ₜ[R] (p.1, (0 : Y)) + l ⊗ₜ[R] ((0 : X), p.2)
        rw [← tmul_add]
        congr 1
        exact Prod.ext (add_zero p.1).symm (zero_add p.2).symm)
      (fun a b ha hb => by
        simp only [map_add]
        conv_lhs => rw [ha, hb]
        abel)
  have hXi := Module.Flat.iff_rTensor_injective'.mp hX L
  have hYi := Module.Flat.iff_rTensor_injective'.mp hY L
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have h1 : L.subtype.rTensor X ((LinearMap.fst R X Y).lTensor L u) = 0 := by
    have hc : L.subtype.rTensor X ((LinearMap.fst R X Y).lTensor L u) =
        (LinearMap.fst R X Y).lTensor R (L.subtype.rTensor (X × Y) u) :=
      TensorProduct.induction_on u (by simp) (fun _ _ => rfl)
        (fun a b ha hb => by simp only [map_add, ha, hb])
    rw [hc, hu, map_zero]
  have h2 : L.subtype.rTensor Y ((LinearMap.snd R X Y).lTensor L u) = 0 := by
    have hc : L.subtype.rTensor Y ((LinearMap.snd R X Y).lTensor L u) =
        (LinearMap.snd R X Y).lTensor R (L.subtype.rTensor (X × Y) u) :=
      TensorProduct.induction_on u (by simp) (fun _ _ => rfl)
        (fun a b ha hb => by simp only [map_add, ha, hb])
    rw [hc, hu, map_zero]
  have hu1 : (LinearMap.fst R X Y).lTensor L u = 0 := hXi (by rwa [map_zero])
  have hu2 : (LinearMap.snd R X Y).lTensor L u = 0 := hYi (by rwa [map_zero])
  rw [hdecomp u, hu1, hu2, map_zero, map_zero, add_zero]

/-- The syzygy differential module is flat over `TruncCubic A ⧸ sqIdeal A`. -/
theorem syzygyQuotModule_flat {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0} {eps : P0 →ₗ[A] M2}
    (hi0 : Function.Injective i0) (h1 : Function.Exact i0 d1)
    (h2 : Function.Exact d1 eps) (heps : Function.Surjective eps)
    [Module.Flat A M0] [Module.Flat A (P1 ⧸ LinearMap.range i0)] [Module.Flat A M2] :
    @Module.Flat (TruncCubic A ⧸ TruncCubic.sqIdeal A) (M0 × P1 × P0 × M2) _ _
      (syzygyQuotModule h1 h2) := by
  have _ : Module.Flat A ((P1 ⧸ LinearMap.range i0) × M2) := flat_prod
  have _ : Module.Flat A (M0 × (P1 ⧸ LinearMap.range i0) × M2) := flat_prod
  have hflatQ :
      Module.Flat A ((M0 × P1 × P0 × M2) ⧸ LinearMap.range (syzygyDiff i0 d1 eps)) :=
    Module.Flat.of_linearEquiv (syzygyDiffQuotEquiv h1 h2 heps)
  let mD : Module (DualRing A) (M0 × P1 × P0 × M2) :=
    DualRing.mkModule (syzygyDiff i0 d1 eps) (syzygyDiff_sq_zero h1 h2)
  have hDflat : @Module.Flat (DualRing A) (M0 × P1 × P0 × M2) _ _ mD :=
    DualRing.flat_mkModule (syzygyDiff i0 d1 eps) (syzygyDiff_sq_zero h1 h2)
      (syzygyDiff_exact hi0 h1 h2 heps) hflatQ
  exact @flat_compHom_of_ringEquiv (TruncCubic A ⧸ TruncCubic.sqIdeal A) (DualRing A) _ _
    (TruncCubic.quotEquivDual (A := A)) (M0 × P1 × P0 × M2) _ mD hDflat

/-- **Truncated-polynomial Yoneda-square obstruction**: if `P0` is projective over `A` and the
syzygy differential module `M0 × P1 × P0 × M2` over `TruncCubic A ⧸ sqIdeal A` lifts to a flat
`(TruncCubic A)`-module `F` (in any universe `Type w`), then `i0 : M0 →ₗ[A] P1` admits an
`A`-linear retraction `r : P1 →ₗ[A] M0`. -/
theorem retraction_of_flat_lift {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0} {eps : P0 →ₗ[A] M2}
    (h1 : Function.Exact i0 d1) (h2 : Function.Exact d1 eps) [Module.Projective A P0]
    (F : Type w) [AddCommGroup F] [Module (TruncCubic A) F] [Module.Flat (TruncCubic A) F]
    (e : by
      letI := syzygyQuotModule h1 h2
      exact (((TruncCubic A ⧸ TruncCubic.sqIdeal A) ⊗[TruncCubic A] F)
        ≃ₗ[TruncCubic A ⧸ TruncCubic.sqIdeal A] (M0 × P1 × P0 × M2))) :
    ∃ r : P1 →ₗ[A] M0, ∀ m0 : M0, r (i0 m0) = m0 := by
  let R := TruncCubic A
  let I := TruncCubic.sqIdeal A
  let N := M0 × P1 × P0 × M2
  let D := syzygyDiff i0 d1 eps
  let _ : Module (R ⧸ I) N := syzygyQuotModule h1 h2
  let _ : Module A F := Module.compHom F (TruncCubic.ofConst (A := A))
  have hsmulConst : ∀ (a : A) (n : N),
      (Ideal.Quotient.mk I (TruncCubic.ofConst a)) • n = a • n := fun a n => by
    change a • n + (0 : A) • D n = a • n
    simp
  have hsmulX : ∀ n : N,
      (Ideal.Quotient.mk I (TruncCubic.genX A)) • n = D n := fun n => by
    change (0 : A) • n + (1 : A) • D n = D n
    simp
  have hRsmulOne : ∀ r : R, r • (1 : R ⧸ I) = Ideal.Quotient.mk I r := fun r => by
    rw [Algebra.smul_def, mul_one]
    rfl
  let q : F →ₗ[A] N :=
    { toFun := fun z => e ((1 : R ⧸ I) ⊗ₜ[R] z)
      map_add' := fun z₁ z₂ => by rw [tmul_add, map_add]
      map_smul' := fun a z => by
        change e ((1 : R ⧸ I) ⊗ₜ[R] (TruncCubic.ofConst a • z)) = a • e ((1 : R ⧸ I) ⊗ₜ[R] z)
        rw [← smul_tmul, hRsmulOne]
        have htmul : Ideal.Quotient.mk I (TruncCubic.ofConst a) ⊗ₜ[R] z =
            (Ideal.Quotient.mk I (TruncCubic.ofConst a)) • ((1 : R ⧸ I) ⊗ₜ[R] z) := by
          rw [smul_tmul', smul_eq_mul, mul_one]
        rw [htmul, e.map_smul, hsmulConst] }
  have hqX : ∀ z : F, q (TruncCubic.genX A • z) = D (q z) := fun z => by
    change e ((1 : R ⧸ I) ⊗ₜ[R] (TruncCubic.genX A • z)) = D (e ((1 : R ⧸ I) ⊗ₜ[R] z))
    rw [← smul_tmul, hRsmulOne]
    have htmul : Ideal.Quotient.mk I (TruncCubic.genX A) ⊗ₜ[R] z =
        (Ideal.Quotient.mk I (TruncCubic.genX A)) • ((1 : R ⧸ I) ⊗ₜ[R] z) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, e.map_smul, hsmulX]
  have hq_surj : Function.Surjective q := fun n => by
    suffices ∀ t : (R ⧸ I) ⊗[R] F, ∃ z : F, (1 : R ⧸ I) ⊗ₜ[R] z = t by
      obtain ⟨z, hz⟩ := this (e.symm n)
      exact ⟨z, by change e ((1 : R ⧸ I) ⊗ₜ[R] z) = n; rw [hz, e.apply_symm_apply]⟩
    intro t
    refine TensorProduct.induction_on t ⟨0, tmul_zero _ _⟩ ?_ ?_
    · intro s z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      exact ⟨r • z, by rw [← smul_tmul, hRsmulOne]⟩
    · rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
      exact ⟨z₁ + z₂, tmul_add _ z₁ z₂⟩
  have hq_ker : ∀ z : F, q z = 0 ↔ ∃ y : F, TruncCubic.genX2 A • y = z := fun z => by
    change e ((1 : R ⧸ I) ⊗ₜ[R] z) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective]
    exact TruncCubic.one_tmul_quot_eq_zero_iff (TruncCubic.genX2 A) z
  -- Induced multiplication-by-x map `barT : N →ₗ[A] F` defined by `barT (q z) = x • z`.
  have hbarT_wd : ∀ z₁ z₂ : F, q z₁ = q z₂ →
      TruncCubic.genX A • z₁ = TruncCubic.genX A • z₂ := by
    intro z₁ z₂ hqz
    have hsub : q (z₁ - z₂) = 0 := by rw [map_sub, hqz, sub_self]
    obtain ⟨y, hy⟩ := (hq_ker (z₁ - z₂)).mp hsub
    rw [← sub_eq_zero, ← smul_sub, ← hy, ← mul_smul, TruncCubic.genX_mul_genX2, zero_smul]
  let barT : N →ₗ[A] F :=
    { toFun := fun n => TruncCubic.genX A • Classical.choose (hq_surj n)
      map_add' := fun n₁ n₂ => by
        have h₁ := Classical.choose_spec (hq_surj n₁)
        have h₂ := Classical.choose_spec (hq_surj n₂)
        have h₁₂ := Classical.choose_spec (hq_surj (n₁ + n₂))
        rw [← smul_add]
        exact hbarT_wd _ _ (by rw [h₁₂, map_add, h₁, h₂])
      map_smul' := fun a n => by
        have hn := Classical.choose_spec (hq_surj n)
        have han := Classical.choose_spec (hq_surj (a • n))
        let zn : F := Classical.choose (hq_surj n)
        have hcomm : TruncCubic.genX A • (TruncCubic.ofConst a • zn) =
            TruncCubic.ofConst a • (TruncCubic.genX A • zn) := by
          rw [← mul_smul, ← mul_smul, mul_comm]
        have hqaz : q (TruncCubic.ofConst a • zn) = a • q zn := q.map_smul a zn
        change TruncCubic.genX A • Classical.choose (hq_surj (a • n)) =
          TruncCubic.ofConst a • (TruncCubic.genX A • zn)
        rw [← hcomm]
        exact hbarT_wd _ _ (by rw [han, hqaz, hn]) }
  have hbarT_eq : ∀ z : F, barT (q z) = TruncCubic.genX A • z := fun z =>
    hbarT_wd _ _ (Classical.choose_spec (hq_surj (q z)))
  have hq_barT : ∀ n : N, q (barT n) = D n := fun n => by
    change q (TruncCubic.genX A • Classical.choose (hq_surj n)) = D n
    rw [hqX, Classical.choose_spec (hq_surj n)]
  -- Projection `pr0 : ker q →ₗ[A] M0` sending `x^2 • y` to `(q y).1`.
  have hpr0_wd : ∀ y₁ y₂ : F, TruncCubic.genX2 A • y₁ = TruncCubic.genX2 A • y₂ →
      (q y₁).1 = (q y₂).1 := by
    intro y₁ y₂ hy
    have h0 : TruncCubic.genX2 A • (y₁ - y₂) = 0 := by rw [smul_sub, hy, sub_self]
    obtain ⟨u, hu⟩ := TruncCubic.exists_genX_smul_of_genX2_smul_eq_zero h0
    have hqu : q y₁ - q y₂ = D (q u) := by rw [← map_sub, ← hu, hqX]
    have hfst : (q y₁).1 - (q y₂).1 = 0 := congr_arg Prod.fst hqu
    exact sub_eq_zero.mp hfst
  let pr0 : LinearMap.ker q →ₗ[A] M0 :=
    { toFun := fun v => (q (Classical.choose ((hq_ker v.1).mp v.2))).1
      map_add' := fun v₁ v₂ => by
        let y₁ : F := Classical.choose ((hq_ker v₁.1).mp v₁.2)
        let y₂ : F := Classical.choose ((hq_ker v₂.1).mp v₂.2)
        let y₁₂ : F := Classical.choose ((hq_ker (v₁ + v₂).1).mp (v₁ + v₂).2)
        have h₁ : TruncCubic.genX2 A • y₁ = v₁.1 := Classical.choose_spec ((hq_ker v₁.1).mp v₁.2)
        have h₂ : TruncCubic.genX2 A • y₂ = v₂.1 := Classical.choose_spec ((hq_ker v₂.1).mp v₂.2)
        have h₁₂ : TruncCubic.genX2 A • y₁₂ = v₁.1 + v₂.1 :=
          Classical.choose_spec ((hq_ker (v₁ + v₂).1).mp (v₁ + v₂).2)
        have heq : (q y₁₂).1 = (q (y₁ + y₂)).1 :=
          hpr0_wd y₁₂ (y₁ + y₂) (by rw [h₁₂, smul_add, h₁, h₂])
        change (q y₁₂).1 = (q y₁).1 + (q y₂).1
        rw [heq, map_add]
        rfl
      map_smul' := fun a v => by
        let yv : F := Classical.choose ((hq_ker v.1).mp v.2)
        let yav : F := Classical.choose ((hq_ker (a • v).1).mp (a • v).2)
        have hv : TruncCubic.genX2 A • yv = v.1 := Classical.choose_spec ((hq_ker v.1).mp v.2)
        have hav : TruncCubic.genX2 A • yav = TruncCubic.ofConst a • v.1 :=
          Classical.choose_spec ((hq_ker (a • v).1).mp (a • v).2)
        have hcomm : TruncCubic.genX2 A • (TruncCubic.ofConst a • yv) =
            TruncCubic.ofConst a • v.1 := by
          rw [← mul_smul, mul_comm, mul_smul, hv]
        have heq : (q yav).1 = (q (TruncCubic.ofConst a • yv)).1 :=
          hpr0_wd yav (TruncCubic.ofConst a • yv) (hav.trans hcomm.symm)
        have hqay : q (TruncCubic.ofConst a • yv) = a • q yv := q.map_smul a yv
        change (q yav).1 = a • (q yv).1
        rw [heq, hqay]
        rfl }
  have hpr0_eq : ∀ (y : F) (hy : TruncCubic.genX2 A • y ∈ LinearMap.ker q),
      pr0 ⟨TruncCubic.genX2 A • y, hy⟩ = (q y).1 := fun y hy =>
    hpr0_wd _ y (Classical.choose_spec ((hq_ker (TruncCubic.genX2 A • y)).mp hy))
  -- Lift the inclusion `e0 : P0 →ₗ[A] N` across `q : F →ₗ[A] N` using projectivity of `P0`.
  let e0 : P0 →ₗ[A] N :=
    { toFun := fun p0 => (0, 0, p0, 0)
      map_add' := fun x y =>
        Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (Prod.ext rfl (add_zero 0).symm))
      map_smul' := fun a x =>
        Prod.ext (smul_zero a).symm (Prod.ext (smul_zero a).symm
          (Prod.ext rfl (smul_zero a).symm)) }
  let e1 : P1 →ₗ[A] N :=
    { toFun := fun p1 => (0, p1, 0, 0)
      map_add' := fun x y =>
        Prod.ext (add_zero 0).symm (Prod.ext rfl (Prod.ext (add_zero 0).symm (add_zero 0).symm))
      map_smul' := fun a x =>
        Prod.ext (smul_zero a).symm (Prod.ext rfl
          (Prod.ext (smul_zero a).symm (smul_zero a).symm)) }
  obtain ⟨e0Lift, he0Lift⟩ := Module.projective_lifting_property q e0 hq_surj
  let g : P1 →ₗ[A] F := barT.comp e1 - e0Lift.comp d1
  have hg_ker : ∀ p1 : P1, g p1 ∈ LinearMap.ker q := fun p1 => by
    change q (barT (e1 p1) - e0Lift (d1 p1)) = 0
    have hl : q (e0Lift (d1 p1)) = e0 (d1 p1) := LinearMap.congr_fun he0Lift (d1 p1)
    have hD1 : D (e1 p1) = e0 (d1 p1) :=
      Prod.ext rfl (Prod.ext (map_zero i0) (Prod.ext rfl (map_zero eps)))
    rw [map_sub, hq_barT, hl, hD1, sub_self]
  let gKer : P1 →ₗ[A] LinearMap.ker q := LinearMap.codRestrict (LinearMap.ker q) g hg_ker
  refine ⟨pr0.comp gKer, fun m0 => ?_⟩
  obtain ⟨z, hz⟩ := hq_surj (m0, 0, 0, 0)
  have hxz : q (TruncCubic.genX A • z) = e1 (i0 m0) := by
    rw [hqX, hz]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (map_zero d1) (map_zero eps)))
  have hbarTi0 : barT (e1 (i0 m0)) = TruncCubic.genX2 A • z := by
    rw [← hxz, hbarT_eq, ← mul_smul, TruncCubic.genX_mul_genX]
  have hgi0 : g (i0 m0) = TruncCubic.genX2 A • z := by
    change barT (e1 (i0 m0)) - e0Lift (d1 (i0 m0)) = _
    rw [h1.apply_apply_eq_zero m0, map_zero, sub_zero, hbarTi0]
  have hmem : TruncCubic.genX2 A • z ∈ LinearMap.ker q := hgi0 ▸ hg_ker (i0 m0)
  have hsub : gKer (i0 m0) = ⟨TruncCubic.genX2 A • z, hmem⟩ := Subtype.ext hgi0
  change pr0 (gKer (i0 m0)) = m0
  rw [hsub, hpr0_eq, hz]

/-- If an `A`-linear injection `i0 : M0 →ₗ[A] P1` admits a retraction and `P1` is projective, then
`P1 ⧸ range i0` is projective. -/
lemma projective_quot_of_retraction {i0 : M0 →ₗ[A] P1} [Module.Projective A P1]
    (r : P1 →ₗ[A] M0) (hr : ∀ m0, r (i0 m0) = m0) :
    Module.Projective A (P1 ⧸ LinearMap.range i0) := by
  let proj : P1 →ₗ[A] P1 := LinearMap.id - i0.comp r
  have hker : ∀ p1 ∈ LinearMap.range i0, proj p1 = 0 := by
    rintro _ ⟨m0, rfl⟩
    change i0 m0 - i0 (r (i0 m0)) = 0
    rw [hr, sub_self]
  let sec : (P1 ⧸ LinearMap.range i0) →ₗ[A] P1 := (LinearMap.range i0).liftQ proj hker
  have hsec : (LinearMap.range i0).mkQ.comp sec = LinearMap.id := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨p1, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range i0) q
    change (LinearMap.range i0).mkQ (p1 - i0 (r p1)) = (LinearMap.range i0).mkQ p1
    have hmem : (LinearMap.range i0).mkQ (i0 (r p1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range i0)).mpr ⟨r p1, rfl⟩
    rw [map_sub, hmem, sub_zero]
  exact Module.Projective.of_split sec (LinearMap.range i0).mkQ hsec

/-- **General non-lifting theorem**: any flat `A`-module `M2` having a two-step exact sequence
`0 -> M0 -> P1 -> P0 -> M2 -> 0` with `P0, P1` projective, `M0` and `P1 ⧸ range i0` flat, and
`P1 ⧸ range i0` not projective produces a flat `(TruncCubic A ⧸ sqIdeal A)`-module admitting no
flat `(TruncCubic A)`-lift in any universe `Type w`. -/
theorem not_exists_flat_lift_of_syzygy {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0}
    {eps : P0 →ₗ[A] M2} (h1 : Function.Exact i0 d1) (h2 : Function.Exact d1 eps)
    [Module.Projective A P0] [Module.Projective A P1]
    (hnotproj : ¬ Module.Projective A (P1 ⧸ LinearMap.range i0))
    (F : Type w) [AddCommGroup F] [Module (TruncCubic A) F] (hF : Module.Flat (TruncCubic A) F) :
    letI := syzygyQuotModule h1 h2
    IsEmpty (((TruncCubic A ⧸ TruncCubic.sqIdeal A) ⊗[TruncCubic A] F)
      ≃ₗ[TruncCubic A ⧸ TruncCubic.sqIdeal A] (M0 × P1 × P0 × M2)) := by
  let _ := syzygyQuotModule h1 h2
  refine ⟨fun e => ?_⟩
  obtain ⟨r, hr⟩ := retraction_of_flat_lift h1 h2 F e
  exact hnotproj (projective_quot_of_retraction r hr)

/-- Equip an `A`-module `F` carrying a 3-nilpotent endomorphism `T` (`T^3 = 0`) with the induced
`(TruncCubic A)`-module structure `r • z = r.c0 • z + r.c1 • T z + r.c2 • T (T z)`. -/
abbrev TruncCubic.mkModule {F : Type w} [AddCommGroup F] [Module A F]
    (T : F →ₗ[A] F) (hT : ∀ z, T (T (T z)) = 0) : Module (TruncCubic A) F where
  smul r z := r.c0 • z + r.c1 • T z + r.c2 • T (T z)
  one_smul z := by
    change (1 : A) • z + (0 : A) • T z + (0 : A) • T (T z) = z
    simp
  mul_smul r s z := by
    change (r.c0 * s.c0) • z + (r.c0 * s.c1 + r.c1 * s.c0) • T z +
        (r.c0 * s.c2 + r.c1 * s.c1 + r.c2 * s.c0) • T (T z) =
      r.c0 • (s.c0 • z + s.c1 • T z + s.c2 • T (T z)) +
        r.c1 • T (s.c0 • z + s.c1 • T z + s.c2 • T (T z)) +
        r.c2 • T (T (s.c0 • z + s.c1 • T z + s.c2 • T (T z)))
    simp only [map_add, map_smul, hT, smul_zero, add_zero, smul_add, add_smul, mul_smul]
    abel
  smul_zero r := by
    change r.c0 • (0 : F) + r.c1 • T 0 + r.c2 • T (T 0) = 0
    simp
  smul_add r y z := by
    change r.c0 • (y + z) + r.c1 • T (y + z) + r.c2 • T (T (y + z)) =
      (r.c0 • y + r.c1 • T y + r.c2 • T (T y)) + (r.c0 • z + r.c1 • T z + r.c2 • T (T z))
    simp only [map_add, smul_add]
    abel
  add_smul r s z := by
    change (r.c0 + s.c0) • z + (r.c1 + s.c1) • T z + (r.c2 + s.c2) • T (T z) =
      (r.c0 • z + r.c1 • T z + r.c2 • T (T z)) + (s.c0 • z + s.c1 • T z + s.c2 • T (T z))
    simp only [add_smul]
    abel
  zero_smul z := by
    change (0 : A) • z + (0 : A) • T z + (0 : A) • T (T z) = 0
    simp

private lemma cubicAugTensor_injective {F : Type w} [AddCommGroup F] [Module A F]
    (T : F →ₗ[A] F) (hT : ∀ z, T (T (T z)) = 0) (J : Ideal A) :
    letI : Module (TruncCubic A) F := TruncCubic.mkModule T hT
    letI : Module (TruncCubic A) J := Module.compHom J (TruncCubic.fstHom (A := A))
    ∃ fwd : (J ⊗[TruncCubic A] F) →+ (J ⊗[A] (F ⧸ LinearMap.range T)),
      (∀ (x : J) (z : F), fwd (x ⊗ₜ[TruncCubic A] z) = x ⊗ₜ[A] (LinearMap.range T).mkQ z) ∧
      Function.Injective fwd := by
  let _ : Module (TruncCubic A) F := TruncCubic.mkModule T hT
  let _ : Module (TruncCubic A) J := Module.compHom J (TruncCubic.fstHom (A := A))
  let Tim : Submodule A F := LinearMap.range T
  let Q := F ⧸ Tim
  let _ : Module (TruncCubic A) (J ⊗[A] Q) :=
    Module.compHom (J ⊗[A] Q) (TruncCubic.fstHom (A := A))
  let fwdBil : J →ₗ[TruncCubic A] F →ₗ[TruncCubic A] (J ⊗[A] Q) :=
    { toFun := fun x =>
        { toFun := fun z => x ⊗ₜ[A] Tim.mkQ z
          map_add' := fun y z => by rw [map_add, tmul_add]
          map_smul' := fun r z => by
            change x ⊗ₜ[A] Tim.mkQ (r.c0 • z + r.c1 • T z + r.c2 • T (T z)) =
              r.c0 • (x ⊗ₜ[A] Tim.mkQ z)
            have h1 : Tim.mkQ (T z) = 0 := (Submodule.Quotient.mk_eq_zero Tim).mpr ⟨z, rfl⟩
            have h2 : Tim.mkQ (T (T z)) = 0 :=
              (Submodule.Quotient.mk_eq_zero Tim).mpr ⟨T z, rfl⟩
            rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2,
              smul_zero, smul_zero, add_zero, add_zero, tmul_smul] }
      map_add' := fun x y => LinearMap.ext fun z => by simp [add_tmul]
      map_smul' := fun r x => LinearMap.ext fun z => by
        change (r.c0 • x) ⊗ₜ[A] Tim.mkQ z = r.c0 • (x ⊗ₜ[A] Tim.mkQ z)
        rw [smul_tmul, tmul_smul] }
  let fwd : (J ⊗[TruncCubic A] F) →+ (J ⊗[A] Q) := (TensorProduct.lift fwdBil).toAddMonoidHom
  let _ : Module A (J ⊗[TruncCubic A] F) :=
    Module.compHom (J ⊗[TruncCubic A] F) (TruncCubic.ofConst (A := A))
  let bwdRow : J →ₗ[A] Q →ₗ[A] (J ⊗[TruncCubic A] F) :=
    { toFun := fun x =>
        Tim.liftQ
          { toFun := fun z => x ⊗ₜ[TruncCubic A] z
            map_add' := fun y z => tmul_add x y z
            map_smul' := fun a z => by
              have hz : a • z = (TruncCubic.ofConst a : TruncCubic A) • z := by
                change a • z = a • z + (0 : A) • T z + (0 : A) • T (T z)
                simp
              change x ⊗ₜ[TruncCubic A] (a • z) =
                (TruncCubic.ofConst a : TruncCubic A) • (x ⊗ₜ[TruncCubic A] z)
              rw [hz, tmul_smul] }
          (fun z hz => by
            rcases hz with ⟨y, rfl⟩
            have hy : T y = TruncCubic.genX A • y := by
              change T y = (0 : A) • y + (1 : A) • T y + (0 : A) • T (T y)
              simp
            change x ⊗ₜ[TruncCubic A] T y = 0
            rw [hy, ← smul_tmul (TruncCubic.genX A) x y]
            have hx : TruncCubic.genX A • x = 0 := by change (0 : A) • x = 0; simp
            rw [hx, zero_tmul])
      map_add' := fun x y => LinearMap.ext fun q => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Tim q
        exact add_tmul x y z
      map_smul' := fun a x => LinearMap.ext fun q => by
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Tim q
        exact smul_tmul' (TruncCubic.ofConst a) x z }
  let bwd : (J ⊗[A] Q) →+ (J ⊗[TruncCubic A] F) := (TensorProduct.lift bwdRow).toAddMonoidHom
  refine ⟨fwd, fun _ _ => rfl, Function.LeftInverse.injective (g := bwd) fun t => ?_⟩
  exact TensorProduct.induction_on t (by rw [map_zero, map_zero]) (fun _ _ => rfl)
    (fun u v hu hv => by rw [map_add, map_add, hu, hv])

/-- Flatness criterion over `TruncCubic A`: if `T^3 = 0`, `ker T ⊆ range T^2`, `ker T^2 ⊆ range T`,
and `F ⧸ range T` is flat over `A`, then `F` is flat over `TruncCubic A`. -/
theorem TruncCubic.flat_mkModule {F : Type w} [AddCommGroup F] [Module A F]
    (T : F →ₗ[A] F) (hT : ∀ z, T (T (T z)) = 0)
    (hker1 : ∀ z, T z = 0 → ∃ y, T (T y) = z)
    (hker2 : ∀ z, T (T z) = 0 → z ∈ LinearMap.range T)
    (hflat : Module.Flat A (F ⧸ LinearMap.range T)) :
    @Module.Flat (TruncCubic A) F _ _ (TruncCubic.mkModule T hT) := by
  let R := TruncCubic A
  let _ : Module R F := TruncCubic.mkModule T hT
  let Tim : Submodule A F := LinearMap.range T
  let T2im : Submodule A F := LinearMap.range (T.comp T)
  let Q := F ⧸ Tim
  refine Module.Flat.iff_rTensor_injective'.mpr fun L => ?_
  let L0 : Ideal A :=
    { carrier := {a | ∃ b c, (⟨a, b, c⟩ : R) ∈ L}
      add_mem' := by
        rintro a₁ a₂ ⟨b₁, c₁, h₁⟩ ⟨b₂, c₂, h₂⟩
        exact ⟨b₁ + b₂, c₁ + c₂, L.add_mem h₁ h₂⟩
      zero_mem' := ⟨0, 0, L.zero_mem⟩
      smul_mem' := by
        rintro d a ⟨b, c, h⟩
        have hm := L.mul_mem_left (TruncCubic.ofConst d) h
        have heq : TruncCubic.ofConst d * (⟨a, b, c⟩ : R) = ⟨d * a, d * b, d * c⟩ := by
          apply TruncCubic.ext <;> simp [TruncCubic.ofConst]
        exact ⟨d * b, d * c, heq ▸ hm⟩ }
  let L' : Ideal R :=
    { carrier := {r | r ∈ L ∧ r.c0 = 0}
      add_mem' := fun {r₁ r₂} h₁ h₂ =>
        ⟨L.add_mem h₁.1 h₂.1, by change r₁.c0 + r₂.c0 = 0; rw [h₁.2, h₂.2, add_zero]⟩
      zero_mem' := ⟨L.zero_mem, rfl⟩
      smul_mem' := fun s {r} h =>
        ⟨L.mul_mem_left s h.1, by change s.c0 * r.c0 = 0; rw [h.2, mul_zero]⟩ }
  let L1 : Ideal A :=
    { carrier := {b | ∃ c, (⟨0, b, c⟩ : R) ∈ L}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        have heq : (⟨0, b₁, c₁⟩ : R) + ⟨0, b₂, c₂⟩ = ⟨0, b₁ + b₂, c₁ + c₂⟩ := by apply ext <;> simp
        exact ⟨c₁ + c₂, heq ▸ L.add_mem h₁ h₂⟩
      zero_mem' := ⟨0, L.zero_mem⟩
      smul_mem' := by
        rintro d b ⟨c, h⟩
        have heq : TruncCubic.ofConst d * (⟨0, b, c⟩ : R) = ⟨0, d * b, d * c⟩ := by
          apply TruncCubic.ext <;> simp [TruncCubic.ofConst]
        exact ⟨d * c, heq ▸ L.mul_mem_left (TruncCubic.ofConst d) h⟩ }
  let L2 : Ideal A :=
    { carrier := {c | (⟨0, 0, c⟩ : R) ∈ L}
      add_mem' := fun {c₁ c₂} h₁ h₂ => by
        have heq : (⟨0, 0, c₁⟩ : R) + ⟨0, 0, c₂⟩ = ⟨0, 0, c₁ + c₂⟩ := by apply ext <;> simp
        change (⟨0, 0, c₁ + c₂⟩ : R) ∈ L
        exact heq ▸ L.add_mem h₁ h₂
      zero_mem' := L.zero_mem
      smul_mem' := fun d {c} h => by
        have heq : TruncCubic.ofConst d * (⟨0, 0, c⟩ : R) = ⟨0, 0, d * c⟩ := by
          apply TruncCubic.ext <;> simp [TruncCubic.ofConst]
        change (⟨0, 0, d * c⟩ : R) ∈ L
        exact heq ▸ L.mul_mem_left (TruncCubic.ofConst d) h }
  let _ : Module R L0 := Module.compHom L0 (TruncCubic.fstHom (A := A))
  let _ : Module R L1 := Module.compHom L1 (TruncCubic.fstHom (A := A))
  let _ : Module R L2 := Module.compHom L2 (TruncCubic.fstHom (A := A))
  let f0 : L →ₗ[R] L0 :=
    { toFun := fun x => ⟨x.1.c0, x.1.c1, x.1.c2, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g0 : L' →ₗ[R] L :=
    { toFun := fun y => ⟨y.1, y.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f1 : L' →ₗ[R] L1 :=
    { toFun := fun y => ⟨y.1.c1, y.1.c2, by
        have hy : (⟨0, y.1.c1, y.1.c2⟩ : R) = y.1 := by apply ext <;> simp [y.2.2]
        exact hy.symm ▸ y.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun s y => Subtype.ext (by
        change s.c0 * y.1.c1 + s.c1 * y.1.c0 = s.c0 * y.1.c1
        simp [y.2.2]) }
  let g1 : L2 →ₗ[R] L' :=
    { toFun := fun w => ⟨⟨0, 0, w.1⟩, w.2, rfl⟩
      map_add' := fun w₁ w₂ => Subtype.ext (by
        apply TruncCubic.ext
        · exact (add_zero (0 : A)).symm
        · exact (add_zero (0 : A)).symm
        · rfl)
      map_smul' := fun s w => by
        apply Subtype.ext; apply TruncCubic.ext
        · change (0 : A) = s.c0 * 0; simp
        · change (0 : A) = s.c0 * 0 + s.c1 * 0; simp
        · change s.c0 * w.1 = s.c0 * w.1 + s.c1 * 0 + s.c2 * 0; simp }
  have hex0 : Function.Exact (g0.rTensor F) (f0.rTensor F) :=
    rTensor_exact F
      (fun x => ⟨fun hx => ⟨⟨x.1, x.2, congr_arg Subtype.val hx⟩, rfl⟩,
        by rintro ⟨y, rfl⟩; exact Subtype.ext y.2.2⟩)
      (by rintro ⟨a, b, c, h⟩; exact ⟨⟨⟨a, b, c⟩, h⟩, rfl⟩)
  have hex1 : Function.Exact (g1.rTensor F) (f1.rTensor F) :=
    rTensor_exact F
      (fun y => ⟨fun hy => by
          have hb : y.1.c1 = 0 := congr_arg Subtype.val hy
          have heq : (⟨0, 0, y.1.c2⟩ : R) = y.1 := by apply ext <;> simp [y.2.2, hb]
          exact ⟨⟨y.1.c2, heq.symm ▸ y.2.1⟩, Subtype.ext heq⟩,
        by rintro ⟨w, rfl⟩; rfl⟩)
      (by rintro ⟨b, c, h⟩; exact ⟨⟨⟨0, b, c⟩, h, rfl⟩, rfl⟩)
  obtain ⟨fwd0, hfwd0, hfwd0_inj⟩ := cubicAugTensor_injective T hT L0
  obtain ⟨fwd1, hfwd1, hfwd1_inj⟩ := cubicAugTensor_injective T hT L1
  obtain ⟨fwd2, hfwd2, hfwd2_inj⟩ := cubicAugTensor_injective T hT L2
  let barT1 : Q →ₗ[A] (F ⧸ T2im) :=
    Tim.liftQ (T2im.mkQ.comp T) (by
      rintro _ ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero T2im).mpr ⟨z, rfl⟩)
  have hbarT1_inj : Function.Injective barT1 :=
    (injective_iff_map_eq_zero barT1).mpr fun q hq => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Tim q
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero T2im).mp hq
      have h0 : T (z - T y) = 0 := by
        have hy' : T (T y) = T z := hy
        rw [map_sub, hy', sub_self]
      obtain ⟨w, hw⟩ := hker1 (z - T y) h0
      have hz : z = T (y + T w) := by
        rw [map_add, hw]
        abel
      exact (Submodule.Quotient.mk_eq_zero Tim).mpr ⟨y + T w, hz.symm⟩
  let barT2 : Q →ₗ[A] F :=
    Tim.liftQ (T.comp T) (by rintro _ ⟨z, rfl⟩; exact hT z)
  have hbarT2_inj : Function.Injective barT2 :=
    (injective_iff_map_eq_zero barT2).mpr fun q hq => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective Tim q
      exact (Submodule.Quotient.mk_eq_zero Tim).mpr (hker2 z hq)
  let muL : (L ⊗[R] F) →+ F :=
    (TensorProduct.lid R F).toAddMonoidHom.comp (L.subtype.rTensor F).toAddMonoidHom
  have hc0 : ∀ u : L ⊗[R] F,
      Tim.mkQ (muL u) = (TensorProduct.lid A Q) (L0.subtype.rTensor Q (fwd0 (f0.rTensor F u))) :=
    fun u => TensorProduct.induction_on u (by simp)
      (fun x z => by
        change Tim.mkQ ((TensorProduct.lid R F) (x.1 ⊗ₜ[R] z)) =
          (TensorProduct.lid A Q) (L0.subtype.rTensor Q (fwd0 (f0 x ⊗ₜ[R] z)))
        rw [hfwd0, TensorProduct.lid_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype,
          TensorProduct.lid_tmul]
        change Tim.mkQ (x.1.c0 • z + x.1.c1 • T z + x.1.c2 • T (T z)) = x.1.c0 • Tim.mkQ z
        have h1 : Tim.mkQ (T z) = 0 := (Submodule.Quotient.mk_eq_zero Tim).mpr ⟨z, rfl⟩
        have h2 : Tim.mkQ (T (T z)) = 0 := (Submodule.Quotient.mk_eq_zero Tim).mpr ⟨T z, rfl⟩
        rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2,
          smul_zero, smul_zero, add_zero, add_zero])
      (fun a b ha hb => by simp only [map_add, ha, hb])
  have hc1 : ∀ v : L' ⊗[R] F,
      T2im.mkQ (muL (g0.rTensor F v)) =
        barT1 ((TensorProduct.lid A Q) (L1.subtype.rTensor Q (fwd1 (f1.rTensor F v)))) :=
    fun v => TensorProduct.induction_on v (by simp)
      (fun y z => by
        change T2im.mkQ ((TensorProduct.lid R F) (y.1 ⊗ₜ[R] z)) =
          barT1 ((TensorProduct.lid A Q) (L1.subtype.rTensor Q (fwd1 (f1 y ⊗ₜ[R] z))))
        rw [hfwd1, TensorProduct.lid_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype,
          TensorProduct.lid_tmul]
        change T2im.mkQ (y.1.c0 • z + y.1.c1 • T z + y.1.c2 • T (T z)) =
          barT1 (y.1.c1 • Tim.mkQ z)
        have h2 : T2im.mkQ (T (T z)) = 0 := (Submodule.Quotient.mk_eq_zero T2im).mpr ⟨z, rfl⟩
        rw [y.2.2, zero_smul, zero_add, map_add, map_smul, map_smul, h2, smul_zero, add_zero,
          map_smul]
        rfl)
      (fun a b ha hb => by simp only [map_add, ha, hb])
  have hc2 : ∀ w : L2 ⊗[R] F,
      muL (g0.rTensor F (g1.rTensor F w)) =
        barT2 ((TensorProduct.lid A Q) (L2.subtype.rTensor Q (fwd2 w))) :=
    fun w => TensorProduct.induction_on w (by simp)
      (fun x z => by
        change (TensorProduct.lid R F) ((⟨0, 0, x.1⟩ : R) ⊗ₜ[R] z) =
          barT2 ((TensorProduct.lid A Q) (L2.subtype.rTensor Q (fwd2 (x ⊗ₜ[R] z))))
        rw [hfwd2, TensorProduct.lid_tmul, LinearMap.rTensor_tmul, Submodule.coe_subtype,
          TensorProduct.lid_tmul]
        change (0 : A) • z + (0 : A) • T z + x.1 • T (T z) = barT2 (x.1 • Tim.mkQ z)
        rw [zero_smul, zero_smul, add_zero, zero_add, map_smul]
        rfl)
      (fun a b ha hb => by simp only [map_add, ha, hb])
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have hmu : muL u = 0 := by simp [muL, hu]
  have hL0 := Module.Flat.iff_rTensor_injective'.mp hflat L0
  have hL1 := Module.Flat.iff_rTensor_injective'.mp hflat L1
  have hL2 := Module.Flat.iff_rTensor_injective'.mp hflat L2
  have hf0u : f0.rTensor F u = 0 :=
    hfwd0_inj (by
      rw [map_zero]
      exact hL0 (by
        rw [map_zero]
        exact (TensorProduct.lid A Q).injective (by rw [map_zero, ← hc0 u, hmu, map_zero])))
  obtain ⟨v, rfl⟩ := (hex0 u).mp hf0u
  have hf1v : f1.rTensor F v = 0 :=
    hfwd1_inj (by
      rw [map_zero]
      exact hL1 (by
        rw [map_zero]
        exact (TensorProduct.lid A Q).injective (by
          rw [map_zero]
          exact hbarT1_inj (by rw [map_zero, ← hc1 v, hmu, map_zero]))))
  obtain ⟨w, rfl⟩ := (hex1 v).mp hf1v
  have hw : w = 0 :=
    hfwd2_inj (by
      rw [map_zero]
      exact hL2 (by
        rw [map_zero]
        exact (TensorProduct.lid A Q).injective (by
          rw [map_zero]
          exact hbarT2_inj (by rw [map_zero, ← hc2 w, hmu]))))
  rw [hw, map_zero, map_zero]

/-- **Positive converse**: whenever `i0 : M0 →ₗ[A] P1` has an `A`-linear retraction `r`, the
syzygy differential module `M0 × P1 × P0 × M2` lifts to an explicit flat `(TruncCubic A)`-module
`F = (M0 × M0 × M0) × (ker r × P0 × P0 × M2)`. -/
theorem exists_flat_lift_of_retraction {i0 : M0 →ₗ[A] P1} {d1 : P1 →ₗ[A] P0} {eps : P0 →ₗ[A] M2}
    (h1 : Function.Exact i0 d1) (h2 : Function.Exact d1 eps) (heps : Function.Surjective eps)
    [Module.Flat A M0] [Module.Flat A (P1 ⧸ LinearMap.range i0)] [Module.Flat A M2]
    (r : P1 →ₗ[A] M0) (hr : ∀ m0, r (i0 m0) = m0) :
    ∃ (F : Type v) (_ : AddCommGroup F) (_ : Module (TruncCubic A) F),
      Module.Flat (TruncCubic A) F ∧
      Nonempty (by
        letI := syzygyQuotModule h1 h2
        exact (((TruncCubic A ⧸ TruncCubic.sqIdeal A) ⊗[TruncCubic A] F)
          ≃ₗ[TruncCubic A ⧸ TruncCubic.sqIdeal A] (M0 × P1 × P0 × M2))) := by
  let M1 := LinearMap.ker r
  let i1 : M1 →ₗ[A] P0 := d1.comp M1.subtype
  have hi1_inj : Function.Injective i1 :=
    (injective_iff_map_eq_zero i1).mpr fun m hm => by
      obtain ⟨a, ha⟩ := (h1 m.1).mp hm
      have ha0 : a = 0 := by rw [← hr a, ha]; exact m.2
      exact Subtype.ext (by rw [← ha, ha0, map_zero]; rfl)
  have hi1_exact : ∀ p0 : P0, eps p0 = 0 → ∃ m : M1, i1 m = p0 := fun p0 hp0 => by
    obtain ⟨p1, rfl⟩ := (h2 p0).mp hp0
    refine ⟨⟨p1 - i0 (r p1), by change r (p1 - i0 (r p1)) = 0; rw [map_sub, hr, sub_self]⟩, ?_⟩
    change d1 (p1 - i0 (r p1)) = d1 p1
    rw [map_sub, h1.apply_apply_eq_zero, sub_zero]
  -- `M1 ≃ₗ[A] P1 ⧸ range i0`, hence `M1` is flat over `A`.
  let m1Equiv : M1 ≃ₗ[A] (P1 ⧸ LinearMap.range i0) :=
    LinearEquiv.ofBijective ((LinearMap.range i0).mkQ.comp M1.subtype)
      ⟨(injective_iff_map_eq_zero _).mpr fun m hm => by
          obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range i0)).mp hm
          have ha' : i0 a = m.1 := ha
          have ha0 : a = 0 := by rw [← hr a, ha']; exact m.2
          exact Subtype.ext (by rw [← ha', ha0, map_zero]; rfl),
        fun q => by
          obtain ⟨p1, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range i0) q
          refine ⟨⟨p1 - i0 (r p1), by
            change r (p1 - i0 (r p1)) = 0; rw [map_sub, hr, sub_self]⟩, ?_⟩
          change (LinearMap.range i0).mkQ (p1 - i0 (r p1)) = (LinearMap.range i0).mkQ p1
          have h0 : (LinearMap.range i0).mkQ (i0 (r p1)) = 0 :=
            (Submodule.Quotient.mk_eq_zero (LinearMap.range i0)).mpr ⟨r p1, rfl⟩
          rw [map_sub, h0, sub_zero]⟩
  have _ : Module.Flat A M1 := Module.Flat.of_linearEquiv m1Equiv
  let F : Type v := (M0 × M0 × M0) × (M1 × P0 × P0 × M2)
  let T : F →ₗ[A] F :=
    { toFun := fun z =>
        ((0, z.1.1, z.1.2.1), (0, i1 z.2.1, z.2.2.1, eps z.2.2.2.1))
      map_add' := fun y z =>
        Prod.ext (Prod.ext (add_zero 0).symm (Prod.ext rfl rfl))
          (Prod.ext (add_zero 0).symm (Prod.ext (map_add i1 _ _)
            (Prod.ext rfl (map_add eps _ _))))
      map_smul' := fun a z =>
        Prod.ext (Prod.ext (smul_zero a).symm (Prod.ext rfl rfl))
          (Prod.ext (smul_zero a).symm (Prod.ext (map_smul i1 a _)
            (Prod.ext rfl (map_smul eps a _)))) }
  have hT3 : ∀ z : F, T (T (T z)) = 0 := fun z =>
    Prod.ext (Prod.ext rfl (Prod.ext rfl rfl))
      (Prod.ext rfl (Prod.ext (map_zero i1)
        (Prod.ext (map_zero i1) (h2.apply_apply_eq_zero z.2.1.1))))
  have hker1 : ∀ z : F, T z = 0 → ∃ y : F, T (T y) = z := by
    rintro ⟨⟨a, b, c⟩, ⟨m1, p0, q0, m2⟩⟩ hz
    have ha : a = 0 := congr_arg (fun w : F => w.1.2.1) hz
    have hb : b = 0 := congr_arg (fun w : F => w.1.2.2) hz
    have hm1 : m1 = 0 := hi1_inj (by
      have h : i1 m1 = 0 := congr_arg (fun w : F => w.2.2.1) hz
      exact h.trans (map_zero i1).symm)
    have hp0 : p0 = 0 := congr_arg (fun w : F => w.2.2.2.1) hz
    obtain ⟨m', rfl⟩ := hi1_exact q0 (congr_arg (fun w : F => w.2.2.2.2) hz)
    obtain ⟨p', rfl⟩ := heps m2
    subst ha hb hm1 hp0
    exact ⟨((c, 0, 0), (m', p', 0, 0)),
      Prod.ext (Prod.ext rfl (Prod.ext rfl rfl))
        (Prod.ext rfl (Prod.ext (map_zero i1) (Prod.ext rfl rfl)))⟩
  have hker2 : ∀ z : F, T (T z) = 0 → z ∈ LinearMap.range T := by
    rintro ⟨⟨a, b, c⟩, ⟨m1, p0, q0, m2⟩⟩ hz
    have ha : a = 0 := congr_arg (fun w : F => w.1.2.2) hz
    have hm1 : m1 = 0 := hi1_inj (by
      have h : i1 m1 = 0 := congr_arg (fun w : F => w.2.2.2.1) hz
      exact h.trans (map_zero i1).symm)
    obtain ⟨m', rfl⟩ := hi1_exact p0 (congr_arg (fun w : F => w.2.2.2.2) hz)
    obtain ⟨q', rfl⟩ := heps m2
    subst ha hm1
    exact ⟨((b, c, 0), (m', q0, q', 0)), rfl⟩
  -- `F ⧸ range T ≃ₗ[A] M0 × M1 × M2`, which is flat over `A`.
  let qPhi : F →ₗ[A] (M0 × M1 × M2) :=
    { toFun := fun z => (z.1.1, z.2.1, eps z.2.2.1)
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext rfl (map_add eps _ _))
      map_smul' := fun a _ => Prod.ext rfl (Prod.ext rfl (map_smul eps a _)) }
  have hqPhi_ker : LinearMap.ker qPhi = LinearMap.range T := by
    ext ⟨⟨a, b, c⟩, ⟨m1, p0, q0, m2⟩⟩
    constructor
    · intro h
      have ha : a = 0 := congr_arg Prod.fst h
      have hm1 : m1 = 0 := congr_arg (fun w => w.2.1) h
      obtain ⟨m', rfl⟩ := hi1_exact p0 (congr_arg (fun w => w.2.2) h)
      obtain ⟨q', rfl⟩ := heps m2
      subst ha hm1
      exact ⟨((b, c, 0), (m', q0, q', 0)), rfl⟩
    · rintro ⟨y, heq⟩
      rw [← heq]
      exact Prod.ext rfl (Prod.ext rfl (h2.apply_apply_eq_zero y.2.1.1))
  have hqPhi_surj : Function.Surjective qPhi := by
    rintro ⟨a, m1, m2⟩
    obtain ⟨p0, rfl⟩ := heps m2
    exact ⟨((a, 0, 0), (m1, p0, 0, 0)), rfl⟩
  have _ : Module.Flat A (M1 × M2) := flat_prod
  have _ : Module.Flat A (M0 × M1 × M2) := flat_prod
  have hflatFT : Module.Flat A (F ⧸ LinearMap.range T) :=
    Module.Flat.of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ hqPhi_ker.symm).trans
        (qPhi.quotKerEquivOfSurjective hqPhi_surj))
  let R := TruncCubic A
  let I := TruncCubic.sqIdeal A
  let mF : Module R F := TruncCubic.mkModule T hT3
  have hFflat : @Module.Flat R F _ _ mF := TruncCubic.flat_mkModule T hT3 hker1 hker2 hflatFT
  let _ : Module R F := mF
  let N := M0 × P1 × P0 × M2
  let D := syzygyDiff i0 d1 eps
  let _ : Module (R ⧸ I) N := syzygyQuotModule h1 h2
  -- Surjection `psi : F → N` with `ker psi = x^2 • F` inducing `(R ⧸ I) ⊗[R] F ≃ₗ[R ⧸ I] N`.
  let psi : F →+ N :=
    { toFun := fun z => (z.1.1, i0 z.1.2.1 + z.2.1.1, z.2.2.1, eps z.2.2.2.1)
      map_zero' := by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (map_zero eps)))
        simp
      map_add' := fun y z => by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (map_add eps _ _)))
        change i0 (y.1.2.1 + z.1.2.1) + (y.2.1.1 + z.2.1.1) =
          (i0 y.1.2.1 + y.2.1.1) + (i0 z.1.2.1 + z.2.1.1)
        rw [map_add]
        abel }
  have hpsi_smul : ∀ (r : R) (z : F), psi (r • z) = (Ideal.Quotient.mk I r) • psi z := by
    intro r z
    have hDpsi : psi (T z) = D (psi z) := by
      refine Prod.ext rfl (Prod.ext (add_zero (i0 z.1.1)) (Prod.ext ?_ rfl))
      change d1 z.2.1.1 = d1 (i0 z.1.2.1 + z.2.1.1)
      rw [map_add, h1.apply_apply_eq_zero, zero_add]
    have hT2psi : psi (T (T z)) = 0 :=
      Prod.ext rfl (Prod.ext (by change i0 0 + 0 = 0; rw [map_zero, add_zero])
        (Prod.ext (map_zero i1) (h2.apply_apply_eq_zero z.2.1.1)))
    have hconst : ∀ (a : A) (w : F), psi (a • w) = a • psi w := fun a w =>
      Prod.ext rfl (Prod.ext
        (by
          change i0 (a • w.1.2.1) + a • w.2.1.1 = a • (i0 w.1.2.1 + w.2.1.1)
          rw [map_smul, smul_add])
        (Prod.ext rfl (map_smul eps a w.2.2.2.1)))
    change psi (r.c0 • z + r.c1 • T z + r.c2 • T (T z)) = r.c0 • psi z + r.c1 • D (psi z)
    rw [map_add, map_add, hconst, hconst, hconst, hDpsi, hT2psi, smul_zero, add_zero]
  have hpsi_surj : Function.Surjective psi := by
    rintro ⟨m0, p1, p0, m2⟩
    obtain ⟨q0, rfl⟩ := heps m2
    let m1 : M1 := ⟨p1 - i0 (r p1), by change r (p1 - i0 (r p1)) = 0; rw [map_sub, hr, sub_self]⟩
    refine ⟨((m0, r p1, 0), (m1, p0, q0, 0)), ?_⟩
    exact Prod.ext rfl (Prod.ext (add_sub_cancel (i0 (r p1)) p1) (Prod.ext rfl rfl))
  have hpsi_ker : ∀ z : F, psi z = 0 → ∃ y : F, TruncCubic.genX2 A • y = z := by
    rintro ⟨⟨a, b, c⟩, ⟨m1, p0, q0, m2⟩⟩ hz
    have ha : a = 0 := congr_arg Prod.fst hz
    have hbm : i0 b + m1.1 = 0 := congr_arg (fun w : N => w.2.1) hz
    have hb : b = 0 := by
      have := congr_arg r hbm
      rw [map_add, hr, m1.2, add_zero, map_zero] at this
      exact this
    have hm1 : m1 = 0 := Subtype.ext (by rw [hb, map_zero, zero_add] at hbm; exact hbm)
    have hp0 : p0 = 0 := congr_arg (fun w : N => w.2.2.1) hz
    obtain ⟨m', rfl⟩ := hi1_exact q0 (congr_arg (fun w : N => w.2.2.2) hz)
    obtain ⟨p', rfl⟩ := heps m2
    subst ha hb hm1 hp0
    refine ⟨((c, 0, 0), (m', p', 0, 0)), ?_⟩
    change (0 : A) • _ + (0 : A) • T _ + (1 : A) • T (T ((c, 0, 0), (m', p', 0, 0))) = _
    rw [zero_smul, zero_smul, add_zero, zero_add, one_smul]
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl rfl))
      (Prod.ext rfl (Prod.ext (map_zero i1) (Prod.ext rfl rfl)))
  let _ : Module R N := Module.compHom N (Ideal.Quotient.mk I)
  have _ : SMulCommClass R R N :=
    ⟨fun r₁ r₂ n => by
      change Ideal.Quotient.mk I r₁ • (Ideal.Quotient.mk I r₂ • n) =
        Ideal.Quotient.mk I r₂ • (Ideal.Quotient.mk I r₁ • n)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩
  let psiBil : (R ⧸ I) →ₗ[R] F →ₗ[R] N :=
    { toFun := fun s =>
        { toFun := fun z => s • psi z
          map_add' := fun y z => by rw [map_add, smul_add]
          map_smul' := fun r z => by
            change s • psi (r • z) = Ideal.Quotient.mk I r • (s • psi z)
            rw [hpsi_smul, ← mul_smul, mul_comm, mul_smul] }
      map_add' := fun s₁ s₂ => LinearMap.ext fun z => add_smul s₁ s₂ (psi z)
      map_smul' := fun r s => LinearMap.ext fun z => mul_smul (Ideal.Quotient.mk I r) s (psi z) }
  let liftMap : ((R ⧸ I) ⊗[R] F) →ₗ[R ⧸ I] N :=
    { toFun := TensorProduct.lift psiBil
      map_add' := map_add (TensorProduct.lift psiBil)
      map_smul' := fun s t =>
        TensorProduct.induction_on t (by simp)
          (fun s' z => by
            change (s * s') • psi z = s • (s' • psi z)
            exact mul_smul s s' (psi z))
          (fun u v hu hv => by rw [smul_add, map_add, hu, hv, map_add, smul_add]) }
  have hred : ∀ t : (R ⧸ I) ⊗[R] F, ∃ z : F, (1 : R ⧸ I) ⊗ₜ[R] z = t := fun t =>
    TensorProduct.induction_on t ⟨0, tmul_zero _ _⟩
      (fun s z => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
        refine ⟨r • z, ?_⟩
        rw [← smul_tmul, Algebra.smul_def, mul_one]
        rfl)
      (fun _ _ ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ + z₂, by rw [tmul_add, h₁, h₂]⟩)
  have hbij : Function.Bijective liftMap :=
    ⟨(injective_iff_map_eq_zero liftMap).mpr fun t ht => by
        obtain ⟨z, rfl⟩ := hred t
        have hpz : psi z = 0 := by
          change (1 : R ⧸ I) • psi z = 0 at ht
          rwa [one_smul] at ht
        exact (TruncCubic.one_tmul_quot_eq_zero_iff (TruncCubic.genX2 A) z).mpr (hpsi_ker z hpz),
      fun n => by
        obtain ⟨z, rfl⟩ := hpsi_surj n
        exact ⟨(1 : R ⧸ I) ⊗ₜ[R] z, one_smul (R ⧸ I) (psi z)⟩⟩
  exact ⟨F, inferInstance, mF, hFflat, ⟨LinearEquiv.ofBijective liftMap hbij⟩⟩

/-- **Exact flat-lifting characterization**: when `P0` is projective and `M0`, `P1 ⧸ range i0`,
`M2` are flat over `A` (in the same universe as `A`), the syzygy differential module over
`TruncCubic A ⧸ sqIdeal A` has a flat lift to `TruncCubic A` iff `i0` has a retraction. -/
theorem hasFlatLift_syzygy_iff_retraction {M0' P1' P0' M2' : Type u}
    [AddCommGroup M0'] [Module A M0'] [AddCommGroup P1'] [Module A P1']
    [AddCommGroup P0'] [Module A P0'] [AddCommGroup M2'] [Module A M2']
    {i0 : M0' →ₗ[A] P1'} {d1 : P1' →ₗ[A] P0'} {eps : P0' →ₗ[A] M2'}
    (h1 : Function.Exact i0 d1) (h2 : Function.Exact d1 eps) (heps : Function.Surjective eps)
    [Module.Projective A P0'] [Module.Flat A M0']
    [Module.Flat A (P1' ⧸ LinearMap.range i0)] [Module.Flat A M2'] :
    @HasFlatLift (TruncCubic A) _ (TruncCubic.sqIdeal A)
      (M0' × P1' × P0' × M2') _ (syzygyQuotModule h1 h2) ↔
      ∃ r : P1' →ₗ[A] M0', ∀ m0 : M0', r (i0 m0) = m0 := by
  constructor
  · rintro ⟨F, hFa, hFm, hFf, ⟨e⟩⟩
    let _ := hFa; let _ := hFm; have _ := hFf
    exact retraction_of_flat_lift h1 h2 F e
  · rintro ⟨r, hr⟩
    exact exists_flat_lift_of_retraction h1 h2 heps r hr

/-- **Projective-dimension-1 criterion**: when both `P0` and `P1` are projective over `A`, the
syzygy differential module lifts to a flat `(TruncCubic A)`-module iff the first syzygy
`P1 ⧸ range i0` is projective over `A` (i.e., `M2` has projective dimension at most `1`). -/
theorem hasFlatLift_syzygy_iff_projective {M0' P1' P0' M2' : Type u}
    [AddCommGroup M0'] [Module A M0'] [AddCommGroup P1'] [Module A P1']
    [AddCommGroup P0'] [Module A P0'] [AddCommGroup M2'] [Module A M2']
    {i0 : M0' →ₗ[A] P1'} {d1 : P1' →ₗ[A] P0'} {eps : P0' →ₗ[A] M2'}
    (hi0 : Function.Injective i0) (h1 : Function.Exact i0 d1)
    (h2 : Function.Exact d1 eps) (heps : Function.Surjective eps)
    [Module.Projective A P0'] [Module.Projective A P1'] [Module.Flat A M0']
    [Module.Flat A (P1' ⧸ LinearMap.range i0)] [Module.Flat A M2'] :
    @HasFlatLift (TruncCubic A) _ (TruncCubic.sqIdeal A)
      (M0' × P1' × P0' × M2') _ (syzygyQuotModule h1 h2) ↔
      Module.Projective A (P1' ⧸ LinearMap.range i0) := by
  rw [hasFlatLift_syzygy_iff_retraction h1 h2 heps]
  refine ⟨fun ⟨r, hr⟩ => projective_quot_of_retraction r hr, fun hproj => ?_⟩
  have _ : Module.Projective A (P1' ⧸ LinearMap.range i0) := hproj
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property
    (LinearMap.range i0).mkQ LinearMap.id (Submodule.Quotient.mk_surjective _)
  let diffMap : P1' →ₗ[A] P1' := LinearMap.id - sec.comp (LinearMap.range i0).mkQ
  have hmem : ∀ p1 : P1', diffMap p1 ∈ LinearMap.range i0 := fun p1 => by
    refine (Submodule.Quotient.mk_eq_zero (LinearMap.range i0)).mp ?_
    change (LinearMap.range i0).mkQ (p1 - sec ((LinearMap.range i0).mkQ p1)) = 0
    have hs : (LinearMap.range i0).mkQ (sec ((LinearMap.range i0).mkQ p1)) =
        (LinearMap.range i0).mkQ p1 :=
      LinearMap.congr_fun hsec ((LinearMap.range i0).mkQ p1)
    rw [map_sub, hs, sub_self]
  let retRange : P1' →ₗ[A] LinearMap.range i0 :=
    LinearMap.codRestrict (LinearMap.range i0) diffMap hmem
  let isoI0 : M0' ≃ₗ[A] LinearMap.range i0 := LinearEquiv.ofInjective i0 hi0
  refine ⟨isoI0.symm.toLinearMap.comp retRange, fun m0 => ?_⟩
  apply isoI0.injective
  change isoI0 (isoI0.symm (retRange (i0 m0))) = isoI0 m0
  rw [isoI0.apply_symm_apply]
  apply Subtype.ext
  have h0 : (LinearMap.range i0).mkQ (i0 m0) = 0 :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range i0)).mpr ⟨m0, rfl⟩
  change i0 m0 - sec ((LinearMap.range i0).mkQ (i0 m0)) = i0 m0
  rw [h0, map_zero, sub_zero]

end SyzygyObstruction

/-! ### Part 4: Non-projective ideal in the Boolean ring `ℕ → ZMod 2` -/

/-- The countable-product Boolean ring `∏_{n : ℕ} 𝔽₂`. -/
abbrev BoolSeq : Type := ℕ → ZMod 2

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma boolSeq_mul_self (a : BoolSeq) : a * a = a :=
  funext fun n => zmod2_mul_self (a n)

lemma boolSeq_add_self (a : BoolSeq) : a + a = 0 :=
  funext fun n => zmod2_add_self (a n)

/-- Indicator element in `BoolSeq` of a subset `S ⊆ ℕ`. -/
noncomputable def indSeq (S : Set ℕ) : BoolSeq := by
  classical
  exact fun n => if n ∈ S then 1 else 0

lemma indSeq_apply_of_mem {S : Set ℕ} {n : ℕ} (hn : n ∈ S) : indSeq S n = 1 := by
  classical
  change (if n ∈ S then (1 : ZMod 2) else 0) = 1
  exact if_pos hn

lemma indSeq_apply_of_notMem {S : Set ℕ} {n : ℕ} (hn : n ∉ S) : indSeq S n = 0 := by
  classical
  change (if n ∈ S then (1 : ZMod 2) else 0) = 0
  exact if_neg hn

/-- Every finitely generated ideal of `BoolSeq` is principal (hence generated by an idempotent). -/
lemma boolSeq_fg_ideal_principal (K : Ideal BoolSeq) (hK : K.FG) :
    ∃ e : BoolSeq, K = Ideal.span {e} := by
  classical
  rcases hK with ⟨s, rfl⟩
  refine Finset.induction_on s ⟨0, by simp⟩ ?_
  intro a t _ ⟨e, he⟩
  refine ⟨a + e + a * e, ?_⟩
  rw [Finset.coe_insert, Ideal.span_insert, he]
  refine le_antisymm ?_ ?_
  · rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨⟨a, ?_⟩, ⟨e, ?_⟩⟩
    · calc
        a = a + (a * e + a * e) := by rw [boolSeq_add_self, add_zero]
        _ = a * a + a * e + a * a * e := by rw [boolSeq_mul_self]; abel
        _ = (a + e + a * e) * a := by ring
    · calc
        e = e + (a * e + a * e) := by rw [boolSeq_add_self, add_zero]
        _ = a * e + e * e + a * (e * e) := by rw [boolSeq_mul_self]; abel
        _ = (a + e + a * e) * e := by ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have ha : a ∈ Ideal.span {a} ⊔ Ideal.span {e} :=
      Ideal.mem_sup_left (Ideal.subset_span rfl)
    have he' : e ∈ Ideal.span {a} ⊔ Ideal.span {e} :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    exact add_mem (add_mem ha he') ((Ideal.span {a} ⊔ Ideal.span {e}).mul_mem_left a he')

/-- Every module over the Boolean ring `BoolSeq` is flat. -/
theorem boolSeq_module_flat (M : Type v) [AddCommGroup M] [Module BoolSeq M] :
    Module.Flat BoolSeq M := by
  refine Module.Flat.iff_rTensor_injective.mpr fun K hK => ?_
  obtain ⟨e, rfl⟩ := boolSeq_fg_ideal_principal K hK
  let L : Ideal BoolSeq := Ideal.span {e}
  let ret : BoolSeq →ₗ[BoolSeq] L :=
    { toFun := fun a => ⟨a * e, Ideal.mem_span_singleton.mpr ⟨a, mul_comm a e⟩⟩
      map_add' := fun a b => Subtype.ext (add_mul a b e)
      map_smul' := fun c a => Subtype.ext (mul_assoc c a e) }
  have hret : ret.comp L.subtype = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp x.2
    change x.1 * e = x.1
    rw [hb, mul_comm e b, mul_assoc, boolSeq_mul_self]
  have hcomp : (ret.rTensor M).comp (L.subtype.rTensor M) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hret, LinearMap.rTensor_id]
  exact Function.LeftInverse.injective (LinearMap.congr_fun hcomp)

/-- The proper ideal of finitely supported sequences in `BoolSeq`. -/
def finSuppIdeal : Ideal BoolSeq where
  carrier := {a | {n : ℕ | a n ≠ 0}.Finite}
  add_mem' {a b} ha hb :=
    (ha.union hb).subset fun n hn => by
      by_cases han : a n = 0
      · refine Or.inr fun hbn => hn ?_
        change a n + b n = 0
        rw [han, hbn, zero_add]
      · exact Or.inl han
  zero_mem' := by simp
  smul_mem' c {a} ha :=
    ha.subset fun n hn => fun han => hn (by change c n * a n = 0; rw [han, mul_zero])

lemma finSuppIdeal_ne_top : finSuppIdeal ≠ ⊤ := by
  intro h
  have h1 : ({n : ℕ | (1 : BoolSeq) n ≠ 0} : Set ℕ).Finite := by
    change (1 : BoolSeq) ∈ finSuppIdeal
    rw [h]
    exact Submodule.mem_top
  have huniv : ({n : ℕ | (1 : BoolSeq) n ≠ 0} : Set ℕ) = Set.univ :=
    Set.ext fun n => by simp
  rw [huniv] at h1
  exact Set.infinite_univ h1

/-- Any maximal ideal `J` of `BoolSeq` containing `finSuppIdeal` is not projective over
`BoolSeq`. -/
theorem not_projective_of_finSupp_le_maximal (J : Ideal BoolSeq) [hmax : J.IsMaximal]
    (hfin : finSuppIdeal ≤ J) : ¬ Module.Projective BoolSeq J := by
  classical
  intro hproj
  let pi1 : (J →₀ BoolSeq) →ₗ[BoolSeq] J := Finsupp.linearCombination BoolSeq (fun y : J => y)
  have hpi1_surj : Function.Surjective pi1 := fun y =>
    ⟨Finsupp.single y 1, by simp [pi1]⟩
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property pi1 LinearMap.id hpi1_surj
  have hsec_apply : ∀ a : J, ∑ g ∈ (sec a).support, ((sec a) g) * g.1 = a.1 := fun a => by
    have ha : pi1 (sec a) = a := LinearMap.congr_fun hsec a
    have hval : (pi1 (sec a)).1 = a.1 := congr_arg Subtype.val ha
    have hsum : (pi1 (sec a)).1 = ∑ g ∈ (sec a).support, ((sec a) g) * g.1 := by
      change (∑ g ∈ (sec a).support, (sec a) g • g : J).1 = _
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    exact hsum.symm.trans hval
  let basisSeq : ℕ → J := fun n =>
    ⟨Pi.single n 1, hfin ((Set.finite_singleton n).subset fun k hk => by
      by_contra hkn
      exact hk (Pi.single_eq_of_ne hkn 1))⟩
  -- Pointwise determination of `sec a` from the standard idempotents `basisSeq n`.
  have hcoord : ∀ (a : J) (g : J) (n : ℕ),
      (sec a g) n = a.1 n * (sec (basisSeq n) g) n := fun a g n => by
    have hrel : (basisSeq n).1 • a = (fun _ : ℕ => a.1 n) • basisSeq n := by
      apply Subtype.ext
      funext k
      by_cases hkn : k = n
      · subst hkn
        simp [basisSeq]
      · simp [basisSeq, Pi.single_eq_of_ne hkn]
    have hmap := congr_arg (fun z : J => (sec z g) n) hrel
    have hL : (sec ((basisSeq n).1 • a) g) n = (sec a g) n := by
      rw [sec.map_smul]
      simp [basisSeq]
    have hR : (sec ((fun _ : ℕ => a.1 n) • basisSeq n) g) n =
        a.1 n * (sec (basisSeq n) g) n := by
      rw [sec.map_smul]
      rfl
    exact hL.symm.trans (hmap.trans hR)
  let T : J → Set ℕ := fun g => {n : ℕ | (sec (basisSeq n) g) n ≠ 0 ∧ g.1 n ≠ 0}
  -- Every `a : J` can meet only finitely many `T g` (those in `(sec a).support`).
  have hmem_supp : ∀ (a : J) (g : J) {n : ℕ}, n ∈ T g → a.1 n ≠ 0 → g ∈ (sec a).support := by
    intro a g n hng han
    refine Finsupp.mem_support_iff.mpr fun hzero => ?_
    have hmul : a.1 n * (sec (basisSeq n) g) n ≠ 0 := mul_ne_zero han hng.1
    have hval : (sec a g) n = 0 := by rw [hzero]; rfl
    exact hmul (hcoord a g n ▸ hval)
  -- Every `n : ℕ` lies in at least one `T g` and in only finitely many `T g`.
  have hcover : ∀ n : ℕ, ∃ g : J, n ∈ T g := fun n => by
    by_contra hnone
    have hnone' : ∀ g : J, (sec (basisSeq n) g) n ≠ 0 → g.1 n = 0 := fun g hc => by
      by_contra hgn
      exact hnone ⟨g, hc, hgn⟩
    have h1 : (∑ g ∈ (sec (basisSeq n)).support,
        (sec (basisSeq n) g) n * g.1 n) = (1 : ZMod 2) := by
      have := congr_fun (hsec_apply (basisSeq n)) n
      simpa [basisSeq] using this
    have h0 : (∑ g ∈ (sec (basisSeq n)).support,
        (sec (basisSeq n) g) n * g.1 n) = 0 := by
      refine Finset.sum_eq_zero fun g _ => ?_
      by_cases hc : (sec (basisSeq n) g) n = 0
      · rw [hc, zero_mul]
      · rw [hnone' g hc, mul_zero]
    exact one_ne_zero (h1.symm.trans h0)
  have hpoint_fin : ∀ n : ℕ, {g : J | n ∈ T g}.Finite := fun n =>
    (sec (basisSeq n)).support.finite_toSet.subset fun g hg =>
      hmem_supp (basisSeq n) g hg (by simp [basisSeq])
  -- Every indicator `indSeq (T g)` lies in `J`.
  have hind_mem : ∀ g : J, indSeq (T g) ∈ J := fun g => by
    have heq : indSeq (T g) = indSeq (T g) * g.1 := funext fun n => by
      by_cases hn : n ∈ T g
      · rw [Pi.mul_apply, indSeq_apply_of_mem hn, zmod2_eq_one_of_ne_zero hn.2, mul_one]
      · rw [Pi.mul_apply, indSeq_apply_of_notMem hn, zero_mul]
    rw [heq]
    exact J.mul_mem_left (indSeq (T g)) g.2
  -- Finite unions of sets with indicator in `J` still have indicator in `J`.
  have hunion_mem : ∀ (F : Finset J), indSeq (⋃ g ∈ F, T g) ∈ J := fun F => by
    refine Finset.induction_on F ?_ ?_
    · have hemp : indSeq (⋃ g ∈ (∅ : Finset J), T g) = 0 := funext fun n => by
        simp [indSeq_apply_of_notMem]
      rw [hemp]
      exact J.zero_mem
    · intro g s _ ih
      let U : Set ℕ := ⋃ h ∈ s, T h
      have hform : indSeq (⋃ h ∈ insert g s, T h) =
          indSeq (T g) + indSeq U + indSeq (T g) * indSeq U := funext fun n => by
        have hiff : n ∈ (⋃ h ∈ insert g s, T h) ↔ n ∈ T g ∨ n ∈ U := by simp [U]
        by_cases h1 : n ∈ T g <;> by_cases h2 : n ∈ U
        · have hu : n ∈ ⋃ h ∈ insert g s, T h := hiff.mpr (Or.inl h1)
          simp only [Pi.add_apply, Pi.mul_apply, indSeq_apply_of_mem hu,
            indSeq_apply_of_mem h1, indSeq_apply_of_mem h2, mul_one]
          rw [zmod2_add_self, zero_add]
        · have hu : n ∈ ⋃ h ∈ insert g s, T h := hiff.mpr (Or.inl h1)
          simp only [Pi.add_apply, Pi.mul_apply, indSeq_apply_of_mem hu,
            indSeq_apply_of_mem h1, indSeq_apply_of_notMem h2, mul_zero, add_zero]
        · have hu : n ∈ ⋃ h ∈ insert g s, T h := hiff.mpr (Or.inr h2)
          simp only [Pi.add_apply, Pi.mul_apply, indSeq_apply_of_mem hu,
            indSeq_apply_of_notMem h1, indSeq_apply_of_mem h2, zero_mul, zero_add, add_zero]
        · have hu : n ∉ ⋃ h ∈ insert g s, T h := fun h => (hiff.mp h).elim h1 h2
          simp only [Pi.add_apply, Pi.mul_apply, indSeq_apply_of_notMem hu,
            indSeq_apply_of_notMem h1, indSeq_apply_of_notMem h2, zero_mul, add_zero]
      rw [hform]
      exact add_mem (add_mem (hind_mem g) ih) (J.mul_mem_left (indSeq (T g)) ih)
  -- Therefore `G0 = {g : J | (T g).Nonempty}` is infinite.
  let G0 : Set J := {g : J | (T g).Nonempty}
  have hG0_inf : G0.Infinite := by
    intro hG0_fin
    let F : Finset J := hG0_fin.toFinset
    have hone : indSeq (⋃ g ∈ F, T g) = 1 := funext fun n => by
      obtain ⟨g, hng⟩ := hcover n
      have hgF : g ∈ F := hG0_fin.mem_toFinset.mpr ⟨n, hng⟩
      exact indSeq_apply_of_mem (Set.mem_biUnion hgF hng)
    have h1J : (1 : BoolSeq) ∈ J := hone ▸ hunion_mem F
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem J h1J isUnit_one)
  -- Recursively choose `(g_k, n_k)` with `n_k ∈ T (g_k)` and both `g_k`, `n_k` pairwise distinct.
  have hstep : ∀ (k : ℕ) (prev : Fin k → J × ℕ),
      ∃ p : J × ℕ, p.2 ∈ T p.1 ∧ (∀ i : Fin k, p.1 ≠ (prev i).1) ∧
        (∀ i : Fin k, p.2 ≠ (prev i).2) := fun k prev => by
    let bad : Set J :=
      (Set.range fun i : Fin k => (prev i).1) ∪ ⋃ i : Fin k, {g : J | (prev i).2 ∈ T g}
    have hbad_fin : bad.Finite :=
      (Set.finite_range _).union (Set.finite_iUnion fun i => hpoint_fin (prev i).2)
    obtain ⟨g, hgG0, hgBad⟩ := (hG0_inf.sdiff hbad_fin).nonempty
    obtain ⟨n, hng⟩ := hgG0
    refine ⟨(g, n), hng, ?_, ?_⟩
    · intro i hgi
      exact hgBad (Or.inl ⟨i, hgi.symm⟩)
    · intro i hni
      exact hgBad (Or.inr (Set.mem_iUnion.mpr ⟨i, hni ▸ hng⟩))
  let seq : ∀ k : ℕ, (Fin k → J × ℕ) :=
    Nat.rec Fin.elim0 fun k prev =>
      Fin.snoc (α := fun _ => J × ℕ) prev (Classical.choose (hstep k prev))
  have hseq_prefix : ∀ (j k : ℕ) (h : j < k),
      seq k ⟨j, h⟩ = seq (j + 1) (Fin.last j) := by
    intro j k h
    induction k with
    | zero => exact absurd h (Nat.not_lt_zero j)
    | succ m ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hjm | rfl
      · change Fin.snoc (α := fun _ => J × ℕ) (seq m) _ (Fin.castSucc ⟨j, hjm⟩) = _
        rw [Fin.snoc_castSucc]
        exact ih hjm
      · rfl
  let pair : ℕ → J × ℕ := fun k => seq (k + 1) (Fin.last k)
  have hpair_spec : ∀ k : ℕ, (pair k).2 ∈ T (pair k).1 ∧
      (∀ j < k, (pair k).1 ≠ (pair j).1) ∧ (∀ j < k, (pair k).2 ≠ (pair j).2) := fun k => by
    have hspec := Classical.choose_spec (hstep k (seq k))
    have hlast : pair k = Classical.choose (hstep k (seq k)) :=
      Fin.snoc_last (α := fun _ => J × ℕ) (Classical.choose (hstep k (seq k))) (seq k)
    rw [hlast]
    refine ⟨hspec.1, fun j hjk => ?_, fun j hjk => ?_⟩
    · simpa [pair, hseq_prefix j k hjk] using hspec.2.1 ⟨j, hjk⟩
    · simpa [pair, hseq_prefix j k hjk] using hspec.2.2 ⟨j, hjk⟩
  have hg_inj : Function.Injective (fun k => (pair k).1) := fun a b hab => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab.symm ((hpair_spec b).2.1 a h)
    · rfl
    · exact absurd hab ((hpair_spec a).2.1 b h)
  have hn_inj : Function.Injective (fun k => (pair k).2) := fun a b hab => by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab.symm ((hpair_spec b).2.2 a h)
    · rfl
    · exact absurd hab ((hpair_spec a).2.2 b h)
  -- Split `{n_k}` into even and odd indices and use primality of `J`.
  let E0 : Set ℕ := Set.range fun k : ℕ => (pair (2 * k)).2
  let E1 : Set ℕ := Set.range fun k : ℕ => (pair (2 * k + 1)).2
  have hprod : indSeq E0 * indSeq E1 = 0 := funext fun n => by
    by_cases h0 : n ∈ E0
    · have h1 : n ∉ E1 := by
        rintro ⟨l, hl⟩
        rcases h0 with ⟨k, hk⟩
        have hmod : (2 * k) % 2 = (2 * l + 1) % 2 :=
          congr_arg (· % 2) (hn_inj (hk.trans hl.symm))
        simp at hmod
      rw [Pi.mul_apply, indSeq_apply_of_notMem h1, mul_zero]; rfl
    · rw [Pi.mul_apply, indSeq_apply_of_notMem h0, zero_mul]; rfl
  have hprime : J.IsPrime := hmax.isPrime
  have hmem01 : indSeq E0 ∈ J ∨ indSeq E1 ∈ J :=
    hprime.mem_or_mem (hprod.symm ▸ J.zero_mem)
  rcases hmem01 with h0J | h1J
  · let a : J := ⟨indSeq E0, h0J⟩
    have hinf : (Set.range fun k : ℕ => (pair (2 * k)).1).Infinite :=
      Set.infinite_range_of_injective fun k l hkl =>
        Nat.mul_left_cancel Nat.zero_lt_two (hg_inj hkl)
    have hsub : (Set.range fun k : ℕ => (pair (2 * k)).1) ⊆ (sec a).support := by
      rintro _ ⟨k, rfl⟩
      refine hmem_supp a (pair (2 * k)).1 (hpair_spec (2 * k)).1 ?_
      have hmemE : (pair (2 * k)).2 ∈ E0 := ⟨k, rfl⟩
      change indSeq E0 (pair (2 * k)).2 ≠ 0
      rw [indSeq_apply_of_mem hmemE]
      exact one_ne_zero
    exact hinf ((sec a).support.finite_toSet.subset hsub)
  · let a : J := ⟨indSeq E1, h1J⟩
    have hinf : (Set.range fun k : ℕ => (pair (2 * k + 1)).1).Infinite :=
      Set.infinite_range_of_injective fun k l hkl =>
        Nat.mul_left_cancel Nat.zero_lt_two (Nat.succ.inj (hg_inj hkl))
    have hsub : (Set.range fun k : ℕ => (pair (2 * k + 1)).1) ⊆ (sec a).support := by
      rintro _ ⟨k, rfl⟩
      refine hmem_supp a (pair (2 * k + 1)).1 (hpair_spec (2 * k + 1)).1 ?_
      have hmemE : (pair (2 * k + 1)).2 ∈ E1 := ⟨k, rfl⟩
      change indSeq E1 (pair (2 * k + 1)).2 ≠ 0
      rw [indSeq_apply_of_mem hmemE]
      exact one_ne_zero
    exact hinf ((sec a).support.finite_toSet.subset hsub)

/-- Canonical free presentation `(J →₀ A) →ₗ[A] J` of an ideal `J`. -/
noncomputable def idealPres {A : Type u} [CommRing A] (J : Ideal A) : (J →₀ A) →ₗ[A] J :=
  Finsupp.linearCombination A (fun y : J => y)

lemma idealPres_surjective {A : Type u} [CommRing A] (J : Ideal A) :
    Function.Surjective (idealPres J) := fun y =>
  ⟨Finsupp.single y 1, by
    unfold idealPres
    rw [Finsupp.linearCombination_single, one_smul]⟩

lemma idealPres_ker_not_proj_quot {A : Type u} [CommRing A] (J : Ideal A)
    (hnotprojJ : ¬ Module.Projective A J) :
    ¬ Module.Projective A
        ((J →₀ A) ⧸ LinearMap.range (LinearMap.ker (idealPres J)).subtype) := fun hp => by
  have _ : Module.Projective A
      ((J →₀ A) ⧸ LinearMap.range (LinearMap.ker (idealPres J)).subtype) := hp
  let hq : ((J →₀ A) ⧸ LinearMap.range (LinearMap.ker (idealPres J)).subtype) ≃ₗ[A] J :=
    (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype (LinearMap.ker (idealPres J)))).trans
      ((idealPres J).quotKerEquivOfSurjective (idealPres_surjective J))
  exact hnotprojJ (Module.Projective.of_equiv hq)

/-- Extract an opaque two-step projective resolution `0 -> M0 -> P1 -> P0 -> A ⧸ J -> 0` for any
non-projective ideal `J` of `A`, keeping `Finsupp` out of downstream unification. -/
lemma exists_two_step_resolution_of_nonproj_ideal (A : Type u) [CommRing A] (J : Ideal A)
    (hnotprojJ : ¬ Module.Projective A J) :
    ∃ (M0 P1 P0 M2 : Type u)
      (_ : AddCommGroup M0) (_ : Module A M0)
      (_ : AddCommGroup P1) (_ : Module A P1)
      (_ : AddCommGroup P0) (_ : Module A P0)
      (_ : AddCommGroup M2) (_ : Module A M2)
      (i0 : M0 →ₗ[A] P1) (d1 : P1 →ₗ[A] P0) (eps : P0 →ₗ[A] M2),
      Function.Injective i0 ∧ Function.Exact i0 d1 ∧ Function.Exact d1 eps ∧
      Function.Surjective eps ∧ Module.Projective A P0 ∧ Module.Projective A P1 ∧
      ¬ Module.Projective A (P1 ⧸ LinearMap.range i0) := by
  have h1 : Function.Exact (LinearMap.ker (idealPres J)).subtype
      (J.subtype.comp (idealPres J)) := fun p1 =>
    ⟨fun hp1 => ⟨⟨p1, Subtype.ext hp1⟩, rfl⟩,
      by rintro ⟨m0, rfl⟩; change (idealPres J m0.1).1 = 0; rw [m0.2]; rfl⟩
  have h2 : Function.Exact (J.subtype.comp (idealPres J)) J.mkQ := fun p0 => by
    rw [show J.mkQ p0 = 0 ↔ p0 ∈ J from Submodule.Quotient.mk_eq_zero J]
    exact ⟨fun hp0 =>
        let ⟨p1, hp1⟩ := idealPres_surjective J ⟨p0, hp0⟩
        ⟨p1, congr_arg Subtype.val hp1⟩,
      by rintro ⟨p1, rfl⟩; exact (idealPres J p1).2⟩
  exact ⟨LinearMap.ker (idealPres J), J →₀ A, A, A ⧸ J,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    (LinearMap.ker (idealPres J)).subtype, J.subtype.comp (idealPres J), J.mkQ,
    Subtype.val_injective, h1, h2, Submodule.Quotient.mk_surjective J,
    inferInstance, inferInstance, idealPres_ker_not_proj_quot J hnotprojJ⟩

/-- Over any von Neumann regular / absolutely flat commutative ring `A` possessing a non-projective
ideal `J`, there exists a flat `(TruncCubic A ⧸ sqIdeal A)`-module admitting no flat
`(TruncCubic A)`-lift in any universe `Type w`. -/
theorem exists_counterexample_of_nonproj_ideal (A : Type u) [CommRing A]
    (hflat : ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Flat A M)
    (J : Ideal A) (hnotprojJ : ¬ Module.Projective A J) :
    ∃ (R0 : Type u) (_ : CommRing R0) (I0 : Ideal R0)
      (N0 : Type u) (_ : AddCommGroup N0) (_ : Module (R0 ⧸ I0) N0),
      Module.Flat (R0 ⧸ I0) N0 ∧
      ∀ (F : Type w) [AddCommGroup F] [Module R0 F],
        Module.Flat R0 F → IsEmpty (((R0 ⧸ I0) ⊗[R0] F) ≃ₗ[R0 ⧸ I0] N0) := by
  obtain ⟨M0, P1, P0, M2, _, _, _, _, _, _, _, _, i0, d1, eps,
    hi0, h1, h2, heps, hP0, hP1, hnotproj⟩ :=
    exists_two_step_resolution_of_nonproj_ideal A J hnotprojJ
  have _ : Module.Flat A M0 := hflat M0
  have _ : Module.Flat A (P1 ⧸ LinearMap.range i0) := hflat (P1 ⧸ LinearMap.range i0)
  have _ : Module.Flat A M2 := hflat M2
  exact ⟨TruncCubic A, inferInstance, TruncCubic.sqIdeal A,
    M0 × P1 × P0 × M2, inferInstance, syzygyQuotModule h1 h2,
    syzygyQuotModule_flat hi0 h1 h2 heps,
    fun F _ _ hF => not_exists_flat_lift_of_syzygy h1 h2 hnotproj F hF⟩

/-- Small (`Type 0`) counterexample to flat lifting over ring quotients, ruling out flat lifts in
every universe `Type w`. -/
theorem exists_counterexample_small :
    ∃ (R0 : Type) (_ : CommRing R0) (I0 : Ideal R0)
      (N0 : Type) (_ : AddCommGroup N0) (_ : Module (R0 ⧸ I0) N0),
      Module.Flat (R0 ⧸ I0) N0 ∧
      ∀ (F : Type w) [AddCommGroup F] [Module R0 F],
        Module.Flat R0 F → IsEmpty (((R0 ⧸ I0) ⊗[R0] F) ≃ₗ[R0 ⧸ I0] N0) := by
  obtain ⟨J, hJmax, hJle⟩ := finSuppIdeal.exists_le_maximal finSuppIdeal_ne_top
  have _ : J.IsMaximal := hJmax
  exact exists_counterexample_of_nonproj_ideal BoolSeq boolSeq_module_flat J
    (not_projective_of_finSupp_le_maximal J hJle)

/-! ### Part 5: Universe-polymorphic transport and main disproof -/

/-- Ring equivalence `ULift.{u} R0 ≃+* R0`. -/
def uliftRingEquiv (R0 : Type) [CommRing R0] : ULift.{u} R0 ≃+* R0 where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Lifted `S0`-module structure on `ULift.{v} N0`. -/
abbrev uliftModuleInst (S0 : Type) [CommRing S0] (N0 : Type) [AddCommGroup N0] [Module S0 N0] :
    Module S0 (ULift.{v} N0) where
  smul s x := ULift.up (s • x.down)
  one_smul x := congr_arg ULift.up (one_smul S0 x.down)
  mul_smul s t x := congr_arg ULift.up (mul_smul s t x.down)
  smul_zero s := congr_arg ULift.up (smul_zero s)
  smul_add s x y := congr_arg ULift.up (smul_add s x.down y.down)
  add_smul s t x := congr_arg ULift.up (add_smul s t x.down)
  zero_smul x := congr_arg ULift.up (zero_smul S0 x.down)

/-- Linear equivalence `ULift.{v} N0 ≃ₗ[S0] N0`. -/
def uliftLinearEquiv (S0 : Type) [CommRing S0] (N0 : Type) [AddCommGroup N0] [Module S0 N0] :
    letI := uliftModuleInst.{v} S0 N0
    ULift.{v} N0 ≃ₗ[S0] N0 := by
  letI := uliftModuleInst.{v} S0 N0
  exact
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **Disproof of MathOverflow 289825** (universe-polymorphic in both `u` and `v`): not every flat
module over a quotient of a commutative ring lifts to a flat module over the ambient ring. -/
theorem mathoverflow_289825 :
    ¬ (∀ (R : Type u) [CommRing R] (I : Ideal R)
        (N : Type v) [AddCommGroup N] [Module (R ⧸ I) N],
        Module.Flat (R ⧸ I) N → HasFlatLift R I N) := by
  intro h
  obtain ⟨R0, hR0, I0, N0, hN0add, hN0mod, hN0flat, hnoLift⟩ :=
    exists_counterexample_small.{max u v}
  let _ : CommRing R0 := hR0
  let _ : AddCommGroup N0 := hN0add
  let _ : Module (R0 ⧸ I0) N0 := hN0mod
  let R : Type u := ULift.{u} R0
  let eR : R ≃+* R0 := uliftRingEquiv.{u} R0
  let I : Ideal R := Ideal.comap eR.toRingHom I0
  let qHom : R →+* (R0 ⧸ I0) := (Ideal.Quotient.mk I0).comp eR.toRingHom
  have hqSurj : Function.Surjective qHom :=
    (Ideal.Quotient.mk_surjective).comp eR.surjective
  have hqKer : RingHom.ker qHom = I := by
    ext r
    change Ideal.Quotient.mk I0 (eR r) = 0 ↔ eR r ∈ I0
    exact Ideal.Quotient.eq_zero_iff_mem
  let eQ : (R ⧸ I) ≃+* (R0 ⧸ I0) :=
    (Ideal.quotEquivOfEq hqKer.symm).trans (RingHom.quotientKerEquivOfSurjective hqSurj)
  have heQ_mk : ∀ r : R, eQ (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I0 (eR r) :=
    fun _ => rfl
  let N : Type v := ULift.{v} N0
  let _ : Module (R0 ⧸ I0) N := uliftModuleInst.{v} (R0 ⧸ I0) N0
  have _ : Module.Flat (R0 ⧸ I0) N :=
    Module.Flat.of_linearEquiv (uliftLinearEquiv.{v} (R0 ⧸ I0) N0)
  let _ : Module (R ⧸ I) N := Module.compHom N eQ.toRingHom
  have hNflat : Module.Flat (R ⧸ I) N := flat_compHom_of_ringEquiv eQ N
  obtain ⟨F, hFadd, hFmod, hFflat, ⟨eLift⟩⟩ := h R I N hNflat
  let _ : AddCommGroup F := hFadd
  let _ : Module R F := hFmod
  have hsmulR : ∀ (r : R) (s : R ⧸ I) (z : F), (r • s) ⊗ₜ[R] z = s ⊗ₜ[R] (r • z) :=
    fun r s z => smul_tmul r s z
  let _ : Module R0 F := Module.compHom F eR.symm.toRingHom
  have hFflat0 : Module.Flat R0 F := flat_compHom_of_ringEquiv eR.symm F
  -- Transport `eLift : ((R ⧸ I) ⊗[R] F) ≃ₗ[R ⧸ I] N` to `((R0 ⧸ I0) ⊗[R0] F) ≃ₗ[R0 ⧸ I0] N0`.
  let tFwd : ((R ⧸ I) ⊗[R] F) →+ ((R0 ⧸ I0) ⊗[R0] F) :=
    TensorProduct.liftAddHom
      { toFun := fun s =>
          { toFun := fun z => eQ s ⊗ₜ[R0] z
            map_zero' := tmul_zero _ _
            map_add' := fun z₁ z₂ => tmul_add _ z₁ z₂ }
        map_zero' := AddMonoidHom.ext fun z => by
          change eQ 0 ⊗ₜ[R0] z = 0
          rw [map_zero, zero_tmul]
        map_add' := fun s₁ s₂ => AddMonoidHom.ext fun z => by
          change eQ (s₁ + s₂) ⊗ₜ[R0] z = eQ s₁ ⊗ₜ[R0] z + eQ s₂ ⊗ₜ[R0] z
          rw [map_add, add_tmul] }
      (fun r s z => by
        have hrz : r • z = (eR r : R0) • z := by
          change r • z = eR.symm (eR r) • z
          simp
        change eQ (Ideal.Quotient.mk I r * s) ⊗ₜ[R0] z = eQ s ⊗ₜ[R0] (r • z)
        rw [map_mul, heQ_mk, hrz]
        exact TensorProduct.smul_tmul (R := R0) (eR r) (eQ s) z)
  let tBwd : ((R0 ⧸ I0) ⊗[R0] F) →+ ((R ⧸ I) ⊗[R] F) :=
    TensorProduct.liftAddHom
      { toFun := fun s0 =>
          { toFun := fun z => eQ.symm s0 ⊗ₜ[R] z
            map_zero' := tmul_zero _ _
            map_add' := fun z₁ z₂ => tmul_add _ z₁ z₂ }
        map_zero' := AddMonoidHom.ext fun z => by
          change eQ.symm 0 ⊗ₜ[R] z = 0
          rw [map_zero, zero_tmul]
        map_add' := fun s₁ s₂ => AddMonoidHom.ext fun z => by
          change eQ.symm (s₁ + s₂) ⊗ₜ[R] z = eQ.symm s₁ ⊗ₜ[R] z + eQ.symm s₂ ⊗ₜ[R] z
          rw [map_add, add_tmul] }
      (fun r0 s0 z => by
        have hmk : eQ.symm (Ideal.Quotient.mk I0 r0) = Ideal.Quotient.mk I (eR.symm r0) :=
          eQ.injective (by rw [eQ.apply_symm_apply, heQ_mk, eR.apply_symm_apply])
        change eQ.symm (Ideal.Quotient.mk I0 r0 * s0) ⊗ₜ[R] z =
          eQ.symm s0 ⊗ₜ[R] (eR.symm r0 • z)
        rw [map_mul, hmk]
        exact hsmulR (eR.symm r0) (eQ.symm s0) z)
  let iso0 : ((R0 ⧸ I0) ⊗[R0] F) ≃ₗ[R0 ⧸ I0] N0 :=
    { toFun := fun t => (eLift (tBwd t)).down
      invFun := fun n0 => tFwd (eLift.symm (ULift.up n0))
      map_add' := fun t₁ t₂ => by rw [map_add, map_add]; rfl
      map_smul' := fun s0 t => by
        have htb : tBwd (s0 • t) = eQ.symm s0 • tBwd t :=
          TensorProduct.induction_on t (by simp)
            (fun s' z => by
              change eQ.symm (s0 * s') ⊗ₜ[R] z = eQ.symm s0 • (eQ.symm s' ⊗ₜ[R] z)
              rw [map_mul]
              rfl)
            (fun u v hu hv => by rw [smul_add, map_add, hu, hv, map_add, smul_add])
        change (eLift (tBwd (s0 • t))).down = s0 • (eLift (tBwd t)).down
        rw [htb, eLift.map_smul]
        change (eQ (eQ.symm s0)) • (eLift (tBwd t)).down = _
        rw [eQ.apply_symm_apply]
      left_inv := fun t => by
        have hcomp : tFwd (tBwd t) = t :=
          TensorProduct.induction_on t (by simp)
            (fun s0 z => by
              change eQ (eQ.symm s0) ⊗ₜ[R0] z = s0 ⊗ₜ[R0] z
              rw [eQ.apply_symm_apply])
            (fun u v hu hv => by rw [map_add, map_add, hu, hv])
        change tFwd (eLift.symm (eLift (tBwd t))) = t
        rw [eLift.symm_apply_apply, hcomp]
      right_inv := fun n0 => by
        have hcomp : ∀ t : (R ⧸ I) ⊗[R] F, tBwd (tFwd t) = t := fun t =>
          TensorProduct.induction_on t (by simp)
            (fun s z => by
              change eQ.symm (eQ s) ⊗ₜ[R] z = s ⊗ₜ[R] z
              rw [eQ.symm_apply_apply])
            (fun u v hu hv => by rw [map_add, map_add, hu, hv])
        change (eLift (tBwd (tFwd (eLift.symm (ULift.up n0))))).down = n0
        rw [hcomp, eLift.apply_symm_apply] }
  exact (hnoLift F hFflat0).false iso0

end Mathoverflow289825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289825.main) :=
  Mathoverflow289825.mathoverflow_289825
