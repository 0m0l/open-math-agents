import OMAStatements.S_mo_32310
import Mathlib

/-!
# Disproof of MathOverflow 32310

We construct, in every universe `u`, a commutative Noetherian ring `R : Type u` and finitely
generated `R`-modules `M, N : ModuleCat.{u} R` such that for every `m : ℕ`,
`Module.annihilator R (Abelian.Ext M N (m + 1))` equals a prime ideal `𝔭_m` with `𝔭_m` pairwise
distinct, so `minimalPrimesExt R M N (m + 1) = {𝔭_m}` is neither eventually periodic nor even
finitely valued.

Specifically, for a characteristic-zero field `K : Type u` (`ULift ℚ`):
- `R = K[t][x₁, x₂, x₃, x₄] / (x₁², x₂², x₃², x₄², x₃x₄, x₁x₃ + 2x₂x₃, x₁x₄ + x₂x₄, 𝔪³)` is
  realized directly as an 8-tuple of polynomials in `K[t]` (free of rank 8 over `K[t]`, hence
  Noetherian).
- `M = R² / im(D₀)` admits an explicit 2-generated free resolution with differentials
  `D_{2k} = [[x₄, 2^{2k} x₂], [x₁, x₃]]` and `D_{2k+1} = [[x₃, 2^{2k+1} x₁], [2x₂, 2x₄]]`,
  whose exactness is verified by explicit closed-form preimages.
- `N = K[t] × K[t]` has `R`-action where `x₁, x₂, x₃` send `(e, f) ↦ (0, e)` and `x₄` sends
  `(e, f) ↦ (0, t e)`.
- Dimension shifting via `Abelian.Ext` long exact sequences yields
  `Module.annihilator R (Abelian.Ext M N (m + 1)) = ker (r ↦ r.c0.eval (2^m)) = 𝔭_m`.
-/

namespace MO32310

noncomputable section

open CategoryTheory

universe u

section Construction

variable {K : Type u} [Field K]

/-- Polynomials over `K` in one variable `t`. -/
abbrev P (K : Type u) [Field K] := Polynomial K

/-- The commutative `K[t]`-algebra
`K[t][x₁, x₂, x₃, x₄] / (x₁², x₂², x₃², x₄², x₃x₄, x₁x₃ + 2x₂x₃, x₁x₄ + x₂x₄, 𝔪³)`,
with `K[t]`-basis `1, x₁, x₂, x₃, x₄, z₁ = x₁x₂, z₂ = x₂x₃, z₃ = x₂x₄`. -/
structure R (K : Type u) [Field K] where
  c0 : P K
  x1 : P K
  x2 : P K
  x3 : P K
  x4 : P K
  z1 : P K
  z2 : P K
  z3 : P K

namespace R

lemma ext {a b : R K}
    (hc0 : a.c0 = b.c0) (hx1 : a.x1 = b.x1) (hx2 : a.x2 = b.x2) (hx3 : a.x3 = b.x3)
    (hx4 : a.x4 = b.x4) (hz1 : a.z1 = b.z1) (hz2 : a.z2 = b.z2) (hz3 : a.z3 = b.z3) :
    a = b := by
  cases a; cases b; simp_all

def zero : R K := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : R K := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

def add (a b : R K) : R K :=
  ⟨a.c0 + b.c0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3,
   a.x4 + b.x4, a.z1 + b.z1, a.z2 + b.z2, a.z3 + b.z3⟩

def neg (a : R K) : R K :=
  ⟨-a.c0, -a.x1, -a.x2, -a.x3, -a.x4, -a.z1, -a.z2, -a.z3⟩

def sub (a b : R K) : R K :=
  ⟨a.c0 - b.c0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3,
   a.x4 - b.x4, a.z1 - b.z1, a.z2 - b.z2, a.z3 - b.z3⟩

def mul (a b : R K) : R K :=
  ⟨a.c0 * b.c0,
   a.c0 * b.x1 + a.x1 * b.c0,
   a.c0 * b.x2 + a.x2 * b.c0,
   a.c0 * b.x3 + a.x3 * b.c0,
   a.c0 * b.x4 + a.x4 * b.c0,
   a.c0 * b.z1 + a.z1 * b.c0 + a.x1 * b.x2 + a.x2 * b.x1,
   a.c0 * b.z2 + a.z2 * b.c0 + a.x2 * b.x3 + a.x3 * b.x2 - 2 * (a.x1 * b.x3 + a.x3 * b.x1),
   a.c0 * b.z3 + a.z3 * b.c0 + a.x2 * b.x4 + a.x4 * b.x2 - (a.x1 * b.x4 + a.x4 * b.x1)⟩

def psmul (p : P K) (a : R K) : R K :=
  ⟨p * a.c0, p * a.x1, p * a.x2, p * a.x3, p * a.x4, p * a.z1, p * a.z2, p * a.z3⟩

instance : Zero (R K) := ⟨zero⟩
instance : One (R K) := ⟨one⟩
instance : Add (R K) := ⟨add⟩
instance : Neg (R K) := ⟨neg⟩
instance : Sub (R K) := ⟨sub⟩
instance : Mul (R K) := ⟨mul⟩
instance : SMul (P K) (R K) := ⟨psmul⟩

@[simp] lemma zero_c0 : (0 : R K).c0 = 0 := rfl
@[simp] lemma zero_x1 : (0 : R K).x1 = 0 := rfl
@[simp] lemma zero_x2 : (0 : R K).x2 = 0 := rfl
@[simp] lemma zero_x3 : (0 : R K).x3 = 0 := rfl
@[simp] lemma zero_x4 : (0 : R K).x4 = 0 := rfl
@[simp] lemma zero_z1 : (0 : R K).z1 = 0 := rfl
@[simp] lemma zero_z2 : (0 : R K).z2 = 0 := rfl
@[simp] lemma zero_z3 : (0 : R K).z3 = 0 := rfl

@[simp] lemma one_c0 : (1 : R K).c0 = 1 := rfl
@[simp] lemma one_x1 : (1 : R K).x1 = 0 := rfl
@[simp] lemma one_x2 : (1 : R K).x2 = 0 := rfl
@[simp] lemma one_x3 : (1 : R K).x3 = 0 := rfl
@[simp] lemma one_x4 : (1 : R K).x4 = 0 := rfl
@[simp] lemma one_z1 : (1 : R K).z1 = 0 := rfl
@[simp] lemma one_z2 : (1 : R K).z2 = 0 := rfl
@[simp] lemma one_z3 : (1 : R K).z3 = 0 := rfl

@[simp] lemma add_c0 (a b : R K) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_x1 (a b : R K) : (a + b).x1 = a.x1 + b.x1 := rfl
@[simp] lemma add_x2 (a b : R K) : (a + b).x2 = a.x2 + b.x2 := rfl
@[simp] lemma add_x3 (a b : R K) : (a + b).x3 = a.x3 + b.x3 := rfl
@[simp] lemma add_x4 (a b : R K) : (a + b).x4 = a.x4 + b.x4 := rfl
@[simp] lemma add_z1 (a b : R K) : (a + b).z1 = a.z1 + b.z1 := rfl
@[simp] lemma add_z2 (a b : R K) : (a + b).z2 = a.z2 + b.z2 := rfl
@[simp] lemma add_z3 (a b : R K) : (a + b).z3 = a.z3 + b.z3 := rfl

@[simp] lemma neg_c0 (a : R K) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_x1 (a : R K) : (-a).x1 = -a.x1 := rfl
@[simp] lemma neg_x2 (a : R K) : (-a).x2 = -a.x2 := rfl
@[simp] lemma neg_x3 (a : R K) : (-a).x3 = -a.x3 := rfl
@[simp] lemma neg_x4 (a : R K) : (-a).x4 = -a.x4 := rfl
@[simp] lemma neg_z1 (a : R K) : (-a).z1 = -a.z1 := rfl
@[simp] lemma neg_z2 (a : R K) : (-a).z2 = -a.z2 := rfl
@[simp] lemma neg_z3 (a : R K) : (-a).z3 = -a.z3 := rfl

@[simp] lemma sub_c0 (a b : R K) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_x1 (a b : R K) : (a - b).x1 = a.x1 - b.x1 := rfl
@[simp] lemma sub_x2 (a b : R K) : (a - b).x2 = a.x2 - b.x2 := rfl
@[simp] lemma sub_x3 (a b : R K) : (a - b).x3 = a.x3 - b.x3 := rfl
@[simp] lemma sub_x4 (a b : R K) : (a - b).x4 = a.x4 - b.x4 := rfl
@[simp] lemma sub_z1 (a b : R K) : (a - b).z1 = a.z1 - b.z1 := rfl
@[simp] lemma sub_z2 (a b : R K) : (a - b).z2 = a.z2 - b.z2 := rfl
@[simp] lemma sub_z3 (a b : R K) : (a - b).z3 = a.z3 - b.z3 := rfl

@[simp] lemma mul_c0 (a b : R K) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_x1 (a b : R K) : (a * b).x1 = a.c0 * b.x1 + a.x1 * b.c0 := rfl
@[simp] lemma mul_x2 (a b : R K) : (a * b).x2 = a.c0 * b.x2 + a.x2 * b.c0 := rfl
@[simp] lemma mul_x3 (a b : R K) : (a * b).x3 = a.c0 * b.x3 + a.x3 * b.c0 := rfl
@[simp] lemma mul_x4 (a b : R K) : (a * b).x4 = a.c0 * b.x4 + a.x4 * b.c0 := rfl
@[simp] lemma mul_z1 (a b : R K) :
    (a * b).z1 = a.c0 * b.z1 + a.z1 * b.c0 + a.x1 * b.x2 + a.x2 * b.x1 := rfl
@[simp] lemma mul_z2 (a b : R K) :
    (a * b).z2 = a.c0 * b.z2 + a.z2 * b.c0 + a.x2 * b.x3 + a.x3 * b.x2 -
      2 * (a.x1 * b.x3 + a.x3 * b.x1) := rfl
@[simp] lemma mul_z3 (a b : R K) :
    (a * b).z3 = a.c0 * b.z3 + a.z3 * b.c0 + a.x2 * b.x4 + a.x4 * b.x2 -
      (a.x1 * b.x4 + a.x4 * b.x1) := rfl

@[simp] lemma psmul_c0 (p : P K) (a : R K) : (p • a).c0 = p * a.c0 := rfl
@[simp] lemma psmul_x1 (p : P K) (a : R K) : (p • a).x1 = p * a.x1 := rfl
@[simp] lemma psmul_x2 (p : P K) (a : R K) : (p • a).x2 = p * a.x2 := rfl
@[simp] lemma psmul_x3 (p : P K) (a : R K) : (p • a).x3 = p * a.x3 := rfl
@[simp] lemma psmul_x4 (p : P K) (a : R K) : (p • a).x4 = p * a.x4 := rfl
@[simp] lemma psmul_z1 (p : P K) (a : R K) : (p • a).z1 = p * a.z1 := rfl
@[simp] lemma psmul_z2 (p : P K) (a : R K) : (p • a).z2 = p * a.z2 := rfl
@[simp] lemma psmul_z3 (p : P K) (a : R K) : (p • a).z3 = p * a.z3 := rfl

instance : CommRing (R K) where
  add_assoc a b c := by apply R.ext <;> simp [add_assoc]
  zero_add a := by apply R.ext <;> simp
  add_zero a := by apply R.ext <;> simp
  add_comm a b := by apply R.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply R.ext <;> simp
  sub_eq_add_neg a b := by apply R.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply R.ext <;> simp <;> ring
  one_mul a := by apply R.ext <;> simp
  mul_one a := by apply R.ext <;> simp
  zero_mul a := by apply R.ext <;> simp
  mul_zero a := by apply R.ext <;> simp
  left_distrib a b c := by apply R.ext <;> simp <;> ring
  right_distrib a b c := by apply R.ext <;> simp <;> ring
  mul_comm a b := by apply R.ext <;> simp <;> ring

def ofP : P K →+* R K where
  toFun p := ⟨p, 0, 0, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by apply R.ext <;> simp
  map_zero' := rfl
  map_add' p q := by apply R.ext <;> simp

@[simp] lemma ofP_c0 (p : P K) : (ofP p).c0 = p := rfl
@[simp] lemma ofP_x1 (p : P K) : (ofP p).x1 = 0 := rfl
@[simp] lemma ofP_x2 (p : P K) : (ofP p).x2 = 0 := rfl
@[simp] lemma ofP_x3 (p : P K) : (ofP p).x3 = 0 := rfl
@[simp] lemma ofP_x4 (p : P K) : (ofP p).x4 = 0 := rfl
@[simp] lemma ofP_z1 (p : P K) : (ofP p).z1 = 0 := rfl
@[simp] lemma ofP_z2 (p : P K) : (ofP p).z2 = 0 := rfl
@[simp] lemma ofP_z3 (p : P K) : (ofP p).z3 = 0 := rfl

instance : Algebra (P K) (R K) where
  algebraMap := ofP
  smul := psmul
  smul_def' p a := by apply R.ext <;> simp
  commutes' p a := mul_comm _ _

/-- `K[t]`-linear equivalence `R K ≃ₗ[K[t]] (Fin 8 → K[t])`. -/
def toFin8 : R K ≃ₗ[P K] (Fin 8 → P K) where
  toFun a i := match i with
    | ⟨0, _⟩ => a.c0
    | ⟨1, _⟩ => a.x1
    | ⟨2, _⟩ => a.x2
    | ⟨3, _⟩ => a.x3
    | ⟨4, _⟩ => a.x4
    | ⟨5, _⟩ => a.z1
    | ⟨6, _⟩ => a.z2
    | ⟨7, _⟩ => a.z3
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
  left_inv a := by cases a; rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl
  map_add' a b := by
    funext i
    fin_cases i <;> rfl
  map_smul' p a := by
    funext i
    fin_cases i <;> rfl

instance : Module.Finite (P K) (R K) :=
  Module.Finite.equiv toFin8.symm

instance : IsNoetherianRing (R K) :=
  IsNoetherianRing.of_finite (P K) (R K)

def X1 : R K := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def X2 : R K := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def X3 : R K := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
def X4 : R K := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def ofC (c : K) : R K := ofP (Polynomial.C c)

@[simp] lemma X1_c0 : (X1 : R K).c0 = 0 := rfl
@[simp] lemma X1_x1 : (X1 : R K).x1 = 1 := rfl
@[simp] lemma X1_x2 : (X1 : R K).x2 = 0 := rfl
@[simp] lemma X1_x3 : (X1 : R K).x3 = 0 := rfl
@[simp] lemma X1_x4 : (X1 : R K).x4 = 0 := rfl
@[simp] lemma X1_z1 : (X1 : R K).z1 = 0 := rfl
@[simp] lemma X1_z2 : (X1 : R K).z2 = 0 := rfl
@[simp] lemma X1_z3 : (X1 : R K).z3 = 0 := rfl

@[simp] lemma X2_c0 : (X2 : R K).c0 = 0 := rfl
@[simp] lemma X2_x1 : (X2 : R K).x1 = 0 := rfl
@[simp] lemma X2_x2 : (X2 : R K).x2 = 1 := rfl
@[simp] lemma X2_x3 : (X2 : R K).x3 = 0 := rfl
@[simp] lemma X2_x4 : (X2 : R K).x4 = 0 := rfl
@[simp] lemma X2_z1 : (X2 : R K).z1 = 0 := rfl
@[simp] lemma X2_z2 : (X2 : R K).z2 = 0 := rfl
@[simp] lemma X2_z3 : (X2 : R K).z3 = 0 := rfl

@[simp] lemma X3_c0 : (X3 : R K).c0 = 0 := rfl
@[simp] lemma X3_x1 : (X3 : R K).x1 = 0 := rfl
@[simp] lemma X3_x2 : (X3 : R K).x2 = 0 := rfl
@[simp] lemma X3_x3 : (X3 : R K).x3 = 1 := rfl
@[simp] lemma X3_x4 : (X3 : R K).x4 = 0 := rfl
@[simp] lemma X3_z1 : (X3 : R K).z1 = 0 := rfl
@[simp] lemma X3_z2 : (X3 : R K).z2 = 0 := rfl
@[simp] lemma X3_z3 : (X3 : R K).z3 = 0 := rfl

@[simp] lemma X4_c0 : (X4 : R K).c0 = 0 := rfl
@[simp] lemma X4_x1 : (X4 : R K).x1 = 0 := rfl
@[simp] lemma X4_x2 : (X4 : R K).x2 = 0 := rfl
@[simp] lemma X4_x3 : (X4 : R K).x3 = 0 := rfl
@[simp] lemma X4_x4 : (X4 : R K).x4 = 1 := rfl
@[simp] lemma X4_z1 : (X4 : R K).z1 = 0 := rfl
@[simp] lemma X4_z2 : (X4 : R K).z2 = 0 := rfl
@[simp] lemma X4_z3 : (X4 : R K).z3 = 0 := rfl

@[simp] lemma ofC_c0 (c : K) : (ofC c).c0 = Polynomial.C c := rfl
@[simp] lemma ofC_x1 (c : K) : (ofC c).x1 = 0 := rfl
@[simp] lemma ofC_x2 (c : K) : (ofC c).x2 = 0 := rfl
@[simp] lemma ofC_x3 (c : K) : (ofC c).x3 = 0 := rfl
@[simp] lemma ofC_x4 (c : K) : (ofC c).x4 = 0 := rfl
@[simp] lemma ofC_z1 (c : K) : (ofC c).z1 = 0 := rfl
@[simp] lemma ofC_z2 (c : K) : (ofC c).z2 = 0 := rfl
@[simp] lemma ofC_z3 (c : K) : (ofC c).z3 = 0 := rfl

/-- Evaluation ring homomorphism `r ↦ r.c0.eval a`. -/
def ev (a : K) : R K →+* K where
  toFun r := r.c0.eval a
  map_one' := by simp
  map_mul' r s := by simp
  map_zero' := by simp
  map_add' r s := by simp

/-- The prime (in fact maximal) ideal `𝔭_n = ker (r ↦ r.c0.eval (2^n))`. -/
def primeIdeal (n : ℕ) : Ideal (R K) :=
  RingHom.ker (ev ((2 : K) ^ n))

instance primeIdeal_isPrime (n : ℕ) : (primeIdeal (K := K) n).IsPrime :=
  RingHom.ker_isPrime (ev ((2 : K) ^ n))

lemma mem_primeIdeal_iff (n : ℕ) (r : R K) :
    r ∈ primeIdeal (K := K) n ↔ r.c0.eval ((2 : K) ^ n) = 0 :=
  Iff.rfl

end R

lemma poly_C_two : (Polynomial.C (2 : K) : P K) = 2 :=
  map_ofNat Polynomial.C 2

/-- The free rank-2 module `R²`. -/
abbrev R2 (K : Type u) [Field K] := R K × R K

/-- Even differential `D_even c (u, v) = (X₄ u + c X₂ v, X₁ u + X₃ v)`. -/
def Deven (c : K) : R2 K →ₗ[R K] R2 K where
  toFun p := (R.X4 * p.1 + (R.ofC c * R.X2) * p.2, R.X1 * p.1 + R.X3 * p.2)
  map_add' p q := by apply Prod.ext <;> apply R.ext <;> simp <;> ring
  map_smul' r p := by
    change (R.X4 * (r * p.1) + R.ofC c * R.X2 * (r * p.2),
            R.X1 * (r * p.1) + R.X3 * (r * p.2)) =
           (r * (R.X4 * p.1 + R.ofC c * R.X2 * p.2),
            r * (R.X1 * p.1 + R.X3 * p.2))
    apply Prod.ext <;> apply R.ext <;> simp <;> ring

/-- Odd differential `D_odd d (u, v) = (X₃ u + d X₁ v, 2 X₂ u + 2 X₄ v)`. -/
def Dodd (d : K) : R2 K →ₗ[R K] R2 K where
  toFun p := (R.X3 * p.1 + (R.ofC d * R.X1) * p.2,
              (R.ofC 2 * R.X2) * p.1 + (R.ofC 2 * R.X4) * p.2)
  map_add' p q := by apply Prod.ext <;> apply R.ext <;> simp <;> ring
  map_smul' r p := by
    change (R.X3 * (r * p.1) + R.ofC d * R.X1 * (r * p.2),
            R.ofC 2 * R.X2 * (r * p.1) + R.ofC 2 * R.X4 * (r * p.2)) =
           (r * (R.X3 * p.1 + R.ofC d * R.X1 * p.2),
            r * (R.ofC 2 * R.X2 * p.1 + R.ofC 2 * R.X4 * p.2))
    apply Prod.ext <;> apply R.ext <;> simp <;> ring

lemma Deven_comp_Dodd (c : K) (p : R2 K) :
    Deven c (Dodd (2 * c) p) = 0 := by
  rcases p with ⟨u, v⟩
  apply Prod.ext <;>
  · apply R.ext <;> simp [Deven, Dodd, poly_C_two] <;> ring

lemma Dodd_comp_Deven (d : K) (p : R2 K) :
    Dodd d (Deven (2 * d) p) = 0 := by
  rcases p with ⟨u, v⟩
  apply Prod.ext <;>
  · apply R.ext <;> simp [Deven, Dodd, poly_C_two] <;> ring

lemma ker_Deven_le_range_Dodd [CharZero K] {c : K} (hc : c ≠ 0) {p : R2 K}
    (hp : Deven c p = 0) : ∃ w : R2 K, Dodd (2 * c) w = p := by
  rcases p with ⟨u, v⟩
  have h1 : (Deven c (u, v)).1 = 0 := congrArg Prod.fst hp
  have h2 : (Deven c (u, v)).2 = 0 := congrArg Prod.snd hp
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have h2cK : (2 * c : K) ≠ 0 := mul_ne_zero h2K hc
  have hu0 : u.c0 = 0 := by
    have := congrArg R.x4 h1
    simpa [Deven] using this
  have hv0 : v.c0 = 0 := by
    have := congrArg R.x3 h2
    simpa [Deven] using this
  have hv1 : v.x1 = 0 := by
    have := congrArg R.z1 h1
    simp [Deven] at this
    exact this.resolve_left hc
  have hv3 : v.x3 = 0 := by
    have := congrArg R.z2 h1
    simp [Deven] at this
    exact this.resolve_left hc
  have hu2 : u.x2 = 0 := by
    have := congrArg R.z1 h2
    simpa [Deven] using this
  have hu4 : u.x4 = 0 := by
    have := congrArg R.z3 h2
    simp [Deven] at this
    exact this
  have hu1 : u.x1 = Polynomial.C c * v.x4 := by
    have := congrArg R.z3 h1
    simp [Deven, hu2] at this
    linear_combination -this
  have hv2 : v.x2 = 2 * u.x3 := by
    have := congrArg R.z2 h2
    simp [Deven, hv1] at this
    linear_combination this
  let inv2 : P K := Polynomial.C (2⁻¹ : K)
  let inv2c : P K := Polynomial.C ((2 * c)⁻¹ : K)
  have h2_inv2 : (2 : P K) * inv2 = 1 := by
    rw [← poly_C_two (K := K)]
    change Polynomial.C (2 : K) * Polynomial.C (2⁻¹ : K) = 1
    rw [← map_mul, mul_inv_cancel₀ h2K, map_one]
  have h2c_inv2c : Polynomial.C (2 : K) * Polynomial.C c * inv2c = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h2cK, map_one]
  have hmul1 : Polynomial.C (2 : K) * Polynomial.C c * inv2 = Polynomial.C c := by
    change Polynomial.C (2 : K) * Polynomial.C c * Polynomial.C (2⁻¹ : K) = Polynomial.C c
    rw [← map_mul, ← map_mul]
    congr 1
    field_simp [h2K]
  have hmul2 : (2 : P K) * inv2c * Polynomial.C c = 1 := by
    rw [← poly_C_two (K := K)]
    change Polynomial.C (2 : K) * Polynomial.C ((2 * c)⁻¹ : K) * Polynomial.C c = 1
    rw [← map_mul, ← map_mul]
    have : (2 : K) * (2 * c)⁻¹ * c = 1 := by field_simp [h2K, hc]
    rw [this, map_one]
  let wu : R K :=
    ⟨u.x3, inv2 * v.z1, u.z2 + v.z1, inv2 * v.z2,
     inv2c * (Polynomial.C c * v.z3 - u.z1), 0, 0, 0⟩
  let wv : R K :=
    ⟨inv2 * v.x4, 0, inv2c * u.z1, 0, -(inv2c * u.z3), 0, 0, 0⟩
  refine ⟨(wu, wv), ?_⟩
  apply Prod.ext
  · apply R.ext
    · simp [Dodd, wu, wv, hu0]
    · simp [Dodd, wu, wv, hu1]
      linear_combination v.x4 * hmul1
    · simp [Dodd, wu, wv, hu2]
    · simp [Dodd, wu, wv]
    · simp [Dodd, wu, wv, hu4]
    · simp [Dodd, wu, wv]
      linear_combination u.z1 * h2c_inv2c
    · simp [Dodd, wu, wv]
      linear_combination -v.z1 * h2_inv2
    · simp [Dodd, wu, wv]
      linear_combination u.z3 * h2c_inv2c
  · apply R.ext
    · simp [Dodd, wu, wv, hv0]
    · simp [Dodd, wu, wv, hv1]
    · simp [Dodd, wu, wv, hv2, poly_C_two]
    · simp [Dodd, wu, wv, hv3]
    · simp [Dodd, wu, wv, poly_C_two]
      linear_combination v.x4 * h2_inv2
    · simp [Dodd, wu, wv, poly_C_two]
      linear_combination v.z1 * h2_inv2
    · simp [Dodd, wu, wv, poly_C_two]
      linear_combination v.z2 * h2_inv2
    · simp [Dodd, wu, wv, poly_C_two]
      linear_combination v.z3 * hmul2

lemma ker_Dodd_le_range_Deven [CharZero K] {d : K} (hd : d ≠ 0) {p : R2 K}
    (hp : Dodd d p = 0) : ∃ w : R2 K, Deven (2 * d) w = p := by
  rcases p with ⟨u, v⟩
  have h1 : (Dodd d (u, v)).1 = 0 := congrArg Prod.fst hp
  have h2 : (Dodd d (u, v)).2 = 0 := congrArg Prod.snd hp
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have h2C : Polynomial.C (2 : K) ≠ 0 := by simp [h2K]
  have h2dK : (2 * d : K) ≠ 0 := mul_ne_zero h2K hd
  have hu0 : u.c0 = 0 := by
    have := congrArg R.x3 h1
    simpa [Dodd] using this
  have hv0 : v.c0 = 0 := by
    have := congrArg R.x1 h1
    simp [Dodd] at this
    exact this.resolve_left hd
  have hv2 : v.x2 = 0 := by
    have := congrArg R.z1 h1
    simp [Dodd] at this
    exact this.resolve_left hd
  have hv4 : v.x4 = 0 := by
    have := congrArg R.z3 h1
    simp [Dodd] at this
    exact this.resolve_left hd
  have hu1 : u.x1 = 0 := by
    have := congrArg R.z1 h2
    simp [Dodd] at this
    exact this
  have hu3 : u.x3 = 0 := by
    have := congrArg R.z2 h2
    simp [Dodd] at this
    exact this
  have hu2 : u.x2 = Polynomial.C (2 * d) * v.x3 := by
    have := congrArg R.z2 h1
    simp [Dodd, hu1] at this
    rw [map_mul, poly_C_two]
    linear_combination this
  have hu4 : u.x4 = v.x1 := by
    have := congrArg R.z3 h2
    simp [Dodd, hv2] at this
    have hmul : Polynomial.C (2 : K) * (u.x4 - v.x1) = 0 := by linear_combination this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2C)
  let inv2d : P K := Polynomial.C ((2 * d)⁻¹ : K)
  have h2d_inv2d : Polynomial.C (2 : K) * Polynomial.C d * inv2d = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h2dK, map_one]
  have hmul : (2 : P K) * inv2d * Polynomial.C d = 1 := by
    rw [← poly_C_two (K := K)]
    change Polynomial.C (2 : K) * Polynomial.C ((2 * d)⁻¹ : K) * Polynomial.C d = 1
    rw [← map_mul, ← map_mul]
    have : (2 : K) * (2 * d)⁻¹ * d = 1 := by field_simp [h2K, hd]
    rw [this, map_one]
  let wu : R K :=
    ⟨v.x1, v.z1 - u.z3, v.z1, -(inv2d * (Polynomial.C d * v.z2 + u.z1)), -v.z3, 0, 0, 0⟩
  let wv : R K :=
    ⟨v.x3, inv2d * u.z1, 0, inv2d * u.z2, 0, 0, 0, 0⟩
  refine ⟨(wu, wv), ?_⟩
  apply Prod.ext
  · apply R.ext
    · simp [Deven, wu, wv, hu0]
    · simp [Deven, wu, wv, hu1]
    · simp [Deven, wu, wv, hu2]
    · simp [Deven, wu, wv, hu3]
    · simp [Deven, wu, wv, hu4]
    · simp [Deven, wu, wv]
      linear_combination u.z1 * h2d_inv2d
    · simp [Deven, wu, wv]
      linear_combination u.z2 * h2d_inv2d
    · simp [Deven, wu, wv]
  · apply R.ext
    · simp [Deven, wu, wv, hv0]
    · simp [Deven, wu, wv]
    · simp [Deven, wu, wv, hv2]
    · simp [Deven, wu, wv]
    · simp [Deven, wu, wv, hv4]
    · simp [Deven, wu, wv]
    · simp [Deven, wu, wv]
      linear_combination v.z2 * hmul
    · simp [Deven, wu, wv]

/-- The `n`-th differential `D n : R² →ₗ[R] R²` of the 2-generated free resolution. -/
def D (n : ℕ) : R2 K →ₗ[R K] R2 K :=
  if Even n then Deven ((2 : K) ^ n) else Dodd ((2 : K) ^ n)

lemma D_even_eq {n : ℕ} (hn : Even n) : D (K := K) n = Deven ((2 : K) ^ n) := by
  simp [D, hn]

lemma D_odd_eq {n : ℕ} (hn : ¬ Even n) : D (K := K) n = Dodd ((2 : K) ^ n) := by
  simp [D, hn]

lemma D_comp_succ (n : ℕ) (p : R2 K) : D n (D (n + 1) p) = 0 := by
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    rw [D_even_eq hn, D_odd_eq hn1, pow_succ']
    exact Deven_comp_Dodd ((2 : K) ^ n) p
  · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
    rw [D_odd_eq hn, D_even_eq hn1, pow_succ']
    exact Dodd_comp_Deven ((2 : K) ^ n) p

lemma ker_D_eq_range_succ [CharZero K] (n : ℕ) :
    LinearMap.ker (D (K := K) n) = LinearMap.range (D (K := K) (n + 1)) := by
  ext p
  constructor
  · intro hp
    have hpow : ((2 : K) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      rw [LinearMap.mem_ker, D_even_eq hn] at hp
      rw [LinearMap.mem_range, D_odd_eq hn1, pow_succ']
      exact ker_Deven_le_range_Dodd hpow hp
    · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      rw [LinearMap.mem_ker, D_odd_eq hn] at hp
      rw [LinearMap.mem_range, D_even_eq hn1, pow_succ']
      exact ker_Dodd_le_range_Deven hpow hp
  · rintro ⟨w, rfl⟩
    exact D_comp_succ n w

/-- The `n`-th syzygy submodule `K_n = im(D n) ≤ R²`. -/
def Ksub (n : ℕ) : Submodule (R K) (R2 K) :=
  LinearMap.range (D (K := K) n)

/-- The finitely generated `R`-module `M = R² / K_0`. -/
abbrev Mtype (K : Type u) [Field K] := R2 K ⧸ Ksub (K := K) 0

/-- The rank-2 `K[t]`-module `N = K[t] e ⊕ K[t] f` with `x₁, x₂, x₃ • e = f`,
`x₄ • e = t f`, and `x_j • f = 0`. -/
structure Ntype (K : Type u) [Field K] where
  fst : P K
  snd : P K

namespace Ntype

lemma ext {a b : Ntype K} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; simp_all

instance : Zero (Ntype K) := ⟨⟨0, 0⟩⟩
instance : Add (Ntype K) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance : Neg (Ntype K) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
instance : Sub (Ntype K) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩

@[simp] lemma zero_fst : (0 : Ntype K).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : Ntype K).snd = 0 := rfl
@[simp] lemma add_fst (a b : Ntype K) : (a + b).fst = a.fst + b.fst := rfl
@[simp] lemma add_snd (a b : Ntype K) : (a + b).snd = a.snd + b.snd := rfl
@[simp] lemma neg_fst (a : Ntype K) : (-a).fst = -a.fst := rfl
@[simp] lemma neg_snd (a : Ntype K) : (-a).snd = -a.snd := rfl
@[simp] lemma sub_fst (a b : Ntype K) : (a - b).fst = a.fst - b.fst := rfl
@[simp] lemma sub_snd (a b : Ntype K) : (a - b).snd = a.snd - b.snd := rfl

instance : AddCommGroup (Ntype K) where
  add_assoc a b c := by apply Ntype.ext <;> simp [add_assoc]
  zero_add a := by apply Ntype.ext <;> simp
  add_zero a := by apply Ntype.ext <;> simp
  add_comm a b := by apply Ntype.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Ntype.ext <;> simp
  sub_eq_add_neg a b := by apply Ntype.ext <;> simp [sub_eq_add_neg]

def rsmul (r : R K) (a : Ntype K) : Ntype K :=
  ⟨r.c0 * a.fst, r.c0 * a.snd + (r.x1 + r.x2 + r.x3 + Polynomial.X * r.x4) * a.fst⟩

instance : SMul (R K) (Ntype K) := ⟨rsmul⟩

@[simp] lemma smul_fst (r : R K) (a : Ntype K) : (r • a).fst = r.c0 * a.fst := rfl
@[simp] lemma smul_snd (r : R K) (a : Ntype K) :
    (r • a).snd = r.c0 * a.snd + (r.x1 + r.x2 + r.x3 + Polynomial.X * r.x4) * a.fst := rfl

instance : Module (R K) (Ntype K) where
  one_smul a := by apply Ntype.ext <;> simp
  mul_smul r s a := by apply Ntype.ext <;> simp <;> ring
  smul_zero r := by apply Ntype.ext <;> simp
  smul_add r a b := by apply Ntype.ext <;> simp <;> ring
  add_smul r s a := by apply Ntype.ext <;> simp <;> ring
  zero_smul a := by apply Ntype.ext <;> simp

instance : Module.Finite (R K) (Ntype K) := by
  refine Module.Finite.of_surjective
    ({ toFun := fun p : R2 K => p.1 • (⟨1, 0⟩ : Ntype K) + p.2 • (⟨0, 1⟩ : Ntype K)
       map_add' := fun p q => by simp [add_smul]; abel
       map_smul' := fun r p => by simp [smul_add, mul_smul] } : R2 K →ₗ[R K] Ntype K) ?_
  intro a
  refine ⟨(R.ofP a.fst, R.ofP a.snd), ?_⟩
  apply Ntype.ext <;> simp

end Ntype

/-- Short exact sequence `0 → K_0 → R² → M → 0`. -/
def shortComplexTop : ShortComplex (ModuleCat.{u} (R K)) where
  X₁ := ModuleCat.of (R K) (Ksub (K := K) 0)
  X₂ := ModuleCat.of (R K) (R2 K)
  X₃ := ModuleCat.of (R K) (Mtype K)
  f := ModuleCat.ofHom (Ksub (K := K) 0).subtype
  g := ModuleCat.ofHom (Ksub (K := K) 0).mkQ
  zero := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero (Ksub (K := K) 0)).mpr x.2

lemma shortExact_top : (shortComplexTop (K := K)).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    change Submodule.Quotient.mk (p := Ksub (K := K) 0) x = 0 ↔
      ∃ y : Ksub (K := K) 0, y.1 = x
    have hq : Submodule.Quotient.mk (p := Ksub (K := K) 0) x = 0 ↔ x ∈ Ksub (K := K) 0 :=
      Submodule.Quotient.mk_eq_zero _
    rw [hq]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr (Ksub (K := K) 0).injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (Ksub (K := K) 0).mkQ_surjective

/-- Short exact sequence `0 → K_{n+1} → R² → K_n → 0`. -/
def shortComplexStep (n : ℕ) : ShortComplex (ModuleCat.{u} (R K)) where
  X₁ := ModuleCat.of (R K) (Ksub (K := K) (n + 1))
  X₂ := ModuleCat.of (R K) (R2 K)
  X₃ := ModuleCat.of (R K) (Ksub (K := K) n)
  f := ModuleCat.ofHom (Ksub (K := K) (n + 1)).subtype
  g := ModuleCat.ofHom (D (K := K) n).rangeRestrict
  zero := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨_, ⟨w, rfl⟩⟩
    exact Subtype.ext (D_comp_succ n w)

lemma shortExact_step [CharZero K] (n : ℕ) : (shortComplexStep (K := K) n).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    change (D (K := K) n).rangeRestrict x = 0 ↔ ∃ y : Ksub (K := K) (n + 1), y.1 = x
    have hker : (D (K := K) n).rangeRestrict x = 0 ↔ x ∈ Ksub (K := K) (n + 1) := by
      rw [Subtype.ext_iff]
      change D (K := K) n (x : R2 K) = 0 ↔ (x : R2 K) ∈ LinearMap.range (D (K := K) (n + 1))
      exact LinearMap.mem_ker.symm.trans (by rw [ker_D_eq_range_succ n]; exact Iff.rfl)
    rw [hker]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr (Ksub (K := K) (n + 1)).injective_subtype
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (D (K := K) n).surjective_rangeRestrict

lemma projective_R2 : Projective (ModuleCat.of (R K) (R2 K)) :=
  ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of (R K) (R2 K))

/-- For any `R`-linear equivalence `A ≃ₗ[R] B`, the annihilators coincide. -/
lemma annihilator_eq_of_linearEquiv {A B : Type*} [AddCommGroup A] [Module (R K) A]
    [AddCommGroup B] [Module (R K) B] (e : A ≃ₗ[R K] B) :
    Module.annihilator (R K) A = Module.annihilator (R K) B := by
  ext r
  simp only [Module.mem_annihilator]
  constructor
  · intro hr b
    have h := hr (e.symm b)
    simpa [map_smul] using congrArg e h
  · intro hr a
    have h := hr (e a)
    exact e.injective (by simpa [map_smul] using h)

/-- The canonical evaluation of `ψ : R² →ₗ[R] N` on `(D_even c)(1, 0)` and `(D_even c)(0, 1)`. -/
lemma apply_Deven_basis (c : K) (ψ : R2 K →ₗ[R K] Ntype K) :
    ψ (Deven c (1, 0)) = ⟨0, Polynomial.X * (ψ (1, 0)).fst + (ψ (0, 1)).fst⟩ ∧
    ψ (Deven c (0, 1)) = ⟨0, Polynomial.C c * (ψ (1, 0)).fst + (ψ (0, 1)).fst⟩ := by
  have h1 : Deven c (1, 0) = (R.X4 : R K) • ((1, 0) : R2 K) + (R.X1 : R K) • ((0, 1) : R2 K) := by
    apply Prod.ext <;> apply R.ext <;> simp [Deven]
  have h2 : Deven c (0, 1) =
      (R.ofC c * R.X2 : R K) • ((1, 0) : R2 K) + (R.X3 : R K) • ((0, 1) : R2 K) := by
    apply Prod.ext <;> apply R.ext <;> simp [Deven]
  constructor
  · rw [h1, map_add, map_smul, map_smul]
    apply Ntype.ext <;> simp
  · rw [h2, map_add, map_smul, map_smul]
    apply Ntype.ext <;> simp

lemma apply_Dodd_basis (d : K) (ψ : R2 K →ₗ[R K] Ntype K) :
    ψ (Dodd d (1, 0)) = ⟨0, (ψ (1, 0)).fst + 2 * (ψ (0, 1)).fst⟩ ∧
    ψ (Dodd d (0, 1)) = ⟨0, Polynomial.C d * (ψ (1, 0)).fst + 2 * Polynomial.X * (ψ (0, 1)).fst⟩ := by
  have h1 : Dodd d (1, 0) =
      (R.X3 : R K) • ((1, 0) : R2 K) + (R.ofC (2 : K) * R.X2 : R K) • ((0, 1) : R2 K) := by
    apply Prod.ext <;> apply R.ext <;> simp [Dodd]
  have h2 : Dodd d (0, 1) =
      (R.ofC d * R.X1 : R K) • ((1, 0) : R2 K) + (R.ofC (2 : K) * R.X4 : R K) • ((0, 1) : R2 K) := by
    apply Prod.ext <;> apply R.ext <;> simp [Dodd]
  constructor
  · rw [h1, map_add, map_smul, map_smul]
    apply Ntype.ext <;> simp [poly_C_two]
  · rw [h2, map_add, map_smul, map_smul]
    apply Ntype.ext
    · simp
    · simp only [Ntype.add_snd, Ntype.smul_snd, R.mul_c0, R.mul_x1, R.mul_x2, R.mul_x3, R.mul_x4,
        R.ofC_c0, R.ofC_x1, R.ofC_x2, R.ofC_x3, R.ofC_x4, R.X1_c0, R.X1_x1, R.X1_x2, R.X1_x3,
        R.X1_x4, R.X4_c0, R.X4_x1, R.X4_x2, R.X4_x3, R.X4_x4, poly_C_two]
      ring

/-- Construct an `R`-linear map `R² →ₗ[R] N` from its images on `(1, 0)` and `(0, 1)`. -/
def mkR2Hom (v1 v2 : Ntype K) : R2 K →ₗ[R K] Ntype K where
  toFun p := p.1 • v1 + p.2 • v2
  map_add' p q := by simp [add_smul]; abel
  map_smul' r p := by simp [smul_add, mul_smul]

@[simp] lemma mkR2Hom_10 (v1 v2 : Ntype K) : mkR2Hom v1 v2 (1, 0) = v1 := by
  simp [mkR2Hom]

@[simp] lemma mkR2Hom_01 (v1 v2 : Ntype K) : mkR2Hom v1 v2 (0, 1) = v2 := by
  simp [mkR2Hom]

lemma r2Hom_ext {f g : R2 K →ₗ[R K] Ntype K}
    (h1 : f (1, 0) = g (1, 0)) (h2 : f (0, 1) = g (0, 1)) : f = g := by
  apply LinearMap.ext; intro p
  have hp : p = p.1 • ((1, 0) : R2 K) + p.2 • ((0, 1) : R2 K) := by apply Prod.ext <;> simp
  rw [hp, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

section ExtComputation

variable [CharZero K]

/-- Dimension shifting `Ext^{k+1}(X₁, Y) ≃ₗ[R] Ext^{k+2}(X₃, Y)` for a short exact sequence
with projective middle term `X₂`. -/
def extShiftEquiv {S : ShortComplex (ModuleCat.{u} (R K))}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{u} (R K)) (k : ℕ) :
    Abelian.Ext S.X₁ Y (k + 1) ≃ₗ[R K] Abelian.Ext S.X₃ Y (k + 2) := by
  have h1 : 1 + (k + 1) = k + 2 := by omega
  refine LinearEquiv.ofBijective (Abelian.Ext.precompOfLinear hS.extClass (R K) Y h1) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y x h1 hx
    rw [Abelian.Ext.eq_zero_of_projective x₂, Abelian.Ext.comp_zero] at hx₂
    exact hx₂.symm
  · intro x₃
    exact Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃
      (Abelian.Ext.eq_zero_of_projective _) h1

/-- Iterated dimension shifting `Ext^{k+1}(K_j, Y) ≃ₗ[R] Ext^1(K_{j+k}, Y)`. -/
def extKsubShift (Y : ModuleCat.{u} (R K)) :
    ∀ (k j : ℕ), Abelian.Ext (ModuleCat.of (R K) (Ksub (K := K) j)) Y (k + 1) ≃ₗ[R K]
      Abelian.Ext (ModuleCat.of (R K) (Ksub (K := K) (j + k))) Y 1
  | 0, j => LinearEquiv.refl (R K) _
  | k + 1, j => by
    have : Projective (shortComplexStep (K := K) j).X₂ := projective_R2
    let e1 := (extShiftEquiv (shortExact_step j) Y k).symm
    let e2 := extKsubShift Y k (j + 1)
    have hidx : j + 1 + k = j + (k + 1) := by omega
    exact (e1.trans e2).trans (by rw [hidx])

omit [CharZero K] in
/-- Characterization of the annihilator of `Ext^1(S.X₃, Y)` via the connecting map
`Hom(S.X₁, Y) ↠ Ext^1(S.X₃, Y)` when `S.X₂` is projective. -/
lemma mem_annihilator_ext_one_iff {S : ShortComplex (ModuleCat.{u} (R K))}
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{u} (R K)) (r : R K) :
    r ∈ Module.annihilator (R K) (Abelian.Ext S.X₃ Y 1) ↔
      ∀ φ : S.X₁ ⟶ Y, ∃ ψ : S.X₂ ⟶ Y, S.f ≫ ψ = r • φ := by
  let δ : (S.X₁ ⟶ Y) →ₗ[R K] Abelian.Ext S.X₃ Y 1 :=
    (Abelian.Ext.precompOfLinear hS.extClass (R K) Y (show 1 + 0 = 1 by rfl)).comp
      (Abelian.Ext.linearEquiv₀ (R := R K)).symm.toLinearMap
  have hδ_surj : Function.Surjective δ := by
    intro x₃
    obtain ⟨x₁, hx₁⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃
      (Abelian.Ext.eq_zero_of_projective _) (show 1 + 0 = 1 by rfl)
    refine ⟨Abelian.Ext.linearEquiv₀ (R := R K) x₁, ?_⟩
    simpa [δ] using hx₁
  have hδ_zero : ∀ φ : S.X₁ ⟶ Y, δ φ = 0 ↔ ∃ ψ : S.X₂ ⟶ Y, S.f ≫ ψ = φ := by
    intro φ
    constructor
    · intro h0
      obtain ⟨x₂, hx₂⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y
        ((Abelian.Ext.linearEquiv₀ (R := R K)).symm φ) (show 1 + 0 = 1 by rfl) h0
      refine ⟨Abelian.Ext.linearEquiv₀ (R := R K) x₂, ?_⟩
      apply (Abelian.Ext.linearEquiv₀ (R := R K)).symm.injective
      change Abelian.Ext.mk₀ (S.f ≫ Abelian.Ext.linearEquiv₀ (R := R K) x₂) =
        Abelian.Ext.mk₀ φ
      rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_linearEquiv₀_apply]
      exact hx₂
    · rintro ⟨ψ, rfl⟩
      change hS.extClass.comp (Abelian.Ext.mk₀ (S.f ≫ ψ)) (show 1 + 0 = 1 by rfl) = 0
      simp only [← Abelian.Ext.mk₀_comp_mk₀, ShortComplex.ShortExact.extClass_comp_assoc]
  rw [Module.mem_annihilator]
  constructor
  · intro hr φ
    rw [← hδ_zero]
    rw [map_smul]
    exact hr (δ φ)
  · intro h x
    obtain ⟨φ, rfl⟩ := hδ_surj x
    rw [← map_smul]
    exact (hδ_zero (r • φ)).mpr (h φ)

/-- If `θ : R² →ₗ[R] N` vanishes on `im(D (m + 1))`, then its first coordinates on the basis
are both zero (since `det M_{m+1}(t) ≠ 0` in `K[t]`). -/
lemma fst_eq_zero_of_comp_D_succ_eq_zero (m : ℕ) (θ : R2 K →ₗ[R K] Ntype K)
    (hθ : ∀ w : R2 K, θ (D (m + 1) w) = 0) :
    (θ (1, 0)).fst = 0 ∧ (θ (0, 1)).fst = 0 := by
  have hXsub : ∀ a : K, (Polynomial.X - Polynomial.C a : P K) ≠ 0 := by
    intro a h
    have := congrArg (Polynomial.eval (a + 1)) h
    simp at this
  have h2P : (2 : P K) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : K)) h
    simp at this
  by_cases hm : Even (m + 1)
  · have ⟨h1, h2⟩ := apply_Deven_basis ((2 : K) ^ (m + 1)) θ
    have hz1 : θ (Deven ((2 : K) ^ (m + 1)) (1, 0)) = 0 := by
      rw [← D_even_eq hm]; exact hθ (1, 0)
    have hz2 : θ (Deven ((2 : K) ^ (m + 1)) (0, 1)) = 0 := by
      rw [← D_even_eq hm]; exact hθ (0, 1)
    have eq1 : Polynomial.X * (θ (1, 0)).fst + (θ (0, 1)).fst = 0 := by
      have := congrArg Ntype.snd (h1.symm.trans hz1); simpa using this
    have eq2 : Polynomial.C ((2 : K) ^ (m + 1)) * (θ (1, 0)).fst + (θ (0, 1)).fst = 0 := by
      have := congrArg Ntype.snd (h2.symm.trans hz2); simpa using this
    have hdet : (Polynomial.X - Polynomial.C ((2 : K) ^ (m + 1))) * (θ (1, 0)).fst = 0 := by
      linear_combination eq1 - eq2
    have ha : (θ (1, 0)).fst = 0 := (mul_eq_zero.mp hdet).resolve_left (hXsub _)
    have hb : (θ (0, 1)).fst = 0 := by rw [ha] at eq1; simpa using eq1
    exact ⟨ha, hb⟩
  · have ⟨h1, h2⟩ := apply_Dodd_basis ((2 : K) ^ (m + 1)) θ
    have hz1 : θ (Dodd ((2 : K) ^ (m + 1)) (1, 0)) = 0 := by
      rw [← D_odd_eq hm]; exact hθ (1, 0)
    have hz2 : θ (Dodd ((2 : K) ^ (m + 1)) (0, 1)) = 0 := by
      rw [← D_odd_eq hm]; exact hθ (0, 1)
    have eq1 : (θ (1, 0)).fst + 2 * (θ (0, 1)).fst = 0 := by
      have := congrArg Ntype.snd (h1.symm.trans hz1); simpa using this
    have eq2 : Polynomial.C ((2 : K) ^ (m + 1)) * (θ (1, 0)).fst +
        2 * Polynomial.X * (θ (0, 1)).fst = 0 := by
      have := congrArg Ntype.snd (h2.symm.trans hz2); simpa using this
    have hdet : (2 : P K) * (Polynomial.X - Polynomial.C ((2 : K) ^ (m + 1))) *
        (θ (0, 1)).fst = 0 := by
      linear_combination eq2 - Polynomial.C ((2 : K) ^ (m + 1)) * eq1
    have hb : (θ (0, 1)).fst = 0 :=
      (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero h2P (hXsub _))
    have ha : (θ (1, 0)).fst = 0 := by rw [hb] at eq1; simpa using eq1
    exact ⟨ha, hb⟩

/-- Unified calculation of `Module.annihilator R (Ext^1(S.X₃, N)) = primeIdeal m`
whenever `S` is a short exact sequence `0 → K_m → R² → S.X₃ → 0` with `S.f = K_m.subtype`. -/
lemma annihilator_ext_one_eq_primeIdeal (m : ℕ)
    {Q : ModuleCat.{u} (R K)} {g : ModuleCat.of (R K) (R2 K) ⟶ Q}
    {hzero : ModuleCat.ofHom (Ksub (K := K) m).subtype ≫ g = 0}
    (hS : (ShortComplex.mk (ModuleCat.ofHom (Ksub (K := K) m).subtype) g hzero).ShortExact) :
    Module.annihilator (R K) (Abelian.Ext Q (ModuleCat.of (R K) (Ntype K)) 1) =
      R.primeIdeal (K := K) m := by
  have : Projective (ShortComplex.mk (ModuleCat.ofHom (Ksub (K := K) m).subtype) g hzero).X₂ :=
    projective_R2
  ext r
  rw [mem_annihilator_ext_one_iff hS (ModuleCat.of (R K) (Ntype K)) r, R.mem_primeIdeal_iff]
  constructor
  · intro hr
    -- Explicit witness `φ₀ : K_m →ₗ[R] N` with `φ₀ (D m (a, b)) = ⟨0, a.c0⟩`.
    let θ0 : R2 K →ₗ[R K] Ntype K := mkR2Hom ⟨0, 1⟩ ⟨0, 0⟩
    have hθ0_ker : ∀ w : R2 K, D (K := K) m w = 0 → θ0 w = 0 := by
      intro w hw
      have hw' : w ∈ LinearMap.range (D (K := K) (m + 1)) := by
        rw [← ker_D_eq_range_succ m]; exact hw
      rcases hw' with ⟨z, rfl⟩
      have h10 : (D (K := K) (m + 1) z).1.c0 = 0 := by
        by_cases h : Even (m + 1)
        · rw [D_even_eq h]; simp [Deven]
        · rw [D_odd_eq h]; simp [Dodd]
      apply Ntype.ext <;> simp [θ0, mkR2Hom, h10]
    let φ0_lin : Ksub (K := K) m →ₗ[R K] Ntype K :=
      { toFun := fun x => θ0 x.2.choose
        map_add' := fun x y => by
          have hx := x.2.choose_spec
          have hy := y.2.choose_spec
          have hxy := (x + y).2.choose_spec
          have hdiff : D (K := K) m ((x + y).2.choose - (x.2.choose + y.2.choose)) = 0 := by
            rw [map_sub, map_add, hx, hy, hxy, Submodule.coe_add, sub_self]
          have := hθ0_ker _ hdiff
          rw [map_sub, map_add, sub_eq_zero] at this
          exact this
        map_smul' := fun s x => by
          have hx := x.2.choose_spec
          have hsx := (s • x).2.choose_spec
          have hdiff : D (K := K) m ((s • x).2.choose - s • x.2.choose) = 0 := by
            rw [map_sub, map_smul, hx, hsx, Submodule.coe_smul, sub_self]
          have := hθ0_ker _ hdiff
          rw [map_sub, map_smul, sub_eq_zero] at this
          exact this }
    have hφ0_apply : ∀ w : R2 K, φ0_lin ((D (K := K) m).rangeRestrict w) = θ0 w := by
      intro w
      change θ0 ((D (K := K) m).rangeRestrict w).2.choose = θ0 w
      have hdiff : D (K := K) m (((D (K := K) m).rangeRestrict w).2.choose - w) = 0 := by
        rw [map_sub, ((D (K := K) m).rangeRestrict w).2.choose_spec]
        exact sub_self _
      have := hθ0_ker _ hdiff
      rwa [map_sub, sub_eq_zero] at this
    obtain ⟨ψ, hψ⟩ := hr (ModuleCat.ofHom φ0_lin)
    have hcomp : ∀ w : R2 K, ψ.hom (D (K := K) m w) = r • θ0 w := by
      intro w
      have hw := congrArg (fun f : ModuleCat.of (R K) (Ksub (K := K) m) ⟶
          ModuleCat.of (R K) (Ntype K) => f.hom ((D (K := K) m).rangeRestrict w)) hψ
      change ψ.hom (D (K := K) m w) = r • φ0_lin ((D (K := K) m).rangeRestrict w) at hw
      rwa [hφ0_apply] at hw
    have h10 : ψ.hom (D (K := K) m (1, 0)) = ⟨0, r.c0⟩ := by
      rw [hcomp (1, 0)]
      apply Ntype.ext <;> simp [θ0]
    have h01 : ψ.hom (D (K := K) m (0, 1)) = 0 := by
      rw [hcomp (0, 1)]
      apply Ntype.ext <;> simp [θ0]
    by_cases hm : Even m
    · rw [D_even_eq hm] at h10 h01
      have ⟨e1, e2⟩ := apply_Deven_basis ((2 : K) ^ m) ψ.hom
      have eq1 : Polynomial.X * (ψ.hom (1, 0)).fst + (ψ.hom (0, 1)).fst = r.c0 := by
        have := congrArg Ntype.snd (e1.symm.trans h10); simpa using this
      have eq2 : Polynomial.C ((2 : K) ^ m) * (ψ.hom (1, 0)).fst + (ψ.hom (0, 1)).fst = 0 := by
        have := congrArg Ntype.snd (e2.symm.trans h01); simpa using this
      have hsub : (Polynomial.X - Polynomial.C ((2 : K) ^ m)) * (ψ.hom (1, 0)).fst = r.c0 := by
        linear_combination eq1 - eq2
      have := congrArg (Polynomial.eval ((2 : K) ^ m)) hsub
      simpa using this.symm
    · rw [D_odd_eq hm] at h10 h01
      have ⟨e1, e2⟩ := apply_Dodd_basis ((2 : K) ^ m) ψ.hom
      have eq1 : (ψ.hom (1, 0)).fst + 2 * (ψ.hom (0, 1)).fst = r.c0 := by
        have := congrArg Ntype.snd (e1.symm.trans h10); simpa using this
      have eq2 : Polynomial.C ((2 : K) ^ m) * (ψ.hom (1, 0)).fst +
          2 * Polynomial.X * (ψ.hom (0, 1)).fst = 0 := by
        have := congrArg Ntype.snd (e2.symm.trans h01); simpa using this
      have hsub : Polynomial.C ((2 : K) ^ m) * r.c0 =
          2 * (Polynomial.C ((2 : K) ^ m) - Polynomial.X) * (ψ.hom (0, 1)).fst := by
        linear_combination -(Polynomial.C ((2 : K) ^ m) * eq1 - eq2)
      have hev := congrArg (Polynomial.eval ((2 : K) ^ m)) hsub
      simpa using hev
  · intro hrc0 φ
    -- Pull `φ : K_m → N` back to `θ = φ ∘ D_m : R² → N`.
    let φlin : Ksub (K := K) m →ₗ[R K] Ntype K := φ.hom
    let θ : R2 K →ₗ[R K] Ntype K := φlin.comp (D (K := K) m).rangeRestrict
    have hθ_vanish : ∀ w : R2 K, θ (D (K := K) (m + 1) w) = 0 := by
      intro w
      have h0 : ((D (K := K) m).rangeRestrict (D (K := K) (m + 1) w) : Ksub (K := K) m) =
          (0 : Ksub (K := K) m) := Subtype.ext (D_comp_succ m w)
      change φlin ((D (K := K) m).rangeRestrict (D (K := K) (m + 1) w)) = 0
      rw [h0]
      exact φlin.map_zero
    have ⟨hfst1, hfst2⟩ := fst_eq_zero_of_comp_D_succ_eq_zero m θ hθ_vanish
    have hdiv : (Polynomial.X - Polynomial.C ((2 : K) ^ m)) ∣ r.c0 :=
      Polynomial.dvd_iff_isRoot.mpr hrc0
    rcases hdiv with ⟨q0, hq0⟩
    let v1 : P K := (θ (1, 0)).snd
    let v2 : P K := (θ (0, 1)).snd
    by_cases hm : Even m
    · let a : P K := q0 * (v1 - v2)
      let b : P K := r.c0 * v2 - Polynomial.C ((2 : K) ^ m) * a
      let ψ : R2 K →ₗ[R K] Ntype K := mkR2Hom ⟨a, 0⟩ ⟨b, 0⟩
      refine ⟨ModuleCat.ofHom ψ, ?_⟩
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨_, ⟨w, rfl⟩⟩
      change ψ (D (K := K) m w) = r • θ w
      have hlin : ψ.comp (D (K := K) m) = r • θ := by
        apply r2Hom_ext
        · change ψ (D (K := K) m (1, 0)) = r • θ (1, 0)
          rw [D_even_eq hm, (apply_Deven_basis ((2 : K) ^ m) ψ).1]
          apply Ntype.ext
          · simp [hfst1]
          · simp only [ψ, mkR2Hom_10, mkR2Hom_01, Ntype.smul_snd, hfst1, mul_zero, add_zero]
            change Polynomial.X * a + b = r.c0 * v1
            dsimp only [a, b]
            linear_combination (v1 - v2) * hq0.symm
        · change ψ (D (K := K) m (0, 1)) = r • θ (0, 1)
          rw [D_even_eq hm, (apply_Deven_basis ((2 : K) ^ m) ψ).2]
          apply Ntype.ext
          · simp [hfst2]
          · simp only [ψ, mkR2Hom_10, mkR2Hom_01, Ntype.smul_snd, hfst2, mul_zero, add_zero]
            change Polynomial.C ((2 : K) ^ m) * a + b = r.c0 * v2
            dsimp only [a, b]
            ring
      exact LinearMap.congr_fun hlin w
    · let b : P K := Polynomial.C (2⁻¹ : K) * q0 * (v2 - Polynomial.C ((2 : K) ^ m) * v1)
      let a : P K := r.c0 * v1 - 2 * b
      let ψ : R2 K →ₗ[R K] Ntype K := mkR2Hom ⟨a, 0⟩ ⟨b, 0⟩
      have h2_inv2 : (2 : P K) * Polynomial.C (2⁻¹ : K) = 1 := by
        rw [← poly_C_two (K := K), ← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0),
          map_one]
      refine ⟨ModuleCat.ofHom ψ, ?_⟩
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨_, ⟨w, rfl⟩⟩
      change ψ (D (K := K) m w) = r • θ w
      have hlin : ψ.comp (D (K := K) m) = r • θ := by
        apply r2Hom_ext
        · change ψ (D (K := K) m (1, 0)) = r • θ (1, 0)
          rw [D_odd_eq hm, (apply_Dodd_basis ((2 : K) ^ m) ψ).1]
          apply Ntype.ext
          · simp [hfst1]
          · simp only [ψ, mkR2Hom_10, mkR2Hom_01, Ntype.smul_snd, hfst1, mul_zero, add_zero]
            change a + 2 * b = r.c0 * v1
            dsimp only [a]
            ring
        · change ψ (D (K := K) m (0, 1)) = r • θ (0, 1)
          rw [D_odd_eq hm, (apply_Dodd_basis ((2 : K) ^ m) ψ).2]
          apply Ntype.ext
          · simp [hfst2]
          · simp only [ψ, mkR2Hom_10, mkR2Hom_01, Ntype.smul_snd, hfst2, mul_zero, add_zero]
            change Polynomial.C ((2 : K) ^ m) * a + 2 * Polynomial.X * b = r.c0 * v2
            dsimp only [a, b]
            linear_combination
              (v2 - Polynomial.C ((2 : K) ^ m) * v1) * q0 *
                (Polynomial.X - Polynomial.C ((2 : K) ^ m)) * h2_inv2 +
              (v2 - Polynomial.C ((2 : K) ^ m) * v1) * hq0.symm
      exact LinearMap.congr_fun hlin w

/-- For every `m : ℕ`, `Module.annihilator R (Ext^{m+1}_R(M, N)) = primeIdeal m`. -/
lemma annihilator_ext_succ (m : ℕ) :
    Module.annihilator (R K)
      (Abelian.Ext (ModuleCat.of (R K) (Mtype K)) (ModuleCat.of (R K) (Ntype K)) (m + 1)) =
      R.primeIdeal (K := K) m := by
  cases m with
  | zero =>
    exact annihilator_ext_one_eq_primeIdeal 0 (shortExact_top (K := K))
  | succ n =>
    have : Projective (shortComplexTop (K := K)).X₂ := projective_R2
    let e1 := (extShiftEquiv (shortExact_top (K := K)) (ModuleCat.of (R K) (Ntype K)) n).symm
    let e2 := extKsubShift (K := K) (ModuleCat.of (R K) (Ntype K)) n 0
    have hidx : 0 + n = n := zero_add n
    let e3 : Abelian.Ext (ModuleCat.of (R K) (Ksub (K := K) (0 + n)))
        (ModuleCat.of (R K) (Ntype K)) 1 ≃ₗ[R K]
        Abelian.Ext (ModuleCat.of (R K) (Ksub (K := K) n))
        (ModuleCat.of (R K) (Ntype K)) 1 := by rw [hidx]
    change Module.annihilator (R K)
      (Abelian.Ext (shortComplexTop (K := K)).X₃ (ModuleCat.of (R K) (Ntype K)) (n + 2)) = _
    rw [annihilator_eq_of_linearEquiv ((e1.trans e2).trans e3)]
    exact annihilator_ext_one_eq_primeIdeal (n + 1) (shortExact_step (K := K) n)

lemma primeIdeal_ne_of_ne {m n : ℕ} (hmn : m ≠ n) :
    R.primeIdeal (K := K) m ≠ R.primeIdeal (K := K) n := by
  intro heq
  let r : R K := R.ofP (Polynomial.X - Polynomial.C ((2 : K) ^ m))
  have hrm : r ∈ R.primeIdeal (K := K) m := by
    rw [R.mem_primeIdeal_iff]
    change (Polynomial.X - Polynomial.C ((2 : K) ^ m)).eval ((2 : K) ^ m) = 0
    simp
  rw [heq, R.mem_primeIdeal_iff] at hrm
  change (Polynomial.X - Polynomial.C ((2 : K) ^ m)).eval ((2 : K) ^ n) = 0 at hrm
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hrm
  have hpow : ((2 : K) ^ n : K) = (2 : K) ^ m := sub_eq_zero.mp hrm
  have hnat : (2 ^ n : ℕ) = 2 ^ m := by
    apply Nat.cast_injective (R := K)
    simpa using hpow
  exact hmn (Nat.pow_right_injective (by norm_num) hnat).symm

end ExtComputation

end Construction

end

end MO32310

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32310.main) := by
  intro hmain
  let K := ULift ℚ
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (congrArg ULift.down h)⟩
  let M : ModuleCat (MO32310.R K) := ModuleCat.of (MO32310.R K) (MO32310.Mtype K)
  let N : ModuleCat (MO32310.R K) := ModuleCat.of (MO32310.R K) (MO32310.Ntype K)
  obtain ⟨t, period, hper, hstat⟩ := hmain (MO32310.R K) M N
  have h1 := hstat (t + 1) (Nat.le_succ t)
  simp only [OMA.S_mo_32310.minimalPrimesExt] at h1
  have hL : (Module.annihilator (MO32310.R K)
      (CategoryTheory.Abelian.Ext M N (t + 1))).minimalPrimes =
      {MO32310.R.primeIdeal (K := K) t} := by
    rw [MO32310.annihilator_ext_succ (K := K) t]
    exact Ideal.minimalPrimes_eq_subsingleton_self
  have hR : (Module.annihilator (MO32310.R K)
      (CategoryTheory.Abelian.Ext M N (t + 1 + period))).minimalPrimes =
      {MO32310.R.primeIdeal (K := K) (t + period)} := by
    have hidx : t + 1 + period = (t + period) + 1 := by omega
    rw [hidx, MO32310.annihilator_ext_succ (K := K) (t + period)]
    exact Ideal.minimalPrimes_eq_subsingleton_self
  rw [hL, hR] at h1
  have hp_eq : MO32310.R.primeIdeal (K := K) t =
      MO32310.R.primeIdeal (K := K) (t + period) :=
    Set.singleton_eq_singleton_iff.mp h1
  exact MO32310.primeIdeal_ne_of_ne (K := K) (by omega) hp_eq
