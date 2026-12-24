import OMAStatements.S_mo_464648
import Mathlib

/-!
# Disproof of MathOverflow 464648

We construct an explicit connected, semisimple, almost-simple, anisotropic linear algebraic group
$G_{18} = \mathrm{SU}_1(D, \tau) \subseteq \mathrm{SL}_{18,\mathbb{Q}}$ over $F = \mathbb{Q}$ of
outer Killing-Cartan type ${}^2 A_2$, where $D = (L/E, \rho, \alpha)$ is the degree-$3$ cyclic
division algebra over $E = \mathbb{Q}(\sqrt{2})$ with $L = E(\eta)$ ($\eta^3 - 3\eta + 1 = 0$),
$\alpha = (33 + 20\sqrt{2})/17$, and unitary involution $\tau$ fixing $\mathbb{Q}$. Its real points
$G_{18}(\mathbb{R}) \cong \mathrm{SL}_3(\mathbb{R})$ are non-compact, its geometric Lie algebra
$\mathfrak{sl}_3(\overline{\mathbb{Q}})$ of dimension $8$ excludes type $D_4$ and all exceptional
types, and a cubic Casimir obstruction proves $\mathrm{Lie}(G_{18}) \not\cong [B, B]$ for every
finite-dimensional $\mathbb{Q}$-division algebra $B$.
-/

namespace OMA.P_mo_464648

def mkLieEquiv {F L₁ L₂ : Type} [CommRing F] [LieRing L₁] [LieAlgebra F L₁]
    [LieRing L₂] [LieAlgebra F L₂] (e : L₁ ≃ₗ[F] L₂) (h : ∀ x y, e ⁅x, y⁆ = ⁅e x, e y⁆) :
    L₁ ≃ₗ⁅F⁆ L₂ :=
  { e with map_lie' := @h }

open OMA.S_mo_464648
open scoped DirectSum

local instance (priority := 900) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
local instance (priority := 900) {R A : Type} [CommRing R] [Ring A] [Algebra R A] :
    LieAlgebra R A := LieAlgebra.ofAssociativeAlgebra

/-! ### Section 1: Cyclic division algebra $D = (L/E, \rho, \alpha)$ of degree $3$ and unitary involution $\tau$ -/

/-- The cyclic cubic algebra $K_R = R[\eta]/(\eta^3 + \eta^2 - 2\eta - 1)$ in basis $1, \eta, \eta^2$. -/
structure K3 (R : Type) where
  c0 : R
  c1 : R
  c2 : R
  deriving DecidableEq

lemma K3.ext {R : Type} {x y : K3 R} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; simp_all

namespace K3

section CommRing
variable {R : Type} [CommRing R]

instance : Zero (K3 R) := ⟨⟨0, 0, 0⟩⟩
instance : One (K3 R) := ⟨⟨1, 0, 0⟩⟩
instance : Add (K3 R) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Neg (K3 R) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance : Sub (K3 R) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance : Mul (K3 R) := ⟨fun x y =>
  let e3 := x.c1 * y.c2 + x.c2 * y.c1
  let e4 := x.c2 * y.c2
  ⟨x.c0 * y.c0 + e3 - e4,
   x.c0 * y.c1 + x.c1 * y.c0 + 2 * e3 - e4,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - e3 + 3 * e4⟩⟩

def ofR (r : R) : K3 R := ⟨r, 0, 0⟩
@[simp] lemma zero_c (R : Type) [CommRing R] :
    (0 : K3 R).c0 = 0 ∧ (0 : K3 R).c1 = 0 ∧ (0 : K3 R).c2 = 0 := ⟨rfl, rfl, rfl⟩
@[simp] lemma one_c (R : Type) [CommRing R] :
    (1 : K3 R).c0 = 1 ∧ (1 : K3 R).c1 = 0 ∧ (1 : K3 R).c2 = 0 := ⟨rfl, rfl, rfl⟩
@[simp] lemma add_c (x y : K3 R) :
    (x + y).c0 = x.c0 + y.c0 ∧ (x + y).c1 = x.c1 + y.c1 ∧ (x + y).c2 = x.c2 + y.c2 := ⟨rfl, rfl, rfl⟩
@[simp] lemma neg_c (x : K3 R) :
    (-x).c0 = -x.c0 ∧ (-x).c1 = -x.c1 ∧ (-x).c2 = -x.c2 := ⟨rfl, rfl, rfl⟩
@[simp] lemma sub_c (x y : K3 R) :
    (x - y).c0 = x.c0 - y.c0 ∧ (x - y).c1 = x.c1 - y.c1 ∧ (x - y).c2 = x.c2 - y.c2 := ⟨rfl, rfl, rfl⟩
@[simp] lemma mul_c (x y : K3 R) :
    (x * y).c0 = x.c0 * y.c0 + (x.c1 * y.c2 + x.c2 * y.c1) - x.c2 * y.c2 ∧
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + 2 * (x.c1 * y.c2 + x.c2 * y.c1) - x.c2 * y.c2 ∧
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - (x.c1 * y.c2 + x.c2 * y.c1) + 3 * (x.c2 * y.c2) :=
  ⟨rfl, rfl, rfl⟩
@[simp] lemma ofR_c (r : R) :
    (ofR r).c0 = r ∧ (ofR r).c1 = 0 ∧ (ofR r).c2 = 0 := ⟨rfl, rfl, rfl⟩

instance : CommRing (K3 R) where
  add := (· + ·)
  add_assoc a b c := by apply K3.ext <;> apply add_assoc
  zero := 0
  zero_add a := by apply K3.ext <;> apply zero_add
  add_zero a := by apply K3.ext <;> apply add_zero
  nsmul := nsmulRec
  add_comm a b := by apply K3.ext <;> apply add_comm
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by apply K3.ext <;> apply sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel a := by apply K3.ext <;> apply neg_add_cancel
  mul := (· * ·)
  mul_assoc a b c := by apply K3.ext <;> simp <;> ring
  one := 1
  one_mul a := by apply K3.ext <;> simp
  mul_one a := by apply K3.ext <;> simp
  zero_mul a := by apply K3.ext <;> simp
  mul_zero a := by apply K3.ext <;> simp
  left_distrib a b c := by apply K3.ext <;> simp <;> ring
  right_distrib a b c := by apply K3.ext <;> simp <;> ring
  mul_comm a b := by apply K3.ext <;> simp <;> ring
  natCast n := ⟨n, 0, 0⟩
  natCast_zero := by apply K3.ext; exact Nat.cast_zero; rfl; rfl
  natCast_succ n := by apply K3.ext; exact Nat.cast_succ n; exact (add_zero 0).symm; exact (add_zero 0).symm
  intCast n := ⟨n, 0, 0⟩
  intCast_ofNat n := by apply K3.ext; exact Int.cast_natCast n; rfl; rfl
  intCast_negSucc n := by apply K3.ext; exact Int.cast_negSucc n; exact neg_zero.symm; exact neg_zero.symm

def ofRHom : R →+* K3 R where
  toFun := ofR
  map_one' := rfl
  map_mul' a b := by apply K3.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply K3.ext <;> simp

@[simp] lemma ofRHom_apply (r : R) : ofRHom r = ofR r := rfl
@[simp] lemma natCast_c (n : ℕ) :
    (n : K3 R).c0 = n ∧ (n : K3 R).c1 = 0 ∧ (n : K3 R).c2 = 0 := ⟨rfl, rfl, rfl⟩
@[simp] lemma intCast_c (n : ℤ) :
    (n : K3 R).c0 = n ∧ (n : K3 R).c1 = 0 ∧ (n : K3 R).c2 = 0 := ⟨rfl, rfl, rfl⟩
@[simp] lemma ofNat_c (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : K3 R).c0 = OfNat.ofNat n ∧
    (OfNat.ofNat n : K3 R).c1 = 0 ∧ (OfNat.ofNat n : K3 R).c2 = 0 := ⟨rfl, rfl, rfl⟩
lemma ofR_mul (a b : R) : ofR (a * b) = ofR a * ofR b := ofRHom.map_mul a b
lemma ofR_one : ofR (1 : R) = 1 := rfl
lemma ofR_zero : ofR (0 : R) = 0 := rfl



-- Simpler direct Algebra instance:
def rho (x : K3 R) : K3 R := ⟨x.c0 - 2 * x.c1 + 3 * x.c2, -x.c2, x.c1 - x.c2⟩

def rhoHom : K3 R →+* K3 R where
  toFun := rho
  map_one' := by apply K3.ext <;> simp [rho]
  map_mul' a b := by apply K3.ext <;> simp [rho] <;> ring
  map_zero' := by apply K3.ext <;> simp [rho]
  map_add' a b := by apply K3.ext <;> simp [rho] <;> ring

@[simp] lemma rho_rho_rho (x : K3 R) : rho (rho (rho x)) = x := by
  apply K3.ext <;> simp [rho] <;> ring

@[simp] lemma rho_ofR (r : R) : rho (ofR r) = ofR r := by
  apply K3.ext <;> simp [rho]

@[simp] lemma rho_one : rho (1 : K3 R) = 1 := rhoHom.map_one
@[simp] lemma rho_zero : rho (0 : K3 R) = 0 := rhoHom.map_zero
lemma rho_add (x y : K3 R) : rho (x + y) = rho x + rho y := rhoHom.map_add x y
lemma rho_neg (x : K3 R) : rho (-x) = -rho x := rhoHom.map_neg x
lemma rho_sub (x y : K3 R) : rho (x - y) = rho x - rho y := rhoHom.map_sub x y
lemma rho_mul (x y : K3 R) : rho (x * y) = rho x * rho y := rhoHom.map_mul x y

def norm (x : K3 R) : R := (x * rho x * rho (rho x)).c0

lemma mul_rho_mul_rho2 (x : K3 R) : x * rho x * rho (rho x) = ofR (norm x) := by
  apply K3.ext
  · rfl
  · simp [rho]; ring
  · simp [rho]; ring

lemma norm_mul (x y : K3 R) : norm (x * y) = norm x * norm y := by
  have h : ofR (norm (x * y)) = ofR (norm x * norm y) := by
    rw [← mul_rho_mul_rho2, ofR_mul, ← mul_rho_mul_rho2, ← mul_rho_mul_rho2]
    simp only [rho_mul]; ring
  simpa using congrArg K3.c0 h

lemma norm_one : norm (1 : K3 R) = 1 := by simp [norm, rho]
lemma norm_ofR (r : R) : norm (ofR r) = r ^ 3 := by simp [norm]; ring
lemma norm_rho (x : K3 R) : norm (rho x) = norm x := by
  have h : ofR (norm (rho x)) = ofR (norm x) := by
    rw [← mul_rho_mul_rho2, ← mul_rho_mul_rho2, rho_rho_rho]; ring
  simpa using congrArg K3.c0 h

def tr (x : K3 R) : R := 3 * x.c0 - x.c1 + 5 * x.c2

lemma add_rho_add_rho2 (x : K3 R) : x + rho x + rho (rho x) = ofR (tr x) := by
  apply K3.ext <;> simp [rho, tr] <;> ring

def map {S : Type} [CommRing S] (f : R →+* S) : K3 R →+* K3 S where
  toFun x := ⟨f x.c0, f x.c1, f x.c2⟩
  map_one' := by apply K3.ext <;> simp
  map_mul' a b := by apply K3.ext <;> simp [map_ofNat]
  map_zero' := by apply K3.ext <;> simp
  map_add' a b := by apply K3.ext <;> simp

@[simp] lemma map_c {S : Type} [CommRing S] (f : R →+* S) (x : K3 R) :
    (map f x).c0 = f x.c0 ∧ (map f x).c1 = f x.c1 ∧ (map f x).c2 = f x.c2 := ⟨rfl, rfl, rfl⟩

lemma map_rho {S : Type} [CommRing S] (f : R →+* S) (x : K3 R) :
    map f (rho x) = rho (map f x) := by
  apply K3.ext <;> simp [rho, map_ofNat]

lemma map_norm {S : Type} [CommRing S] (f : R →+* S) (x : K3 R) :
    f (norm x) = norm (map f x) := by
  change f (x * rho x * rho (rho x)).c0 = _
  have : map f (x * rho x * rho (rho x)) = map f x * rho (map f x) * rho (rho (map f x)) := by
    simp [map_mul, map_rho]
  exact congrArg K3.c0 this

/-- Evaluation $K_R \to R$ given a root $\theta \in R$ of $\theta^3 + \theta^2 - 2\theta - 1 = 0$. -/
def evalRoot (θ : R) (hθ : θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0) : K3 R →+* R where
  toFun x := x.c0 + x.c1 * θ + x.c2 * θ ^ 2
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_c]
    linear_combination (-(a.c1 * b.c2 + a.c2 * b.c1) + (1 - θ) * a.c2 * b.c2) * hθ
  map_zero' := by simp
  map_add' a b := by simp only [add_c]; ring

lemma root_rho {θ : R} (hθ : θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0) :
    (θ ^ 2 - 2) ^ 3 + (θ ^ 2 - 2) ^ 2 - 2 * (θ ^ 2 - 2) - 1 = 0 := by
  linear_combination (θ ^ 3 - θ ^ 2 - 2 * θ + 1) * hθ

lemma evalRoot_rho {θ : R} (hθ : θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0) (x : K3 R) :
    evalRoot θ hθ (rho x) = evalRoot (θ ^ 2 - 2) (root_rho hθ) x := by
  simp only [evalRoot, rho, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  linear_combination -x.c2 * (θ - 1) * hθ

end CommRing

lemma f17_no_root : ∀ t : ZMod 17, t ^ 3 + t ^ 2 - 2 * t - 1 ≠ 0 := by decide

lemma norm_zmod17_ne_zero (x : K3 (ZMod 17)) (hx : x ≠ 0) : x.norm ≠ 0 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let f : Polynomial (ZMod 17) := Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1
  have hf_deg : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have hf_irr : Irreducible f := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun t ht => ?_
    have hr : Polynomial.IsRoot f t := (Polynomial.mem_roots (by intro h0; simp [h0] at hf_deg)).mp ht
    exact f17_no_root t (by simpa [f, Polynomial.IsRoot] using hr)
  let p : Polynomial (ZMod 17) :=
    Polynomial.C x.c0 + Polynomial.C x.c1 * Polynomial.X + Polynomial.C x.c2 * Polynomial.X ^ 2
  have hp_ne : p ≠ 0 := by
    intro h0
    refine hx (K3.ext ?_ ?_ ?_)
    · change x.c0 = 0; simpa [p] using congrArg (fun q => q.coeff 0) h0
    · change x.c1 = 0; simpa [p] using congrArg (fun q => q.coeff 1) h0
    · change x.c2 = 0; simpa [p] using congrArg (fun q => q.coeff 2) h0
  have hp_deg : p.natDegree ≤ 2 := by dsimp [p]; compute_degree!
  have hndvd : ¬ f ∣ p := fun hd => by
    have := Polynomial.natDegree_le_of_dvd hd hp_ne; omega
  have hcop : IsCoprime f p := hf_irr.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  let ev : Polynomial (ZMod 17) →+* K3 (ZMod 17) :=
    Polynomial.eval₂RingHom ofRHom ⟨0, 1, 0⟩
  have hev_f : ev f = 0 := by
    let η : K3 (ZMod 17) := ⟨0, 1, 0⟩
    have h0 : ev f = η ^ 3 + η ^ 2 - 2 * η - 1 := by simp [ev, f, η]
    have h2 : η ^ 2 = ⟨0, 0, 1⟩ := by rw [sq]; apply K3.ext <;> simp [η, mul_c]
    have h3 : η ^ 3 = ⟨1, 2, -1⟩ := by rw [pow_succ, h2]; apply K3.ext <;> simp [η, mul_c]
    have h2η : (2 : K3 (ZMod 17)) * η = ⟨0, 2, 0⟩ := by
      have : (2 : K3 (ZMod 17)) = ⟨2, 0, 0⟩ := rfl
      rw [this]; apply K3.ext <;> simp [η, mul_c]
    rw [h0, h3, h2, h2η]; apply K3.ext <;> simp [add_c, sub_c, one_c, zero_c]
  have hev_p : ev p = x := by
    let η : K3 (ZMod 17) := ⟨0, 1, 0⟩
    have h0 : ev p = ofR x.c0 + ofR x.c1 * η + ofR x.c2 * η ^ 2 := by
      simp [ev, p, η, ofRHom_apply]
    have h2 : η ^ 2 = ⟨0, 0, 1⟩ := by rw [sq]; apply K3.ext <;> simp [η, mul_c]
    rw [h0, h2]; apply K3.ext <;> simp [η, add_c, mul_c, ofR_c]
  have hinv : ev v * x = 1 := by
    have := congrArg ev huv
    rw [map_add, map_mul, map_mul, hev_f, mul_zero, zero_add, hev_p, map_one] at this
    exact this
  intro hn
  have h1 : (1 : ZMod 17) = 0 := by
    rw [← norm_one, ← hinv, norm_mul, hn, mul_zero]
  exact one_ne_zero h1

end K3

/-- The real quadratic algebra $E_R = R[\sqrt 2] = R[r]/(r^2 - 2)$ in basis $1, r$. -/
structure E2 (R : Type) where
  a : R
  b : R
  deriving DecidableEq

lemma E2.ext {R : Type} {x y : E2 R} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

namespace E2

section CommRing
variable {R : Type} [CommRing R]

instance : Zero (E2 R) := ⟨⟨0, 0⟩⟩
instance : One (E2 R) := ⟨⟨1, 0⟩⟩
instance : Add (E2 R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (E2 R) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (E2 R) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul (E2 R) := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

def ofR (r : R) : E2 R := ⟨r, 0⟩
@[simp] lemma zero_c : (0 : E2 R).a = 0 ∧ (0 : E2 R).b = 0 := ⟨rfl, rfl⟩
@[simp] lemma one_c : (1 : E2 R).a = 1 ∧ (1 : E2 R).b = 0 := ⟨rfl, rfl⟩
@[simp] lemma add_c (x y : E2 R) : (x + y).a = x.a + y.a ∧ (x + y).b = x.b + y.b := ⟨rfl, rfl⟩
@[simp] lemma neg_c (x : E2 R) : (-x).a = -x.a ∧ (-x).b = -x.b := ⟨rfl, rfl⟩
@[simp] lemma sub_c (x y : E2 R) : (x - y).a = x.a - y.a ∧ (x - y).b = x.b - y.b := ⟨rfl, rfl⟩
@[simp] lemma mul_c (x y : E2 R) :
    (x * y).a = x.a * y.a + 2 * x.b * y.b ∧ (x * y).b = x.a * y.b + x.b * y.a := ⟨rfl, rfl⟩
@[simp] lemma ofR_c (r : R) : (ofR r).a = r ∧ (ofR r).b = 0 := ⟨rfl, rfl⟩

instance : CommRing (E2 R) where
  add := (· + ·)
  add_assoc x y z := by apply E2.ext <;> apply add_assoc
  zero := 0
  zero_add x := by apply E2.ext <;> apply zero_add
  add_zero x := by apply E2.ext <;> apply add_zero
  nsmul := nsmulRec
  add_comm x y := by apply E2.ext <;> apply add_comm
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := by apply E2.ext <;> apply sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel x := by apply E2.ext <;> apply neg_add_cancel
  mul := (· * ·)
  mul_assoc x y z := by apply E2.ext <;> simp <;> ring
  one := 1
  one_mul x := by apply E2.ext <;> simp
  mul_one x := by apply E2.ext <;> simp
  zero_mul x := by apply E2.ext <;> simp
  mul_zero x := by apply E2.ext <;> simp
  left_distrib x y z := by apply E2.ext <;> simp <;> ring
  right_distrib x y z := by apply E2.ext <;> simp <;> ring
  mul_comm x y := by apply E2.ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := by apply E2.ext; exact Nat.cast_zero; rfl
  natCast_succ n := by apply E2.ext; exact Nat.cast_succ n; exact (add_zero 0).symm
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := by apply E2.ext; exact Int.cast_natCast n; rfl
  intCast_negSucc n := by apply E2.ext; exact Int.cast_negSucc n; exact neg_zero.symm

def ofRHom : R →+* E2 R where
  toFun := ofR
  map_one' := rfl
  map_mul' a b := by apply E2.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply E2.ext <;> simp

@[simp] lemma ofRHom_apply (r : R) : ofRHom r = ofR r := rfl
@[simp] lemma natCast_c (n : ℕ) : (n : E2 R).a = n ∧ (n : E2 R).b = 0 := ⟨rfl, rfl⟩
@[simp] lemma intCast_c (n : ℤ) : (n : E2 R).a = n ∧ (n : E2 R).b = 0 := ⟨rfl, rfl⟩
@[simp] lemma ofNat_c (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : E2 R).a = OfNat.ofNat n ∧ (OfNat.ofNat n : E2 R).b = 0 := ⟨rfl, rfl⟩

def conj (x : E2 R) : E2 R := ⟨x.a, -x.b⟩

def conjHom : E2 R →+* E2 R where
  toFun := conj
  map_one' := by apply E2.ext <;> simp [conj]
  map_mul' x y := E2.ext (by simp [conj]) (by simp [conj]; ring)
  map_zero' := by apply E2.ext <;> simp [conj]
  map_add' x y := E2.ext (by simp [conj]) (by simp [conj]; ring)

@[simp] lemma conj_conj (x : E2 R) : conj (conj x) = x := by
  apply E2.ext; rfl; exact neg_neg x.b

def norm (x : E2 R) : R := x.a ^ 2 - 2 * x.b ^ 2

lemma norm_mul (x y : E2 R) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_c]; ring

lemma mul_conj (x : E2 R) : x * conj x = ofR (norm x) := by
  apply E2.ext <;> simp only [mul_c, ofR_c, norm, conj] <;> ring

def map {S : Type} [CommRing S] (f : R →+* S) : E2 R →+* E2 S where
  toFun x := ⟨f x.a, f x.b⟩
  map_one' := by apply E2.ext <;> simp
  map_mul' x y := by apply E2.ext <;> simp [map_ofNat]
  map_zero' := by apply E2.ext <;> simp
  map_add' x y := by apply E2.ext <;> simp

@[simp] lemma map_c {S : Type} [CommRing S] (f : R →+* S) (x : E2 R) :
    (map f x).a = f x.a ∧ (map f x).b = f x.b := ⟨rfl, rfl⟩

end CommRing

lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  refine irrational_sqrt_two ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, ← Rat.cast_pow, h, Rat.cast_ofNat]

lemma int_norm_ne_zero {x : E2 ℤ} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro hn
  have hb : x.b = 0 := by
    by_contra hb0
    refine rat_sq_ne_two ((x.a : ℚ) / (x.b : ℚ)) ?_
    have hbQ : (x.b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    have hnQ : (x.a : ℚ) ^ 2 - 2 * (x.b : ℚ) ^ 2 = 0 := by exact_mod_cast hn
    field_simp [hbQ]; linarith
  have ha : x.a = 0 := by
    simp only [norm, hb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, sq_eq_zero_iff] at hn
    exact hn
  exact hx (E2.ext ha hb)

lemma rat_norm_ne_zero {x : E2 ℚ} (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro hn
  have hb : x.b = 0 := by
    by_contra hb0
    refine rat_sq_ne_two (x.a / x.b) ?_
    simp only [norm] at hn; field_simp [hb0]; linarith
  have ha : x.a = 0 := by
    simp only [norm, hb, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, sq_eq_zero_iff] at hn
    exact hn
  exact hx (E2.ext ha hb)

noncomputable instance : Field (E2 ℚ) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg E2.a h)⟩
  inv x := ⟨x.a / x.norm, -x.b / x.norm⟩
  mul_inv_cancel x hx := by
    have hn := rat_norm_ne_zero hx
    apply E2.ext <;> simp only [mul_c, one_c] <;>
      (field_simp [hn]; simp only [norm]; ring)
  inv_zero := by apply E2.ext <;> (change _ = (0 : ℚ); simp [norm, zero_c])
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- The prime-17 homomorphism $\mathbb{Z}[\sqrt 2] \to \mathbb{F}_{17}$ sending $\sqrt 2 \mapsto 6$. -/
def phi17 : E2 ℤ →+* ZMod 17 where
  toFun x := (x.a : ZMod 17) + 6 * (x.b : ZMod 17)
  map_one' := by simp only [one_c]; norm_num
  map_mul' x y := by
    simp only [mul_c]; push_cast
    have h36 : (36 : ZMod 17) = 2 := by decide
    linear_combination -h36 * (x.b : ZMod 17) * (y.b : ZMod 17)
  map_zero' := by simp only [zero_c]; norm_num
  map_add' x y := by simp only [add_c]; push_cast; ring

def piZ : E2 ℤ := ⟨5, 2⟩
def piBarZ : E2 ℤ := ⟨5, -2⟩

lemma phi17_eq_zero_iff (x : E2 ℤ) : phi17 x = 0 ↔ ∃ y : E2 ℤ, x = piZ * y := by
  constructor
  · intro h
    have hdvd : (17 : ℤ) ∣ x.a + 6 * x.b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x.a + 6 * x.b) 17).mp (by push_cast; exact h)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨⟨5 * t - 2 * x.b, x.b - 2 * t⟩, E2.ext ?_ ?_⟩ <;> simp only [mul_c, piZ] <;> omega
  · rintro ⟨y, rfl⟩
    rw [map_mul, show phi17 piZ = 0 by decide, zero_mul]

lemma piZ_factor (x : E2 ℤ) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : E2 ℤ), x = piZ ^ k * u ∧ phi17 u ≠ 0 := by
  suffices ∀ m : ℕ, x.norm.natAbs ≤ m →
      ∃ (k : ℕ) (u : E2 ℤ), x = piZ ^ k * u ∧ phi17 u ≠ 0 from this _ le_rfl
  intro m
  induction m generalizing x with
  | zero =>
    intro hm
    exact absurd (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hm)) (int_norm_ne_zero hx)
  | succ m ih =>
    intro hm
    by_cases h0 : phi17 x = 0
    · obtain ⟨y, rfl⟩ := (phi17_eq_zero_iff x).mp h0
      have hy0 : y ≠ 0 := fun h => hx (by rw [h, mul_zero])
      have hnm : (piZ * y).norm.natAbs = 17 * y.norm.natAbs := by
        rw [norm_mul, show piZ.norm = 17 by decide, Int.natAbs_mul]; rfl
      have hpos : 0 < y.norm.natAbs := Int.natAbs_pos.mpr (int_norm_ne_zero hy0)
      obtain ⟨k, u, rfl, hu⟩ := ih y hy0 (by omega)
      exact ⟨k + 1, u, by rw [pow_succ', mul_assoc], hu⟩
    · exact ⟨0, x, by rw [pow_zero, one_mul], h0⟩

lemma piZ_pow_eq_imp {k₁ k₂ : ℕ} {u₁ u₂ : E2 ℤ}
    (hu₁ : phi17 u₁ ≠ 0) (hu₂ : phi17 u₂ ≠ 0)
    (heq : piZ ^ k₁ * u₁ = piZ ^ k₂ * u₂) : k₁ = k₂ := by
  have hdom : ∀ {a b : E2 ℤ}, a ≠ 0 → a * b = 0 → b = 0 := fun {a b} ha hab => by
    by_contra hb
    exact mul_ne_zero (int_norm_ne_zero ha) (int_norm_ne_zero hb)
      (by rw [← norm_mul, hab]; rfl)
  have hpi : piZ ≠ 0 := by decide
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with
    | zero => rfl
    | succ k₂ =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      exact absurd ((phi17_eq_zero_iff u₁).mpr ⟨_, heq⟩) hu₁
  | succ k₁ ih =>
    cases k₂ with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq
      exact absurd ((phi17_eq_zero_iff u₂).mpr ⟨_, heq.symm⟩) hu₂
    | succ k₂ =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ← sub_eq_zero, ← mul_sub] at heq
      exact congrArg Nat.succ (ih (sub_eq_zero.mp (hdom hpi heq)))

/-- The norm-$1$ element $\alpha = (5 + 2\sqrt 2)/(5 - 2\sqrt 2) = (33 + 20\sqrt 2)/17 \in E$. -/
def alpha (R : Type) [CommRing R] [Algebra ℚ R] : E2 R :=
  ⟨algebraMap ℚ R (33 / 17), algebraMap ℚ R (20 / 17)⟩

def alphaInv (R : Type) [CommRing R] [Algebra ℚ R] : E2 R :=
  conj (alpha R)

lemma alpha_mul_inv (R : Type) [CommRing R] [Algebra ℚ R] :
    alpha R * alphaInv R = 1 := by
  apply E2.ext <;> simp only [mul_c, one_c, alpha, alphaInv, conj]
  · have h2 : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
    have hq : (33 / 17 : ℚ) * (33 / 17) + 2 * (20 / 17) * -(20 / 17) = 1 := by norm_num
    simpa only [map_add, map_mul, map_neg, map_one, ← h2] using congrArg (algebraMap ℚ R) hq
  · rw [← map_neg, ← map_mul, ← map_mul, ← map_add,
      show (33 / 17 : ℚ) * -(20 / 17) + (20 / 17) * (33 / 17) = 0 by norm_num, map_zero]

lemma alpha_norm (R : Type) [CommRing R] [Algebra ℚ R] : (alpha R).norm = 1 := by
  have h := congrArg E2.a (alpha_mul_inv R)
  dsimp only [alphaInv] at h
  rwa [mul_conj] at h

end E2

/-- Key arithmetic input: $\alpha \notin \mathrm{Nm}_{L/E}(L^\times)$ and $L = K_3(E_2(\mathbb{Q}))$
has anisotropic cubic norm. -/
lemma k3_e2_int_prim (w : K3 (E2 ℤ)) (hw : w ≠ 0) :
    ∃ (k : ℕ) (w₀ : K3 (E2 ℤ)),
      w = K3.ofR (E2.piZ ^ k) * w₀ ∧ K3.map E2.phi17 w₀ ≠ 0 := by
  let sz : K3 (E2 ℤ) → ℕ := fun v =>
    v.c0.norm.natAbs + v.c1.norm.natAbs + v.c2.norm.natAbs
  suffices ∀ m : ℕ, sz w ≤ m →
      ∃ (k : ℕ) (w₀ : K3 (E2 ℤ)),
        w = K3.ofR (E2.piZ ^ k) * w₀ ∧ K3.map E2.phi17 w₀ ≠ 0 from this _ le_rfl
  intro m
  induction m generalizing w with
  | zero =>
    intro hm
    have h0 : w.c0 = 0 := by
      by_contra h; have := Int.natAbs_pos.mpr (E2.int_norm_ne_zero h); dsimp [sz] at hm; omega
    have h1 : w.c1 = 0 := by
      by_contra h; have := Int.natAbs_pos.mpr (E2.int_norm_ne_zero h); dsimp [sz] at hm; omega
    have h2 : w.c2 = 0 := by
      by_contra h; have := Int.natAbs_pos.mpr (E2.int_norm_ne_zero h); dsimp [sz] at hm; omega
    exact absurd (K3.ext h0 h1 h2) hw
  | succ m ih =>
    intro hm
    by_cases hp : K3.map E2.phi17 w = 0
    · obtain ⟨y0, hy0⟩ := (E2.phi17_eq_zero_iff w.c0).mp (congrArg K3.c0 hp)
      obtain ⟨y1, hy1⟩ := (E2.phi17_eq_zero_iff w.c1).mp (congrArg K3.c1 hp)
      obtain ⟨y2, hy2⟩ := (E2.phi17_eq_zero_iff w.c2).mp (congrArg K3.c2 hp)
      let y : K3 (E2 ℤ) := ⟨y0, y1, y2⟩
      have hwy : w = K3.ofR E2.piZ * y := by
        apply K3.ext <;> simp [y, hy0, hy1, hy2]
      have hy_ne : y ≠ 0 := fun h => hw (by rw [hwy, h, mul_zero])
      have hsz : sz w = 17 * sz y := by
        have hmul : ∀ u : E2 ℤ, (E2.piZ * u).norm.natAbs = 17 * u.norm.natAbs := fun u => by
          rw [E2.norm_mul, show E2.piZ.norm = 17 by decide, Int.natAbs_mul]; rfl
        simp only [sz, hy0, hy1, hy2, hmul]; ring
      have hsy_pos : 0 < sz y := by
        by_contra h0
        have h0' : sz y = 0 := by omega
        have hc0 : y0 = 0 := by
          by_contra h; have := Int.natAbs_pos.mpr (E2.int_norm_ne_zero h); dsimp [sz, y] at h0'; omega
        have hc1 : y1 = 0 := by
          by_contra h; have := Int.natAbs_pos.mpr (E2.int_norm_ne_zero h); dsimp [sz, y] at h0'; omega
        have hc2 : y2 = 0 := by
          by_contra h; have := Int.natAbs_pos.mpr (E2.int_norm_ne_zero h); dsimp [sz, y] at h0'; omega
        exact hy_ne (K3.ext hc0 hc1 hc2)
      obtain ⟨k, w₀, hyw, hw₀⟩ := ih y hy_ne (by omega)
      exact ⟨k + 1, w₀, by rw [hwy, hyw, pow_succ', K3.ofR_mul, mul_assoc], hw₀⟩
    · exact ⟨0, w, by rw [pow_zero, show K3.ofR (1 : E2 ℤ) = 1 from rfl, one_mul], hp⟩

lemma clear_denom_L (z : K3 (E2 ℚ)) :
    ∃ (N : ℕ) (w : K3 (E2 ℤ)), 0 < N ∧
      K3.ofR (N : E2 ℚ) * z = K3.map (E2.map (Int.castRingHom ℚ)) w := by
  let d : ℕ := z.c0.a.den * z.c0.b.den * z.c1.a.den * z.c1.b.den * z.c2.a.den * z.c2.b.den
  have hd : 0 < d := by positivity
  have hcl : ∀ q : ℚ, q.den ∣ d → ∃ n : ℤ, (d : ℚ) * q = (n : ℚ) := fun q ⟨k, hk⟩ =>
    ⟨q.num * k, by
      have hqd : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
      calc (d : ℚ) * q = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hk]; push_cast; ring
        _ = ((q.num * (k : ℤ) : ℤ) : ℚ) := by rw [hqd]; push_cast; ring⟩
  obtain ⟨n0a, h0a⟩ := hcl z.c0.a ⟨z.c0.b.den * z.c1.a.den * z.c1.b.den * z.c2.a.den * z.c2.b.den, by dsimp [d]; ring⟩
  obtain ⟨n0b, h0b⟩ := hcl z.c0.b ⟨z.c0.a.den * z.c1.a.den * z.c1.b.den * z.c2.a.den * z.c2.b.den, by dsimp [d]; ring⟩
  obtain ⟨n1a, h1a⟩ := hcl z.c1.a ⟨z.c0.a.den * z.c0.b.den * z.c1.b.den * z.c2.a.den * z.c2.b.den, by dsimp [d]; ring⟩
  obtain ⟨n1b, h1b⟩ := hcl z.c1.b ⟨z.c0.a.den * z.c0.b.den * z.c1.a.den * z.c2.a.den * z.c2.b.den, by dsimp [d]; ring⟩
  obtain ⟨n2a, h2a⟩ := hcl z.c2.a ⟨z.c0.a.den * z.c0.b.den * z.c1.a.den * z.c1.b.den * z.c2.b.den, by dsimp [d]; ring⟩
  obtain ⟨n2b, h2b⟩ := hcl z.c2.b ⟨z.c0.a.den * z.c0.b.den * z.c1.a.den * z.c1.b.den * z.c2.a.den, by dsimp [d]; ring⟩
  refine ⟨d, ⟨⟨n0a, n0b⟩, ⟨n1a, n1b⟩, ⟨n2a, n2b⟩⟩, hd, ?_⟩
  apply K3.ext <;> apply E2.ext <;> simp [h0a, h0b, h1a, h1b, h2a, h2b]

lemma L_norm_ne_zero {z : K3 (E2 ℚ)} (hz : z ≠ 0) : z.norm ≠ 0 := by
  obtain ⟨N, w, hN, hw⟩ := clear_denom_L z
  have hN0 : (N : E2 ℚ) ≠ 0 := fun h =>
    hN.ne' (by simpa using congrArg E2.a h)
  have hw_ne : w ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hw
    have : z = K3.ofR ((N : E2 ℚ)⁻¹) * (K3.ofR (N : E2 ℚ) * z) := by
      rw [← mul_assoc, ← K3.ofR_mul, inv_mul_cancel₀ hN0, K3.ofR_one, one_mul]
    rw [hw, mul_zero] at this; exact hz this
  obtain ⟨k, w₀, rfl, hw₀⟩ := k3_e2_int_prim w hw_ne
  intro hzn
  have hwnQ : E2.map (Int.castRingHom ℚ) (K3.ofR (E2.piZ ^ k) * w₀).norm = 0 := by
    rw [K3.map_norm, ← hw, K3.norm_mul, hzn, mul_zero]
  have hwn : (K3.ofR (E2.piZ ^ k) * w₀).norm = 0 :=
    E2.ext (by simpa using congrArg E2.a hwnQ)
           (by simpa using congrArg E2.b hwnQ)
  rw [K3.norm_mul, K3.norm_ofR] at hwn
  have hnorm_pow : ∀ (u : E2 ℤ) (m : ℕ), (u ^ m).norm = u.norm ^ m := fun u m => by
    induction m with
    | zero => simp [E2.norm]
    | succ m ih => rw [pow_succ, E2.norm_mul, ih, pow_succ]
  have hpi0 : (E2.piZ ^ k) ^ 3 ≠ 0 := fun h => by
    have hn : E2.piZ.norm ^ (k * 3) = 0 := by rw [← hnorm_pow, pow_mul, h]; rfl
    exact E2.int_norm_ne_zero (by decide : E2.piZ ≠ 0) (eq_zero_of_pow_eq_zero hn)
  have hw₀n : w₀.norm = 0 := by
    by_contra h
    exact mul_ne_zero (E2.int_norm_ne_zero hpi0) (E2.int_norm_ne_zero h)
      (by rw [← E2.norm_mul, hwn]; rfl)
  refine K3.norm_zmod17_ne_zero _ hw₀ ?_
  rw [← K3.map_norm, hw₀n, map_zero]

noncomputable instance : Field (K3 (E2 ℚ)) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg (fun x => x.c0.a) h)⟩
  inv z := K3.ofR z.norm⁻¹ * (K3.rho z * K3.rho (K3.rho z))
  mul_inv_cancel z hz := by
    have h : z * (K3.ofR z.norm⁻¹ * (K3.rho z * K3.rho (K3.rho z))) =
        K3.ofR z.norm⁻¹ * (z * K3.rho z * K3.rho (K3.rho z)) := by ring
    rw [h, K3.mul_rho_mul_rho2, ← K3.ofR_mul, inv_mul_cancel₀ (L_norm_ne_zero hz),
      K3.ofR_one]
  inv_zero := by
    have : (0 : K3 (E2 ℚ)).norm = 0 := by simp [K3.norm]
    rw [this, inv_zero, K3.ofR_zero, zero_mul]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

lemma alpha_not_L_norm (z : K3 (E2 ℚ)) : z.norm ≠ E2.alpha ℚ := by
  intro hz
  obtain ⟨N, w, hN, hw⟩ := clear_denom_L z
  have hw_ne : w ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hw
    have := congrArg K3.norm hw
    rw [K3.norm_mul, K3.norm_ofR, hz] at this
    have hn := congrArg E2.norm this
    rw [E2.norm_mul, E2.alpha_norm, mul_one] at hn
    have h0n : (0 : K3 (E2 ℚ)).norm = 0 := by simp [K3.norm]
    have h1 : ((N : E2 ℚ) ^ 3).a = (N : ℚ) ^ 3 ∧ ((N : E2 ℚ) ^ 3).b = 0 := by simp [pow_succ]
    have h2 : ((N : ℚ) ^ 3) ^ 2 = 0 := by simp [E2.norm, h1.1, h1.2, h0n] at hn; linarith
    exact hN.ne' (Nat.cast_eq_zero.mp (eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero h2)))
  obtain ⟨k, w₀, rfl, hw₀⟩ := k3_e2_int_prim w hw_ne
  let ι : E2 ℤ →+* E2 ℚ := E2.map (Int.castRingHom ℚ)
  have hι_inj : Function.Injective ι := fun x y h =>
    E2.ext (by simpa [ι] using congrArg E2.a h)
           (by simpa [ι] using congrArg E2.b h)
  have hpi_rel : ι E2.piBarZ * E2.alpha ℚ = ι E2.piZ := by
    apply E2.ext <;> simp [ι, E2.piBarZ, E2.piZ, E2.alpha] <;> norm_num
  have heqZ : E2.piBarZ * ((E2.piZ ^ k) ^ 3 * w₀.norm) = (N : E2 ℤ) ^ 3 * E2.piZ := by
    apply hι_inj
    simp only [map_mul, map_pow, map_natCast]
    have hwn : ι (E2.piZ ^ k) ^ 3 * ι w₀.norm = (N : E2 ℚ) ^ 3 * E2.alpha ℚ := by
      rw [← map_pow, ← map_mul, ← K3.norm_ofR, ← K3.norm_mul,
        show ι = E2.map (Int.castRingHom ℚ) from rfl, K3.map_norm, ← hw, K3.norm_mul,
        K3.norm_ofR, hz]
    rw [← map_pow ι E2.piZ k, hwn]; linear_combination ((N : E2 ℚ) ^ 3) * hpi_rel
  have hN_ne : (N : E2 ℤ) ≠ 0 := fun h =>
    hN.ne' (Int.ofNat_eq_zero.mp (by simpa using congrArg E2.a h))
  obtain ⟨m, uN, huN_eq, huN_phi⟩ := E2.piZ_factor (N : E2 ℤ) hN_ne
  have hphi_w₀ : E2.phi17 w₀.norm ≠ 0 := by
    rw [K3.map_norm]; exact K3.norm_zmod17_ne_zero _ hw₀
  have hphi_lhs : E2.phi17 (E2.piBarZ * w₀.norm) ≠ 0 := by
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    rw [map_mul]; exact mul_ne_zero (by decide) hphi_w₀
  have hphi_rhs : E2.phi17 (uN ^ 3) ≠ 0 := by
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    rw [map_pow]; exact pow_ne_zero 3 huN_phi
  have hpow : E2.piZ ^ (3 * k) * (E2.piBarZ * w₀.norm) = E2.piZ ^ (3 * m + 1) * (uN ^ 3) := by
    calc E2.piZ ^ (3 * k) * (E2.piBarZ * w₀.norm)
        = E2.piBarZ * ((E2.piZ ^ k) ^ 3 * w₀.norm) := by rw [← pow_mul]; ring
      _ = (N : E2 ℤ) ^ 3 * E2.piZ := heqZ
      _ = (E2.piZ ^ m * uN) ^ 3 * E2.piZ := by rw [huN_eq]
      _ = E2.piZ ^ (3 * m + 1) * (uN ^ 3) := by rw [mul_pow, ← pow_mul, pow_succ]; ring
  have hk := E2.piZ_pow_eq_imp hphi_lhs hphi_rhs hpow
  omega

/-- The degree-$3$ cyclic algebra $D_R = L_R \oplus L_R u \oplus L_R u^2$ with $u^3 = \alpha$ and
$u x = \rho(x) u$, over any commutative $\mathbb{Q}$-algebra $R$. -/
structure CycD (R : Type) where
  d0 : K3 (E2 R)
  d1 : K3 (E2 R)
  d2 : K3 (E2 R)

lemma CycD.ext {R : Type} {x y : CycD R} (h0 : x.d0 = y.d0) (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) :
    x = y := by
  cases x; cases y; simp_all

namespace CycD

section Alg
variable {R : Type} [CommRing R] [Algebra ℚ R]

def alK (R : Type) [CommRing R] [Algebra ℚ R] : K3 (E2 R) := K3.ofR (E2.alpha R)
def alInvK (R : Type) [CommRing R] [Algebra ℚ R] : K3 (E2 R) := K3.ofR (E2.alphaInv R)

lemma alK_mul_inv : alK R * alInvK R = 1 := by
  change K3.ofRHom (E2.alpha R) * K3.ofRHom (E2.alphaInv R) = 1
  rw [← map_mul, E2.alpha_mul_inv, map_one]

@[simp] lemma rho_alK : K3.rho (alK R) = alK R := K3.rho_ofR _
@[simp] lemma rho_alInvK : K3.rho (alInvK R) = alInvK R := K3.rho_ofR _

instance : Zero (CycD R) := ⟨⟨0, 0, 0⟩⟩
instance : One (CycD R) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CycD R) := ⟨fun x y => ⟨x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2⟩⟩
instance : Neg (CycD R) := ⟨fun x => ⟨-x.d0, -x.d1, -x.d2⟩⟩
instance : Sub (CycD R) := ⟨fun x y => ⟨x.d0 - y.d0, x.d1 - y.d1, x.d2 - y.d2⟩⟩
instance : Mul (CycD R) := ⟨fun x y =>
  ⟨x.d0 * y.d0 + alK R * (x.d1 * K3.rho y.d2 + x.d2 * K3.rho (K3.rho y.d1)),
   x.d0 * y.d1 + x.d1 * K3.rho y.d0 + alK R * (x.d2 * K3.rho (K3.rho y.d2)),
   x.d0 * y.d2 + x.d1 * K3.rho y.d1 + x.d2 * K3.rho (K3.rho y.d0)⟩⟩

omit [Algebra ℚ R] in
@[simp] lemma zero_c : (0 : CycD R).d0 = 0 ∧ (0 : CycD R).d1 = 0 ∧ (0 : CycD R).d2 = 0 := ⟨rfl, rfl, rfl⟩
omit [Algebra ℚ R] in
@[simp] lemma one_c : (1 : CycD R).d0 = 1 ∧ (1 : CycD R).d1 = 0 ∧ (1 : CycD R).d2 = 0 := ⟨rfl, rfl, rfl⟩
omit [Algebra ℚ R] in
@[simp] lemma add_c (x y : CycD R) :
    (x + y).d0 = x.d0 + y.d0 ∧ (x + y).d1 = x.d1 + y.d1 ∧ (x + y).d2 = x.d2 + y.d2 := ⟨rfl, rfl, rfl⟩
omit [Algebra ℚ R] in
@[simp] lemma neg_c (x : CycD R) :
    (-x).d0 = -x.d0 ∧ (-x).d1 = -x.d1 ∧ (-x).d2 = -x.d2 := ⟨rfl, rfl, rfl⟩
omit [Algebra ℚ R] in
@[simp] lemma sub_c (x y : CycD R) :
    (x - y).d0 = x.d0 - y.d0 ∧ (x - y).d1 = x.d1 - y.d1 ∧ (x - y).d2 = x.d2 - y.d2 := ⟨rfl, rfl, rfl⟩
@[simp] lemma mul_c (x y : CycD R) :
    (x * y).d0 = x.d0 * y.d0 + alK R * (x.d1 * K3.rho y.d2 + x.d2 * K3.rho (K3.rho y.d1)) ∧
    (x * y).d1 = x.d0 * y.d1 + x.d1 * K3.rho y.d0 + alK R * (x.d2 * K3.rho (K3.rho y.d2)) ∧
    (x * y).d2 = x.d0 * y.d2 + x.d1 * K3.rho y.d1 + x.d2 * K3.rho (K3.rho y.d0) := ⟨rfl, rfl, rfl⟩

instance : Ring (CycD R) where
  add := (· + ·)
  add_assoc a b c := by apply CycD.ext <;> apply add_assoc
  zero := 0
  zero_add a := by apply CycD.ext <;> apply zero_add
  add_zero a := by apply CycD.ext <;> apply add_zero
  nsmul := nsmulRec
  add_comm a b := by apply CycD.ext <;> apply add_comm
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by apply CycD.ext <;> apply sub_eq_add_neg
  zsmul := zsmulRec
  neg_add_cancel a := by apply CycD.ext <;> apply neg_add_cancel
  mul := (· * ·)
  mul_assoc a b c := by
    apply CycD.ext <;>
      simp only [mul_c, K3.rho_add, K3.rho_mul, K3.rho_rho_rho, rho_alK] <;>
      ring
  one := 1
  one_mul a := by apply CycD.ext <;> simp
  mul_one a := by apply CycD.ext <;> simp
  zero_mul a := by apply CycD.ext <;> simp
  mul_zero a := by apply CycD.ext <;> simp
  left_distrib a b c := by apply CycD.ext <;> simp only [mul_c, add_c, K3.rho_add] <;> ring
  right_distrib a b c := by apply CycD.ext <;> simp <;> ring
  natCast n := ⟨n, 0, 0⟩
  natCast_zero := by apply CycD.ext; exact Nat.cast_zero; rfl; rfl
  natCast_succ n := by apply CycD.ext; exact Nat.cast_succ n; exact (add_zero 0).symm; exact (add_zero 0).symm
  intCast n := ⟨n, 0, 0⟩
  intCast_ofNat n := by apply CycD.ext; exact Int.cast_natCast n; rfl; rfl
  intCast_negSucc n := by apply CycD.ext; exact Int.cast_negSucc n; exact neg_zero.symm; exact neg_zero.symm

def ofRHom : R →+* CycD R where
  toFun r := ⟨K3.ofR (E2.ofR r), 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;> simp

@[simp] lemma ofRHom_c (r : R) :
    (ofRHom r).d0 = K3.ofR (E2.ofR r) ∧ (ofRHom r).d1 = 0 ∧ (ofRHom r).d2 = 0 := ⟨rfl, rfl, rfl⟩

def rsmul (r : R) (x : CycD R) : CycD R :=
  let s2 : E2 R → E2 R := fun u => ⟨r * u.a, r * u.b⟩
  let s3 : K3 (E2 R) → K3 (E2 R) := fun z => ⟨s2 z.c0, s2 z.c1, s2 z.c2⟩
  ⟨s3 x.d0, s3 x.d1, s3 x.d2⟩

lemma rsmul_eq_ofRHom_mul (r : R) (x : CycD R) : rsmul r x = ofRHom r * x := by
  apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;> simp [rsmul]

instance : Algebra R (CycD R) where
  algebraMap := ofRHom
  commutes' r x := by apply CycD.ext <;> simp <;> ring
  smul := rsmul
  smul_def' := rsmul_eq_ofRHom_mul

/-- Involution $\tau$ of the second kind on $D_R$: $\tau|_K = \mathrm{id}$, $\tau(\sqrt 2) = -\sqrt 2$,
$\tau(u) = u^{-1} = \alpha^{-1} u^2$. -/
def ltau (z : K3 (E2 R)) : K3 (E2 R) := K3.map E2.conjHom z

omit [Algebra ℚ R] in
@[simp] lemma ltau_ltau (z : K3 (E2 R)) : ltau (ltau z) = z := by
  apply K3.ext <;> exact E2.conj_conj _

omit [Algebra ℚ R] in
lemma ltau_rho (z : K3 (E2 R)) : ltau (K3.rho z) = K3.rho (ltau z) := K3.map_rho E2.conjHom z
omit [Algebra ℚ R] in
@[simp] lemma ltau_zero : ltau (0 : K3 (E2 R)) = 0 := map_zero _
omit [Algebra ℚ R] in
@[simp] lemma ltau_one : ltau (1 : K3 (E2 R)) = 1 := map_one _
omit [Algebra ℚ R] in
lemma ltau_add (a b : K3 (E2 R)) : ltau (a + b) = ltau a + ltau b := map_add _ a b
omit [Algebra ℚ R] in
lemma ltau_mul (a b : K3 (E2 R)) : ltau (a * b) = ltau a * ltau b := map_mul _ a b

@[simp] lemma ltau_alK : ltau (alK R) = alInvK R := by
  apply K3.ext <;> apply E2.ext <;> simp [ltau, alK, alInvK, E2.conjHom, E2.conj, E2.alphaInv]
@[simp] lemma ltau_alInvK : ltau (alInvK R) = alK R := by
  rw [← ltau_alK, ltau_ltau]

def tau (x : CycD R) : CycD R :=
  ⟨ltau x.d0, alInvK R * K3.rho (ltau x.d2), alInvK R * K3.rho (K3.rho (ltau x.d1))⟩

@[simp] lemma tau_c (x : CycD R) :
    (tau x).d0 = ltau x.d0 ∧
    (tau x).d1 = alInvK R * K3.rho (ltau x.d2) ∧
    (tau x).d2 = alInvK R * K3.rho (K3.rho (ltau x.d1)) := ⟨rfl, rfl, rfl⟩

@[simp] lemma tau_one : tau (1 : CycD R) = 1 := by apply CycD.ext <;> simp
@[simp] lemma tau_zero : tau (0 : CycD R) = 0 := by apply CycD.ext <;> simp

lemma tau_add (x y : CycD R) : tau (x + y) = tau x + tau y := by
  apply CycD.ext <;> simp only [tau_c, add_c, ltau_add, K3.rho_add] <;> ring

lemma tau_smul (r : R) (x : CycD R) : tau (r • x) = r • tau x := by
  have hrc : ltau (K3.ofR (E2.ofR r)) = K3.ofR (E2.ofR r) := by
    apply K3.ext <;> apply E2.ext <;> simp [ltau, E2.conjHom, E2.conj]
  change tau (rsmul r x) = rsmul r (tau x)
  rw [rsmul_eq_ofRHom_mul, rsmul_eq_ofRHom_mul]
  apply CycD.ext <;>
    simp only [tau_c, mul_c, ofRHom_c, zero_mul, mul_zero, add_zero,
      ltau_mul, hrc, K3.rho_mul, K3.rho_ofR] <;>
    ring

@[simp] lemma tau_tau (x : CycD R) : tau (tau x) = x := by
  have hmul : alInvK R * alK R = 1 := by rw [mul_comm]; exact alK_mul_inv
  apply CycD.ext <;>
    simp only [tau_c, ltau_mul, ltau_rho, ltau_ltau, ltau_alInvK, K3.rho_mul, rho_alK,
      K3.rho_rho_rho]
  · rw [← mul_assoc, hmul, one_mul]
  · rw [← mul_assoc, hmul, one_mul]

lemma tau_mul (x y : CycD R) : tau (x * y) = tau y * tau x := by
  have hmul : alK R * alInvK R = 1 := alK_mul_inv
  apply CycD.ext <;>
    simp only [tau_c, mul_c, ltau_add, ltau_mul, ltau_rho, ltau_alK, K3.rho_add, K3.rho_mul,
      K3.rho_rho_rho, rho_alInvK]
  · linear_combination (ltau x.d1 * K3.rho (ltau y.d2) +
      ltau x.d2 * K3.rho (K3.rho (ltau y.d1))) * alInvK R * (-hmul)
  · linear_combination K3.rho (ltau x.d1) * K3.rho (K3.rho (ltau y.d1)) * alInvK R * (-hmul)
  · ring

/-- Matrix realization $\phi_L : D_R \to M_3(L_R)$ defining the reduced norm and reduced trace. -/
def phiL (x : CycD R) : Matrix (Fin 3) (Fin 3) (K3 (E2 R)) :=
  !![x.d0, alK R * x.d2, alK R * x.d1;
     K3.rho (K3.rho x.d1), K3.rho (K3.rho x.d0), alK R * K3.rho (K3.rho x.d2);
     K3.rho x.d2, K3.rho x.d1, K3.rho x.d0]

lemma phiL_one : phiL (1 : CycD R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiL]

lemma phiL_mul (x y : CycD R) : phiL (x * y) = phiL x * phiL y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiL, Matrix.mul_apply, Fin.sum_univ_three, K3.rho_add, K3.rho_mul] <;>
    ring

def nrd (x : CycD R) : E2 R := (phiL x).det.c0

lemma det_phiL_eq_ofR_nrd (x : CycD R) : (phiL x).det = K3.ofR (nrd x) := by
  have hrho : K3.rho (phiL x).det = (phiL x).det := by
    simp [phiL, Matrix.det_fin_three, K3.rho_add, K3.rho_sub, K3.rho_mul]
    ring
  set z := (phiL x).det
  have h1 : z.c1 = 0 ∧ z.c2 = 0 := by
    have hc1 : -z.c2 = z.c1 := congrArg K3.c1 hrho
    have hc2 : z.c1 - z.c2 = z.c2 := congrArg K3.c2 hrho
    have h3 : (3 : E2 R) * z.c2 = 0 := by linear_combination -(hc1 + hc2)
    have h3inv : E2.ofR (algebraMap ℚ R (1 / 3)) * (3 : E2 R) = 1 := by
      have hq : algebraMap ℚ R (3⁻¹) * 3 = 1 := by
        simpa only [map_mul, map_ofNat, map_one] using
          congrArg (algebraMap ℚ R) (show (3⁻¹ : ℚ) * 3 = 1 by norm_num)
      have h3e : (3 : E2 R) = ⟨3, 0⟩ := rfl
      rw [h3e]; apply E2.ext <;> simp [one_div, hq]
    have hz2 : z.c2 = 0 := by
      calc z.c2 = 1 * z.c2 := (one_mul _).symm
        _ = E2.ofR (algebraMap ℚ R (1 / 3)) * ((3 : E2 R) * z.c2) := by rw [← mul_assoc, h3inv]
        _ = 0 := by rw [h3, mul_zero]
    exact ⟨by rw [← hc1, hz2, neg_zero], hz2⟩
  exact K3.ext rfl h1.1 h1.2

lemma nrd_one : nrd (1 : CycD R) = 1 := by simp [nrd, phiL_one]

lemma nrd_mul (x y : CycD R) : nrd (x * y) = nrd x * nrd y := by
  have h : K3.ofR (nrd (x * y)) = K3.ofR (nrd x * nrd y) := by
    rw [← det_phiL_eq_ofR_nrd, phiL_mul, Matrix.det_mul,
      det_phiL_eq_ofR_nrd, det_phiL_eq_ofR_nrd, ← K3.ofR_mul]
  exact congrArg K3.c0 h

def trd (x : CycD R) : E2 R := x.d0.tr

lemma trace_phiL_eq_ofR_trd (x : CycD R) : (phiL x).trace = K3.ofR (trd x) := by
  simp [phiL, Matrix.trace, Matrix.diag, Fin.sum_univ_three, trd, ← K3.add_rho_add_rho2]
  ring

def map_func {S : Type} [CommRing S] [Algebra ℚ S] (f : R →ₐ[ℚ] S) : CycD R →+* CycD S where
  toFun x := ⟨K3.map (E2.map f.toRingHom) x.d0,
              K3.map (E2.map f.toRingHom) x.d1,
              K3.map (E2.map f.toRingHom) x.d2⟩
  map_one' := by
    refine CycD.ext (map_one (K3.map (E2.map f.toRingHom)))
      (map_zero (K3.map (E2.map f.toRingHom))) (map_zero (K3.map (E2.map f.toRingHom)))
  map_mul' x y := by
    have hal : K3.map (E2.map f.toRingHom) (alK R) = alK S := by
      apply K3.ext <;> apply E2.ext <;> simp [alK, E2.alpha]
    apply CycD.ext <;> simp only [mul_c, map_add, map_mul, K3.map_rho, hal]
  map_zero' := by apply CycD.ext <;> exact map_zero _
  map_add' x y := by apply CycD.ext <;> exact map_add _ _ _

end Alg

/-- Wedderburn's theorem for prime degree $3$: since $\alpha \notin \mathrm{Nm}_{L/E}(L^\times)$,
$D_{\mathbb{Q}}$ has no nonzero zero-divisors and hence is a division ring. -/
lemma mul_eq_zero_iff_Q {x y : CycD ℚ} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun hxy => ?_, fun h => h.elim (fun hx => by rw [hx, zero_mul]) (fun hy => by rw [hy, mul_zero])⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨hx, hy⟩
  -- Step 1: no nonzero `y` with `y.d2 = 0` can satisfy `x * y = 0` for `x ≠ 0`.
  have step1 : ∀ (a b : CycD ℚ), a ≠ 0 → b ≠ 0 → b.d2 = 0 → a * b ≠ 0 := by
    intro a b ha hb hb2 hab
    by_cases hb1 : b.d1 = 0
    · have hb0 : b.d0 ≠ 0 := fun h0 => hb (CycD.ext h0 hb1 hb2)
      have h0 : a.d0 * b.d0 = 0 := by
        have := congrArg CycD.d0 hab; simp only [mul_c, zero_c, hb1, hb2, K3.rho_zero, mul_zero, add_zero] at this; exact this
      have h1 : a.d1 * K3.rho b.d0 = 0 := by
        have := congrArg CycD.d1 hab; simp only [mul_c, zero_c, hb1, hb2, K3.rho_zero, mul_zero, add_zero, zero_add] at this; exact this
      have h2 : a.d2 * K3.rho (K3.rho b.d0) = 0 := by
        have := congrArg CycD.d2 hab; simp only [mul_c, zero_c, hb1, hb2, K3.rho_zero, mul_zero, add_zero, zero_add] at this; exact this
      have hr1 : K3.rho b.d0 ≠ 0 := fun h => hb0 (by rw [← K3.rho_rho_rho b.d0, h, K3.rho_zero, K3.rho_zero])
      have hr2 : K3.rho (K3.rho b.d0) ≠ 0 := fun h => hb0 (by rw [← K3.rho_rho_rho b.d0, h, K3.rho_zero])
      exact ha (CycD.ext ((mul_eq_zero.mp h0).resolve_right hb0)
        ((mul_eq_zero.mp h1).resolve_right hr1) ((mul_eq_zero.mp h2).resolve_right hr2))
    · -- Scale on the right by `⟨ρ²(b.d1⁻¹), 0, 0⟩` so `b' = ⟨z, 1, 0⟩`.
      let z : K3 (E2 ℚ) := b.d0 * K3.rho (K3.rho b.d1⁻¹)
      have hab' : a * (⟨z, 1, 0⟩ : CycD ℚ) = 0 := by
        have hsc : b * (⟨K3.rho (K3.rho b.d1⁻¹), 0, 0⟩ : CycD ℚ) = ⟨z, 1, 0⟩ := by
          apply CycD.ext
          · change b.d0 * _ + _ = z; simp [z]
          · change _ + b.d1 * K3.rho (K3.rho (K3.rho b.d1⁻¹)) + _ = 1
            simp [K3.rho_rho_rho, mul_inv_cancel₀ hb1]
          · change b.d0 * 0 + b.d1 * K3.rho 0 + b.d2 * _ = 0; simp [hb2]
        rw [← hsc, ← mul_assoc, hab, zero_mul]
      have eq0 : a.d0 * z + alK ℚ * a.d2 = 0 := by
        have := congrArg CycD.d0 hab'
        change a.d0 * z + alK ℚ * (a.d1 * K3.rho 0 + a.d2 * K3.rho (K3.rho 1)) = 0 at this
        simpa using this
      have eq1 : a.d1 * K3.rho z + a.d0 = 0 := by
        have := congrArg CycD.d1 hab'
        change a.d0 * 1 + a.d1 * K3.rho z + alK ℚ * (a.d2 * K3.rho (K3.rho 0)) = 0 at this
        simpa [add_comm] using this
      have eq2 : a.d2 * K3.rho (K3.rho z) + a.d1 = 0 := by
        have := congrArg CycD.d2 hab'
        change a.d0 * 0 + a.d1 * K3.rho 1 + a.d2 * K3.rho (K3.rho z) = 0 at this
        simpa [add_comm] using this
      have ha2 : a.d2 ≠ 0 := fun h2 => by
        have h1 : a.d1 = 0 := by simpa [h2] using eq2
        have h0 : a.d0 = 0 := by simpa [h1] using eq1
        exact ha (CycD.ext h0 h1 h2)
      have ha1 : a.d1 = -a.d2 * K3.rho (K3.rho z) := by linear_combination eq2
      have ha0 : a.d0 = a.d2 * K3.rho z * K3.rho (K3.rho z) := by
        linear_combination eq1 - K3.rho z * ha1
      have hnorm : a.d2 * (K3.ofR ((-z).norm) - alK ℚ) = 0 := by
        have hmz : (-z) * K3.rho (-z) * K3.rho (K3.rho (-z)) = -(z * K3.rho z * K3.rho (K3.rho z)) := by
          simp only [K3.rho_neg]; ring
        rw [← K3.mul_rho_mul_rho2, hmz]
        linear_combination -eq0 + z * ha0
      have heq := sub_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left ha2)
      exact alpha_not_L_norm (-z) (congrArg K3.c0 heq)
  by_cases hy2 : y.d2 = 0
  · exact step1 x y hx hy hy2 hxy
  · -- Scale `y` on the right to `y' = ⟨p, q, 1⟩`, then eliminate `d2` from `y' * u`.
    let sc : CycD ℚ := ⟨K3.rho y.d2⁻¹, 0, 0⟩
    let y' : CycD ℚ := y * sc
    have hy'2 : y'.d2 = 1 := by
      change y.d0 * 0 + y.d1 * K3.rho 0 + y.d2 * K3.rho (K3.rho (K3.rho y.d2⁻¹)) = 1
      simp [K3.rho_rho_rho, mul_inv_cancel₀ hy2]
    have hxy' : x * y' = 0 := by simp [y', ← mul_assoc, hxy]
    have hy'_ne : y' ≠ 0 := fun h => one_ne_zero (by rw [← hy'2, h]; rfl)
    let w : CycD ℚ := ⟨-K3.rho y'.d1, 1, 0⟩
    have hw_ne : w ≠ 0 := fun h => (one_ne_zero : (1 : K3 (E2 ℚ)) ≠ 0) (congrArg CycD.d1 h)
    have hyw2 : (y' * w).d2 = 0 := by
      change y'.d0 * 0 + y'.d1 * K3.rho 1 + y'.d2 * K3.rho (K3.rho (-K3.rho y'.d1)) = 0
      rw [hy'2, K3.rho_neg, K3.rho_neg, K3.rho_rho_rho, K3.rho_one]; ring
    have hxyw : x * (y' * w) = 0 := by rw [← mul_assoc, hxy', zero_mul]
    have hyw0 : y' * w = 0 := by
      by_contra hne'; exact step1 x (y' * w) hx hne' hyw2 hxyw
    exact step1 y' w hy'_ne hw_ne rfl hyw0

/-- Explicit 18-dimensional $\mathbb{Q}$-linear coordinates on $D_R$. -/
def coords (R : Type) [CommRing R] [Algebra ℚ R] : CycD R ≃ₗ[R] (Fin 18 → R) where
  toFun x i := match i.1 with
    | 0 => x.d0.c0.a | 1 => x.d0.c0.b | 2 => x.d0.c1.a | 3 => x.d0.c1.b
    | 4 => x.d0.c2.a | 5 => x.d0.c2.b | 6 => x.d1.c0.a | 7 => x.d1.c0.b
    | 8 => x.d1.c1.a | 9 => x.d1.c1.b | 10 => x.d1.c2.a | 11 => x.d1.c2.b
    | 12 => x.d2.c0.a | 13 => x.d2.c0.b | 14 => x.d2.c1.a | 15 => x.d2.c1.b
    | 16 => x.d2.c2.a | _ => x.d2.c2.b
  invFun v :=
    ⟨⟨⟨v 0, v 1⟩, ⟨v 2, v 3⟩, ⟨v 4, v 5⟩⟩,
     ⟨⟨v 6, v 7⟩, ⟨v 8, v 9⟩, ⟨v 10, v 11⟩⟩,
     ⟨⟨v 12, v 13⟩, ⟨v 14, v 15⟩, ⟨v 16, v 17⟩⟩⟩
  left_inv x := by apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl

instance finiteDim_Q : FiniteDimensional ℚ (CycD ℚ) :=
  Module.Finite.equiv (coords ℚ).symm

lemma exists_right_inv_Q {x : CycD ℚ} (hx : x ≠ 0) : ∃ y : CycD ℚ, x * y = 1 ∧ y * x = 1 := by
  let Lx : CycD ℚ →ₗ[ℚ] CycD ℚ :=
    { toFun := fun y => x * y
      map_add' := mul_add x
      map_smul' := fun r y => by simp only [Algebra.smul_def, RingHom.id_apply, ← mul_assoc, Algebra.commutes r x] }
  have hinj : Function.Injective Lx := fun a b h =>
    sub_eq_zero.mp ((mul_eq_zero_iff_Q.mp (show x * (a - b) = 0 by rw [mul_sub, sub_eq_zero]; exact h)).resolve_left hx)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  refine ⟨y, hy, ?_⟩
  apply hinj
  change x * (y * x) = x * 1
  have hxy : x * y = 1 := hy
  rw [← mul_assoc, hxy, one_mul, mul_one]

lemma nontrivial_Q : Nontrivial (CycD ℚ) :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg (fun x => x.d0.c0.a) h)⟩⟩

noncomputable instance divisionRingQ : DivisionRing (CycD ℚ) :=
  let := nontrivial_Q
  letI := Classical.decEq (CycD ℚ)
  DivisionRing.ofIsUnitOrEqZero fun x =>
    if hx : x = 0 then Or.inr hx
    else Or.inl ⟨⟨x, (exists_right_inv_Q hx).choose,
      (exists_right_inv_Q hx).choose_spec.1, (exists_right_inv_Q hx).choose_spec.2⟩, rfl⟩

end CycD


/-! ### Section 2: Unified splitting $(D_K, \tau) \cong (M_3(K) \times M_3(K), (A, B) \mapsto (B^T, A^T))$ -/

structure SplitData (K : Type) [Field K] [Algebra ℚ K] where
  s : K
  hs : s ^ 2 = 2
  θ : K
  hθ : θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0
  c : K
  hc : c ^ 3 = algebraMap ℚ K (33 / 17) + algebraMap ℚ K (20 / 17) * s

namespace SplitData
variable {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)

lemma s_ne_zero : sd.s ≠ 0 := fun h => by
  have := sd.hs; have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance; have hs := sd.hs; rw [h] at hs; norm_num at hs

def alp : K := algebraMap ℚ K (33 / 17) + algebraMap ℚ K (20 / 17) * sd.s
def alm : K := algebraMap ℚ K (33 / 17) - algebraMap ℚ K (20 / 17) * sd.s

lemma alp_mul_alm : sd.alp * sd.alm = 1 := by
  have h1 : (algebraMap ℚ K (33 / 17)) ^ 2 - (algebraMap ℚ K (20 / 17)) ^ 2 * 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_ofNat (algebraMap ℚ K) 2, ← map_mul, ← map_sub]
    norm_num
  calc sd.alp * sd.alm
      = (algebraMap ℚ K (33 / 17)) ^ 2 - (algebraMap ℚ K (20 / 17)) ^ 2 * sd.s ^ 2 := by
        dsimp [alp, alm]; ring
    _ = 1 := by rw [sd.hs, h1]

lemma c_ne_zero : sd.c ≠ 0 := fun h => by
  have hc0 : sd.alp = 0 := by dsimp only [alp]; rw [← sd.hc, h, zero_pow (by decide)]
  have := sd.alp_mul_alm; rw [hc0, zero_mul] at this; exact zero_ne_one this

lemma cinv_cubed : sd.c⁻¹ ^ 3 = sd.alm := by
  apply mul_left_cancel₀ (pow_ne_zero 3 sd.c_ne_zero)
  rw [← mul_pow, mul_inv_cancel₀ sd.c_ne_zero, one_pow, sd.hc]; exact sd.alp_mul_alm.symm

def ePos : E2 K →+* K where
  toFun x := x.a + x.b * sd.s
  map_one' := by simp
  map_mul' x y := by
    simp only [E2.mul_c]
    linear_combination x.b * y.b * (-sd.hs)
  map_zero' := by simp
  map_add' x y := by simp; ring

def eNeg : E2 K →+* K where
  toFun x := x.a - x.b * sd.s
  map_one' := by simp
  map_mul' x y := by
    simp only [E2.mul_c]
    linear_combination x.b * y.b * (-sd.hs)
  map_zero' := by simp
  map_add' x y := by simp; ring

lemma ePos_conj (x : E2 K) : sd.ePos (E2.conj x) = sd.eNeg x := by simp [ePos, eNeg, E2.conj]; ring
lemma eNeg_conj (x : E2 K) : sd.eNeg (E2.conj x) = sd.ePos x := by simp [ePos, eNeg, E2.conj]
lemma ePos_alpha : sd.ePos (E2.alpha K) = sd.alp := rfl
lemma eNeg_alpha : sd.eNeg (E2.alpha K) = sd.alm := by simp [eNeg, E2.alpha, alm, sub_eq_add_neg]
lemma ePos_alphaInv : sd.ePos (E2.alphaInv K) = sd.alm := by rw [E2.alphaInv, ePos_conj, eNeg_alpha]
lemma eNeg_alphaInv : sd.eNeg (E2.alphaInv K) = sd.alp := by rw [E2.alphaInv, eNeg_conj, ePos_alpha]

lemma ePos_mul_eNeg (x : E2 K) : sd.ePos x * sd.eNeg x = x.norm := by
  simp only [ePos, eNeg, E2.norm, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  linear_combination -x.b ^ 2 * sd.hs

lemma eSplit_inj {x : E2 K} (hp : sd.ePos x = 0) (hn : sd.eNeg x = 0) : x = 0 := by
  have ha : (2 : K) * x.a = 0 := by
    change x.a + x.b * sd.s = 0 at hp; change x.a - x.b * sd.s = 0 at hn
    linear_combination hp + hn
  have hb : (2 : K) * (x.b * sd.s) = 0 := by
    change x.a + x.b * sd.s = 0 at hp; change x.a - x.b * sd.s = 0 at hn
    linear_combination hp - hn
  have h2 : (2 : K) ≠ 0 := by
    have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
    exact (by norm_num : (2 : K) ≠ 0)
  exact E2.ext ((mul_eq_zero.mp ha).resolve_left h2)
    ((mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left h2)).resolve_right sd.s_ne_zero)

def lPos : K3 (E2 K) →+* K := (K3.evalRoot sd.θ sd.hθ).comp (K3.map sd.ePos)
def lNeg : K3 (E2 K) →+* K := (K3.evalRoot sd.θ sd.hθ).comp (K3.map sd.eNeg)

lemma lPos_ltau (z : K3 (E2 K)) : sd.lPos (CycD.ltau z) = sd.lNeg z := by
  simp [lPos, lNeg, CycD.ltau, K3.evalRoot, E2.conjHom, ePos_conj]

lemma lNeg_ltau (z : K3 (E2 K)) : sd.lNeg (CycD.ltau z) = sd.lPos z := by
  simp [lPos, lNeg, CycD.ltau, K3.evalRoot, E2.conjHom, eNeg_conj]

/-- Vandermonde nonvanishing: the three roots $\theta, \theta^2 - 2, 3 - \theta - \theta^2$ are
distinct, so evaluation on $1, \rho, \rho^2$ is injective on $K_3(K)$. -/
lemma k3_eval_inj {y : K3 K}
    (h0 : K3.evalRoot sd.θ sd.hθ y = 0)
    (h1 : K3.evalRoot sd.θ sd.hθ (K3.rho y) = 0)
    (h2 : K3.evalRoot sd.θ sd.hθ (K3.rho (K3.rho y)) = 0) : y = 0 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  have h7 : (7 : K) ≠ 0 := by norm_num
  have htr : ∀ z : K3 K,
      K3.evalRoot sd.θ sd.hθ z + K3.evalRoot sd.θ sd.hθ (K3.rho z) +
        K3.evalRoot sd.θ sd.hθ (K3.rho (K3.rho z)) = z.tr := by
    intro z
    rw [← map_add, ← map_add, K3.add_rho_add_rho2]
    simp [K3.evalRoot, K3.ofR]
  -- Multiply `y` by `1`, `η = ⟨0,1,0⟩`, `η² = ⟨0,0,1⟩` and take traces: Gram det is `49 ≠ 0`!
  have t0 : (3 : K) * y.c0 - y.c1 + 5 * y.c2 = 0 := by
    have := htr y; rw [h0, h1, h2] at this; simpa [K3.tr] using this.symm
  have hmul_zero : ∀ w : K3 K, (y * w).tr = 0 := fun w => by
    have := htr (y * w)
    simp only [K3.rho_mul, map_mul, h0, h1, h2, zero_mul, add_zero] at this
    exact this.symm
  have t1 : -y.c0 + 5 * y.c1 - 4 * y.c2 = 0 := by
    have := hmul_zero ⟨0, 1, 0⟩
    have heq : (y * (⟨0, 1, 0⟩ : K3 K)).tr = -y.c0 + 5 * y.c1 - 4 * y.c2 := by
      simp [K3.tr]; ring
    rwa [← heq]
  have t2 : (5 : K) * y.c0 - 4 * y.c1 + 13 * y.c2 = 0 := by
    have := hmul_zero ⟨0, 0, 1⟩
    have heq : (y * (⟨0, 0, 1⟩ : K3 K)).tr = 5 * y.c0 - 4 * y.c1 + 13 * y.c2 := by
      simp [K3.tr]; ring
    rwa [← heq]
  have hc0 : (7 : K) * y.c0 = 0 := by linear_combination 7 * t0 - t1 - 3 * t2
  have hc1 : (7 : K) * y.c1 = 0 := by linear_combination -t0 + 2 * t1 + t2
  have hc2 : (7 : K) * y.c2 = 0 := by linear_combination -3 * t0 + t1 + 2 * t2
  exact K3.ext ((mul_eq_zero.mp hc0).resolve_left h7)
    ((mul_eq_zero.mp hc1).resolve_left h7) ((mul_eq_zero.mp hc2).resolve_left h7)

def dPos : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1, sd.c, sd.c ^ 2]
def dPosInv : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1, sd.c⁻¹, (sd.c ^ 2)⁻¹]
def dNeg : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1, sd.c⁻¹, sd.c⁻¹ ^ 2]
def dNegInv : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1, sd.c, sd.c ^ 2]

lemma dPos_mul_inv : sd.dPos * sd.dPosInv = 1 := by
  have hc := sd.c_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [dPos, dPosInv, hc, pow_ne_zero 2 hc]

lemma dPosInv_mul : sd.dPosInv * sd.dPos = 1 := by
  have hc := sd.c_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [dPos, dPosInv, hc, pow_ne_zero 2 hc]

lemma dNeg_mul_inv : sd.dNeg * sd.dNegInv = 1 := by
  have hc := sd.c_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [dNeg, dNegInv, hc, inv_pow]

lemma dNegInv_mul : sd.dNegInv * sd.dNeg = 1 := by
  have hc := sd.c_ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [dNeg, dNegInv, hc, inv_pow]

def splitPos (x : CycD K) : Matrix (Fin 3) (Fin 3) K :=
  sd.dPos * (CycD.phiL x).map sd.lPos * sd.dPosInv

def splitNeg (x : CycD K) : Matrix (Fin 3) (Fin 3) K :=
  sd.dNeg * (CycD.phiL x).map sd.lNeg * sd.dNegInv

def splitHom : CycD K →ₐ[K] Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K where
  toFun x := (sd.splitPos x, sd.splitNeg x)
  map_one' := by
    apply Prod.ext
    · simp [splitPos, CycD.phiL_one, sd.dPos_mul_inv]
    · simp [splitNeg, CycD.phiL_one, sd.dNeg_mul_inv]
  map_mul' x y := by
    apply Prod.ext
    · simp only [splitPos, CycD.phiL_mul, Matrix.map_mul]
      calc sd.dPos * ((CycD.phiL x).map sd.lPos * (CycD.phiL y).map sd.lPos) * sd.dPosInv
          = sd.dPos * (CycD.phiL x).map sd.lPos * (sd.dPosInv * sd.dPos) *
              (CycD.phiL y).map sd.lPos * sd.dPosInv := by
              rw [sd.dPosInv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [splitNeg, Prod.mk_mul_mk, Matrix.mul_assoc]
    · simp only [splitNeg, CycD.phiL_mul, Matrix.map_mul]
      calc sd.dNeg * ((CycD.phiL x).map sd.lNeg * (CycD.phiL y).map sd.lNeg) * sd.dNegInv
          = sd.dNeg * (CycD.phiL x).map sd.lNeg * (sd.dNegInv * sd.dNeg) *
              (CycD.phiL y).map sd.lNeg * sd.dNegInv := by
              rw [sd.dNegInv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [splitPos, Prod.mk_mul_mk, Matrix.mul_assoc]
  map_zero' := by
    have h0 : CycD.phiL (0 : CycD K) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [CycD.phiL]
    apply Prod.ext <;> simp [splitPos, splitNeg, h0]
  map_add' x y := by
    have ha : CycD.phiL (x + y) = CycD.phiL x + CycD.phiL y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [CycD.phiL, K3.rho_add, mul_add]
    apply Prod.ext <;> simp [splitPos, splitNeg, ha, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    apply Prod.ext
    · change sd.splitPos (CycD.ofRHom r) = (algebraMap K (Matrix (Fin 3) (Fin 3) K)) r
      rw [Algebra.algebraMap_eq_smul_one]
      have hm : (CycD.phiL (CycD.ofRHom r)).map sd.lPos = r • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [CycD.phiL, lPos, K3.evalRoot, ePos]
      simp [splitPos, hm, sd.dPos_mul_inv]
    · change sd.splitNeg (CycD.ofRHom r) = (algebraMap K (Matrix (Fin 3) (Fin 3) K)) r
      rw [Algebra.algebraMap_eq_smul_one]
      have hm : (CycD.phiL (CycD.ofRHom r)).map sd.lNeg = r • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [CycD.phiL, lNeg, K3.evalRoot, eNeg]
      simp [splitNeg, hm, sd.dNeg_mul_inv]

lemma splitHom_injective : Function.Injective sd.splitHom := by
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  have hp : (CycD.phiL x).map sd.lPos = 0 := by
    have h1 : sd.splitPos x = 0 := congrArg Prod.fst hx
    calc (CycD.phiL x).map sd.lPos
        = sd.dPosInv * sd.splitPos x * sd.dPos := by
          calc (CycD.phiL x).map sd.lPos = (sd.dPosInv * sd.dPos) * ((CycD.phiL x).map sd.lPos) * (sd.dPosInv * sd.dPos) := by rw [sd.dPosInv_mul, Matrix.one_mul, Matrix.mul_one]
            _ = sd.dPosInv * sd.splitPos x * sd.dPos := by simp only [splitPos, Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have hn : (CycD.phiL x).map sd.lNeg = 0 := by
    have h1 : sd.splitNeg x = 0 := congrArg Prod.snd hx
    calc (CycD.phiL x).map sd.lNeg
        = sd.dNegInv * sd.splitNeg x * sd.dNeg := by
          calc (CycD.phiL x).map sd.lNeg = (sd.dNegInv * sd.dNeg) * ((CycD.phiL x).map sd.lNeg) * (sd.dNegInv * sd.dNeg) := by rw [sd.dNegInv_mul, Matrix.one_mul, Matrix.mul_one]
            _ = sd.dNegInv * sd.splitNeg x * sd.dNeg := by simp only [splitNeg, Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have entryP := fun i j => congrFun (congrFun hp i) j
  have entryN := fun i j => congrFun (congrFun hn i) j
  have halp : sd.lPos (CycD.alK K) = sd.alp := by
    simp [lPos, CycD.alK, K3.map, K3.evalRoot, K3.ofR, ePos_alpha]
  have halm : sd.lNeg (CycD.alK K) = sd.alm := by
    simp [lNeg, CycD.alK, K3.map, K3.evalRoot, K3.ofR, eNeg_alpha]
  have halp_ne : sd.alp ≠ 0 := fun h => zero_ne_one (by have := sd.alp_mul_alm; rwa [h, zero_mul] at this)
  have halm_ne : sd.alm ≠ 0 := fun h => zero_ne_one (by have := sd.alp_mul_alm; rwa [h, mul_zero] at this)
  have killZ : ∀ z : K3 (E2 K),
      sd.lPos z = 0 → sd.lPos (K3.rho z) = 0 → sd.lPos (K3.rho (K3.rho z)) = 0 →
      sd.lNeg z = 0 → sd.lNeg (K3.rho z) = 0 → sd.lNeg (K3.rho (K3.rho z)) = 0 → z = 0 := by
    intro z p0 p1 p2 n0 n1 n2
    have kp : K3.map sd.ePos z = 0 := sd.k3_eval_inj p0
      (by simpa [lPos, K3.map_rho] using p1) (by simpa [lPos, K3.map_rho] using p2)
    have kn : K3.map sd.eNeg z = 0 := sd.k3_eval_inj n0
      (by simpa [lNeg, K3.map_rho] using n1) (by simpa [lNeg, K3.map_rho] using n2)
    exact K3.ext
      (sd.eSplit_inj (congrArg K3.c0 kp) (congrArg K3.c0 kn))
      (sd.eSplit_inj (congrArg K3.c1 kp) (congrArg K3.c1 kn))
      (sd.eSplit_inj (congrArg K3.c2 kp) (congrArg K3.c2 kn))
  have hd0 : x.d0 = 0 := killZ x.d0
    (by simpa [CycD.phiL] using entryP 0 0) (by simpa [CycD.phiL] using entryP 2 2)
    (by simpa [CycD.phiL] using entryP 1 1) (by simpa [CycD.phiL] using entryN 0 0)
    (by simpa [CycD.phiL] using entryN 2 2) (by simpa [CycD.phiL] using entryN 1 1)
  have hd1 : x.d1 = 0 := killZ x.d1
    (by have := entryP 0 2; simp [CycD.phiL, halp] at this; exact this.resolve_left halp_ne)
    (by simpa [CycD.phiL] using entryP 2 1) (by simpa [CycD.phiL] using entryP 1 0)
    (by have := entryN 0 2; simp [CycD.phiL, halm] at this; exact this.resolve_left halm_ne)
    (by simpa [CycD.phiL] using entryN 2 1) (by simpa [CycD.phiL] using entryN 1 0)
  have hd2 : x.d2 = 0 := killZ x.d2
    (by have := entryP 0 1; simp [CycD.phiL, halp] at this; exact this.resolve_left halp_ne)
    (by simpa [CycD.phiL] using entryP 2 0)
    (by have := entryP 1 2; simp [CycD.phiL, halp] at this; exact this.resolve_left halp_ne)
    (by have := entryN 0 1; simp [CycD.phiL, halm] at this; exact this.resolve_left halm_ne)
    (by simpa [CycD.phiL] using entryN 2 0)
    (by have := entryN 1 2; simp [CycD.phiL, halm] at this; exact this.resolve_left halm_ne)
  exact CycD.ext hd0 hd1 hd2

noncomputable def splitEquiv :
    CycD K ≃ₐ[K] Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K :=
  AlgEquiv.ofBijective sd.splitHom ⟨sd.splitHom_injective, by
    have : FiniteDimensional K (CycD K) := Module.Finite.equiv (CycD.coords K).symm
    have hfr1 : Module.finrank K (CycD K) = 18 := by
      rw [LinearEquiv.finrank_eq (CycD.coords K), Module.finrank_fin_fun]
    have hfr2 : Module.finrank K (Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K) = 18 := by
      simp [Module.finrank_prod, Module.finrank_matrix]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := sd.splitHom.toLinearMap)
      (hfr1.trans hfr2.symm)).mp sd.splitHom_injective⟩

lemma splitNeg_tau (x : CycD K) : sd.splitNeg (CycD.tau x) = (sd.splitPos x).transpose := by
  have hc := sd.c_ne_zero
  have halp : sd.lPos (CycD.alK K) = sd.c ^ 3 := by
    rw [sd.hc]; simp [lPos, CycD.alK, K3.evalRoot, ePos_alpha, alp]
  have halm : sd.lNeg (CycD.alK K) = sd.alm := by
    simp [lNeg, CycD.alK, K3.map, K3.evalRoot, K3.ofR, eNeg_alpha]
  have halmi : sd.lNeg (CycD.alInvK K) = sd.alp := by
    simp [lNeg, CycD.alInvK, K3.map, K3.evalRoot, K3.ofR, eNeg_alphaInv]
  have hmul : sd.alm * sd.alp = 1 := by rw [mul_comm]; exact sd.alp_mul_alm
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [splitNeg, splitPos, dNeg, dNegInv, dPos, dPosInv, CycD.phiL,
      K3.rho_mul, CycD.rho_alInvK, K3.rho_rho_rho, ← CycD.ltau_rho, lNeg_ltau,
      halp, halm, halmi] <;>
    field_simp [hc]
  all_goals first | rw [hmul, one_mul] | rfl | (rw [sd.hc]; rfl)

lemma splitPos_add (u v : CycD K) : sd.splitPos (u + v) = sd.splitPos u + sd.splitPos v :=
  congrArg Prod.fst (sd.splitHom.map_add u v)

lemma splitPos_smul (c : K) (u : CycD K) : sd.splitPos (c • u) = c • sd.splitPos u :=
  congrArg Prod.fst (sd.splitHom.map_smul_of_tower c u)

lemma splitEquiv_symm_smul (c : K) (P : Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K) :
    sd.splitEquiv.symm (c • P) = c • sd.splitEquiv.symm P :=
  sd.splitEquiv.injective <| by
    have h1 := sd.splitEquiv.apply_symm_apply (c • P)
    have h2 := sd.splitEquiv.apply_symm_apply P
    have h3 : sd.splitEquiv (c • sd.splitEquiv.symm P) =
        c • sd.splitEquiv (sd.splitEquiv.symm P) :=
      sd.splitHom.map_smul_of_tower c (sd.splitEquiv.symm P)
    rw [h1, h3, h2]

lemma splitEquiv_symm_one : sd.splitEquiv.symm (1, 1) = 1 :=
  sd.splitEquiv.symm.map_one

lemma splitPos_tau (x : CycD K) : sd.splitPos (CycD.tau x) = (sd.splitNeg x).transpose := by
  have h := sd.splitNeg_tau (CycD.tau x)
  rw [CycD.tau_tau] at h
  simpa using congrArg Matrix.transpose h.symm

lemma det_splitPos (x : CycD K) : (sd.splitPos x).det = sd.ePos (CycD.nrd x) := by
  have hd : ((CycD.phiL x).map sd.lPos).det = sd.lPos (CycD.phiL x).det :=
    (RingHom.map_det sd.lPos (CycD.phiL x)).symm
  calc (sd.splitPos x).det
      = (sd.dPos * sd.dPosInv).det * ((CycD.phiL x).map sd.lPos).det := by
        simp only [splitPos, Matrix.det_mul]; ring
    _ = sd.ePos (CycD.nrd x) := by
        rw [sd.dPos_mul_inv, Matrix.det_one, one_mul, hd, CycD.det_phiL_eq_ofR_nrd]
        simp [lPos, K3.evalRoot]

lemma det_splitNeg (x : CycD K) : (sd.splitNeg x).det = sd.eNeg (CycD.nrd x) := by
  have hd : ((CycD.phiL x).map sd.lNeg).det = sd.lNeg (CycD.phiL x).det :=
    (RingHom.map_det sd.lNeg (CycD.phiL x)).symm
  calc (sd.splitNeg x).det
      = (sd.dNeg * sd.dNegInv).det * ((CycD.phiL x).map sd.lNeg).det := by
        simp only [splitNeg, Matrix.det_mul]; ring
    _ = sd.eNeg (CycD.nrd x) := by
        rw [sd.dNeg_mul_inv, Matrix.det_one, one_mul, hd, CycD.det_phiL_eq_ofR_nrd]
        simp [lNeg, K3.evalRoot]

lemma trace_splitPos (x : CycD K) : (sd.splitPos x).trace = sd.ePos (CycD.trd x) := by
  have htr : ((CycD.phiL x).map sd.lPos).trace = sd.lPos (CycD.phiL x).trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [splitPos, Matrix.trace_mul_cycle, sd.dPosInv_mul, Matrix.one_mul,
    htr, CycD.trace_phiL_eq_ofR_trd]
  simp [lPos, K3.evalRoot]

lemma trace_splitNeg (x : CycD K) : (sd.splitNeg x).trace = sd.eNeg (CycD.trd x) := by
  have htr : ((CycD.phiL x).map sd.lNeg).trace = sd.lNeg (CycD.phiL x).trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [splitNeg, Matrix.trace_mul_cycle, sd.dNegInv_mul, Matrix.one_mul,
    htr, CycD.trace_phiL_eq_ofR_trd]
  simp [lNeg, K3.evalRoot]

lemma su_group_iff (x : CycD K) :
    (x * CycD.tau x = 1 ∧ CycD.nrd x = 1) ↔
      (sd.splitPos x).det = 1 ∧ sd.splitNeg x = (sd.splitPos x).adjugate.transpose := by
  constructor
  · rintro ⟨hxt, hn⟩
    have hdet : (sd.splitPos x).det = 1 := by rw [sd.det_splitPos, hn, map_one]
    have hprod : sd.splitPos x * (sd.splitNeg x).transpose = 1 := by
      rw [← sd.splitPos_tau]
      have h0 := congrArg (fun z => (sd.splitHom z).1) hxt
      rw [map_mul, map_one] at h0; exact h0
    have hadj : (sd.splitNeg x).transpose = (sd.splitPos x).adjugate := by
      calc (sd.splitNeg x).transpose
          = ((sd.splitPos x).adjugate * sd.splitPos x) * (sd.splitNeg x).transpose := by
            rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
        _ = (sd.splitPos x).adjugate := by rw [Matrix.mul_assoc, hprod, Matrix.mul_one]
    exact ⟨hdet, by simpa using congrArg Matrix.transpose hadj⟩
  · rintro ⟨hdet, hneg⟩
    have hAB : sd.splitPos x * (sd.splitNeg x).transpose = 1 := by
      rw [hneg, Matrix.transpose_transpose, Matrix.mul_adjugate, hdet, one_smul]
    have hBA : sd.splitNeg x * (sd.splitPos x).transpose = 1 := by
      rw [hneg, ← Matrix.transpose_mul, Matrix.mul_adjugate, hdet, one_smul, Matrix.transpose_one]
    have hxt : x * CycD.tau x = 1 := sd.splitHom_injective (by
      rw [map_mul, map_one]
      exact Prod.ext (by change sd.splitPos x * sd.splitPos (CycD.tau x) = 1; rwa [sd.splitPos_tau])
        (by change sd.splitNeg x * sd.splitNeg (CycD.tau x) = 1; rwa [sd.splitNeg_tau]))
    have hdetN : (sd.splitNeg x).det = 1 := by
      have := congrArg Matrix.det hAB
      rw [Matrix.det_mul, hdet, one_mul, Matrix.det_transpose, Matrix.det_one] at this
      exact this
    have hn : CycD.nrd x = 1 := by
      have : CycD.nrd x - 1 = 0 := sd.eSplit_inj
        (by rw [map_sub, map_one, ← sd.det_splitPos, hdet, sub_self])
        (by rw [map_sub, map_one, ← sd.det_splitNeg, hdetN, sub_self])
      exact sub_eq_zero.mp this
    exact ⟨hxt, hn⟩

lemma su_lie_iff (x : CycD K) :
    (x + CycD.tau x = 0 ∧ CycD.trd x = 0) ↔
      (sd.splitPos x).trace = 0 ∧ sd.splitNeg x = -(sd.splitPos x).transpose := by
  constructor
  · rintro ⟨hxt, htr⟩
    have hp : sd.splitPos x + (sd.splitNeg x).transpose = 0 := by
      rw [← sd.splitPos_tau]
      have h0 := congrArg (fun z => (sd.splitHom z).1) hxt
      rw [map_add, map_zero] at h0; exact h0
    exact ⟨by rw [sd.trace_splitPos, htr, map_zero],
      by have : (sd.splitNeg x).transpose = -sd.splitPos x := eq_neg_of_add_eq_zero_right hp
         simpa using congrArg Matrix.transpose this⟩
  · rintro ⟨htr, hneg⟩
    refine ⟨sd.splitHom_injective ?_, sd.eSplit_inj ?_ ?_⟩
    · rw [map_add, map_zero]
      exact Prod.ext
        (by change sd.splitPos x + sd.splitPos (CycD.tau x) = 0
            rw [sd.splitPos_tau, hneg, Matrix.transpose_neg, Matrix.transpose_transpose, add_neg_cancel])
        (by change sd.splitNeg x + sd.splitNeg (CycD.tau x) = 0
            rw [sd.splitNeg_tau, hneg, neg_add_cancel])
    · rwa [← sd.trace_splitPos]
    · rw [← sd.trace_splitNeg, hneg, Matrix.trace_neg, Matrix.trace_transpose, htr, neg_zero]

lemma nrd_splitEquiv_symm (M N : Matrix (Fin 3) (Fin 3) K) :
    CycD.nrd (sd.splitEquiv.symm (M, N)) =
      ⟨(2 : K)⁻¹ * (M.det + N.det), (2 * sd.s)⁻¹ * (M.det - N.det)⟩ := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  have hmn := sd.splitEquiv.apply_symm_apply (M, N)
  have hp : sd.ePos (CycD.nrd (sd.splitEquiv.symm (M, N))) = M.det := by
    rw [← sd.det_splitPos]; exact congrArg Matrix.det (congrArg Prod.fst hmn)
  have hn : sd.eNeg (CycD.nrd (sd.splitEquiv.symm (M, N))) = N.det := by
    rw [← sd.det_splitNeg]; exact congrArg Matrix.det (congrArg Prod.snd hmn)
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hs0 := sd.s_ne_zero
  apply sub_eq_zero.mp; refine sd.eSplit_inj ?_ ?_
  · rw [map_sub, hp]
    change M.det - ((2 : K)⁻¹ * (M.det + N.det) + (2 * sd.s)⁻¹ * (M.det - N.det) * sd.s) = 0
    field_simp [h2, hs0]; ring
  · rw [map_sub, hn]
    change N.det - ((2 : K)⁻¹ * (M.det + N.det) - (2 * sd.s)⁻¹ * (M.det - N.det) * sd.s) = 0
    field_simp [h2, hs0]; ring

end SplitData

noncomputable def splitDataAlgClosure : SplitData (AlgebraicClosure ℚ) := by
  let K := AlgebraicClosure ℚ
  have hs : ∃ s : K, s ^ 2 = 2 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_aeval_eq_zero K
      (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℚ) (by rw [Polynomial.degree_X_pow_sub_C (by decide)]; decide)
    exact ⟨s, sub_eq_zero.mp (by simpa using hs)⟩
  let s := hs.choose; have hs : s ^ 2 = 2 := hs.choose_spec
  have hθ : ∃ θ : K, θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0 := by
    let f : Polynomial ℚ := Polynomial.X ^ 3 + Polynomial.X ^ 2 - 2 * Polynomial.X - 1
    have hf : f.degree ≠ 0 := by
      have : f.natDegree = 3 := by dsimp [f]; compute_degree!
      rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at this), this]; decide
    obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero K f hf
    exact ⟨θ, by simp only [f, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X] at hθ; exact hθ⟩
  let θ := hθ.choose; have hθ : θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0 := hθ.choose_spec
  let a : K := algebraMap ℚ K (33 / 17) + algebraMap ℚ K (20 / 17) * s
  have hc : ∃ c : K, c ^ 3 = a := by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero K
      (Polynomial.X ^ 3 - Polynomial.C a : Polynomial K)
      (by rw [Polynomial.degree_X_pow_sub_C (by decide)]; decide)
    exact ⟨c, sub_eq_zero.mp (by simpa using hc)⟩
  exact ⟨s, hs, θ, hθ, hc.choose, hc.choose_spec⟩

noncomputable def splitDataReal : SplitData ℝ := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hθ : ∃ θ : ℝ, θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0 := by
    let f : ℝ → ℝ := fun t => t ^ 3 + t ^ 2 - 2 * t - 1
    have hcont : ContinuousOn f (Set.Icc 1 2) := (by fun_prop : Continuous f).continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by dsimp [f]; norm_num
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
    exact ⟨θ, hθ⟩
  let θ := hθ.choose; have hθ : θ ^ 3 + θ ^ 2 - 2 * θ - 1 = 0 := hθ.choose_spec
  let a : ℝ := algebraMap ℚ ℝ (33 / 17) + algebraMap ℚ ℝ (20 / 17) * Real.sqrt 2
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha27 : a ≤ 27 := by
    dsimp [a]
    have h2 : Real.sqrt 2 ≤ 2 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have h33 : algebraMap ℚ ℝ (33 / 17) = (33 / 17 : ℝ) := by norm_num
    have h20 : algebraMap ℚ ℝ (20 / 17) = (20 / 17 : ℝ) := by norm_num
    rw [h33, h20]; linarith
  have hc : ∃ c : ℝ, c ^ 3 = a := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ 3) (Set.Icc 0 3) :=
      (continuous_pow 3).continuousOn
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3) hcont
      ⟨by simpa using ha0, by norm_num; exact ha27⟩
    exact ⟨c, hc⟩
  exact ⟨Real.sqrt 2, hs, θ, hθ, hc.choose, hc.choose_spec⟩

/-! ### Section 3: The linear algebraic group $G = \mathrm{SU}_1(D, \tau) \hookrightarrow \mathrm{SL}_{18,\mathbb{Q}}$ -/

noncomputable def basisD (R : Type) [CommRing R] [Algebra ℚ R] (j : Fin 18) : CycD R :=
  (CycD.coords R).symm (Pi.single j 1)

lemma basisD_zero (R : Type) [CommRing R] [Algebra ℚ R] : basisD R 0 = 1 := by
  apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;> simp [basisD, CycD.coords]

lemma sum_coords_basisD {R : Type} [CommRing R] [Algebra ℚ R] (x : CycD R) :
    ∑ j : Fin 18, CycD.coords R x j • basisD R j = x := by
  apply (CycD.coords R).injective
  simp only [map_sum, map_smul, basisD, LinearEquiv.apply_symm_apply]
  ext i; simp [Pi.single_apply]

/-- Faithful left-regular representation $L : D_R \to M_{18}(R)$. -/
noncomputable def leftReg (R : Type) [CommRing R] [Algebra ℚ R] :
    CycD R →ₐ[R] Matrix (Fin 18) (Fin 18) R where
  toFun x := Matrix.of fun i j => CycD.coords R (x * basisD R j) i
  map_one' := by
    ext i j; simp [Matrix.one_apply, basisD, Pi.single_apply]
  map_mul' x y := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hy : y * basisD R j = ∑ k : Fin 18, CycD.coords R (y * basisD R j) k • basisD R k :=
      (sum_coords_basisD _).symm
    conv_lhs => rw [mul_assoc, hy, Finset.mul_sum]
    simp only [mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  map_zero' := by ext i j; simp
  map_add' x y := by ext i j; simp [add_mul]
  commutes' r := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, basisD, Pi.single_apply]

noncomputable def elemOfMat (R : Type) [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin 18) (Fin 18) R) : CycD R :=
  (CycD.coords R).symm (fun i => A i 0)

lemma elemOfMat_leftReg {R : Type} [CommRing R] [Algebra ℚ R] (x : CycD R) :
    elemOfMat R (leftReg R x) = x := by
  apply (CycD.coords R).injective
  ext i; simp [elemOfMat, leftReg, basisD_zero]

lemma leftReg_injective (R : Type) [CommRing R] [Algebra ℚ R] :
    Function.Injective (leftReg R) := fun x y h => by
  rw [← elemOfMat_leftReg x, h, elemOfMat_leftReg]

lemma map_coords {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (x : CycD R) (i : Fin 18) :
    φ (CycD.coords R x i) = CycD.coords S (CycD.map_func φ x) i := by
  fin_cases i <;> rfl

lemma map_basisD {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (j : Fin 18) :
    CycD.map_func φ (basisD R j) = basisD S j := by
  apply (CycD.coords S).injective
  ext i; rw [← map_coords]
  simp only [basisD, LinearEquiv.apply_symm_apply, Pi.single_apply]
  split_ifs <;> simp

lemma map_leftReg {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (x : CycD R) :
    (leftReg R x).map φ = leftReg S (CycD.map_func φ x) := by
  ext i j
  simp only [Matrix.map_apply, leftReg, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.of_apply, map_coords, map_mul, map_basisD]

lemma map_elemOfMat {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (A : Matrix (Fin 18) (Fin 18) R) :
    CycD.map_func φ (elemOfMat R A) = elemOfMat S (A.map φ) := by
  apply (CycD.coords S).injective
  ext i; rw [← map_coords]; simp [elemOfMat]

lemma map_tau {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (x : CycD R) :
    CycD.map_func φ (CycD.tau x) = CycD.tau (CycD.map_func φ x) := by
  have hlt : ∀ z : K3 (E2 R),
      K3.map (E2.map φ.toRingHom) (CycD.ltau z) = CycD.ltau (K3.map (E2.map φ.toRingHom) z) := by
    intro z; apply K3.ext <;> apply E2.ext <;> simp [CycD.ltau, K3.map, E2.map, E2.conjHom, E2.conj]
  have hali : K3.map (E2.map φ.toRingHom) (CycD.alInvK R) = CycD.alInvK S := by
    apply K3.ext <;> apply E2.ext <;>
      simp [CycD.alInvK, K3.ofR, E2.alphaInv, E2.alpha, E2.conj, K3.map, E2.map, φ.commutes]
  apply CycD.ext <;>
    simp only [CycD.map_func, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, CycD.tau,
      map_mul, K3.map_rho, hlt, hali]

lemma map_nrd {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (x : CycD R) :
    E2.map φ.toRingHom (CycD.nrd x) = CycD.nrd (CycD.map_func φ x) := by
  let ψ : K3 (E2 R) →+* K3 (E2 S) := K3.map (E2.map φ.toRingHom)
  have hphi : (CycD.phiL x).map ψ = CycD.phiL (CycD.map_func φ x) := by
    have hal : ψ (CycD.alK R) = CycD.alK S := by
      apply K3.ext <;> apply E2.ext <;> simp [ψ, CycD.alK, K3.ofR, E2.alpha, K3.map, E2.map, φ.commutes]
    ext i j; fin_cases i <;> fin_cases j <;> simp [CycD.phiL, CycD.map_func, ψ, map_mul, K3.map_rho, ← hal]
  have hdet := congrArg K3.c0 ((RingHom.map_det ψ (CycD.phiL x)).trans (congrArg Matrix.det hphi))
  simpa [CycD.nrd, ψ, K3.map] using hdet

/-- Determinant of left multiplication by $A \in M_3(K)$ on $M_3(K)$ is $(\det A)^3$. -/
lemma det_mulLeft_mat3 {K : Type} [Field K] (A : Matrix (Fin 3) (Fin 3) K) :
    LinearMap.det (LinearMap.mulLeft K A) = A.det ^ 3 := by
  let e : Matrix (Fin 3) (Fin 3) K ≃ₗ[K] (Fin 3 → (Fin 3 → K)) :=
    { toFun := fun M j i => M i j
      invFun := fun f => Matrix.of fun i j => f j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : Module.End K (Fin 3 → K) := Matrix.toLin' A
  let L3 : Module.End K (Fin 3 → (Fin 3 → K)) :=
    { toFun := fun f j => L (f j)
      map_add' := fun _ _ => by ext j i; simp [map_add]
      map_smul' := fun _ _ => by ext j i; simp [map_smul] }
  have hconj : e.symm.conj L3 = LinearMap.mulLeft K A := by
    apply LinearMap.ext; intro M; ext i j
    change (L (fun r => M r j)) i = (A * M) i j
    simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← hconj]; refine (LinearMap.det_conj L3 e.symm).trans ?_
  let b' : Module.Basis (Fin 3 × Fin 3) K (Fin 3 → (Fin 3 → K)) :=
    ((Pi.basis fun _ : Fin 3 => Pi.basisFun K (Fin 3)).reindex
      (Equiv.sigmaEquivProd _ _)).reindex (Equiv.prodComm (Fin 3) (Fin 3))
  rw [← LinearMap.det_toMatrix b']
  have hbm' : LinearMap.toMatrix b' b' L3 = Matrix.blockDiagonal (fun _ : Fin 3 => A) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [b', LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply,
      Pi.basis_apply, L3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.blockDiagonal_apply]
    by_cases h : j₁ = j₂
    · subst h; simp [L, Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single]
    · have h0 : (Pi.single j₂ (Pi.basisFun K (Fin 3) i₂) : Fin 3 → Fin 3 → K) j₁ = 0 :=
        Pi.single_eq_of_ne h _
      simp [h]
  rw [hbm', Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin]

lemma det_mulLeft_of_algEquiv_prod {K A B C : Type} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Module.Finite K B]
    [Ring C] [Algebra K C] [Module.Finite K C]
    (e : A ≃ₐ[K] B × C) (x : A) :
    LinearMap.det (LinearMap.mulLeft K x) =
      LinearMap.det (LinearMap.mulLeft K (e x).1) *
      LinearMap.det (LinearMap.mulLeft K (e x).2) := by
  let eL : (B × C) ≃ₗ[K] A := e.symm.toLinearEquiv
  let g := LinearMap.prodMap (LinearMap.mulLeft K (e x).1) (LinearMap.mulLeft K (e x).2)
  have hconj : (eL : (B × C) →ₗ[K] A) ∘ₗ g ∘ₗ (eL.symm : A →ₗ[K] (B × C)) =
      LinearMap.mulLeft K x :=
    LinearMap.ext fun y => e.injective (by
      change e (e.symm ((e x).1 * (e y).1, (e x).2 * (e y).2)) = e (x * y)
      rw [e.apply_symm_apply, map_mul]; rfl)
  rw [← hconj, LinearMap.det_conj g eL, LinearMap.det_prodMap]

lemma trace_mulLeft_of_algEquiv_prod {K A B C : Type} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Ring C] [Algebra K C] [Module.Finite K B] [Module.Finite K C]
    (e : A ≃ₐ[K] B × C) (x : A) :
    LinearMap.trace K A (LinearMap.mulLeft K x) =
      LinearMap.trace K B (LinearMap.mulLeft K (e x).1) +
      LinearMap.trace K C (LinearMap.mulLeft K (e x).2) := by
  let eL : (B × C) ≃ₗ[K] A := e.symm.toLinearEquiv
  let g := LinearMap.prodMap (LinearMap.mulLeft K (e x).1) (LinearMap.mulLeft K (e x).2)
  have hconj : eL.conj g = LinearMap.mulLeft K x :=
    LinearMap.ext fun y => e.injective (by
      change e (e.symm ((e x).1 * (e y).1, (e x).2 * (e y).2)) = e (x * y)
      rw [e.apply_symm_apply, map_mul]; rfl)
  rw [← hconj, LinearMap.trace_conj' g eL]
  exact LinearMap.trace_prodMap' (LinearMap.mulLeft K (e x).1) (LinearMap.mulLeft K (e x).2)

lemma det_leftReg_split {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K) (x : CycD K) :
    (leftReg K x).det = (CycD.nrd x).norm ^ 3 := by
  let f : Module.End K (Fin 18 → K) :=
    (CycD.coords K).toLinearMap ∘ₗ LinearMap.mulLeft K x ∘ₗ (CycD.coords K).symm.toLinearMap
  have hmat : LinearMap.toMatrix (Pi.basisFun K (Fin 18)) (Pi.basisFun K (Fin 18)) f =
      leftReg K x := by
    ext i j; simp [f, leftReg, basisD]
  have h1 : (leftReg K x).det = LinearMap.det (LinearMap.mulLeft K x) := by
    rw [← hmat, LinearMap.det_toMatrix]
    exact LinearMap.det_conj (LinearMap.mulLeft K x) (CycD.coords K)
  rw [h1, det_mulLeft_of_algEquiv_prod sd.splitEquiv x]
  have hp : (sd.splitEquiv x).1 = sd.splitPos x := rfl
  have hn : (sd.splitEquiv x).2 = sd.splitNeg x := rfl
  rw [hp, hn, det_mulLeft_mat3, det_mulLeft_mat3,
    ← mul_pow, sd.det_splitPos, sd.det_splitNeg, sd.ePos_mul_eNeg]

/-- Universal polynomial identity $\det(L_x) = \mathrm{Nm}_{E/\mathbb{Q}}(\mathrm{Nrd}(x))^3$ over
every commutative $\mathbb{Q}$-algebra $R$. -/
lemma det_leftReg_eq {R : Type} [CommRing R] [Algebra ℚ R] (x : CycD R) :
    (leftReg R x).det = (CycD.nrd x).norm ^ 3 := by
  let P := MvPolynomial (Fin 18) ℚ
  let xU : CycD P := (CycD.coords P).symm MvPolynomial.X
  let q : P := (leftReg P xU).det - (CycD.nrd xU).norm ^ 3
  have hq_eval : ∀ (S : Type) [CommRing S] [Algebra ℚ S] (y : CycD S),
      MvPolynomial.aeval (CycD.coords S y) q = (leftReg S y).det - (CycD.nrd y).norm ^ 3 := by
    intro S _ _ y
    let φ : P →ₐ[ℚ] S := MvPolynomial.aeval (CycD.coords S y)
    have hxU : CycD.map_func φ xU = y := by
      apply (CycD.coords S).injective; ext i; rw [← map_coords]; simp only [xU, LinearEquiv.apply_symm_apply]; exact MvPolynomial.aeval_X (CycD.coords S y) i
    have hdet : φ (leftReg P xU).det = (leftReg S y).det := by
      have h0 := RingHom.map_det φ.toRingHom (leftReg P xU); change φ (leftReg P xU).det = ((leftReg P xU).map φ).det at h0; rw [h0, map_leftReg, hxU]
    have hnrd : φ ((CycD.nrd xU).norm ^ 3) = (CycD.nrd y).norm ^ 3 := by
      have hn := map_nrd φ xU; rw [hxU] at hn
      have ha : φ (CycD.nrd xU).a = (CycD.nrd y).a := congrArg E2.a hn
      have hb : φ (CycD.nrd xU).b = (CycD.nrd y).b := congrArg E2.b hn
      rw [map_pow]; congr 1; simp only [E2.norm, map_sub, map_mul, map_pow, map_ofNat, ha, hb]
    change φ q = _; simp only [q, map_sub, hdet, hnrd]
  have hq0 : q = 0 := by
    let K := AlgebraicClosure ℚ
    have hK : MvPolynomial.map (algebraMap ℚ K) q = 0 := by
      apply MvPolynomial.funext
      intro v
      rw [map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      have hv : v = CycD.coords K ((CycD.coords K).symm v) := by simp
      rw [hv, hq_eval, det_leftReg_split splitDataAlgClosure, sub_self]
    exact MvPolynomial.map_injective _ (algebraMap ℚ K).injective (by simpa using hK)
  have := hq_eval R x
  rw [hq0, map_zero] at this
  exact sub_eq_zero.mp this.symm

lemma nrd_tau {R : Type} [CommRing R] [Algebra ℚ R] (x : CycD R) :
    CycD.nrd (CycD.tau x) = E2.conj (CycD.nrd x) := by
  let P := MvPolynomial (Fin 18) ℚ
  let xU : CycD P := (CycD.coords P).symm MvPolynomial.X
  let qa : P := (CycD.nrd (CycD.tau xU)).a - (E2.conj (CycD.nrd xU)).a
  let qb : P := (CycD.nrd (CycD.tau xU)).b - (E2.conj (CycD.nrd xU)).b
  have hev : ∀ (S : Type) [CommRing S] [Algebra ℚ S] (y : CycD S),
      MvPolynomial.aeval (CycD.coords S y) qa =
        (CycD.nrd (CycD.tau y)).a - (E2.conj (CycD.nrd y)).a ∧
      MvPolynomial.aeval (CycD.coords S y) qb =
        (CycD.nrd (CycD.tau y)).b - (E2.conj (CycD.nrd y)).b := by
    intro S _ _ y
    let φ : P →ₐ[ℚ] S := MvPolynomial.aeval (CycD.coords S y)
    have hxU : CycD.map_func φ xU = y := by
      apply (CycD.coords S).injective; ext i; rw [← map_coords]; simp only [xU, LinearEquiv.apply_symm_apply]; exact MvPolynomial.aeval_X (CycD.coords S y) i
    have h1 := map_nrd φ (CycD.tau xU); rw [map_tau, hxU] at h1
    have h2 := map_nrd φ xU; rw [hxU] at h2
    have ha1 : φ (CycD.nrd (CycD.tau xU)).a = (CycD.nrd (CycD.tau y)).a := congrArg E2.a h1
    have ha2 : φ (CycD.nrd xU).a = (CycD.nrd y).a := congrArg E2.a h2
    have hb1 : φ (CycD.nrd (CycD.tau xU)).b = (CycD.nrd (CycD.tau y)).b := congrArg E2.b h1
    have hb2 : φ (CycD.nrd xU).b = (CycD.nrd y).b := congrArg E2.b h2
    exact ⟨by change φ qa = _; simp [qa, E2.conj, ha1, ha2],
           by change φ qb = _; simp [qb, E2.conj, hb1, hb2]⟩
  let K := AlgebraicClosure ℚ
  obtain ⟨sd⟩ : Nonempty (SplitData (AlgebraicClosure ℚ)) := ⟨splitDataAlgClosure⟩
  have hK_eq : ∀ y : CycD K, CycD.nrd (CycD.tau y) = E2.conj (CycD.nrd y) := fun y => by
    apply sub_eq_zero.mp; refine sd.eSplit_inj ?_ ?_
    · rw [map_sub, ← sd.det_splitPos, sd.splitPos_tau, Matrix.det_transpose,
        sd.det_splitNeg, sd.ePos_conj, sub_self]
    · rw [map_sub, ← sd.det_splitNeg, sd.splitNeg_tau, Matrix.det_transpose,
        sd.det_splitPos, sd.eNeg_conj, sub_self]
  have hzero : ∀ p : P, (∀ y : CycD K, MvPolynomial.aeval (CycD.coords K y) p = 0) → p = 0 :=
    fun p hp => MvPolynomial.map_injective _ (algebraMap ℚ K).injective <| by
      apply MvPolynomial.funext; intro v
      rw [map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      simpa using hp ((CycD.coords K).symm v)
  have hqa : qa = 0 := hzero qa fun y => by rw [(hev K y).1, hK_eq, sub_self]
  have hqb : qb = 0 := hzero qb fun y => by rw [(hev K y).2, hK_eq, sub_self]
  obtain ⟨ea, eb⟩ := hev R x
  rw [hqa, map_zero] at ea; rw [hqb, map_zero] at eb
  exact E2.ext (sub_eq_zero.mp ea.symm) (sub_eq_zero.mp eb.symm)

abbrev P18 (R : Type) [CommRing R] := MvPolynomial (Fin 18 × Fin 18) R

noncomputable def univMat18 : Matrix (Fin 18) (Fin 18) (P18 ℚ) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

noncomputable def xUniv18 : CycD (P18 ℚ) := elemOfMat (P18 ℚ) univMat18

noncomputable def G18Generators : Set (P18 ℚ) :=
  {p | p = univMat18.det - 1 ∨
    (∃ ij : Fin 18 × Fin 18, p = univMat18 ij.1 ij.2 - leftReg (P18 ℚ) xUniv18 ij.1 ij.2) ∨
    (∃ i : Fin 18, p = CycD.coords (P18 ℚ) (xUniv18 * CycD.tau xUniv18 - 1) i) ∨
    p = (CycD.nrd xUniv18 - 1).a ∨ p = (CycD.nrd xUniv18 - 1).b}

lemma aeval_G18_iff {R : Type} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin 18) (Fin 18) R) :
    (∀ p ∈ Ideal.span G18Generators,
      MvPolynomial.aeval (fun ij : Fin 18 × Fin 18 => A ij.1 ij.2) p = 0) ↔
    ∃ x : CycD R, A = leftReg R x ∧ x * CycD.tau x = 1 ∧ CycD.nrd x = 1 := by
  let φ : P18 ℚ →ₐ[ℚ] R := MvPolynomial.aeval (fun ij : Fin 18 × Fin 18 => A ij.1 ij.2)
  have hU : univMat18.map φ = A := by ext i j; simp [univMat18, φ]
  have hxU : CycD.map_func φ xUniv18 = elemOfMat R A := by
    dsimp only [xUniv18]; rw [map_elemOfMat, hU]
  have hspan : (∀ p ∈ Ideal.span G18Generators, φ p = 0) ↔ ∀ p ∈ G18Generators, φ p = 0 := by
    refine ⟨fun h p hp => h p (Ideal.subset_span hp), fun h p hp => ?_⟩
    exact Submodule.span_induction (fun q hq => h q hq) (map_zero φ)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
  rw [hspan]
  have heval_lin : ∀ ij : Fin 18 × Fin 18,
      φ (univMat18 ij.1 ij.2 - leftReg (P18 ℚ) xUniv18 ij.1 ij.2) =
        A ij.1 ij.2 - leftReg R (elemOfMat R A) ij.1 ij.2 := fun ij => by
    rw [map_sub, show φ (univMat18 ij.1 ij.2) = A ij.1 ij.2 by simp [univMat18, φ]]
    have hm : φ (leftReg (P18 ℚ) xUniv18 ij.1 ij.2) = ((leftReg (P18 ℚ) xUniv18).map φ) ij.1 ij.2 := rfl
    rw [hm, map_leftReg, hxU]
  have heval_xt : ∀ i : Fin 18,
      φ (CycD.coords (P18 ℚ) (xUniv18 * CycD.tau xUniv18 - 1) i) =
        CycD.coords R (elemOfMat R A * CycD.tau (elemOfMat R A) - 1) i := fun i => by
    rw [map_coords]; simp only [map_sub, map_mul, map_one, map_tau, hxU]
  have heval_nrd : φ (CycD.nrd xUniv18 - 1).a = (CycD.nrd (elemOfMat R A) - 1).a ∧
      φ (CycD.nrd xUniv18 - 1).b = (CycD.nrd (elemOfMat R A) - 1).b := by
    have hn := map_nrd φ xUniv18; rw [hxU] at hn
    exact ⟨by simp [show φ (CycD.nrd xUniv18).a = _ from congrArg E2.a hn],
           by simp [show φ (CycD.nrd xUniv18).b = _ from congrArg E2.b hn]⟩
  constructor
  · intro h
    have hA_eq : A = leftReg R (elemOfMat R A) := Matrix.ext fun i j =>
      sub_eq_zero.mp (by
        rw [← heval_lin (i, j)]
        exact h _ (Or.inr (Or.inl ⟨(i, j), rfl⟩)))
    have hxt_eq : elemOfMat R A * CycD.tau (elemOfMat R A) = 1 :=
      sub_eq_zero.mp ((CycD.coords R).injective (funext fun i => by
        rw [map_zero, Pi.zero_apply, ← heval_xt i]
        exact h _ (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))
    have hna : φ (CycD.nrd xUniv18 - 1).a = 0 := h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hnb : φ (CycD.nrd xUniv18 - 1).b = 0 := h _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    refine ⟨elemOfMat R A, hA_eq, hxt_eq, ?_⟩
    · apply sub_eq_zero.mp
      exact E2.ext (heval_nrd.1.symm.trans hna) (heval_nrd.2.symm.trans hnb)
  · rintro ⟨x, rfl, hxt, hn⟩
    have hx : elemOfMat R (leftReg R x) = x := elemOfMat_leftReg x
    rintro p (rfl | ⟨ij, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl)
    · have hd := RingHom.map_det φ.toRingHom univMat18; change φ univMat18.det = (univMat18.map φ).det at hd; rw [map_sub, map_one, hd, hU, det_leftReg_eq, hn]
      simp [E2.norm]
    · rw [heval_lin, hx, sub_self]
    · rw [heval_xt, hx, hxt, sub_self, map_zero, Pi.zero_apply]
    · rw [heval_nrd.1, hx, hn, sub_self]; rfl
    · rw [heval_nrd.2, hx, hn, sub_self]; rfl

/-- Our counterexample algebraic group $G = \mathrm{SU}_1(D, \tau) \subseteq \mathrm{SL}_{18,\mathbb{Q}}$. -/
noncomputable def G18 : LinearAlgGroup ℚ 18 where
  ideal := Ideal.span G18Generators
  det_sub_one_mem := Ideal.subset_span (Or.inl rfl)
  one_mem R _ _ := (aeval_G18_iff 1).mpr
    ⟨1, (leftReg R).map_one.symm, by simp, CycD.nrd_one⟩
  mul_mem R _ _ {A B} hA hB := by
    obtain ⟨x, hxA, hx1, hx2⟩ := (aeval_G18_iff A).mp hA
    obtain ⟨y, hyB, hy1, hy2⟩ := (aeval_G18_iff B).mp hB
    refine (aeval_G18_iff (A * B)).mpr ⟨x * y, by rw [hxA, hyB, ← map_mul (leftReg R)], ?_, ?_⟩
    · rw [CycD.tau_mul, ← mul_assoc, mul_assoc x y, hy1, mul_one, hx1]
    · rw [CycD.nrd_mul, hx2, hy2, mul_one]
  adjugate_mem R _ _ {A} hA := by
    obtain ⟨x, hxA, hx1, hx2⟩ := (aeval_G18_iff A).mp hA
    have hdet : (leftReg R x).det = 1 := by rw [det_leftReg_eq, hx2]; simp [E2.norm]
    have hmul : leftReg R x * leftReg R (CycD.tau x) = 1 := by
      rw [← map_mul (leftReg R), hx1, map_one]
    have hadj : (leftReg R x).adjugate = leftReg R (CycD.tau x) := by
      calc (leftReg R x).adjugate
          = (leftReg R x).adjugate * (leftReg R x * leftReg R (CycD.tau x)) := by rw [hmul, Matrix.mul_one]
        _ = ((leftReg R x).adjugate * leftReg R x) * leftReg R (CycD.tau x) := by rw [Matrix.mul_assoc]
        _ = leftReg R (CycD.tau x) := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
    have htx : CycD.tau x * x = 1 := leftReg_injective R <| by
      rw [map_mul, map_one, ← hadj, Matrix.adjugate_mul, hdet, one_smul]
    refine (aeval_G18_iff A.adjugate).mpr ⟨CycD.tau x, by rw [hxA, hadj], by rw [CycD.tau_tau, htx], ?_⟩
    rw [nrd_tau, hx2]; apply E2.ext <;> simp [E2.conj]

lemma mem_G18_points {R : Type} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin 18) (Fin 18) R) :
    A ∈ G18.points R ↔ ∃ x : CycD R, A = leftReg R x ∧ x * CycD.tau x = 1 ∧ CycD.nrd x = 1 :=
  aeval_G18_iff A

/-! ### Lie algebra $\mathrm{Lie}(G_{18,K}) = \{L_x : x + \tau(x) = 0,\ \mathrm{Trd}(x) = 0\}$ -/

lemma det_one_add_inr_mat3 {S : Type} [CommRing S] (M : Matrix (Fin 3) (Fin 3) S) :
    (1 + M.map (TrivSqZeroExt.inrHom S S) : Matrix (Fin 3) (Fin 3) (DualNumber S)).det =
      1 + TrivSqZeroExt.inr M.trace := by
  simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.isValue,
    Matrix.add_apply, Matrix.one_apply, Matrix.map_apply, TrivSqZeroExt.inrHom_apply]
  apply TrivSqZeroExt.ext
  · simp
  · simp; ring

lemma trd_comm {K : Type} [Field K] [Algebra ℚ K] (x y : CycD K) :
    CycD.trd (x * y - y * x) = 0 := by
  have trd_sub : ∀ u v : CycD K, CycD.trd (u - v) = CycD.trd u - CycD.trd v := fun u v => by
    apply E2.ext <;> simp [CycD.trd, K3.tr] <;> ring
  have htr_sub : CycD.trd (x * y - y * x) =
      (CycD.phiL (x * y)).trace.c0 - (CycD.phiL (y * x)).trace.c0 := by
    rw [trd_sub, congrArg K3.c0 (CycD.trace_phiL_eq_ofR_trd (x * y)),
      congrArg K3.c0 (CycD.trace_phiL_eq_ofR_trd (y * x))]; rfl
  rw [htr_sub, CycD.phiL_mul, CycD.phiL_mul, Matrix.trace_mul_comm, sub_self]

noncomputable def suLieSubalg (K : Type) [Field K] [Algebra ℚ K] :
    LieSubalgebra K (Matrix (Fin 18) (Fin 18) K) where
  carrier := {X | ∃ x : CycD K, X = leftReg K x ∧ x + CycD.tau x = 0 ∧ CycD.trd x = 0}
  zero_mem' := ⟨0, (leftReg K).map_zero.symm, by simp, by simp [CycD.trd, K3.tr]⟩
  add_mem' := by
    rintro X Y ⟨x, hxX, hx1, hx2⟩ ⟨y, hyY, hy1, hy2⟩
    refine ⟨x + y, by rw [hxX, hyY, ← map_add (leftReg K)], ?_, ?_⟩
    · rw [CycD.tau_add]; calc (x + y) + (CycD.tau x + CycD.tau y)
          = (x + CycD.tau x) + (y + CycD.tau y) := by abel
        _ = 0 := by rw [hx1, hy1, add_zero]
    · simp only [CycD.trd, K3.tr, CycD.add_c, K3.add_c] at hx2 hy2 ⊢
      linear_combination hx2 + hy2
  smul_mem' := by
    rintro c X ⟨x, hxX, hx1, hx2⟩
    refine ⟨c • x, by rw [hxX, ← AlgHom.map_smul_of_tower (leftReg K)], ?_, ?_⟩
    · rw [CycD.tau_smul, ← smul_add, hx1, smul_zero]
    · have : CycD.trd (c • x) = E2.ofR c * CycD.trd x := by
        change (CycD.rsmul c x).d0.tr = E2.ofR c * x.d0.tr
        apply E2.ext <;> simp [CycD.rsmul, K3.tr] <;> ring
      rw [this, hx2, mul_zero]
  lie_mem' := by
    rintro X Y ⟨x, hxX, hx1, _⟩ ⟨y, hyY, hy1, _⟩
    have htx : CycD.tau x = -x := eq_neg_of_add_eq_zero_right hx1
    have hty : CycD.tau y = -y := eq_neg_of_add_eq_zero_right hy1
    refine ⟨x * y - y * x, ?_, ?_, trd_comm x y⟩
    · rw [hxX, hyY]; change leftReg K x * leftReg K y - leftReg K y * leftReg K x = _
      rw [map_sub, map_mul, map_mul]
    · have hsub : CycD.tau (x * y - y * x) = CycD.tau (x * y) - CycD.tau (y * x) := by
        have := CycD.tau_add (x * y - y * x) (y * x)
        rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      rw [hsub, CycD.tau_mul, CycD.tau_mul, htx, hty, neg_mul_neg, neg_mul_neg]
      abel

def e2DualHom (R : Type) [CommRing R] : E2 (DualNumber R) →+* DualNumber (E2 R) where
  toFun u := TrivSqZeroExt.inl ⟨u.a.fst, u.b.fst⟩ + TrivSqZeroExt.inr ⟨u.a.snd, u.b.snd⟩
  map_zero' := TrivSqZeroExt.ext (E2.ext (by simp) (by simp)) (E2.ext (by simp) (by simp))
  map_one' := TrivSqZeroExt.ext (E2.ext (by simp) (by simp))
    (E2.ext (by simp) (by simp))
  map_add' u v := TrivSqZeroExt.ext
    (E2.ext (by simp [E2.add_c]) (by simp [E2.add_c]))
    (E2.ext (by simp [E2.add_c]) (by simp [E2.add_c]))
  map_mul' u v := by
    have hop : ∀ a b : R, MulOpposite.op a • b = b * a := fun _ _ => rfl
    have hopE : ∀ a b : E2 R, MulOpposite.op a • b = b * a := fun _ _ => rfl
    have hma : (u * v).a = u.a * v.a + 2 * u.b * v.b := rfl
    have hmb : (u * v).b = u.a * v.b + u.b * v.a := rfl
    have h2f : (2 : DualNumber R).fst = 2 := rfl
    have h2s : (2 : DualNumber R).snd = 0 := rfl
    refine TrivSqZeroExt.ext (E2.ext ?_ ?_) (E2.ext ?_ ?_)
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, hma, h2f, E2.mul_c]
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, hmb, E2.mul_c]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, smul_eq_mul, hop, hopE, zero_add, add_zero,
        hma, TrivSqZeroExt.fst_mul, h2f, h2s, E2.add_c, E2.mul_c]; ring
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, smul_eq_mul, hop, hopE, zero_add, add_zero,
        hmb, E2.add_c, E2.mul_c]; ring

def k3DualHom (R : Type) [CommRing R] : K3 (DualNumber R) →+* DualNumber (K3 R) where
  toFun u := TrivSqZeroExt.inl ⟨u.c0.fst, u.c1.fst, u.c2.fst⟩ +
    TrivSqZeroExt.inr ⟨u.c0.snd, u.c1.snd, u.c2.snd⟩
  map_zero' := TrivSqZeroExt.ext
    (K3.ext (by simp) (by simp) (by simp)) (K3.ext (by simp) (by simp) (by simp))
  map_one' := TrivSqZeroExt.ext
    (K3.ext (by simp) (by simp) (by simp))
    (K3.ext (by simp) (by simp) (by simp))
  map_add' u v := TrivSqZeroExt.ext
    (K3.ext (by simp [K3.add_c]) (by simp [K3.add_c]) (by simp [K3.add_c]))
    (K3.ext (by simp [K3.add_c]) (by simp [K3.add_c]) (by simp [K3.add_c]))
  map_mul' u v := by
    have hop : ∀ a b : R, MulOpposite.op a • b = b * a := fun _ _ => rfl
    have hopK : ∀ a b : K3 R, MulOpposite.op a • b = b * a := fun _ _ => rfl
    have h2f : (2 : DualNumber R).fst = 2 := rfl
    have h2s : (2 : DualNumber R).snd = 0 := rfl
    have h3f : (3 : DualNumber R).fst = 3 := rfl
    have h3s : (3 : DualNumber R).snd = 0 := rfl
    refine TrivSqZeroExt.ext (K3.ext ?_ ?_ ?_) (K3.ext ?_ ?_ ?_)
    · simp only [K3.mul_c, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
    · simp only [K3.mul_c, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, h2f]
    · simp only [K3.mul_c, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, h3f]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, hop, hopK, K3.mul_c, K3.add_c, K3.zero_c]; simp only [smul_eq_mul, add_zero, zero_add, K3.mul_c]; ring
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, hop, hopK, K3.mul_c, K3.add_c, K3.zero_c,
        h2f, h2s]; simp only [smul_eq_mul, add_zero, zero_add, K3.mul_c]; ring
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, hop, hopK, K3.mul_c, K3.add_c, K3.zero_c,
        h3f, h3s]; simp only [smul_eq_mul, add_zero, zero_add, K3.mul_c]; ring

def dualInlAlg (K : Type) [Field K] [Algebra ℚ K] : K →ₐ[ℚ] DualNumber K :=
  { TrivSqZeroExt.inlHom K K with commutes' := fun _ => rfl }

lemma dual_eq_one_add_eps (K : Type) [Field K] [Algebra ℚ K]
    (X : Matrix (Fin 18) (Fin 18) K) (y : CycD (DualNumber K))
    (hy : 1 + X.map (TrivSqZeroExt.inrHom K K) = leftReg (DualNumber K) y) :
    ∃ x : CycD K,
      y = 1 + (TrivSqZeroExt.inr 1 : DualNumber K) • CycD.map_func (dualInlAlg K) x := by
  let inlA := dualInlAlg K
  let x : CycD K := (CycD.coords K).symm (fun i => (CycD.coords (DualNumber K) y i).snd)
  refine ⟨x, ?_⟩
  let eps : DualNumber K := TrivSqZeroExt.inr 1
  have hfst : CycD.map_func (TrivSqZeroExt.fstHom ℚ K K) y = 1 := by
    apply leftReg_injective K
    rw [← map_leftReg, ← hy, map_one]
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply, TrivSqZeroExt.fstHom_apply]
  apply (CycD.coords (DualNumber K)).injective
  funext i; apply TrivSqZeroExt.ext
  · have h1 : (CycD.coords (DualNumber K) y i).fst = CycD.coords K 1 i := by
      rw [← hfst]; exact map_coords (TrivSqZeroExt.fstHom ℚ K K) y i
    have hc1 : (CycD.coords (DualNumber K) 1 i).fst = CycD.coords K 1 i := by
      have h := congrArg TrivSqZeroExt.fst (map_coords inlA (1 : CycD K) i)
      rw [show CycD.map_func inlA 1 = 1 from map_one _] at h; exact h.symm
    have hs : (CycD.coords (DualNumber K) (eps • CycD.map_func inlA x) i).fst = 0 := by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul,
        show eps.fst = (0 : K) from rfl, zero_mul]
    rw [h1, map_add, Pi.add_apply, TrivSqZeroExt.fst_add, hs, add_zero, hc1]
  · have h1 : (CycD.coords (DualNumber K) (CycD.map_func inlA x) i).fst =
        CycD.coords K x i := (congrArg TrivSqZeroExt.fst (map_coords inlA x i)).symm
    have h1s : (CycD.coords (DualNumber K) 1 i).snd = 0 := by
      have h := congrArg TrivSqZeroExt.snd (map_coords inlA (1 : CycD K) i)
      rw [show CycD.map_func inlA 1 = 1 from map_one _] at h
      exact h.symm
    have hs : (CycD.coords (DualNumber K) (eps • CycD.map_func inlA x) i).snd =
        CycD.coords K x i := by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.snd_mul,
        show eps.fst = (0 : K) from rfl, show eps.snd = (1 : K) from rfl,
        zero_smul, zero_add,
        show MulOpposite.op ((CycD.coords (DualNumber K) (CycD.map_func inlA x) i).fst) • (1 : K) =
          1 * (CycD.coords (DualNumber K) (CycD.map_func inlA x) i).fst from rfl,
        one_mul, h1]
    rw [map_add, Pi.add_apply, TrivSqZeroExt.snd_add, h1s, zero_add, hs]
    exact (congrFun ((CycD.coords K).apply_symm_apply
      (fun j => (CycD.coords (DualNumber K) y j).snd)) i).symm

lemma dual_nrd_one_add_eps (K : Type) [Field K] [Algebra ℚ K] (x : CycD K) :
    let eps : DualNumber K := TrivSqZeroExt.inr 1
    CycD.nrd (1 + eps • CycD.map_func (dualInlAlg K) x) =
      1 + E2.mk (TrivSqZeroExt.inr (CycD.trd x).a) (TrivSqZeroExt.inr (CycD.trd x).b) := by
  let inlA := dualInlAlg K
  intro eps
  let eL : K3 (E2 (DualNumber K)) →+* DualNumber (K3 (E2 K)) :=
    (k3DualHom (E2 K)).comp (K3.map (e2DualHom K))
  let ksm : K3 (E2 (DualNumber K)) → K3 (E2 (DualNumber K)) := fun z =>
    ⟨⟨eps * z.c0.a, eps * z.c0.b⟩, ⟨eps * z.c1.a, eps * z.c1.b⟩, ⟨eps * z.c2.a, eps * z.c2.b⟩⟩
  have heps_inl : ∀ a : K, eps * inlA a = TrivSqZeroExt.inr a := fun a =>
    TrivSqZeroExt.ext (by simp [eps]) (by simp [eps, inlA, dualInlAlg])
  have heL_eps : ∀ z : K3 (E2 K),
      eL (ksm (K3.map (E2.map inlA.toRingHom) z)) = TrivSqZeroExt.inr z := fun z => by
    have h0 : ∀ u : E2 K,
        e2DualHom K ⟨eps * inlA u.a, eps * inlA u.b⟩ = TrivSqZeroExt.inr u := fun u => by
      simp only [heps_inl]
      exact TrivSqZeroExt.ext (E2.ext (by simp [e2DualHom]) (by simp [e2DualHom]))
        (E2.ext (by simp [e2DualHom]) (by simp [e2DualHom]))
    have h1 : K3.map (e2DualHom K) (ksm (K3.map (E2.map inlA.toRingHom) z)) =
        ⟨TrivSqZeroExt.inr z.c0, TrivSqZeroExt.inr z.c1, TrivSqZeroExt.inr z.c2⟩ :=
      K3.ext (h0 z.c0) (h0 z.c1) (h0 z.c2)
    refine (congrArg (k3DualHom (E2 K)) h1).trans ?_
    exact TrivSqZeroExt.ext
      (K3.ext (by simp [k3DualHom]) (by simp [k3DualHom]) (by simp [k3DualHom]))
      (K3.ext (by simp [k3DualHom]) (by simp [k3DualHom]) (by simp [k3DualHom]))
  have heL_al : eL (CycD.alK (DualNumber K)) = TrivSqZeroExt.inl (CycD.alK K) := by
    have hq : ∀ q : ℚ, algebraMap ℚ (DualNumber K) q = TrivSqZeroExt.inl (algebraMap ℚ K q) :=
      fun q => (inlA.commutes q).symm
    have h0 : e2DualHom K (E2.alpha (DualNumber K)) = TrivSqZeroExt.inl (E2.alpha K) := by
      dsimp only [E2.alpha]; rw [hq, hq]
      exact TrivSqZeroExt.ext (E2.ext (by simp [e2DualHom]) (by simp [e2DualHom]))
        (E2.ext (by simp [e2DualHom]) (by simp [e2DualHom]))
    have h1 : K3.map (e2DualHom K) (CycD.alK (DualNumber K)) =
        ⟨TrivSqZeroExt.inl (E2.alpha K), 0, 0⟩ :=
      K3.ext h0 (e2DualHom K).map_zero (e2DualHom K).map_zero
    refine (congrArg (k3DualHom (E2 K)) h1).trans ?_
    exact TrivSqZeroExt.ext
      (K3.ext (by simp [k3DualHom, CycD.alK, K3.ofR])
        (by simp [k3DualHom, CycD.alK, K3.ofR])
        (by simp [k3DualHom, CycD.alK, K3.ofR]))
      (K3.ext (by simp [k3DualHom]) (by simp [k3DualHom]) (by simp [k3DualHom]))
  have hksm_rho : ∀ z, (ksm z).rho = ksm z.rho := fun z => by
    apply K3.ext <;> apply E2.ext <;> simp [ksm, K3.rho] <;> ring
  have hsm_d : ∀ y : CycD (DualNumber K),
      eps • y = CycD.mk (ksm y.d0) (ksm y.d1) (ksm y.d2) := fun _ => rfl
  have hphi : (CycD.phiL (1 + eps • CycD.map_func inlA x)).map eL =
      1 + (CycD.phiL x).map (TrivSqZeroExt.inrHom (K3 (E2 K)) (K3 (E2 K))) := by
    rw [hsm_d]
    refine Matrix.ext fun i j => ?_
    have hmul_eps : ∀ z : K3 (E2 K),
        eL (CycD.alK (DualNumber K) * ksm (K3.map (E2.map inlA.toRingHom) z)) =
          TrivSqZeroExt.inr (CycD.alK K * z) := fun z => by
      rw [map_mul, heL_al, heL_eps, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
    have hadd_eps : ∀ z : K3 (E2 K),
        eL (1 + ksm (K3.map (E2.map inlA.toRingHom) z)) =
          1 + TrivSqZeroExt.inr z := fun z => by
      rw [map_add, map_one, heL_eps]
    fin_cases i <;> fin_cases j <;>
      simp only [CycD.phiL, CycD.one_c, CycD.add_c, CycD.map_func, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, K3.rho_add, K3.rho_one, zero_add,
        hksm_rho, ← K3.map_rho, hadd_eps, hmul_eps, heL_eps,
        TrivSqZeroExt.inrHom_apply]
  have hdet := (RingHom.map_det eL _).trans (congrArg Matrix.det hphi)
  rw [det_one_add_inr_mat3, CycD.trace_phiL_eq_ofR_trd] at hdet
  have heL_c0 : ∀ z : K3 (E2 (DualNumber K)),
      (eL z).fst.c0 = ⟨z.c0.a.fst, z.c0.b.fst⟩ ∧ (eL z).snd.c0 = ⟨z.c0.a.snd, z.c0.b.snd⟩ :=
    fun z => ⟨by simp [eL, k3DualHom, e2DualHom, K3.map],
      by simp [eL, k3DualHom, e2DualHom, K3.map]⟩
  have hf0 := (heL_c0 _).1.symm.trans (congrArg (fun p => p.fst.c0) hdet)
  have hs0 := (heL_c0 _).2.symm.trans (congrArg (fun p => p.snd.c0) hdet)
  have hnrd_c0 : (CycD.phiL (1 + eps • CycD.map_func inlA x)).det.c0 =
      CycD.nrd (1 + eps • CycD.map_func inlA x) := rfl
  rw [hnrd_c0] at hf0 hs0
  apply E2.ext <;> apply TrivSqZeroExt.ext
  · simpa [K3.ofR, E2.add_c, E2.one_c] using congrArg E2.a hf0
  · simpa [K3.ofR, E2.add_c, E2.one_c] using congrArg E2.a hs0
  · simpa [K3.ofR, E2.add_c, E2.one_c] using congrArg E2.b hf0
  · simpa [K3.ofR, E2.add_c, E2.one_c] using congrArg E2.b hs0

lemma dual_leftReg_one_add_eps (K : Type) [Field K] [Algebra ℚ K] (x : CycD K) :
    leftReg (DualNumber K) (1 + (TrivSqZeroExt.inr 1 : DualNumber K) • CycD.map_func (dualInlAlg K) x) =
      1 + (leftReg K x).map (TrivSqZeroExt.inrHom K K) := by
  rw [map_add, map_one, map_smul, ← map_leftReg]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    TrivSqZeroExt.inrHom_apply, smul_eq_mul]
  refine congrArg ((1 : Matrix (Fin 18) (Fin 18) (DualNumber K)) i j + ·) ?_
  exact TrivSqZeroExt.ext (by simp) (by simp [dualInlAlg])

lemma dual_mul_tau_one_add_eps (K : Type) [Field K] [Algebra ℚ K] (x : CycD K) :
    let eps : DualNumber K := TrivSqZeroExt.inr 1
    (1 + eps • CycD.map_func (dualInlAlg K) x) * CycD.tau (1 + eps • CycD.map_func (dualInlAlg K) x) =
      1 + eps • CycD.map_func (dualInlAlg K) (x + CycD.tau x) := by
  let inlA := dualInlAlg K
  intro eps
  have heps2 : eps * eps = 0 := TrivSqZeroExt.inr_mul_inr _ (1 : K) 1
  have htau_d : CycD.tau (1 + eps • CycD.map_func inlA x) =
      1 + eps • CycD.map_func inlA (CycD.tau x) := by
    rw [CycD.tau_add, CycD.tau_one, CycD.tau_smul, map_tau]
  have hsm : ∀ a b : CycD (DualNumber K), (eps • a) * (eps • b) = 0 := fun a b =>
    calc (eps • a) * (eps • b)
        = algebraMap (DualNumber K) (CycD (DualNumber K)) eps *
            (a * algebraMap (DualNumber K) (CycD (DualNumber K)) eps) * b := by
          simp only [Algebra.smul_def, mul_assoc]
      _ = algebraMap (DualNumber K) (CycD (DualNumber K)) (eps * eps) * (a * b) := by
          rw [← Algebra.commutes eps a, map_mul]; simp only [mul_assoc]
      _ = 0 := by rw [heps2, map_zero, zero_mul]
  have hsm_def : ∀ z : CycD (DualNumber K), eps • z =
      ⟨⟨⟨eps * z.d0.c0.a, eps * z.d0.c0.b⟩, ⟨eps * z.d0.c1.a, eps * z.d0.c1.b⟩,
        ⟨eps * z.d0.c2.a, eps * z.d0.c2.b⟩⟩,
       ⟨⟨eps * z.d1.c0.a, eps * z.d1.c0.b⟩, ⟨eps * z.d1.c1.a, eps * z.d1.c1.b⟩,
        ⟨eps * z.d1.c2.a, eps * z.d1.c2.b⟩⟩,
       ⟨⟨eps * z.d2.c0.a, eps * z.d2.c0.b⟩, ⟨eps * z.d2.c1.a, eps * z.d2.c1.b⟩,
        ⟨eps * z.d2.c2.a, eps * z.d2.c2.b⟩⟩⟩ := fun _ => rfl
  have heps_add : ∀ u v : CycD (DualNumber K), eps • (u + v) = eps • u + eps • v := fun u v => by
    rw [hsm_def, hsm_def, hsm_def]
    apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;>
      simp [CycD.add_c, K3.add_c, E2.add_c, mul_add]
  rw [htau_d, map_add, heps_add]
  set a := eps • CycD.map_func inlA x
  set b := eps • CycD.map_func inlA (CycD.tau x)
  calc (1 + a) * (1 + b) = 1 + a + (b + a * b) := by
        simp only [mul_add, add_mul, mul_one, one_mul]
    _ = 1 + (a + b) := by rw [hsm, add_zero, add_assoc]

lemma dual_eps_smul_eq_zero (K : Type) [Field K] [Algebra ℚ K] (z : CycD K)
    (h : 1 + (TrivSqZeroExt.inr 1 : DualNumber K) • CycD.map_func (dualInlAlg K) z = 1) :
    z = 0 := by
  have h0 : (TrivSqZeroExt.inr 1 : DualNumber K) • CycD.map_func (dualInlAlg K) z = 0 :=
    add_left_cancel (h.trans (add_zero 1).symm)
  apply (CycD.coords K).injective; funext i
  have h1 := congrArg (fun w => (CycD.coords (DualNumber K) w i).snd) h0
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← map_coords (dualInlAlg K),
    map_zero, Pi.zero_apply, TrivSqZeroExt.snd_zero] at h1
  simpa [dualInlAlg] using h1

lemma dual_tangent_mp (K : Type) [Field K] [Algebra ℚ K] (X : Matrix (Fin 18) (Fin 18) K)
    (y : CycD (DualNumber K)) (hy : 1 + X.map (TrivSqZeroExt.inrHom K K) = leftReg (DualNumber K) y)
    (hyt : y * CycD.tau y = 1) (hyn : CycD.nrd y = 1) : X ∈ suLieSubalg K := by
  obtain ⟨x, hx⟩ := dual_eq_one_add_eps K X y hy
  have hy' : 1 + (leftReg K x).map (TrivSqZeroExt.inrHom K K) =
      1 + X.map (TrivSqZeroExt.inrHom K K) :=
    (dual_leftReg_one_add_eps K x).symm.trans (by rw [← hx]; exact hy.symm)
  have hX : X = leftReg K x := by
    have hy0 := add_left_cancel hy'
    exact Matrix.ext fun i j => (congrArg TrivSqZeroExt.snd (congrFun (congrFun hy0 i) j)).symm
  have hxt : x + CycD.tau x = 0 :=
    dual_eps_smul_eq_zero K (x + CycD.tau x)
      ((dual_mul_tau_one_add_eps K x).symm.trans (by rw [← hx]; exact hyt))
  have htr : CycD.trd x = 0 := by
    have hyn' : 1 + E2.mk (TrivSqZeroExt.inr (CycD.trd x).a : DualNumber K)
        (TrivSqZeroExt.inr (CycD.trd x).b) = 1 :=
      (dual_nrd_one_add_eps K x).symm.trans (by rw [← hx]; exact hyn)
    have hyn0 := add_left_cancel (hyn'.trans (add_zero 1).symm)
    exact E2.ext (congrArg (fun z => z.a.snd) hyn0) (congrArg (fun z => z.b.snd) hyn0)
  exact ⟨x, hX, hxt, htr⟩

lemma dual_tangent_mpr (K : Type) [Field K] [Algebra ℚ K] (X : Matrix (Fin 18) (Fin 18) K)
    (hX : X ∈ suLieSubalg K) :
    ∃ y : CycD (DualNumber K), 1 + X.map (TrivSqZeroExt.inrHom K K) = leftReg (DualNumber K) y ∧
      y * CycD.tau y = 1 ∧ CycD.nrd y = 1 := by
  rcases hX with ⟨x, rfl, hxt, htr⟩
  refine ⟨1 + (TrivSqZeroExt.inr 1 : DualNumber K) • CycD.map_func (dualInlAlg K) x,
    (dual_leftReg_one_add_eps K x).symm, ?_, ?_⟩
  · have hz : (TrivSqZeroExt.inr 1 : DualNumber K) • (0 : CycD (DualNumber K)) = 0 := by
      apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;> exact mul_zero _
    rw [dual_mul_tau_one_add_eps K x, hxt, map_zero, hz, add_zero]
  · rw [dual_nrd_one_add_eps K x, htr]
    exact E2.ext (by change (1 : DualNumber K) + TrivSqZeroExt.inr 0 = 1; simp)
      (by change (0 : DualNumber K) + TrivSqZeroExt.inr 0 = 0; simp)

lemma dual_tangent_iff (K : Type) [Field K] [Algebra ℚ K] (X : Matrix (Fin 18) (Fin 18) K) :
    1 + X.map (TrivSqZeroExt.inrHom K K) ∈ G18.points (DualNumber K) ↔ X ∈ suLieSubalg K := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 18) (Fin 18) (DualNumber K),
      M = 1 + X.map (TrivSqZeroExt.inrHom K K) := ⟨_, rfl⟩
  rw [← hM, mem_G18_points M, hM]
  exact ⟨fun ⟨y, hy, hyt, hyn⟩ => dual_tangent_mp K X y hy hyt hyn, dual_tangent_mpr K X⟩

lemma G18_lieAlgebra_eq (K : Type) [Field K] [Algebra ℚ K] :
    G18.lieAlgebra K = suLieSubalg K := by
  unfold LinearAlgGroup.lieAlgebra
  have hset : {X : Matrix (Fin 18) (Fin 18) K |
      1 + X.map (TrivSqZeroExt.inrHom K K) ∈ G18.points (DualNumber K)} =
      (suLieSubalg K : Set (Matrix (Fin 18) (Fin 18) K)) :=
    Set.ext (dual_tangent_iff K)
  rw [hset, LieSubalgebra.lieSpan_eq]

lemma splitPos_elemOfMat_mem_sl3 {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    {X : Matrix (Fin 18) (Fin 18) K} (hX : X ∈ G18.lieAlgebra K) :
    sd.splitPos (elemOfMat K X) ∈ LieAlgebra.SpecialLinear.sl (Fin 3) K := by
  obtain ⟨x, rfl, _, htr⟩ : X ∈ suLieSubalg K := by rw [← G18_lieAlgebra_eq]; exact hX
  change (sd.splitPos (elemOfMat K (leftReg K x))).trace = 0
  rw [elemOfMat_leftReg, sd.trace_splitPos, htr, map_zero]

lemma leftReg_symm_mem_G18_lie {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (M : LieAlgebra.SpecialLinear.sl (Fin 3) K) :
    leftReg K (sd.splitEquiv.symm (M.1, -M.1.transpose)) ∈ G18.lieAlgebra K := by
  have hMtr : M.1.trace = 0 := M.2
  rw [G18_lieAlgebra_eq]
  refine ⟨sd.splitEquiv.symm (M.1, -M.1.transpose), rfl, ?_, ?_⟩
  · apply sd.splitEquiv.injective
    have hmn := sd.splitEquiv.apply_symm_apply (M.1, -M.1.transpose)
    rw [map_zero, map_add, hmn]
    refine Prod.ext ?_ ?_
    · change M.1 + sd.splitPos _ = 0
      rw [sd.splitPos_tau, show sd.splitNeg _ = -M.1.transpose from congrArg Prod.snd hmn,
        Matrix.transpose_neg, Matrix.transpose_transpose, add_neg_cancel]
    · change -M.1.transpose + sd.splitNeg _ = 0
      rw [sd.splitNeg_tau, show sd.splitPos _ = M.1 from congrArg Prod.fst hmn, neg_add_cancel]
  · refine sd.eSplit_inj ?_ ?_
    · have hp : sd.splitPos (sd.splitEquiv.symm (M.1, -M.1.transpose)) = M.1 :=
        congrArg Prod.fst (sd.splitEquiv.apply_symm_apply (M.1, -M.1.transpose))
      rw [← sd.trace_splitPos, hp, hMtr]
    · have hn : sd.splitNeg (sd.splitEquiv.symm (M.1, -M.1.transpose)) = -M.1.transpose :=
        congrArg Prod.snd (sd.splitEquiv.apply_symm_apply (M.1, -M.1.transpose))
      rw [← sd.trace_splitNeg, hn, Matrix.trace_neg, Matrix.trace_transpose, hMtr, neg_zero]

noncomputable def G18_lieEquiv_sl3 {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K) :
    G18.lieAlgebra K ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 3) K where
  toFun X := ⟨sd.splitPos (elemOfMat K X.1), splitPos_elemOfMat_mem_sl3 sd X.2⟩
  invFun M := ⟨leftReg K (sd.splitEquiv.symm (M.1, -M.1.transpose)), leftReg_symm_mem_G18_lie sd M⟩
  map_add' X Y := Subtype.ext <| by
    have h0 : elemOfMat K (X.1 + Y.1) = elemOfMat K X.1 + elemOfMat K Y.1 := by
      unfold elemOfMat; rw [← map_add]; congr 1
    change sd.splitPos (elemOfMat K (X.1 + Y.1)) = _
    rw [h0]; exact sd.splitPos_add _ _
  map_smul' r X := Subtype.ext <| by
    have h0 : elemOfMat K (r • X.1) = r • elemOfMat K X.1 := by
      unfold elemOfMat; rw [← map_smul]; congr 1
    change sd.splitPos (elemOfMat K (r • X.1)) = _
    rw [h0]; exact sd.splitPos_smul _ _
  left_inv X := Subtype.ext <| by
    obtain ⟨x, hx, hxt, _⟩ : X.1 ∈ suLieSubalg K := by rw [← G18_lieAlgebra_eq]; exact X.2
    change leftReg K (sd.splitEquiv.symm (sd.splitPos (elemOfMat K X.1),
      -(sd.splitPos (elemOfMat K X.1)).transpose)) = X.1
    rw [hx, elemOfMat_leftReg]
    have hneg : sd.splitNeg x = -(sd.splitPos x).transpose := by
      have h1 : sd.splitPos x + (sd.splitNeg x).transpose = 0 := by
        rw [← sd.splitPos_tau, ← sd.splitPos_add, hxt]
        exact congrArg Prod.fst sd.splitHom.map_zero
      have h2 : (sd.splitNeg x).transpose = -sd.splitPos x := eq_neg_of_add_eq_zero_right h1
      simpa [Matrix.transpose_neg] using congrArg Matrix.transpose h2
    congr 1; apply sd.splitEquiv.injective
    rw [sd.splitEquiv.apply_symm_apply]
    exact Prod.ext rfl hneg.symm
  right_inv M := Subtype.ext <| by
    change sd.splitPos (elemOfMat K (leftReg K _)) = M.1
    rw [elemOfMat_leftReg]
    exact congrArg Prod.fst (sd.splitEquiv.apply_symm_apply (M.1, -M.1.transpose))
  map_lie' {X Y} := by
    obtain ⟨x, hx, _, _⟩ : X.1 ∈ suLieSubalg K := by rw [← G18_lieAlgebra_eq]; exact X.2
    obtain ⟨y, hy, _, _⟩ : Y.1 ∈ suLieSubalg K := by rw [← G18_lieAlgebra_eq]; exact Y.2
    apply Subtype.ext
    change (sd.splitHom (elemOfMat K (X.1 * Y.1 - Y.1 * X.1))).1 =
      (sd.splitHom (elemOfMat K X.1)).1 * (sd.splitHom (elemOfMat K Y.1)).1 -
        (sd.splitHom (elemOfMat K Y.1)).1 * (sd.splitHom (elemOfMat K X.1)).1
    have hxy : X.1 * Y.1 - Y.1 * X.1 = leftReg K (x * y - y * x) := by
      rw [hx, hy, map_sub, map_mul, map_mul]
    rw [hxy, hx, hy, elemOfMat_leftReg, elemOfMat_leftReg, elemOfMat_leftReg,
      map_sub, map_mul, map_mul]
    rfl

/-! ### Section 4: $G_{18}$ is connected, semisimple $\mathbb{Q}$-almost-simple, anisotropic, and non-compact over $\mathbb{R}$ -/

lemma poly_linear_irreducible {R : Type} [CommRing R] [IsDomain R] {a b : R}
    (ha : a ≠ 0) (hcop : IsRelPrime a b) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  set f : Polynomial R := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hdeg : f.natDegree = 1 := by dsimp [f]; compute_degree!
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro p q hpq
  have hp0 : p ≠ 0 := fun h => by simp [h] at hpq; exact (by omega : f.natDegree ≠ 0) (by simp [hpq])
  have hq0 : q ≠ 0 := fun h => by simp [h] at hpq; exact (by omega : f.natDegree ≠ 0) (by simp [hpq])
  have hsum : p.natDegree + q.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
  have hconst_unit : ∀ u v : Polynomial R, f = u * v → u.natDegree = 0 → IsUnit u := by
    intro u v huv hu0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu0] at huv ⊢
    set c := u.coeff 0
    have hda : c ∣ a := ⟨v.coeff 1, by
      have := congrArg (fun g => g.coeff 1) huv; simpa [f, Polynomial.coeff_C_mul] using this⟩
    have hdb : c ∣ b := ⟨v.coeff 0, by
      have := congrArg (fun g => g.coeff 0) huv; simpa [f, Polynomial.coeff_C_mul] using this⟩
    exact (hcop hda hdb).map Polynomial.C
  rcases (show p.natDegree = 0 ∨ q.natDegree = 0 by omega) with hp | hq
  · exact Or.inl (hconst_unit p q hpq hp)
  · exact Or.inr (hconst_unit q p (by rw [mul_comm]; exact hpq) hq)

def peelOptionEquiv {α : Type} [DecidableEq α] (a₀ : α) :
    α ≃ Option {a : α // a ≠ a₀} where
  toFun a := if h : a = a₀ then none else some ⟨a, h⟩
  invFun o := match o with | none => a₀ | some s => s.1
  left_inv a := by by_cases h : a = a₀ <;> simp [h]
  right_inv o := by cases o with | none => simp | some s => simp [s.2]

noncomputable def mvPoly_peel_equiv {K α : Type} [CommSemiring K] [DecidableEq α] (a₀ : α) :
    MvPolynomial α K ≃ₐ[K] Polynomial (MvPolynomial {a : α // a ≠ a₀} K) :=
  (MvPolynomial.renameEquiv K (peelOptionEquiv a₀)).trans
    (MvPolynomial.optionEquivLeft K {a : α // a ≠ a₀})

@[local simp] lemma mvPoly_peel_equiv_self {K α : Type} [CommSemiring K] [DecidableEq α] (a₀ : α) :
    mvPoly_peel_equiv (K := K) a₀ (MvPolynomial.X a₀) = Polynomial.X := by
  simp [mvPoly_peel_equiv, peelOptionEquiv]

@[local simp] lemma mvPoly_peel_equiv_ne {K α : Type} [CommSemiring K] [DecidableEq α]
    (a₀ a : α) (h : a ≠ a₀) :
    mvPoly_peel_equiv (K := K) a₀ (MvPolynomial.X a) =
      Polynomial.C (MvPolynomial.X ⟨a, h⟩) := by
  simp [mvPoly_peel_equiv, peelOptionEquiv, h]

lemma det3_sub_one_irreducible (K : Type) [Field K] [CharZero K] :
    Irreducible ((Matrix.of fun i j : Fin 3 =>
      (MvPolynomial.X (i, j) : MvPolynomial (Fin 3 × Fin 3) K)).det - 1) := by
  let σ := {ij : Fin 3 × Fin 3 // ij ≠ (0, 0)}
  let S := MvPolynomial σ K
  let e := mvPoly_peel_equiv (K := K) ((0, 0) : Fin 3 × Fin 3)
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  let xs : (i j : Fin 3) → (i, j) ≠ (0, 0) → S := fun i j h => MvPolynomial.X ⟨(i, j), h⟩
  let m : S := xs 1 1 (by decide) * xs 2 2 (by decide) - xs 1 2 (by decide) * xs 2 1 (by decide)
  let r : S := -xs 0 1 (by decide) * (xs 1 0 (by decide) * xs 2 2 (by decide) -
      xs 1 2 (by decide) * xs 2 0 (by decide)) +
    xs 0 2 (by decide) * (xs 1 0 (by decide) * xs 2 1 (by decide) -
      xs 1 1 (by decide) * xs 2 0 (by decide)) - 1
  have hX0 : e (MvPolynomial.X (0, 0)) = Polynomial.X := by simp [e]
  have hXn : ∀ (i j : Fin 3) (h : (i, j) ≠ (0, 0)),
      e (MvPolynomial.X (i, j)) = Polynomial.C (xs i j h) := fun i j h => by
    simp [e, h, xs]
  have hev : e.toMulEquiv ((Matrix.of fun i j : Fin 3 => MvPolynomial.X (i, j)).det - 1) =
      Polynomial.C m * Polynomial.X + Polynomial.C r := by
    change e _ = _
    simp only [Matrix.det_fin_three, Matrix.of_apply, map_sub, map_add, map_mul, map_one,
      hX0, hXn 0 1 (by decide), hXn 0 2 (by decide), hXn 1 0 (by decide),
      hXn 1 1 (by decide), hXn 1 2 (by decide), hXn 2 0 (by decide),
      hXn 2 1 (by decide), hXn 2 2 (by decide), m, r, map_neg]
    ring
  rw [hev]
  have hm0 : m ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.aeval (fun s : σ =>
      if s.1 = (1, 1) ∨ s.1 = (2, 2) then (1 : K) else 0)) h
    simp [m, xs] at this
  have hm_irr : Irreducible m := by
    let s11 : σ := ⟨(1, 1), by decide⟩
    let e2 := mvPoly_peel_equiv (K := K) s11
    rw [← MulEquiv.irreducible_iff e2.toMulEquiv]
    let t22 : {s : σ // s ≠ s11} := ⟨⟨(2, 2), by decide⟩, by decide⟩
    let t12 : {s : σ // s ≠ s11} := ⟨⟨(1, 2), by decide⟩, by decide⟩
    let t21 : {s : σ // s ≠ s11} := ⟨⟨(2, 1), by decide⟩, by decide⟩
    let a2 := (MvPolynomial.X t22 : MvPolynomial {s : σ // s ≠ s11} K)
    let b2 := -(MvPolynomial.X t12 * MvPolynomial.X t21 : MvPolynomial {s : σ // s ≠ s11} K)
    have he2 : e2.toMulEquiv m = Polynomial.C a2 * Polynomial.X + Polynomial.C b2 := by
      change e2 m = _
      have p11 : e2 (xs 1 1 (by decide)) = Polynomial.X := by
        simp [e2, xs, s11]
      have p22 : e2 (xs 2 2 (by decide)) = Polynomial.C (MvPolynomial.X t22) :=
        mvPoly_peel_equiv_ne s11 ⟨(2, 2), by decide⟩ (by decide)
      have p12 : e2 (xs 1 2 (by decide)) = Polynomial.C (MvPolynomial.X t12) :=
        mvPoly_peel_equiv_ne s11 ⟨(1, 2), by decide⟩ (by decide)
      have p21 : e2 (xs 2 1 (by decide)) = Polynomial.C (MvPolynomial.X t21) :=
        mvPoly_peel_equiv_ne s11 ⟨(2, 1), by decide⟩ (by decide)
      simp only [m, map_sub, map_mul, p11, p22, p12, p21, a2, b2, map_neg]; ring
    rw [he2]
    have ha2_0 : a2 ≠ 0 := MvPolynomial.X_ne_zero t22
    have ha2_irr : Irreducible a2 := by
      let e3 := mvPoly_peel_equiv (K := K) t22
      rw [← MulEquiv.irreducible_iff e3.toMulEquiv]
      have hx3 : e3.toMulEquiv a2 = Polynomial.X := mvPoly_peel_equiv_self t22
      rw [hx3]; exact Polynomial.irreducible_X
    refine poly_linear_irreducible ha2_0 ((Irreducible.isRelPrime_iff_not_dvd ha2_irr).mpr fun ⟨q, hq⟩ => ?_)
    have := congrArg (MvPolynomial.aeval (fun t : {s : σ // s ≠ s11} =>
      if t = t22 then (0 : K) else 1)) hq
    simp [a2, b2, show t12 ≠ t22 by decide, show t21 ≠ t22 by decide] at this
  refine poly_linear_irreducible hm0 ((Irreducible.isRelPrime_iff_not_dvd hm_irr).mpr fun ⟨q, hq⟩ => ?_)
  have := congrArg (MvPolynomial.aeval (fun _ : σ => (0 : K))) hq
  simp [m, r, xs] at this

noncomputable def invSplitC {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra K R]
    (A B : Matrix (Fin 3) (Fin 3) R) : CycD R :=
  (CycD.coords R).symm fun i =>
    (∑ r : Fin 3, ∑ c : Fin 3,
      algebraMap K R (CycD.coords K (sd.splitEquiv.symm (Matrix.stdBasis K (Fin 3) (Fin 3) (r, c), 0)) i) *
        A r c) +
    (∑ r : Fin 3, ∑ c : Fin 3,
      algebraMap K R (CycD.coords K (sd.splitEquiv.symm (0, Matrix.stdBasis K (Fin 3) (Fin 3) (r, c))) i) *
        B r c)

lemma invSplitC_K {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (A B : Matrix (Fin 3) (Fin 3) K) :
    invSplitC sd K A B = sd.splitEquiv.symm (A, B) := by
  have hAB : (A, B) =
      (∑ r : Fin 3, ∑ c : Fin 3, A r c • (Matrix.stdBasis K (Fin 3) (Fin 3) (r, c), (0 : Matrix (Fin 3) (Fin 3) K))) +
      (∑ r : Fin 3, ∑ c : Fin 3, B r c • ((0 : Matrix (Fin 3) (Fin 3) K), Matrix.stdBasis K (Fin 3) (Fin 3) (r, c))) := by
    ext i j <;>
      simp [Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, Matrix.stdBasis_eq_single, Matrix.single_apply, ite_and]
  apply (CycD.coords K).injective; funext i
  simp only [invSplitC, LinearEquiv.apply_symm_apply, Algebra.algebraMap_self, RingHom.id_apply]
  conv_rhs => rw [hAB]
  simp only [map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_ <;>
    rw [sd.splitEquiv_symm_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma map_invSplitC {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    {R S : Type} [CommRing R] [Algebra ℚ R] [Algebra K R] [IsScalarTower ℚ K R]
    [CommRing S] [Algebra ℚ S] [Algebra K S] [IsScalarTower ℚ K S]
    (φ : R →ₐ[K] S) (A B : Matrix (Fin 3) (Fin 3) R) :
    CycD.map_func (φ.restrictScalars ℚ) (invSplitC sd R A B) = invSplitC sd S (A.map φ) (B.map φ) := by
  apply (CycD.coords S).injective; funext i
  rw [← map_coords (φ.restrictScalars ℚ)]
  change φ (CycD.coords R (invSplitC sd R A B) i) = _
  simp only [invSplitC, LinearEquiv.apply_symm_apply, map_sum, map_add, map_mul,
    φ.commutes, Matrix.map_apply]

lemma mvPoly_eq_zero_of_aeval {K σ : Type} [Field K] [Algebra ℚ K] (p : MvPolynomial σ K)
    (hp : ∀ v : σ → K, MvPolynomial.aeval v p = 0) : p = 0 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  exact MvPolynomial.funext fun v => by
    rw [map_zero]
    have hev : ∀ q : MvPolynomial σ K, MvPolynomial.eval v q = MvPolynomial.aeval v q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.eval_C, MvPolynomial.aeval_C]; rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a s ha => rw [map_mul, map_mul, ha, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    rw [hev p]; exact hp v

lemma invSplitC_mul {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra K R] [IsScalarTower ℚ K R]
    (A1 B1 A2 B2 : Matrix (Fin 3) (Fin 3) R) :
    invSplitC sd R A1 B1 * invSplitC sd R A2 B2 = invSplitC sd R (A1 * A2) (B1 * B2) := by
  let p4 := MvPolynomial (Fin 4 × Fin 3 × Fin 3) K
  let Mf : Fin 4 → Matrix (Fin 3) (Fin 3) p4 := fun t => Matrix.of fun i j => MvPolynomial.X (t, i, j)
  have hu : invSplitC sd p4 (Mf 0) (Mf 1) * invSplitC sd p4 (Mf 2) (Mf 3) =
      invSplitC sd p4 (Mf 0 * Mf 2) (Mf 1 * Mf 3) := by
    apply (CycD.coords p4).injective; funext i; apply sub_eq_zero.mp
    refine mvPoly_eq_zero_of_aeval _ fun v => ?_
    let ev : p4 →ₐ[K] K := MvPolynomial.aeval v
    change ev _ = 0; rw [map_sub]
    change (ev.restrictScalars ℚ) _ - (ev.restrictScalars ℚ) _ = 0
    rw [map_coords, map_coords, map_mul, map_invSplitC, map_invSplitC, map_invSplitC,
      Matrix.map_mul, Matrix.map_mul, invSplitC_K, invSplitC_K, invSplitC_K, ← map_mul,
      Prod.mk_mul_mk, sub_self]
  let ev : p4 →ₐ[K] R := MvPolynomial.aeval fun x =>
    match x.1 with
    | 0 => A1 x.2.1 x.2.2 | 1 => B1 x.2.1 x.2.2 | 2 => A2 x.2.1 x.2.2 | 3 => B2 x.2.1 x.2.2
  have h0 : (Mf 0).map ev = A1 := by ext r c; exact MvPolynomial.aeval_X _ (0, r, c)
  have h1 : (Mf 1).map ev = B1 := by ext r c; exact MvPolynomial.aeval_X _ (1, r, c)
  have h2 : (Mf 2).map ev = A2 := by ext r c; exact MvPolynomial.aeval_X _ (2, r, c)
  have h3 : (Mf 3).map ev = B2 := by ext r c; exact MvPolynomial.aeval_X _ (3, r, c)
  simpa only [map_mul, map_invSplitC, Matrix.map_mul, h0, h1, h2, h3] using
    congrArg (CycD.map_func (ev.restrictScalars ℚ)) hu

lemma invSplitC_su {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra K R] [IsScalarTower ℚ K R]
    (A : Matrix (Fin 3) (Fin 3) R) (hAdet : A.det = 1) :
    invSplitC sd R A A.adjugate.transpose * CycD.tau (invSplitC sd R A A.adjugate.transpose) = 1 ∧
      CycD.nrd (invSplitC sd R A A.adjugate.transpose) = 1 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance
  let p2 := MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) K
  have hvan2 : ∀ p : p2, (∀ M N : Matrix (Fin 3) (Fin 3) K,
      MvPolynomial.aeval (Sum.elim (fun ij => M ij.1 ij.2) (fun ij => N ij.1 ij.2)) p = 0) → p = 0 :=
    fun p hp => mvPoly_eq_zero_of_aeval p fun v => by
      have hv : v = Sum.elim (fun ij => v (Sum.inl ij)) (fun ij => v (Sum.inr ij)) := by
        funext x; cases x <;> rfl
      rw [hv]; exact hp (Matrix.of fun i j => v (Sum.inl (i, j)))
        (Matrix.of fun i j => v (Sum.inr (i, j)))
  let MU : Matrix (Fin 3) (Fin 3) p2 := Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))
  let NU : Matrix (Fin 3) (Fin 3) p2 := Matrix.of fun i j => MvPolynomial.X (Sum.inr (i, j))
  have hone_id : invSplitC sd R 1 1 = 1 := by
    have h := map_invSplitC sd (Algebra.ofId K R) (1 : Matrix (Fin 3) (Fin 3) K) 1
    rw [invSplitC_K, sd.splitEquiv_symm_one, map_one] at h
    have hm1 : (1 : Matrix (Fin 3) (Fin 3) K).map (Algebra.ofId K R) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    rw [hm1] at h; exact h.symm
  have htau_id : ∀ A1 B1 : Matrix (Fin 3) (Fin 3) R,
      CycD.tau (invSplitC sd R A1 B1) = invSplitC sd R B1.transpose A1.transpose := by
    have hu : CycD.tau (invSplitC sd p2 MU NU) = invSplitC sd p2 NU.transpose MU.transpose := by
      apply (CycD.coords p2).injective; funext i; apply sub_eq_zero.mp; apply hvan2; intro M N
      let ev : p2 →ₐ[K] K := MvPolynomial.aeval (Sum.elim (fun ij => M ij.1 ij.2) (fun ij => N ij.1 ij.2))
      have hM : MU.map ev = M := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
      have hN : NU.map ev = N := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
      change ev _ = 0; rw [map_sub]
      change (ev.restrictScalars ℚ) _ - (ev.restrictScalars ℚ) _ = 0
      rw [map_coords, map_coords, map_tau, map_invSplitC, map_invSplitC,
        Matrix.transpose_map, Matrix.transpose_map, hM, hN, invSplitC_K, invSplitC_K]
      have ht : CycD.tau (sd.splitEquiv.symm (M, N)) = sd.splitEquiv.symm (N.transpose, M.transpose) := by
        apply sd.splitEquiv.injective; rw [sd.splitEquiv.apply_symm_apply]
        have hmn := sd.splitEquiv.apply_symm_apply (M, N)
        exact Prod.ext ((sd.splitPos_tau _).trans (congrArg Matrix.transpose (congrArg Prod.snd hmn)))
          ((sd.splitNeg_tau _).trans (congrArg Matrix.transpose (congrArg Prod.fst hmn)))
      rw [ht, sub_self]
    intro A1 B1
    let ev : p2 →ₐ[K] R := MvPolynomial.aeval (Sum.elim (fun ij => A1 ij.1 ij.2) (fun ij => B1 ij.1 ij.2))
    have hM : MU.map ev = A1 := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
    have hN : NU.map ev = B1 := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
    simpa only [map_tau, map_invSplitC, Matrix.transpose_map, hM, hN] using
      congrArg (CycD.map_func (ev.restrictScalars ℚ)) hu
  have hnrd_id : ∀ A1 B1 : Matrix (Fin 3) (Fin 3) R,
      CycD.nrd (invSplitC sd R A1 B1) =
        ⟨algebraMap K R (2 : K)⁻¹ * (A1.det + B1.det),
         algebraMap K R (2 * sd.s)⁻¹ * (A1.det - B1.det)⟩ := by
    have hu : CycD.nrd (invSplitC sd p2 MU NU) =
        ⟨algebraMap K p2 (2 : K)⁻¹ * (MU.det + NU.det),
         algebraMap K p2 (2 * sd.s)⁻¹ * (MU.det - NU.det)⟩ := by
      apply E2.ext <;> apply sub_eq_zero.mp <;> apply hvan2 <;> intro M N
      · let ev : p2 →ₐ[K] K := MvPolynomial.aeval (Sum.elim (fun ij => M ij.1 ij.2) (fun ij => N ij.1 ij.2))
        have hM : MU.map ev = M := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
        have hN : NU.map ev = N := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
        let n0 := CycD.nrd (invSplitC sd p2 MU NU)
        have hn : E2.map (ev.restrictScalars ℚ).toRingHom n0 =
            ⟨(2 : K)⁻¹ * (M.det + N.det), (2 * sd.s)⁻¹ * (M.det - N.det)⟩ := by
          rw [map_nrd, map_invSplitC, hM, hN, invSplitC_K, sd.nrd_splitEquiv_symm]
        have hna : ev n0.a = (2 : K)⁻¹ * (M.det + N.det) := congrArg E2.a hn
        have hdM : ev MU.det = M.det := by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hM]
        have hdN : ev NU.det = N.det := by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hN]
        rw [map_sub, hna, map_mul, ev.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_add, hdM, hdN, sub_self]
      · let ev : p2 →ₐ[K] K := MvPolynomial.aeval (Sum.elim (fun ij => M ij.1 ij.2) (fun ij => N ij.1 ij.2))
        have hM : MU.map ev = M := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
        have hN : NU.map ev = N := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
        let n0 := CycD.nrd (invSplitC sd p2 MU NU)
        have hn : E2.map (ev.restrictScalars ℚ).toRingHom n0 =
            ⟨(2 : K)⁻¹ * (M.det + N.det), (2 * sd.s)⁻¹ * (M.det - N.det)⟩ := by
          rw [map_nrd, map_invSplitC, hM, hN, invSplitC_K, sd.nrd_splitEquiv_symm]
        have hnb : ev n0.b = (2 * sd.s)⁻¹ * (M.det - N.det) := congrArg E2.b hn
        have hdM : ev MU.det = M.det := by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hM]
        have hdN : ev NU.det = N.det := by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hN]
        rw [map_sub, hnb, map_mul, ev.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_sub, hdM, hdN, sub_self]
    intro A1 B1
    let ev : p2 →ₐ[K] R := MvPolynomial.aeval (Sum.elim (fun ij => A1 ij.1 ij.2) (fun ij => B1 ij.1 ij.2))
    have hM : MU.map ev = A1 := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
    have hN : NU.map ev = B1 := by ext r c; change ev (MvPolynomial.X _) = _; rw [MvPolynomial.aeval_X]; rfl
    have hn := map_nrd (ev.restrictScalars ℚ) (invSplitC sd p2 MU NU)
    rw [map_invSplitC, hM, hN] at hn
    have hdM : ev MU.det = A1.det := by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hM]
    have hdN : ev NU.det = B1.det := by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hN]
    rw [← hn, hu]
    exact E2.ext (by change ev _ = _; rw [map_mul, ev.commutes, map_add, hdM, hdN])
      (by change ev _ = _; rw [map_mul, ev.commutes, map_sub, hdM, hdN])
  refine ⟨?_, ?_⟩
  · rw [htau_id, invSplitC_mul, Matrix.transpose_transpose, Matrix.mul_adjugate, hAdet, one_smul,
      ← Matrix.transpose_mul, Matrix.mul_adjugate, hAdet, one_smul, Matrix.transpose_one, hone_id]
  · have hBdet : A.adjugate.transpose.det = 1 := by
      rw [Matrix.det_transpose, Matrix.det_adjugate, hAdet, one_pow]
    rw [hnrd_id, hAdet, hBdet, sub_self, mul_zero]
    refine E2.ext ?_ rfl
    change algebraMap K R (2 : K)⁻¹ * (1 + 1) = 1
    rw [show (1 + 1 : R) = algebraMap K R 2 by rw [map_ofNat]; norm_num, ← map_mul,
      inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one]

noncomputable def sPosC {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra K R] (x : CycD R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c => ∑ i : Fin 18, algebraMap K R ((sd.splitPos (basisD K i)) r c) * CycD.coords R x i

lemma sPosC_det {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra K R] [IsScalarTower ℚ K R] (x : CycD R) :
    (sPosC sd R x).det = (CycD.nrd x).a + (CycD.nrd x).b * algebraMap K R sd.s := by
  have map_sP : ∀ {R1 R2 : Type} [CommRing R1] [Algebra ℚ R1] [Algebra K R1] [IsScalarTower ℚ K R1]
      [CommRing R2] [Algebra ℚ R2] [Algebra K R2] [IsScalarTower ℚ K R2]
      (φ : R1 →ₐ[K] R2) (y : CycD R1),
      (sPosC sd R1 y).map φ = sPosC sd R2 (CycD.map_func (φ.restrictScalars ℚ) y) := by
    intro R1 R2 _ _ _ _ _ _ _ _ φ y; ext r c
    simp only [sPosC, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, φ.commutes]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (map_coords (φ.restrictScalars ℚ) y i)
  have sPos_K : ∀ y : CycD K, sPosC sd K y = sd.splitPos y := fun y => by
    ext r c; conv_rhs => rw [← sum_coords_basisD y]
    have hs : sd.splitPos (∑ j, CycD.coords K y j • basisD K j) =
        ∑ j, CycD.coords K y j • sd.splitPos (basisD K j) := by
      change (sd.splitHom _).1 = _; rw [map_sum, Prod.fst_sum]
      exact Finset.sum_congr rfl fun j _ => sd.splitPos_smul _ _
    simp only [sPosC, Matrix.of_apply, hs, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
  let PK := MvPolynomial (Fin 18) K
  obtain ⟨xK, hxK⟩ : ∃ xK : CycD PK, CycD.coords PK xK = MvPolynomial.X :=
    ⟨(CycD.coords PK).symm MvPolynomial.X, (CycD.coords PK).apply_symm_apply _⟩
  have hxyK : ∀ y : CycD K,
      CycD.map_func ((MvPolynomial.aeval (CycD.coords K y) : PK →ₐ[K] K).restrictScalars ℚ) xK = y :=
    fun y => (CycD.coords K).injective <| funext fun j => by
      rw [← map_coords, hxK]; exact MvPolynomial.aeval_X _ j
  obtain ⟨nxK, hnxK⟩ : ∃ nxK : E2 PK, CycD.nrd xK = nxK := ⟨CycD.nrd xK, rfl⟩
  have map_e2_ab : ∀ {S : Type} [CommRing S] [Algebra ℚ S] [Algebra K S] [IsScalarTower ℚ K S]
      (φ : PK →ₐ[K] S) (e : E2 PK) (w : E2 S),
      E2.map (φ.restrictScalars ℚ).toRingHom e = w → φ e.a = w.a ∧ φ e.b = w.b :=
    fun _ _ _ h => ⟨congrArg E2.a h, congrArg E2.b h⟩
  obtain ⟨detK, hdetK⟩ : ∃ detK : PK, (sPosC sd PK xK).det = detK := ⟨_, rfl⟩
  have hu : detK = nxK.a + nxK.b * algebraMap K PK sd.s := by
    apply sub_eq_zero.mp; refine mvPoly_eq_zero_of_aeval _ fun v => ?_
    obtain ⟨y, hy⟩ : ∃ y : CycD K, CycD.coords K y = v :=
      ⟨(CycD.coords K).symm v, (CycD.coords K).apply_symm_apply v⟩
    rw [← hy]
    let ev : PK →ₐ[K] K := MvPolynomial.aeval (CycD.coords K y)
    have hn : E2.map (ev.restrictScalars ℚ).toRingHom nxK = CycD.nrd y := by
      rw [← hnxK, map_nrd, hxyK y]
    obtain ⟨hna, hnb⟩ := map_e2_ab ev nxK (CycD.nrd y) hn
    have hdet_ev : ev detK = (CycD.nrd y).a + (CycD.nrd y).b * sd.s := by
      rw [← hdetK, AlgHom.map_det, AlgHom.mapMatrix_apply, map_sP, hxyK y, sPos_K,
        sd.det_splitPos]; rfl
    change ev (detK - (nxK.a + nxK.b * algebraMap K PK sd.s)) = 0
    rw [map_sub, hdet_ev, map_add, map_mul, ev.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, hna, hnb, sub_self]
  let evR : PK →ₐ[K] R := MvPolynomial.aeval (CycD.coords R x)
  have hxR : CycD.map_func (evR.restrictScalars ℚ) xK = x :=
    (CycD.coords R).injective <| funext fun i => by
      rw [← map_coords (evR.restrictScalars ℚ), hxK]
      exact MvPolynomial.aeval_X _ i
  have h : evR (sPosC sd PK xK).det = evR (nxK.a + nxK.b * algebraMap K PK sd.s) := by
    rw [hdetK, hu]
  have hn : E2.map (evR.restrictScalars ℚ).toRingHom nxK = CycD.nrd x := by
    rw [← hnxK, map_nrd, hxR]
  obtain ⟨hna, hnb⟩ := map_e2_ab evR nxK (CycD.nrd x) hn
  have hd : evR (sPosC sd PK xK).det = (sPosC sd R x).det := by
    rw [AlgHom.map_det, AlgHom.mapMatrix_apply, map_sP, hxR]
  rwa [hd, map_add, map_mul, evR.commutes, hna, hnb] at h

lemma sPosC_retract {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K)
    (R : Type) [CommRing R] [Algebra ℚ R] [Algebra K R] [IsScalarTower ℚ K R]
    (x : CycD R) (hxt : x * CycD.tau x = 1) (hnrd : CycD.nrd x = 1) :
    (sPosC sd R x).det = 1 ∧ invSplitC sd R (sPosC sd R x) (sPosC sd R x).adjugate.transpose = x := by
  let sNeg : ∀ (S : Type) [CommRing S] [Algebra ℚ S] [Algebra K S], CycD S → Matrix (Fin 3) (Fin 3) S :=
    fun S _ _ _ y => Matrix.of fun r c =>
      ∑ i : Fin 18, algebraMap K S ((sd.splitNeg (basisD K i)) r c) * CycD.coords S y i
  have sPos_K : ∀ y : CycD K, sPosC sd K y = sd.splitPos y := fun y => by
    ext r c; conv_rhs => rw [← sum_coords_basisD y]
    have hs : sd.splitPos (∑ j, CycD.coords K y j • basisD K j) =
        ∑ j, CycD.coords K y j • sd.splitPos (basisD K j) := by
      change (sd.splitHom _).1 = _; rw [map_sum, Prod.fst_sum]
      exact Finset.sum_congr rfl fun j _ => sd.splitPos_smul _ _
    simp only [sPosC, Matrix.of_apply, hs, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
  have sNeg_K : ∀ y : CycD K, sNeg K y = sd.splitNeg y := fun y => by
    ext r c; conv_rhs => rw [← sum_coords_basisD y]
    have hs : sd.splitNeg (∑ j, CycD.coords K y j • basisD K j) =
        ∑ j, CycD.coords K y j • sd.splitNeg (basisD K j) := by
      change (sd.splitHom _).2 = _; rw [map_sum, Prod.snd_sum]
      exact Finset.sum_congr rfl fun j _ => congrArg Prod.snd (sd.splitHom.map_smul_of_tower _ _)
    simp only [sNeg, Matrix.of_apply, hs, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_comm]
  have map_sP : ∀ {R1 R2 : Type} [CommRing R1] [Algebra ℚ R1] [Algebra K R1] [IsScalarTower ℚ K R1]
      [CommRing R2] [Algebra ℚ R2] [Algebra K R2] [IsScalarTower ℚ K R2]
      (φ : R1 →ₐ[K] R2) (y : CycD R1),
      (sPosC sd R1 y).map φ = sPosC sd R2 (CycD.map_func (φ.restrictScalars ℚ) y) := by
    intro R1 R2 _ _ _ _ _ _ _ _ φ y; ext r c
    simp only [sPosC, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, φ.commutes]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (map_coords (φ.restrictScalars ℚ) y i)
  have map_sN : ∀ {R1 R2 : Type} [CommRing R1] [Algebra ℚ R1] [Algebra K R1] [IsScalarTower ℚ K R1]
      [CommRing R2] [Algebra ℚ R2] [Algebra K R2] [IsScalarTower ℚ K R2]
      (φ : R1 →ₐ[K] R2) (y : CycD R1),
      (sNeg R1 y).map φ = sNeg R2 (CycD.map_func (φ.restrictScalars ℚ) y) := by
    intro R1 R2 _ _ _ _ _ _ _ _ φ y; ext r c
    simp only [sNeg, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, φ.commutes]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (map_coords (φ.restrictScalars ℚ) y i)
  let PK := MvPolynomial (Fin 18) K
  let xK : CycD PK := (CycD.coords PK).symm MvPolynomial.X
  have hvan18 : ∀ p : PK, (∀ y : CycD K, MvPolynomial.aeval (CycD.coords K y) p = 0) → p = 0 :=
    fun p hp => mvPoly_eq_zero_of_aeval p fun v => by
      simpa only [LinearEquiv.apply_symm_apply] using hp ((CycD.coords K).symm v)
  let evR : PK →ₐ[K] R := MvPolynomial.aeval (CycD.coords R x)
  have hxR : CycD.map_func (evR.restrictScalars ℚ) xK = x := by
    apply (CycD.coords R).injective; funext i
    rw [← map_coords (evR.restrictScalars ℚ), LinearEquiv.apply_symm_apply]
    exact MvPolynomial.aeval_X _ i
  have hxyK : ∀ y : CycD K,
      CycD.map_func ((MvPolynomial.aeval (CycD.coords K y) : PK →ₐ[K] K).restrictScalars ℚ) xK = y :=
    fun y => (CycD.coords K).injective <| funext fun j => by
      rw [← map_coords, LinearEquiv.apply_symm_apply]; exact MvPolynomial.aeval_X _ j
  have hli : invSplitC sd R (sPosC sd R x) (sNeg R x) = x := by
    have hu : invSplitC sd PK (sPosC sd PK xK) (sNeg PK xK) = xK := by
      apply (CycD.coords PK).injective; funext i; apply sub_eq_zero.mp; apply hvan18; intro y
      let ev : PK →ₐ[K] K := MvPolynomial.aeval (CycD.coords K y)
      change ev _ = 0; rw [map_sub]
      change (ev.restrictScalars ℚ) _ - (ev.restrictScalars ℚ) _ = 0
      rw [map_coords, map_coords, map_invSplitC, map_sP, map_sN, hxyK y, sPos_K, sNeg_K,
        invSplitC_K, show (sd.splitPos y, sd.splitNeg y) = sd.splitEquiv y from rfl,
        sd.splitEquiv.symm_apply_apply, sub_self]
    simpa only [map_invSplitC, map_sP, map_sN, hxR] using
      congrArg (CycD.map_func (evR.restrictScalars ℚ)) hu
  have hdetP : (sPosC sd R x).det = (CycD.nrd x).a + (CycD.nrd x).b * algebraMap K R sd.s := sPosC_det sd R x
  have hprodP : sPosC sd R x * (sNeg R x).transpose = sPosC sd R (x * CycD.tau x) := by
    have hu : sPosC sd PK xK * (sNeg PK xK).transpose = sPosC sd PK (xK * CycD.tau xK) := by
      refine Matrix.ext fun r c => sub_eq_zero.mp (hvan18 _ fun y => ?_)
      let ev : PK →ₐ[K] K := MvPolynomial.aeval (CycD.coords K y)
      have h1 : ev ((sPosC sd PK xK * (sNeg PK xK).transpose) r c) =
          (sd.splitPos y * (sd.splitNeg y).transpose) r c := by
        change ((sPosC sd PK xK * (sNeg PK xK).transpose).map ev) r c = _
        rw [Matrix.map_mul, map_sP, Matrix.transpose_map, map_sN, hxyK y, sPos_K, sNeg_K]
      have h2 : ev ((sPosC sd PK (xK * CycD.tau xK)) r c) = sd.splitPos (y * CycD.tau y) r c := by
        change ((sPosC sd PK (xK * CycD.tau xK)).map ev) r c = _
        rw [map_sP, map_mul, map_tau, hxyK y, sPos_K]
      rw [map_sub, h1, h2, ← sd.splitPos_tau]
      have hpm : sd.splitPos (y * CycD.tau y) = sd.splitPos y * sd.splitPos (CycD.tau y) :=
        congrArg Prod.fst (map_mul sd.splitHom y (CycD.tau y))
      rw [hpm, sub_self]
    ext r c
    have h1 : evR ((sPosC sd PK xK * (sNeg PK xK).transpose) r c) =
        (sPosC sd R x * (sNeg R x).transpose) r c := by
      change ((sPosC sd PK xK * (sNeg PK xK).transpose).map evR) r c = _
      rw [Matrix.map_mul, map_sP, Matrix.transpose_map, map_sN, hxR]
    have h2 : evR ((sPosC sd PK (xK * CycD.tau xK)) r c) = sPosC sd R (x * CycD.tau x) r c := by
      change ((sPosC sd PK (xK * CycD.tau xK)).map evR) r c = _
      rw [map_sP, map_mul, map_tau, hxR]
    exact h1.symm.trans ((congrArg evR (congrFun (congrFun hu r) c)).trans h2)
  have hsP1 : sPosC sd R 1 = 1 := by
    have h := map_sP (Algebra.ofId K R) (1 : CycD K)
    rw [map_one, sPos_K, show sd.splitPos 1 = 1 from congrArg Prod.fst sd.splitHom.map_one] at h
    rw [← h]; ext r c; by_cases hrc : r = c <;> simp [hrc, Matrix.one_apply]
  have hd1 : (sPosC sd R x).det = 1 := by rw [hdetP, hnrd]; simp
  have hp1 : sPosC sd R x * (sNeg R x).transpose = 1 := by rw [hprodP, hxt, hsP1]
  have hneg : sNeg R x = (sPosC sd R x).adjugate.transpose := by
    have h : (sNeg R x).transpose = (sPosC sd R x).adjugate :=
      calc (sNeg R x).transpose
          = ((sPosC sd R x).adjugate * sPosC sd R x) * (sNeg R x).transpose := by
            rw [Matrix.adjugate_mul, hd1, one_smul, Matrix.one_mul]
        _ = (sPosC sd R x).adjugate := by rw [Matrix.mul_assoc, hp1, Matrix.mul_one]
    simpa using congrArg Matrix.transpose h
  exact ⟨hd1, by rwa [← hneg]⟩

theorem G18_isConnected : G18.IsConnected := by
  let K := AlgebraicClosure ℚ
  obtain ⟨sd⟩ : Nonempty (SplitData (AlgebraicClosure ℚ)) := ⟨splitDataAlgClosure⟩
  let IK : Ideal (P18 K) := Ideal.map (MvPolynomial.map (algebraMap ℚ K)) G18.ideal
  let P3 := MvPolynomial (Fin 3 × Fin 3) K
  let X3 : Matrix (Fin 3) (Fin 3) P3 := Matrix.of fun i j => MvPolynomial.X (i, j)
  let J3 : Ideal P3 := Ideal.span {X3.det - 1}
  have hJ3_prime : J3.IsPrime :=
    (Ideal.span_singleton_prime (det3_sub_one_irreducible K).ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (det3_sub_one_irreducible K))
  have : IsDomain (P3 ⧸ J3) := (Ideal.Quotient.isDomain_iff_prime J3).mpr hJ3_prime
  let M3bar : Matrix (Fin 3) (Fin 3) (P3 ⧸ J3) := X3.map (Ideal.Quotient.mk J3)
  have hM3_det : M3bar.det = 1 := by
    have hd : (Ideal.Quotient.mk J3) X3.det = M3bar.det :=
      RingHom.map_det (Ideal.Quotient.mk J3) X3
    have h0 : (Ideal.Quotient.mk J3) (X3.det - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_sub, map_one, hd] at h0; exact sub_eq_zero.mp h0
  let A0 : Matrix (Fin 18) (Fin 18) (P3 ⧸ J3) :=
    leftReg (P3 ⧸ J3) (invSplitC sd (P3 ⧸ J3) M3bar M3bar.adjugate.transpose)
  let Φ : P18 K →ₐ[K] (P3 ⧸ J3) := MvPolynomial.aeval fun ij => A0 ij.1 ij.2
  have hA0_mem : A0 ∈ G18.points (P3 ⧸ J3) :=
    (mem_G18_points A0).mpr ⟨_, rfl, invSplitC_su sd (P3 ⧸ J3) M3bar hM3_det⟩
  have hIK_le : IK ≤ RingHom.ker Φ.toRingHom :=
    Ideal.map_le_iff_le_comap.mpr fun p hp => by
      change Φ (MvPolynomial.map (algebraMap ℚ K) p) = 0
      rw [MvPolynomial.aeval_map_algebraMap]; exact hA0_mem p hp
  let Φbar : (P18 K ⧸ IK) →ₐ[K] (P3 ⧸ J3) := Ideal.Quotient.liftₐ IK Φ hIK_le
  let Q18 := P18 K ⧸ IK
  let A18 : Matrix (Fin 18) (Fin 18) Q18 :=
    Matrix.of fun i j => Ideal.Quotient.mk IK (MvPolynomial.X (i, j))
  have hA18_mem : A18 ∈ G18.points Q18 := fun p hp => by
    have hev : ∀ r : P18 ℚ, MvPolynomial.aeval (fun ij : Fin 18 × Fin 18 => A18 ij.1 ij.2) r =
        Ideal.Quotient.mk IK (MvPolynomial.map (algebraMap ℚ K) r) := fun r => by
      induction r using MvPolynomial.induction_on with
      | C q =>
        rw [MvPolynomial.aeval_C, MvPolynomial.map_C,
          IsScalarTower.algebraMap_apply ℚ K Q18 q]; rfl
      | add u v hu hv =>
        rw [map_add, map_add (MvPolynomial.map (algebraMap ℚ K)),
          map_add (Ideal.Quotient.mk IK), hu, hv]
      | mul_X u ij hu =>
        rw [map_mul, map_mul (MvPolynomial.map (algebraMap ℚ K)),
          map_mul (Ideal.Quotient.mk IK), hu, MvPolynomial.aeval_X, MvPolynomial.map_X]; rfl
    rw [hev p, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_map_of_mem _ hp
  obtain ⟨x18, hx18_eq, hx18_t, hx18_n⟩ := (mem_G18_points A18).mp hA18_mem
  obtain ⟨hsP_det, hsP_ret⟩ := sPosC_retract sd Q18 x18 hx18_t hx18_n
  let Ψ : P3 →ₐ[K] Q18 := MvPolynomial.aeval fun ij => (sPosC sd Q18 x18) ij.1 ij.2
  have hJ3_le : J3 ≤ RingHom.ker Ψ.toRingHom := Ideal.span_le.mpr (by
    rintro _ rfl; change Ψ (X3.det - 1) = 0
    have hX : X3.map Ψ = sPosC sd Q18 x18 := Matrix.ext fun i j => MvPolynomial.aeval_X _ (i, j)
    rw [map_sub, map_one, AlgHom.map_det, AlgHom.mapMatrix_apply, hX, hsP_det, sub_self])
  let Ψbar : (P3 ⧸ J3) →ₐ[K] Q18 := Ideal.Quotient.liftₐ J3 Ψ hJ3_le
  have hM3_Ψ : M3bar.map Ψbar = sPosC sd Q18 x18 :=
    Matrix.ext fun i j => MvPolynomial.aeval_X _ (i, j)
  have hA0_Ψ : A0.map Ψbar = A18 := by
    have h1 := map_leftReg (Ψbar.restrictScalars ℚ) (invSplitC sd (P3 ⧸ J3) M3bar M3bar.adjugate.transpose)
    have hadj : M3bar.adjugate.transpose.map Ψbar = (sPosC sd Q18 x18).adjugate.transpose := by
      rw [Matrix.transpose_map]
      have h0 : M3bar.adjugate.map Ψbar = (M3bar.map Ψbar).adjugate :=
        Matrix.ext fun i j => congrFun (congrFun (RingHom.map_adjugate Ψbar.toRingHom M3bar) i) j
      exact congrArg Matrix.transpose (h0.trans (congrArg Matrix.adjugate hM3_Ψ))
    change (leftReg (P3 ⧸ J3) _).map (Ψbar.restrictScalars ℚ) = A18
    rw [h1, map_invSplitC sd Ψbar, hM3_Ψ, hadj, hsP_ret, hx18_eq]
  have hker_le : RingHom.ker Φ.toRingHom ≤ IK := fun p hp => by
    have hq : ∀ r : P18 K, Ideal.Quotient.mk IK r = Ψbar (Φbar (Ideal.Quotient.mk IK r)) := fun r => by
      induction r using MvPolynomial.induction_on with
      | C c =>
        have hc : Ideal.Quotient.mk IK (MvPolynomial.C c) = algebraMap K Q18 c := rfl
        rw [hc, AlgHom.commutes, AlgHom.commutes]
      | add u v hu hv =>
        rw [map_add (Ideal.Quotient.mk IK), map_add Φbar, map_add Ψbar, ← hu, ← hv]
      | mul_X u ij hu =>
        rw [map_mul (Ideal.Quotient.mk IK), map_mul Φbar, map_mul Ψbar, ← hu]; congr 1
        have hfx : Φbar (Ideal.Quotient.mk IK (MvPolynomial.X ij)) = A0 ij.1 ij.2 :=
          MvPolynomial.aeval_X _ ij
        rw [hfx]; exact (congrFun (congrFun hA0_Ψ ij.1) ij.2).symm
    have h0 : Φbar (Ideal.Quotient.mk IK p) = 0 := hp
    rw [← Ideal.Quotient.eq_zero_iff_mem, hq p, h0, map_zero]
  change IK.IsPrime
  rw [le_antisymm hIK_le hker_le]
  exact RingHom.ker_isPrime Φ.toRingHom

noncomputable def sl3Basis (K : Type) [Field K] :
    Module.Basis (Fin 8) K (LieAlgebra.SpecialLinear.sl (Fin 3) K) := by
  have hmem : ∀ M : Matrix (Fin 3) (Fin 3) K,
      M.trace = 0 → M ∈ LieAlgebra.SpecialLinear.sl (Fin 3) K := fun _ h => h
  let vec : Fin 8 → LieAlgebra.SpecialLinear.sl (Fin 3) K :=
    ![⟨Matrix.single 0 1 1, hmem _ (by simp [Matrix.trace])⟩,
      ⟨Matrix.single 0 2 1, hmem _ (by simp [Matrix.trace])⟩,
      ⟨Matrix.single 1 2 1, hmem _ (by simp [Matrix.trace])⟩,
      ⟨Matrix.single 0 0 1 - Matrix.single 2 2 1,
        hmem _ (by simp [Matrix.trace, Fin.sum_univ_three])⟩,
      ⟨Matrix.single 1 1 1 - Matrix.single 2 2 1,
        hmem _ (by simp [Matrix.trace, Fin.sum_univ_three])⟩,
      ⟨Matrix.single 1 0 1, hmem _ (by simp [Matrix.trace])⟩,
      ⟨Matrix.single 2 1 1, hmem _ (by simp [Matrix.trace])⟩,
      ⟨Matrix.single 2 0 1, hmem _ (by simp [Matrix.trace])⟩]
  refine Module.Basis.ofEquivFun
    { toFun := fun M => ![M.1 0 1, M.1 0 2, M.1 1 2, M.1 0 0, M.1 1 1, M.1 1 0, M.1 2 1, M.1 2 0]
      invFun := fun c => ∑ k : Fin 8, c k • vec k
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl
      left_inv := fun M => by
        have htr : M.1 0 0 + M.1 1 1 + M.1 2 2 = 0 := by
          have h0 : M.1.trace = 0 := M.2; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h0; exact h0
        apply Subtype.ext; ext i j
        simp only [Fin.sum_univ_eight, Fin.isValue,
          vec,
          Matrix.cons_val_zero
          ]
        fin_cases i <;> fin_cases j <;> simp; linear_combination -htr
      right_inv := fun c => by ext k; fin_cases k <;> simp [vec, Fin.sum_univ_eight, Matrix.single] }

lemma sl3Basis_val (K : Type) [Field K] (t : Fin 8) :
    (sl3Basis K t).1 =
      (![Matrix.single 0 1 1, Matrix.single 0 2 1, Matrix.single 1 2 1,
        Matrix.single 0 0 1 - Matrix.single 2 2 1, Matrix.single 1 1 1 - Matrix.single 2 2 1,
        Matrix.single 1 0 1, Matrix.single 2 1 1, Matrix.single 2 0 1] :
          Fin 8 → Matrix (Fin 3) (Fin 3) K) t := by
  fin_cases t <;> simp [sl3Basis, Fin.sum_univ_eight]

lemma finrank_sl3 (K : Type) [Field K] :
    Module.finrank K (LieAlgebra.SpecialLinear.sl (Fin 3) K) = 8 := by
  rw [Module.finrank_eq_card_basis (sl3Basis K), Fintype.card_fin]

lemma sl3_isSimple (K : Type) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 3) K) := by
  have h2 : (2 : K) ≠ 0 := (by norm_num : (2 : K) ≠ 0)
  have h3 : (3 : K) ≠ 0 := by norm_num
  let mkE : (i j : Fin 3) → i ≠ j → LieAlgebra.SpecialLinear.sl (Fin 3) K := fun i j hij =>
    ⟨Matrix.single i j 1, by
      change (Matrix.single i j (1 : K)).trace = 0; simp [Matrix.trace, Matrix.diag, Matrix.single]
      fin_cases i <;> fin_cases j <;> simp_all⟩
  let mkH : (i j : Fin 3) → LieAlgebra.SpecialLinear.sl (Fin 3) K := fun i j =>
    ⟨Matrix.single i i 1 - Matrix.single j j 1, by
      change (Matrix.single i i (1 : K) - Matrix.single j j 1).trace = 0; simp [Matrix.trace, Matrix.diag, Matrix.single]⟩
  have hbr : ∀ x y : LieAlgebra.SpecialLinear.sl (Fin 3) K, (⁅x, y⁆).1 = x.1 * y.1 - y.1 * x.1 :=
    fun _ _ => rfl
  have top_of_E : ∀ (I : LieIdeal K (LieAlgebra.SpecialLinear.sl (Fin 3) K))
      (i j : Fin 3) (hij : i ≠ j), mkE i j hij ∈ I → I = ⊤ := by
    intro I i j hij hmem
    have step : ∀ (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c),
        mkE a b hab ∈ I → mkE a c hac ∈ I ∧ mkE c b hbc.symm ∈ I := by
      intro a b c hab hbc hac h
      have h1 : ⁅mkE b c hbc, mkE a b hab⁆ = -mkE a c hac := by
        apply Subtype.ext; rw [hbr]
        change Matrix.single b c 1 * Matrix.single a b 1 -
          Matrix.single a b 1 * Matrix.single b c 1 = -Matrix.single a c 1
        ext r s; simp [Matrix.single_apply, hac.symm]
      have h2' : ⁅mkE c a hac.symm, mkE a b hab⁆ = mkE c b hbc.symm := by
        apply Subtype.ext; rw [hbr]
        change Matrix.single c a 1 * Matrix.single a b 1 -
          Matrix.single a b 1 * Matrix.single c a 1 = Matrix.single c b 1
        ext r s; simp [Matrix.single_apply, hbc]
      have m1 : -mkE a c hac ∈ I := by rw [← h1]; exact I.lie_mem h
      have m2 : mkE c b hbc.symm ∈ I := by rw [← h2']; exact I.lie_mem h
      exact ⟨by simpa using I.neg_mem m1, m2⟩
    have allE : ∀ (a b : Fin 3) (hab : a ≠ b), mkE a b hab ∈ I := by
      obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j <;> (try contradiction)
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
      have hik := (step i j k hij hkj.symm hki.symm hmem).1
      have hkj' := (step i j k hij hkj.symm hki.symm hmem).2
      have hjk := (step i k j hki.symm hkj hij hik).2
      have hji := (step j k i hkj.symm hki hij.symm hjk).1
      have hki' := (step k j i hkj hij.symm hki hkj').1
      intro a b hab
      by_cases hai : a = i
      · subst hai
        have : b = j ∨ b = k := by omega
        rcases this with rfl | rfl; exact hmem; exact hik
      · by_cases haj : a = j
        · subst haj
          have : b = i ∨ b = k := by omega
          rcases this with rfl | rfl; exact hji; exact hjk
        · have hak : a = k := by omega
          subst hak
          have : b = i ∨ b = j := by omega
          rcases this with rfl | rfl; exact hki'; exact hkj'
    have hH02 : mkH 0 2 ∈ I := by
      have : ⁅mkE 0 2 (by decide), mkE 2 0 (by decide)⁆ = mkH 0 2 := by
        apply Subtype.ext; rw [hbr]; ext r s; fin_cases r <;> fin_cases s <;>
          simp [mkE, mkH, Matrix.mul_apply, Matrix.single]
      rw [← this]; exact I.lie_mem (allE 2 0 (by decide))
    have hH12 : mkH 1 2 ∈ I := by
      have : ⁅mkE 1 2 (by decide), mkE 2 1 (by decide)⁆ = mkH 1 2 := by
        apply Subtype.ext; rw [hbr]; ext r s; fin_cases r <;> fin_cases s <;>
          simp [mkE, mkH, Matrix.mul_apply, Matrix.single]
      rw [← this]; exact I.lie_mem (allE 2 1 (by decide))
    rw [eq_top_iff]; intro M _; rw [← (sl3Basis K).sum_repr M]
    refine I.sum_mem fun t _ => I.smul_mem _ ?_
    have hmem_eq : ∀ {u v : LieAlgebra.SpecialLinear.sl (Fin 3) K},
        u.1 = v.1 → u ∈ I → v ∈ I := fun h hu => Subtype.ext h ▸ hu
    fin_cases t
    · exact hmem_eq (by simp [sl3Basis, mkE]) (allE 0 1 (by decide))
    · exact hmem_eq (by simp [sl3Basis, mkE]) (allE 0 2 (by decide))
    · exact hmem_eq (by simp [sl3Basis, mkE]) (allE 1 2 (by decide))
    · exact hmem_eq (by simp [sl3Basis, mkH]) hH02
    · exact hmem_eq (by simp [sl3Basis, mkH]) hH12
    · exact hmem_eq (by simp [sl3Basis, mkE]) (allE 1 0 (by decide))
    · exact hmem_eq (by simp [sl3Basis, mkE]) (allE 2 1 (by decide))
    · exact hmem_eq (by simp [sl3Basis, mkE]) (allE 2 0 (by decide))
  have extract_off : ∀ (I : LieIdeal K (LieAlgebra.SpecialLinear.sl (Fin 3) K))
      (M : LieAlgebra.SpecialLinear.sl (Fin 3) K), M ∈ I →
      ∀ (i j : Fin 3) (hij : i ≠ j), M.1 i j ≠ 0 → I = ⊤ := by
    intro I M hM i j hij hne
    have hid : ⁅mkE j i hij.symm, ⁅mkE j i hij.symm, M⁆⁆ = (-2 * M.1 i j) • mkE j i hij.symm := by
      have he2 : (Matrix.single j i (1 : K)) * Matrix.single j i 1 = 0 := by
        ext r s; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h : i = t
        · subst h; simp [hij.symm]
        · simp [h]
      have heme : (Matrix.single j i (1 : K)) * M.1 * Matrix.single j i 1 =
          M.1 i j • Matrix.single j i 1 := by
        ext r s; simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        by_cases h1 : j = r <;> by_cases h2' : i = s <;> simp [h1, h2']
      apply Subtype.ext; rw [hbr, hbr]
      change Matrix.single j i 1 * (Matrix.single j i 1 * M.1 - M.1 * Matrix.single j i 1) -
        (Matrix.single j i 1 * M.1 - M.1 * Matrix.single j i 1) * Matrix.single j i 1 =
        (-2 * M.1 i j) • Matrix.single j i 1
      simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, he2, Matrix.zero_mul, heme]
      rw [Matrix.mul_assoc M.1, he2, Matrix.mul_zero]
      ext r s; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases h1 : j = r <;> by_cases h2' : i = s <;> (simp [h1, h2']; try ring)
    have hmem : (-2 * M.1 i j) • mkE j i hij.symm ∈ I := hid ▸ I.lie_mem (I.lie_mem hM)
    have hc : -2 * M.1 i j ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hne
    have hE : mkE j i hij.symm ∈ I := by
      have h0 := I.smul_mem (-2 * M.1 i j)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h0
    exact top_of_E I j i hij.symm hE
  have : Nontrivial (LieIdeal K (LieAlgebra.SpecialLinear.sl (Fin 3) K)) :=
    ⟨⟨⊥, ⊤, fun h => (one_ne_zero (α := K)) <| by
      have hm : mkE 0 1 (by decide) ∈ (⊥ : LieIdeal K (LieAlgebra.SpecialLinear.sl (Fin 3) K)) :=
        h.symm ▸ trivial
      have hz : mkE 0 1 (by decide) = 0 := (LieSubmodule.mem_bot _).mp hm
      simpa [mkE] using congrFun (congrFun (congrArg Subtype.val hz) 0) 1⟩⟩
  refine { non_abelian := fun hab => (one_ne_zero (α := K)) <| by
             let _ := hab
             have h1 : ⁅mkE 0 1 (by decide), mkE 1 2 (by decide)⁆ = 0 := LieModule.IsTrivial.trivial _ _
             have h2 := congrFun (congrFun (congrArg Subtype.val h1) 0) 2
             change ((Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : K)) *
                 (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : K)) -
               (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : K)) *
                 (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : K))) 0 2 = 0 at h2
             simp at h2
           eq_bot_or_eq_top := fun I => ?_ }
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨M, hMI, hM0⟩ : ∃ M ∈ I, M ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun x hx => h x hx)
    by_cases hoff : ∃ i j : Fin 3, i ≠ j ∧ M.1 i j ≠ 0
    · obtain ⟨i, j, hij, hne⟩ := hoff; exact extract_off I M hMI i j hij hne
    · push Not at hoff
      have hdiff : ∃ i j : Fin 3, i ≠ j ∧ M.1 i i ≠ M.1 j j := by
        by_contra hall; push Not at hall
        have h01 := hall 0 1 (by decide); have h02 := hall 0 2 (by decide)
        have htr : M.1 0 0 + M.1 1 1 + M.1 2 2 = 0 := by
          have h0 : M.1.trace = 0 := M.2; simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h0; exact h0
        have h00 : M.1 0 0 = 0 :=
          (mul_eq_zero.mp (show (3 : K) * M.1 0 0 = 0 by linear_combination htr + h01 + h02)).resolve_left h3
        refine hM0 (Subtype.ext (Matrix.ext fun r s => ?_))
        by_cases hrs : r = s
        · subst hrs; fin_cases r
          · exact h00
          · exact h01.symm.trans h00
          · exact h02.symm.trans h00
        · exact hoff r s hrs
      obtain ⟨i, j, hij, hne⟩ := hdiff
      have hNij : (⁅mkE i j hij, M⁆).1 i j = M.1 j j - M.1 i i := by
        rw [hbr]; fin_cases i <;> fin_cases j <;> (try contradiction) <;>
          simp [mkE, Matrix.mul_apply, Matrix.single]
      exact extract_off I _ (I.lie_mem hMI) i j hij (by rw [hNij]; exact sub_ne_zero.mpr hne.symm)

lemma tau_finset_sum {F ι : Type} [Field F] [Algebra ℚ F] (s : Finset ι) (f : ι → CycD F) :
    CycD.tau (∑ i ∈ s, f i) = ∑ i ∈ s, CycD.tau (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, CycD.tau_add, ih, Finset.sum_insert ha]

lemma su_decomp_over_Q {K : Type} [Field K] [Algebra ℚ K]
    (bK : Module.Basis (Module.Basis.ofVectorSpaceIndex ℚ K) ℚ K)
    {z : CycD K} (hzt : z + CycD.tau z = 0) (hzn : CycD.trd z = 0)
    (α : Module.Basis.ofVectorSpaceIndex ℚ K) :
    let x := (CycD.coords ℚ).symm fun i => bK.repr (CycD.coords K z i) α
    x + CycD.tau x = 0 ∧ CycD.trd x = 0 := by
  intro x
  have hlin : ∀ (F : Type) [Field F] [Algebra ℚ F] (y : CycD F) (j : Fin 18),
      CycD.coords F (y + CycD.tau y) j =
        ∑ i : Fin 18, algebraMap ℚ F (CycD.coords ℚ (basisD ℚ i + CycD.tau (basisD ℚ i)) j) *
          CycD.coords F y i := by
    intro F _ _ y j
    conv_lhs => rw [← sum_coords_basisD y]
    rw [tau_finset_sum, ← Finset.sum_add_distrib, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CycD.tau_smul, ← smul_add, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
      show algebraMap ℚ F _ = (Algebra.ofId ℚ F) _ from rfl,
      map_coords]; simp only [map_add, map_tau, map_basisD]
  refine ⟨(CycD.coords ℚ).injective (funext fun j => ?_), E2.ext ?_ ?_⟩
  · have h0 := congrArg (fun c => bK.repr c α)
      ((hlin K z j).symm.trans (by rw [hzt, map_zero, Pi.zero_apply]))
    simp only [map_zero, Finsupp.zero_apply, map_sum, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    rw [hlin ℚ x j]; simpa [x] using h0
  · have h3a : ∀ R [CommRing R], (3 : E2 R).a = 3 := fun _ _ => rfl
    have h3b : ∀ R [CommRing R], (3 : E2 R).b = 0 := fun _ _ => rfl
    have h5a : ∀ R [CommRing R], (5 : E2 R).a = 5 := fun _ _ => rfl
    have h5b : ∀ R [CommRing R], (5 : E2 R).b = 0 := fun _ _ => rfl
    have h0 := congrArg (fun c => bK.repr c α) (congrArg E2.a hzn)
    have htrK : (CycD.trd z).a =
        (3 : ℚ) • CycD.coords K z 0 - CycD.coords K z 2 + (5 : ℚ) • CycD.coords K z 4 := by
      simp [CycD.trd, K3.tr, CycD.coords, h3a, h3b, h5a, h5b, Algebra.smul_def]
    rw [htrK] at h0
    simp only [map_add, map_sub, map_smul, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E2.zero_c, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h0
    simpa [CycD.trd, K3.tr, x, CycD.coords, h3a, h3b, h5a, h5b] using h0
  · have h3a : ∀ R [CommRing R], (3 : E2 R).a = 3 := fun _ _ => rfl
    have h3b : ∀ R [CommRing R], (3 : E2 R).b = 0 := fun _ _ => rfl
    have h5a : ∀ R [CommRing R], (5 : E2 R).a = 5 := fun _ _ => rfl
    have h5b : ∀ R [CommRing R], (5 : E2 R).b = 0 := fun _ _ => rfl
    have h0 := congrArg (fun c => bK.repr c α) (congrArg E2.b hzn)
    have htrK : (CycD.trd z).b =
        (3 : ℚ) • CycD.coords K z 1 - CycD.coords K z 3 + (5 : ℚ) • CycD.coords K z 5 := by
      simp [CycD.trd, K3.tr, CycD.coords, h3a, h3b, h5a, h5b, Algebra.smul_def]
    rw [htrK] at h0
    simp only [map_add, map_sub, map_smul, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E2.zero_c, map_zero,
      Finsupp.coe_zero, Pi.zero_apply] at h0
    simpa [CycD.trd, K3.tr, x, CycD.coords, h3a, h3b, h5a, h5b] using h0

lemma lieSimple_of_equiv {K L1 L2 : Type} [Field K] [LieRing L1] [LieAlgebra K L1]
    [LieRing L2] [LieAlgebra K L2] (e : L1 ≃ₗ⁅K⁆ L2) (hS : LieAlgebra.IsSimple K L2) :
    LieAlgebra.IsSimple K L1 where
  non_abelian hab := hS.non_abelian ⟨fun a b => by
    let _ := hab
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, ← e.map_lie,
      LieModule.IsTrivial.trivial, map_zero]⟩
  eq_bot_or_eq_top I := by
    let J : LieIdeal K L2 :=
      { carrier := {y | e.symm y ∈ I}
        add_mem' := fun ha hb => by change e.symm _ ∈ I; rw [map_add]; exact I.add_mem ha hb
        zero_mem' := by change e.symm 0 ∈ I; rw [map_zero]; exact I.zero_mem
        smul_mem' := fun c _ ha => by change e.symm _ ∈ I; rw [map_smul]; exact I.smul_mem c ha
        lie_mem := fun {z w} hw => by
          change e.symm ⁅z, w⁆ ∈ I; rw [e.symm.map_lie]; exact I.lie_mem hw }
    rcases hS.eq_bot_or_eq_top J with hb | ht
    · left; rw [eq_bot_iff]; intro x hx
      have hmem : e x ∈ J := by change e.symm (e x) ∈ I; rwa [e.symm_apply_apply]
      rw [hb] at hmem; have h0 : e x = 0 := hmem; exact e.injective (h0.trans e.map_zero.symm)
    · right; rw [eq_top_iff]; intro x _
      have hmem : e x ∈ J := ht.symm ▸ trivial
      change e.symm (e x) ∈ I at hmem; rwa [e.symm_apply_apply] at hmem

lemma trd_ab {R : Type} [CommRing R] (y : CycD R) :
    (CycD.trd y).a = 3 * y.d0.c0.a - y.d0.c1.a + 5 * y.d0.c2.a ∧
    (CycD.trd y).b = 3 * y.d0.c0.b - y.d0.c1.b + 5 * y.d0.c2.b := by
  have h3 : (3 : E2 R) = ⟨3, 0⟩ := rfl
  have h5 : (5 : E2 R) = ⟨5, 0⟩ := rfl
  exact ⟨by change (3 * y.d0.c0 - y.d0.c1 + 5 * y.d0.c2).a = _
            rw [h3, h5]; simp only [E2.add_c, E2.sub_c, E2.mul_c]; ring,
         by change (3 * y.d0.c0 - y.d0.c1 + 5 * y.d0.c2).b = _
            rw [h3, h5]; simp only [E2.add_c, E2.sub_c, E2.mul_c]; ring⟩

lemma map_trd_zero {K : Type} [Field K] [Algebra ℚ K] (φ : ℚ →ₐ[ℚ] K)
    {x : CycD ℚ} (htr : CycD.trd x = 0) : CycD.trd (CycD.map_func φ x) = 0 := by
  have m1 : ∀ a b c : ℚ, 3 * a - b + 5 * c = 0 → 3 * φ a - φ b + 5 * φ c = 0 := fun a b c h => by
    have h0 := congrArg φ h
    rw [map_zero, map_add, map_sub, map_mul, map_mul, map_ofNat, map_ofNat] at h0; exact h0
  exact E2.ext
    ((trd_ab _).1.trans (m1 _ _ _ ((trd_ab x).1.symm.trans (congrArg E2.a htr))))
    ((trd_ab _).2.trans (m1 _ _ _ ((trd_ab x).2.symm.trans (congrArg E2.b htr))))

lemma mapQ_mem_lie (K : Type) [Field K] [Algebra ℚ K]
    (X : Matrix (Fin 18) (Fin 18) ℚ) (hX : X ∈ G18.lieAlgebra ℚ) :
    X.map (algebraMap ℚ K) ∈ G18.lieAlgebra K := by
  rw [G18_lieAlgebra_eq] at hX ⊢
  obtain ⟨x, hx, hxt, htr⟩ := hX
  let φ : ℚ →ₐ[ℚ] K := Algebra.ofId ℚ K
  have hml : X.map (algebraMap ℚ K) = leftReg K (CycD.map_func φ x) := by
    rw [hx]; exact map_leftReg φ x
  exact ⟨CycD.map_func φ x, hml,
    by rw [← map_tau, ← map_add, hxt, map_zero], map_trd_zero φ htr⟩

lemma G18_lie_span_top (K : Type) [Field K] [Algebra ℚ K] (Z : G18.lieAlgebra K) :
    Z ∈ Submodule.span K (Set.range (fun X : G18.lieAlgebra ℚ =>
      (⟨X.1.map (algebraMap ℚ K), mapQ_mem_lie K X.1 X.2⟩ : G18.lieAlgebra K))) := by
  classical
  let bK := Module.Basis.ofVectorSpace ℚ K
  let emb : G18.lieAlgebra ℚ → G18.lieAlgebra K := fun X =>
    ⟨X.1.map (algebraMap ℚ K), mapQ_mem_lie K X.1 X.2⟩
  obtain ⟨z, hz, hzt, hzn⟩ : Z.1 ∈ suLieSubalg K := by rw [← G18_lieAlgebra_eq]; exact Z.2
  obtain ⟨cz, hcz⟩ : ∃ cz : Fin 18 → K, CycD.coords K z = cz := ⟨_, rfl⟩
  obtain ⟨supp, hsupp⟩ : ∃ supp : Finset _,
      ∀ (i : Fin 18) ⦃α⦄, α ∈ (bK.repr (cz i)).support → α ∈ supp :=
    ⟨Finset.univ.biUnion fun i : Fin 18 => (bK.repr (cz i)).support,
     fun i _ hα => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hα⟩⟩
  have hdec := su_decomp_over_Q bK hzt hzn
  obtain ⟨xα, hxα, hα_su⟩ : ∃ xα : _ → CycD ℚ,
      (∀ α, CycD.coords ℚ (xα α) = fun i => bK.repr (cz i) α) ∧
      (∀ α, xα α + CycD.tau (xα α) = 0 ∧ CycD.trd (xα α) = 0) :=
    ⟨fun α => (CycD.coords ℚ).symm fun i => bK.repr (cz i) α,
     fun α => (CycD.coords ℚ).apply_symm_apply _, by simpa only [hcz] using hdec⟩
  let Yα : ∀ α, G18.lieAlgebra ℚ := fun α =>
    ⟨leftReg ℚ (xα α), by rw [G18_lieAlgebra_eq]; exact ⟨xα α, rfl, hα_su α⟩⟩
  have hzeq : z = ∑ α ∈ supp, bK α • CycD.map_func (Algebra.ofId ℚ K) (xα α) := by
    apply (CycD.coords K).injective; funext i
    rw [hcz, map_sum, Finset.sum_apply]
    have hterm : ∀ α, CycD.coords K (bK α • CycD.map_func (Algebra.ofId ℚ K) (xα α)) i =
        (bK.repr (cz i) α) • bK α := fun α => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, ← map_coords, hxα α, Algebra.smul_def, mul_comm]; rfl
    simp only [hterm]
    have hrepr : cz i = (bK.repr (cz i)).sum (fun α q => q • bK α) := by
      simpa only [Finsupp.linearCombination_apply] using (bK.linearCombination_repr (cz i)).symm
    conv_lhs => rw [hrepr]
    rw [Finsupp.sum]
    exact Finset.sum_subset (fun α hα => hsupp i hα)
      (fun α _ hα => by rw [Finsupp.notMem_support_iff.mp hα, zero_smul])
  have hval_emb : ∀ α, (bK α • emb (Yα α)).1 =
      leftReg K (bK α • CycD.map_func (Algebra.ofId ℚ K) (xα α)) := fun α => by
    have h1 : (emb (Yα α)).1 = leftReg K (CycD.map_func (Algebra.ofId ℚ K) (xα α)) :=
      map_leftReg (Algebra.ofId ℚ K) (xα α)
    have h2 : leftReg K (bK α • CycD.map_func (Algebra.ofId ℚ K) (xα α)) =
        algebraMap K (Matrix (Fin 18) (Fin 18) K) (bK α) *
          leftReg K (CycD.map_func (Algebra.ofId ℚ K) (xα α)) := by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    change bK α • (emb (Yα α)).1 = _
    rw [h1, h2, ← Algebra.smul_def]
  have hsum_mem : ∀ (S : Finset _) (w : CycD K),
      w = ∑ α ∈ S, bK α • CycD.map_func (Algebra.ofId ℚ K) (xα α) →
      ∀ W : G18.lieAlgebra K, W.1 = leftReg K w →
      W ∈ Submodule.span K (Set.range emb) := by
    intro S; refine Finset.induction_on S (fun w hw W hW => ?_) (fun a S haS ih w hw W hW => ?_)
    · have h0 : W = 0 := Subtype.ext (by rw [hW, hw, Finset.sum_empty, map_zero]; rfl)
      rw [h0]; exact Submodule.zero_mem _
    · rw [Finset.sum_insert haS] at hw
      let W1 : G18.lieAlgebra K := bK a • emb (Yα a)
      let W2 : G18.lieAlgebra K := W - W1
      have hW2 : W2.1 = leftReg K (∑ α ∈ S, bK α • CycD.map_func (Algebra.ofId ℚ K) (xα α)) := by
        change W.1 - W1.1 = _
        rw [hW, hw, map_add, hval_emb a, add_sub_cancel_left]
      have hsplit : W = W1 + W2 := by simp only [W2, add_sub_cancel]
      rw [hsplit]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (bK a) (Submodule.subset_span ⟨Yα a, rfl⟩))
        (ih _ rfl W2 hW2)
  exact hsum_mem supp z hzeq Z hz

theorem G18_isSemisimpleAlmostSimple : G18.IsSemisimpleAlmostSimple := by
  let K := AlgebraicClosure ℚ
  obtain ⟨sd⟩ : Nonempty (SplitData K) := ⟨splitDataAlgClosure⟩
  let eK := G18_lieEquiv_sl3 sd
  have hK_simp : LieAlgebra.IsSimple K (G18.lieAlgebra K) :=
    lieSimple_of_equiv eK (sl3_isSimple K)
  have mapQ_mem : ∀ X ∈ G18.lieAlgebra ℚ, X.map (algebraMap ℚ K) ∈ G18.lieAlgebra K := mapQ_mem_lie K
  let emb : G18.lieAlgebra ℚ → G18.lieAlgebra K := fun X => ⟨X.1.map (algebraMap ℚ K), mapQ_mem X.1 X.2⟩
  have emb_lie : ∀ X Y, emb ⁅X, Y⁆ = ⁅emb X, emb Y⁆ := fun X Y => Subtype.ext <| by
    change (X.1 * Y.1 - Y.1 * X.1).map (algebraMap ℚ K) =
      X.1.map (algebraMap ℚ K) * Y.1.map (algebraMap ℚ K) - Y.1.map (algebraMap ℚ K) * X.1.map (algebraMap ℚ K)
    rw [Matrix.map_sub _ (map_sub _), ← Matrix.map_mul, ← Matrix.map_mul]
  have emb_inj : Function.Injective emb := fun X Y h => Subtype.ext <| Matrix.ext fun i j =>
    (algebraMap ℚ K).injective (by simpa [emb] using congrFun (congrFun (congrArg Subtype.val h) i) j)
  let bK := Module.Basis.ofVectorSpace ℚ K
  have hspan_top : ∀ Z : G18.lieAlgebra K,
      Z ∈ Submodule.span K (Set.range (emb : G18.lieAlgebra ℚ → G18.lieAlgebra K)) :=
    G18_lie_span_top K
  have hnonab : ¬ IsLieAbelian (G18.lieAlgebra ℚ) := fun hab => by
    have hbr0 : ∀ a b : G18.lieAlgebra K, ⁅a, b⁆ = 0 := fun a b =>
      Submodule.span_induction (p := fun a _ => ⁅a, b⁆ = 0)
        (by rintro _ ⟨x, rfl⟩
            exact Submodule.span_induction (p := fun b _ => ⁅emb x, b⁆ = 0)
              (by
                rintro _ ⟨y, rfl⟩; let _ := hab
                have hxy : ⁅x, y⁆ = 0 := LieModule.IsTrivial.trivial x y
                rw [← emb_lie, hxy]; exact Subtype.ext (Matrix.ext fun i j => map_zero (algebraMap ℚ K)))
              (lie_zero _) (fun _ _ _ _ h1 h2 => by rw [lie_add, h1, h2, add_zero])
              (fun c _ _ h => by rw [lie_smul, h, smul_zero]) (hspan_top b))
        (zero_lie _) (fun _ _ _ _ g1 g2 => by rw [add_lie, g1, g2, zero_add])
        (fun c _ _ g => by rw [smul_lie, g, smul_zero]) (hspan_top a)
    have he12 : ⁅sl3Basis K 0, sl3Basis K 2⁆ = sl3Basis K 1 := Subtype.ext <| by
      change (sl3Basis K 0).1 * (sl3Basis K 2).1 - (sl3Basis K 2).1 * (sl3Basis K 0).1 = _
      have hb0 : (sl3Basis K 0).1 = Matrix.single 0 1 1 := by simp [sl3Basis, Fin.sum_univ_eight]
      have hb1 : (sl3Basis K 1).1 = Matrix.single 0 2 1 := by simp [sl3Basis, Fin.sum_univ_eight]
      have hb2 : (sl3Basis K 2).1 = Matrix.single 1 2 1 := by simp [sl3Basis, Fin.sum_univ_eight]
      have hmul0 : (Matrix.single 1 2 (1 : K) : Matrix (Fin 3) (Fin 3) K) *
          Matrix.single 0 1 1 = 0 := Matrix.ext fun r t => by
        rw [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun j _ => by
          simp only [Matrix.single_apply]
          by_cases hj : j = 2
          · subst hj; simp
          · simp [Ne.symm hj]
      rw [hb0, hb1, hb2, Matrix.single_mul_single_same, one_mul, hmul0, sub_zero]
    have h0 := hbr0 (eK.symm (sl3Basis K 0)) (eK.symm (sl3Basis K 2))
    rw [← eK.symm.map_lie, he12] at h0
    exact (sl3Basis K).ne_zero 1 (eK.symm.injective (by simpa using h0))
  refine ⟨hnonab, { non_abelian := hnonab, eq_bot_or_eq_top := fun I => ?_ }⟩
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    let JK_sub : Submodule K (G18.lieAlgebra K) := Submodule.span K (emb '' (I : Set (G18.lieAlgebra ℚ)))
    let JK : LieIdeal K (G18.lieAlgebra K) :=
      { JK_sub with
        lie_mem := fun {a b} hb =>
          Submodule.span_induction (p := fun a _ => ⁅a, b⁆ ∈ JK_sub)
            (by rintro _ ⟨x, rfl⟩
                exact Submodule.span_induction (p := fun b _ => ⁅emb x, b⁆ ∈ JK_sub)
                  (by rintro _ ⟨y, hy, rfl⟩; rw [← emb_lie]
                      exact Submodule.subset_span ⟨⁅x, y⁆, I.lie_mem hy, rfl⟩)
                  (by simp) (fun _ _ _ _ h1 h2 => by rw [lie_add]; exact JK_sub.add_mem h1 h2)
                  (fun c _ _ h => by rw [lie_smul]; exact JK_sub.smul_mem c h) hb)
            (by simp) (fun _ _ _ _ h1 h2 => by rw [add_lie]; exact JK_sub.add_mem h1 h2)
            (fun c _ _ h => by rw [smul_lie]; exact JK_sub.smul_mem c h) (hspan_top a) }
    have hJK_ne : JK ≠ ⊥ := by
      obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
        by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun z hz => h z hz)
      intro hb
      have : emb x ∈ JK := Submodule.subset_span ⟨x, hxI, rfl⟩
      rw [hb] at this
      have he0 : emb x = emb 0 := (show emb x = 0 from this).trans
        (Subtype.ext (Matrix.ext fun i j => (map_zero (algebraMap ℚ K)).symm))
      exact hx0 (emb_inj he0)
    have hJK_top : JK_sub = ⊤ := congrArg LieSubmodule.toSubmodule
      ((hK_simp.eq_bot_or_eq_top JK).resolve_left hJK_ne)
    obtain ⟨α₀, hα₀⟩ : ∃ α₀, bK.repr 1 α₀ ≠ 0 := by
      by_contra h; push Not at h; exact one_ne_zero (bK.repr.injective (by ext α; simp [h α]))
    let π0 : K →ₗ[ℚ] ℚ := (bK.repr 1 α₀)⁻¹ • (Finsupp.lapply α₀ ∘ₗ bK.repr.toLinearMap)
    have hπ1 : π0 1 = 1 := by simp [π0, inv_mul_cancel₀ hα₀]
    rw [eq_top_iff]; intro X _
    have hX_mem : emb X ∈ JK_sub := by rw [hJK_top]; trivial
    rw [Finsupp.mem_span_image_iff_linearCombination] at hX_mem
    obtain ⟨l, hl_supp, hl_eq⟩ := hX_mem
    have hX_eq : X = ∑ Y ∈ l.support, π0 (l Y) • Y := by
      apply Subtype.ext; ext i j
      have := congrArg (fun Z : G18.lieAlgebra K => π0 (Z.1 i j)) hl_eq.symm
      simp only [emb, Matrix.map_apply, Algebra.algebraMap_eq_smul_one, map_smul, hπ1,
        smul_eq_mul, mul_one, Finsupp.linearCombination_apply, Finsupp.sum,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
        map_sum] at this
      rw [this, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun Y _ => by
        rw [SetLike.val_smul, Matrix.smul_apply, mul_smul_comm, mul_one, map_smul,
          smul_eq_mul, smul_eq_mul, mul_comm]
    rw [hX_eq]; exact I.sum_mem fun Y hY => I.smul_mem _ (hl_supp hY)

lemma evalLaurent_eq_sum {R : Type} [CommRing R] [Algebra ℚ R] (u : Rˣ)
    (p : LaurentPolynomial ℚ) (S : Finset ℤ) (hS : p.coeff.support ⊆ S) :
    evalLaurent u p = ∑ k ∈ S, algebraMap ℚ R (p.coeff k) * ((u ^ k : Rˣ) : R) := by
  have hp : p = ∑ k ∈ S, AddMonoidAlgebra.single k (p.coeff k) := by
    apply AddMonoidAlgebra.ext; ext m
    have hcs : (∑ k ∈ S, AddMonoidAlgebra.single k (p.coeff k)).coeff m =
        ∑ k ∈ S, (AddMonoidAlgebra.single k (p.coeff k)).coeff m := by
      classical
      clear hS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has]; exact congrArg _ ih
    rw [hcs]
    simp only [AddMonoidAlgebra.single, Finsupp.single_apply]
    by_cases hm : m ∈ S
    · simp [hm]
    · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = m => hm (h ▸ hk)]
      exact Finsupp.notMem_support_iff.mp fun h => hm (hS h)
  have h1 : ∀ k (q : ℚ),
      evalLaurent u (AddMonoidAlgebra.single k q) = algebraMap ℚ R q * ((u ^ k : Rˣ) : R) := by
    intro k q; change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single k q) = _; rw [AddMonoidAlgebra.liftNC_single]; rfl
  conv_lhs => rw [hp]
  rw [map_sum]; exact Finset.sum_congr rfl fun k _ => h1 k (p.coeff k)

lemma zpow_single_laurent {A : Type} [CommRing A] (a : ℤ) :
    let u : (LaurentPolynomial A)ˣ :=
      { val := AddMonoidAlgebra.single a 1
        inv := AddMonoidAlgebra.single (-a) 1
        val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
        inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl }
    ∀ k : ℤ, ((u ^ k : (LaurentPolynomial A)ˣ) : LaurentPolynomial A) =
      AddMonoidAlgebra.single (k * a) 1 := by
  intro u
  have hp : ∀ n : ℕ, (u : LaurentPolynomial A) ^ n = AddMonoidAlgebra.single ((n : ℤ) * a) 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]; change AddMonoidAlgebra.single _ 1 * AddMonoidAlgebra.single a 1 = _
      rw [AddMonoidAlgebra.single_mul_single, mul_one]; congr 1; push_cast; ring
  have hn : ∀ n : ℕ, u.inv ^ n = AddMonoidAlgebra.single (-(n : ℤ) * a) 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih]; change AddMonoidAlgebra.single _ 1 * AddMonoidAlgebra.single (-a) 1 = _
      rw [AddMonoidAlgebra.single_mul_single, mul_one]; congr 1; push_cast; ring
  intro k; cases k with
  | ofNat n => simpa using hp n
  | negSucc n =>
    change u.inv ^ (n + 1) = _
    rw [hn (n + 1), Int.negSucc_eq]; push_cast; rfl

theorem G18_isAnisotropic : G18.IsAnisotropic := by
  intro M ⟨hM_pts, hM_mul⟩
  let coeffM : ℤ → Matrix (Fin 18) (Fin 18) ℚ := fun k => Matrix.of fun i j => (M i j).coeff k
  let S : Finset ℤ := Finset.univ.biUnion fun ij : Fin 18 × Fin 18 => (M ij.1 ij.2).coeff.support
  have hcoeff_out : ∀ k ∉ S, coeffM k = 0 := fun k hk => Matrix.ext fun i j =>
    Finsupp.notMem_support_iff.mp fun h => hk (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, h⟩)
  have heval_eq : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (u : Rˣ),
      M.map (evalLaurent u) = ∑ k ∈ S, ((u ^ k : Rˣ) : R) • (coeffM k).map (algebraMap ℚ R) := by
    intro R _ _ u; ext i j
    rw [Matrix.map_apply,
      evalLaurent_eq_sum u (M i j) S (fun k hk => Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hk⟩)]
    simp [Matrix.sum_apply, Matrix.smul_apply, coeffM, smul_eq_mul, mul_comm]
  have horth : ∀ a b : ℤ, coeffM a * coeffM b = if a = b then coeffM a else 0 := by
    let R1 := LaurentPolynomial ℚ
    let R2 := LaurentPolynomial R1
    let c2 : R2 → ℤ → ℤ → ℚ := fun p b a => (p.coeff b).coeff a
    have c2_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → R2) (b a : ℤ),
        c2 (∑ x ∈ s, f x) b a = ∑ x ∈ s, c2 (f x) b a := by
      classical
      intro ι s f b a; induction s using Finset.induction_on with
      | empty => rfl
      | insert x s hxs ih =>
        rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
        change ((f x).coeff b).coeff a + _ = _
        exact congrArg _ ih
    let u1 : R2ˣ :=
      { val := AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 1 1)
        inv := AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single (-1) 1)
        val_inv := by
          rw [AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
            add_neg_cancel, mul_one]; rfl
        inv_val := by
          rw [AddMonoidAlgebra.single_mul_single, add_zero, AddMonoidAlgebra.single_mul_single,
            neg_add_cancel, mul_one]; rfl }
    let u2 : R2ˣ :=
      { val := AddMonoidAlgebra.single 1 1
        inv := AddMonoidAlgebra.single (-1) 1
        val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
        inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl }
    have hu1_pow : ∀ k : ℤ, ((u1 ^ k : R2ˣ) : R2) =
        AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single k 1) := by
      let v1 : R1ˣ :=
        { val := AddMonoidAlgebra.single 1 1
          inv := AddMonoidAlgebra.single (-1) 1
          val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
          inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl }
      let inl0 : R1 →+* R2 := AddMonoidAlgebra.singleZeroRingHom
      have hu1v : u1 = Units.map inl0.toMonoidHom v1 := Units.ext rfl
      intro k; rw [hu1v, ← map_zpow]
      change AddMonoidAlgebra.single 0 ((v1 ^ k : R1ˣ) : R1) = _
      rw [zpow_single_laurent (A := ℚ) 1 k, mul_one]
    have hu2_pow : ∀ k : ℤ, ((u2 ^ k : R2ˣ) : R2) = AddMonoidAlgebra.single k 1 := fun k => by
      simpa only [mul_one] using zpow_single_laurent (A := R1) 1 k
    have hcoeff_prod : ∀ (k₁ k₂ a b : ℤ) (q : ℚ),
        c2 ((((u1 ^ k₁ : R2ˣ) : R2) * ((u2 ^ k₂ : R2ˣ) : R2)) * algebraMap ℚ R2 q) b a =
          if k₁ = a ∧ k₂ = b then q else 0 := by
      intro k₁ k₂ a b q
      rw [hu1_pow, hu2_pow,
        show (1 : R1) = AddMonoidAlgebra.single 0 1 from rfl,
        show algebraMap ℚ R2 q = AddMonoidAlgebra.single 0 (AddMonoidAlgebra.single 0 q) from rfl]
      have h11 : (1 : ℚ) * 1 = 1 := one_mul 1
      have h1q : (1 : ℚ) * q = q := one_mul q
      have hm1 : AddMonoidAlgebra.single k₁ (1 : ℚ) * AddMonoidAlgebra.single (0 : ℤ) (1 : ℚ) =
          AddMonoidAlgebra.single k₁ 1 := by
        rw [AddMonoidAlgebra.single_mul_single, add_zero, h11]
      rw [AddMonoidAlgebra.single_mul_single, zero_add, hm1,
        AddMonoidAlgebra.single_mul_single, add_zero,
        AddMonoidAlgebra.single_mul_single, add_zero, h1q]
      dsimp only [c2, AddMonoidAlgebra.single]
      by_cases h2 : k₂ = b
      · subst h2; simp only [Finsupp.single_eq_same, and_true]
        by_cases h1 : k₁ = a <;> simp [h1]
      · simp [h2]
    have hmul := hM_mul R2 u1 u2
    rw [heval_eq, heval_eq, heval_eq] at hmul
    intro a b; ext i j
    have hlhs := congrArg (fun N : Matrix (Fin 18) (Fin 18) R2 => c2 (N i j) b a) hmul
    have hL : c2 ((∑ k ∈ S, ((u1 * u2) ^ k : R2ˣ).1 • (coeffM k).map (algebraMap ℚ R2)) i j) b a =
        if a = b then coeffM a i j else 0 := by
      have hum : ∀ k : ℤ, (((u1 * u2) ^ k : R2ˣ) : R2) =
          ((u1 ^ k : R2ˣ) : R2) * ((u2 ^ k : R2ˣ) : R2) := fun k => by
        exact congrArg Units.val (mul_zpow u1 u2 k)
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        hum, c2_sum, hcoeff_prod]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl]
        by_cases haS : a ∈ S
        · exact (Finset.sum_eq_single a (fun k _ hk => if_neg fun h => hk h.1)
            (fun h => absurd haS h)).trans (if_pos ⟨rfl, rfl⟩)
        · rw [Finset.sum_eq_zero fun k hk => if_neg fun h : k = a ∧ k = a => haS (h.1 ▸ hk),
            hcoeff_out a haS, Matrix.zero_apply]
      · rw [if_neg hab]; exact Finset.sum_eq_zero fun k _ => if_neg fun h => hab (h.1.symm.trans h.2)
    have hR : c2 (((∑ k ∈ S, (u1 ^ k : R2ˣ).1 • (coeffM k).map (algebraMap ℚ R2)) *
        (∑ k ∈ S, (u2 ^ k : R2ˣ).1 • (coeffM k).map (algebraMap ℚ R2))) i j) b a =
        (coeffM a * coeffM b) i j := by
      have hterm : ∀ k1 k2 : ℤ,
          ((u1 ^ k1 : R2ˣ).1 • (coeffM k1).map (algebraMap ℚ R2)) *
            ((u2 ^ k2 : R2ˣ).1 • (coeffM k2).map (algebraMap ℚ R2)) =
            ((u1 ^ k1 : R2ˣ).1 * (u2 ^ k2 : R2ˣ).1) •
              (coeffM k1 * coeffM k2).map (algebraMap ℚ R2) := fun k1 k2 => by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul]
      simp only [Matrix.sum_mul, Matrix.mul_sum, hterm, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul, c2_sum, hcoeff_prod]
      by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
      · have hswap : ∀ k1 k2 : ℤ,
            (if k1 = a ∧ k2 = b then (coeffM k1 * coeffM k2) i j else 0) =
              if k1 = a then (if k2 = b then (coeffM k1 * coeffM k2) i j else 0) else 0 :=
          fun k1 k2 => by by_cases h1 : k1 = a <;> by_cases h2 : k2 = b <;> simp [h1, h2]
        simp only [hswap, Finset.sum_ite_eq', haS, hbS, ↓reduceIte]
      · simp only [hcoeff_out b hbS, Matrix.mul_zero, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k1 hk1 => Finset.sum_eq_zero fun k2 _ => ?_
        exact if_neg fun h : k2 = a ∧ k1 = b => hbS (h.2 ▸ hk1)
      · simp only [hcoeff_out a haS, Matrix.zero_mul, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 hk2 => ?_
        exact if_neg fun h : k2 = a ∧ k1 = b => haS (h.1 ▸ hk2)
      · simp only [hcoeff_out a haS, Matrix.zero_mul, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 hk2 => ?_
        exact if_neg fun h : k2 = a ∧ k1 = b => haS (h.1 ▸ hk2)
    rw [hL, hR] at hlhs
    simpa [apply_ite (fun N : Matrix (Fin 18) (Fin 18) ℚ => N i j)] using hlhs.symm
  have map_pts : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (u : Rˣ),
      M.map (evalLaurent u) ∈ G18.points R := fun R _ _ u p hp => by
    have h0 := congrArg (evalLaurent u) (hM_pts p hp)
    rw [map_zero] at h0
    have hc : (evalLaurent u).comp (MvPolynomial.aeval (fun ij : Fin 18 × Fin 18 => M ij.1 ij.2)) =
        MvPolynomial.aeval (fun ij : Fin 18 × Fin 18 => evalLaurent u (M ij.1 ij.2)) :=
      MvPolynomial.algHom_ext fun ij => by simp
    exact (AlgHom.congr_fun hc p).symm.trans h0
  have hsum_one : ∑ k ∈ S, coeffM k = 1 := by
    let E := M.map (evalLaurent (1 : ℚˣ))
    have hE_det : E.det = 1 := by
      have h0 := map_pts ℚ 1 _ G18.det_sub_one_mem
      have hev : MvPolynomial.aeval (fun ij : Fin 18 × Fin 18 => E ij.1 ij.2)
          ((Matrix.of fun i j : Fin 18 => (MvPolynomial.X (i, j) : P18 ℚ)).det - 1) = E.det - 1 := by
        rw [map_sub, map_one, AlgHom.map_det]
        rw [AlgHom.mapMatrix_apply]
        refine congrArg (fun N : Matrix (Fin 18) (Fin 18) ℚ => N.det - 1) (Matrix.ext fun i j => ?_)
        exact MvPolynomial.aeval_X (fun ij : Fin 18 × Fin 18 => E ij.1 ij.2) (i, j)
      exact sub_eq_zero.mp (hev ▸ h0)
    have hE_idem : E = E * E := by simpa [E] using hM_mul ℚ 1 1
    have hE1 : E = 1 :=
      calc E = E * (E * E.adjugate) := by rw [Matrix.mul_adjugate, hE_det, one_smul, Matrix.mul_one]
        _ = E * E.adjugate := by rw [← Matrix.mul_assoc, ← hE_idem]
        _ = 1 := by rw [Matrix.mul_adjugate, hE_det, one_smul]
    exact ((heval_eq ℚ 1).trans (Finset.sum_congr rfl fun k _ => Matrix.ext fun i j => by simp)).symm.trans hE1
  let H : Matrix (Fin 18) (Fin 18) ℚ := ∑ k ∈ S, (k : ℚ) • coeffM k
  have hH_mem : H ∈ suLieSubalg ℚ := by
    let eps : DualNumber ℚ := TrivSqZeroExt.inr 1
    let u : (DualNumber ℚ)ˣ :=
      { val := 1 + eps
        inv := 1 - eps
        val_inv := TrivSqZeroExt.ext (by simp [eps]) (by simp [eps])
        inv_val := TrivSqZeroExt.ext (by simp [eps]) (by simp [eps]) }
    have hu_pow : ∀ k : ℤ, ((u ^ k : (DualNumber ℚ)ˣ) : DualNumber ℚ) =
        1 + TrivSqZeroExt.inr (k : ℚ) := by
      have hp : ∀ n : ℕ, (u : DualNumber ℚ) ^ n = 1 + TrivSqZeroExt.inr (n : ℚ) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih]; apply TrivSqZeroExt.ext <;> simp [u, eps, add_comm]
      have hn : ∀ n : ℕ, u.inv ^ n = 1 + TrivSqZeroExt.inr (-(n : ℚ)) := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih]; exact TrivSqZeroExt.ext (by simp [u, eps]) (by simp [u, eps])
      intro k; cases k with
      | ofNat n => simpa using hp n
      | negSucc n =>
        change u.inv ^ (n + 1) = _
        rw [hn (n + 1), Int.negSucc_eq]; push_cast; rfl
    have hMeq : M.map (evalLaurent u) = 1 + H.map (TrivSqZeroExt.inrHom ℚ ℚ) := by
      rw [heval_eq]; refine Matrix.ext fun i j => TrivSqZeroExt.ext ?_ ?_
      · have h1 := congrFun (congrFun hsum_one i) j
        have halg : ∀ q : ℚ, algebraMap ℚ (DualNumber ℚ) q = TrivSqZeroExt.inl q := fun _ => rfl
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, halg,
          smul_eq_mul, hu_pow, Matrix.add_apply, TrivSqZeroExt.inrHom_apply,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero]
        rw [TrivSqZeroExt.fst_sum]
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_inl, add_zero, one_mul]
        rw [← Matrix.sum_apply, h1]
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      · have hop : ∀ a b : ℚ, MulOpposite.op a • b = b * a := fun _ _ => rfl
        have halg : ∀ q : ℚ, algebraMap ℚ (DualNumber ℚ) q = TrivSqZeroExt.inl q := fun _ => rfl
        have h10 : ((1 : Matrix (Fin 18) (Fin 18) (DualNumber ℚ)) i j).snd = 0 := by
          by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, halg,
          smul_eq_mul, hu_pow, Matrix.add_apply, TrivSqZeroExt.inrHom_apply,
          TrivSqZeroExt.snd_add, h10, zero_add, TrivSqZeroExt.snd_inr, H]
        rw [TrivSqZeroExt.snd_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
          TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl,
          smul_zero, zero_add, hop]
    exact (dual_tangent_iff ℚ H).mp (hMeq ▸ map_pts (DualNumber ℚ) u)
  obtain ⟨h, hH_eq, hht, _⟩ := hH_mem
  have haH : ∀ a ∈ S, coeffM a * H = (a : ℚ) • coeffM a := fun a ha => by
    simp [H, Matrix.mul_sum, horth, ha]
  have hkill_list : ∀ (L : List ℤ) (a : ℤ), a ∈ S → a ∈ L →
      coeffM a * (L.map fun k : ℤ => H - algebraMap ℚ (Matrix (Fin 18) (Fin 18) ℚ) (k : ℚ)).prod = 0 := by
    intro L; induction L with
    | nil => intro _ _ h; cases h
    | cons k L ih =>
      intro a ha hmem
      rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, Matrix.mul_sub, haH a ha,
        Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, ← sub_smul]
      rcases List.mem_cons.mp hmem with rfl | hL
      · rw [sub_self, zero_smul, Matrix.zero_mul]
      · rw [Matrix.smul_mul, ih a ha hL, smul_zero]
  let L0 : List ℤ := S.toList
  have hprod_mat : (L0.map fun k : ℤ => H - algebraMap ℚ (Matrix (Fin 18) (Fin 18) ℚ) (k : ℚ)).prod = 0 :=
    calc _ = (∑ a ∈ S, coeffM a) * _ := by rw [hsum_one, Matrix.one_mul]
      _ = ∑ a ∈ S, coeffM a * _ := Matrix.sum_mul _ _ _
      _ = 0 := Finset.sum_eq_zero fun a ha => hkill_list L0 a ha (Finset.mem_toList.mpr ha)
  have hprod_D : (L0.map fun k : ℤ => h - algebraMap ℚ (CycD ℚ) (k : ℚ)).prod = 0 :=
    leftReg_injective ℚ <| by
      rw [map_zero, map_list_prod, List.map_map]
      have hfn : ((leftReg ℚ) ∘ fun k : ℤ => h - algebraMap ℚ (CycD ℚ) (k : ℚ)) =
          fun k : ℤ => H - algebraMap ℚ (Matrix (Fin 18) (Fin 18) ℚ) (k : ℚ) := by
        funext k; simp only [Function.comp_apply, map_sub, hH_eq, AlgHom.commutes]
      rw [hfn, hprod_mat]
  have hlist_zero : ∀ L : List ℤ, (L.map fun k : ℤ => h - algebraMap ℚ (CycD ℚ) (k : ℚ)).prod = 0 →
      ∃ k ∈ L, h - algebraMap ℚ (CycD ℚ) (k : ℚ) = 0 := by
    intro L; induction L with
    | nil => simp
    | cons k L ih =>
      rw [List.map_cons, List.prod_cons]; intro h0
      by_cases hk : h - algebraMap ℚ (CycD ℚ) (k : ℚ) = 0
      · exact ⟨k, List.mem_cons_self, hk⟩
      · obtain ⟨u, hu⟩ := CycD.exists_right_inv_Q hk
        have hL0 : (L.map fun m : ℤ => h - algebraMap ℚ (CycD ℚ) (m : ℚ)).prod = 0 := by
          have := congrArg (u * ·) h0
          rwa [← mul_assoc, hu.2, one_mul, mul_zero] at this
        obtain ⟨m, hm, hm0⟩ := ih hL0
        exact ⟨m, List.mem_cons_of_mem k hm, hm0⟩
  obtain ⟨k0, _, hk0⟩ := hlist_zero L0 hprod_D
  have hh_eq : h = algebraMap ℚ (CycD ℚ) (k0 : ℚ) := sub_eq_zero.mp hk0
  have hk0_zero : (k0 : ℚ) = 0 := by
    rw [hh_eq, show CycD.tau (algebraMap ℚ (CycD ℚ) (k0 : ℚ)) = algebraMap ℚ (CycD ℚ) (k0 : ℚ) by
      rw [Algebra.algebraMap_eq_smul_one, CycD.tau_smul, CycD.tau_one], ← map_add] at hht
    have h2k : (k0 : ℚ) + k0 = 0 := by
      have h0 : algebraMap ℚ (CycD ℚ) ((k0 : ℚ) + k0) = ((k0 : ℚ) + k0) • (1 : CycD ℚ) :=
        Algebra.algebraMap_eq_smul_one ((k0 : ℚ) + k0)
      rw [h0] at hht
      have h1 : (((k0 : ℚ) + k0) • (1 : CycD ℚ)).d0.c0.a = (k0 : ℚ) + k0 := by
        change ((k0 : ℚ) + k0) * 1 = _; ring
      exact h1 ▸ congrArg (fun z => z.d0.c0.a) hht
    linarith
  have hH0 : H = 0 := by rw [hH_eq, hh_eq, hk0_zero, map_zero, map_zero]
  have hcoeff_ne0 : ∀ a ≠ (0 : ℤ), coeffM a = 0 := fun a ha => by
    by_cases haS : a ∈ S
    · have h1 := haH a haS; rw [hH0, Matrix.mul_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (Int.cast_ne_zero.mpr ha)
    · exact hcoeff_out a haS
  have hcoeff0 : coeffM 0 = 1 := by
    by_cases h0S : (0 : ℤ) ∈ S
    · rw [← hsum_one]; exact (Finset.sum_eq_single 0 (fun k _ hk => hcoeff_ne0 k hk)
        (fun h => absurd h0S h)).symm
    · rw [Finset.sum_eq_zero fun k hk => hcoeff_ne0 k (fun h => h0S (h ▸ hk))] at hsum_one
      exact absurd (congrFun (congrFun hsum_one 0) 0) zero_ne_one
  refine Matrix.ext fun i j => AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  by_cases hk : k = 0
  · subst hk
    have h1 : (M i j).coeff 0 = (1 : Matrix (Fin 18) (Fin 18) ℚ) i j :=
      congrFun (congrFun hcoeff0 i) j
    rw [h1]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · have h1 : (M i j).coeff k = 0 := congrFun (congrFun (hcoeff_ne0 k hk) i) j
    rw [h1]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    change (0 : ℚ) = Finsupp.single (0 : ℤ) (1 : ℚ) k; simp [hk]

lemma trace_mulLeft_mat3 {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 3) K) :
    LinearMap.trace K (Matrix (Fin 3) (Fin 3) K) (LinearMap.mulLeft K M) = 3 * M.trace := by
  let b3 := Matrix.stdBasis K (Fin 3) (Fin 3)
  rw [LinearMap.trace_eq_matrix_trace K b3]
  have hrep : ∀ (N : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 × Fin 3), b3.repr N p = N p.1 p.2 := by
    intro N p
    have hN : N = ∑ q : Fin 3 × Fin 3, N q.1 q.2 • b3 q := by
      ext r t
      simp [b3, Matrix.stdBasis_eq_single, Matrix.sum_apply, Matrix.single_apply,
        Fintype.sum_prod_type, ite_and]
    conv_lhs => rw [hN]
    simp [map_sum, map_smul, Finsupp.single_apply]
  have hdiag : ∀ p : Fin 3 × Fin 3,
      LinearMap.toMatrix b3 b3 (LinearMap.mulLeft K M) p p = M p.1 p.1 := by
    rintro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply, hrep]
    change (M * b3 (i, j)) i j = M i i
    rw [Matrix.stdBasis_eq_single]; simp [Matrix.mul_apply, Matrix.single]
  simp only [Matrix.trace, Matrix.diag, hdiag, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]

lemma trace_leftReg_split {K : Type} [Field K] [Algebra ℚ K] (sd : SplitData K) (x : CycD K) :
    (leftReg K x).trace = 3 * (sd.splitPos x).trace + 3 * (sd.splitNeg x).trace := by
  let P := Matrix (Fin 3) (Fin 3) K × Matrix (Fin 3) (Fin 3) K
  let g : Module.End K P := LinearMap.prodMap (LinearMap.mulLeft K (sd.splitPos x))
    (LinearMap.mulLeft K (sd.splitNeg x))
  let φ : P ≃ₗ[K] (Fin 18 → K) :=
    { toFun := fun p => CycD.coords K (sd.splitEquiv.symm p)
      invFun := fun v => sd.splitEquiv ((CycD.coords K).symm v)
      left_inv := fun p => by
        change sd.splitEquiv ((CycD.coords K).symm (CycD.coords K (sd.splitEquiv.symm p))) = p
        rw [(CycD.coords K).symm_apply_apply, sd.splitEquiv.apply_symm_apply]
      right_inv := fun v => by
        change CycD.coords K (sd.splitEquiv.symm (sd.splitEquiv ((CycD.coords K).symm v))) = v
        rw [sd.splitEquiv.symm_apply_apply, (CycD.coords K).apply_symm_apply]
      map_add' := fun p q => by rw [map_add, map_add]
      map_smul' := fun r p => by
        have hs : sd.splitEquiv.symm (r • p) = r • sd.splitEquiv.symm p :=
          sd.splitEquiv.symm.toLinearMap.map_smul r p
        rw [hs]; exact (CycD.coords K).map_smul r _ }
  let b : Module.Basis (Fin 18) K P := (Pi.basisFun K (Fin 18)).map φ.symm
  have htr : (leftReg K x).trace = LinearMap.trace K P g := by
    rw [LinearMap.trace_eq_matrix_trace K b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : b i = sd.splitEquiv (basisD K i) := by
      simp only [b, Module.Basis.map_apply, Pi.basisFun_apply]; rfl
    have hgi : g (sd.splitEquiv (basisD K i)) = sd.splitEquiv (x * basisD K i) := by
      have hm := map_mul sd.splitEquiv x (basisD K i)
      exact Prod.ext (congrArg Prod.fst hm).symm (congrArg Prod.snd hm).symm
    have hri : b.repr (sd.splitEquiv (x * basisD K i)) i =
        CycD.coords K (x * basisD K i) i := by
      change φ (sd.splitEquiv (x * basisD K i)) i = _
      change CycD.coords K (sd.splitEquiv.symm (sd.splitEquiv (x * basisD K i))) i = _
      rw [AlgEquiv.symm_apply_apply]
    change leftReg K x i i = LinearMap.toMatrix b b g i i
    rw [LinearMap.toMatrix_apply, hbi, hgi, hri]; rfl
  rw [htr, LinearMap.trace_prodMap', trace_mulLeft_mat3, trace_mulLeft_mat3]

lemma exists_su_real_trace (sd : SplitData ℝ) (t : ℝ) (ht : t ≠ 0) :
    ∃ x : CycD ℝ, x * CycD.tau x = 1 ∧ CycD.nrd x = 1 ∧
      (leftReg ℝ x).trace = 6 * (t + t⁻¹ + 1) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![t, t⁻¹, 1]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![t⁻¹, t, 1]
  have hAB : A * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht]
  have hBA : B * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht]
  have hAdet : A.det = 1 := by simp [A, Matrix.det_diagonal, Fin.prod_univ_three, mul_inv_cancel₀ ht]
  have hBdet : B.det = 1 := by simp [B, Matrix.det_diagonal, Fin.prod_univ_three, inv_mul_cancel₀ ht]
  have hBt : B.transpose = B := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hAt : A.transpose = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have htrA : A.trace = t + t⁻¹ + 1 := by simp [A, Matrix.trace, Fin.sum_univ_three]
  have htrB : B.trace = t⁻¹ + t + 1 := by simp [B, Matrix.trace, Fin.sum_univ_three]
  obtain ⟨x, hx, hxn⟩ : ∃ x : CycD ℝ, sd.splitEquiv x = (A, B) ∧ CycD.nrd x = 1 :=
    ⟨sd.splitEquiv.symm (A, B), sd.splitEquiv.apply_symm_apply (A, B), by
      rw [sd.nrd_splitEquiv_symm, hAdet, hBdet]; apply E2.ext <;> simp; norm_num⟩
  have hxP : sd.splitPos x = A := congrArg Prod.fst hx
  have hxN : sd.splitNeg x = B := congrArg Prod.snd hx
  have hxt : x * CycD.tau x = 1 := sd.splitEquiv.injective <| by
    rw [map_mul, map_one, hx]
    have htau : sd.splitEquiv (CycD.tau x) = (B, A) := Prod.ext
      ((sd.splitPos_tau x).trans ((congrArg Matrix.transpose hxN).trans hBt))
      ((sd.splitNeg_tau x).trans ((congrArg Matrix.transpose hxP).trans hAt))
    rw [htau]; exact Prod.ext hAB hBA
  refine ⟨x, hxt, hxn, ?_⟩
  rw [trace_leftReg_split sd x, hxP, hxN, htrA, htrB]; ring

theorem G18_nonCompactAtInfinitePlaces : G18.NonCompactAtInfinitePlaces := by
  intro v hcomp
  have hv_real : v.IsReal :=
    ⟨v.embedding, by ext q; simp, NumberField.InfinitePlace.mk_embedding v⟩
  let eR := NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv_real
  let rR := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv_real
  have heR_eq : (eR : v.Completion → ℝ) = (rR : v.Completion → ℝ) := rfl
  let φ : ℝ →ₐ[ℚ] v.Completion :=
    { rR.symm.toRingHom with
      commutes' := fun q => by simp [map_ratCast] }
  obtain ⟨sd⟩ : Nonempty (SplitData ℝ) := ⟨splitDataReal⟩
  let trFun : Matrix (Fin 18) (Fin 18) v.Completion → ℝ := fun A => ∑ i : Fin 18, eR (A i i)
  have hcont : Continuous trFun :=
    continuous_finsetSum _ fun i _ => eR.continuous.comp ((continuous_apply i).comp (continuous_apply i))
  obtain ⟨C, hC⟩ := (hcomp.image hcont).isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  let t : ℝ := (n : ℝ) + 1
  have ht : t ≠ 0 := by positivity
  obtain ⟨xm, hxt, hxn, htr_xm⟩ := exists_su_real_trace sd t ht
  let vm : Matrix (Fin 18) (Fin 18) v.Completion := (leftReg ℝ xm).map φ
  have hv_mem : vm ∈ G18.points v.Completion := (mem_G18_points vm).mpr
    ⟨CycD.map_func φ xm, map_leftReg φ xm,
     by rw [← map_tau, ← map_mul, hxt, map_one],
     by rw [← map_nrd, hxn]; exact E2.ext φ.map_one φ.map_zero⟩
  have htr_val : trFun vm = 6 * (t + t⁻¹ + 1) := by
    rw [← htr_xm]
    exact Finset.sum_congr rfl fun i _ => rR.apply_symm_apply ((leftReg ℝ xm) i i)
  have hle : |6 * (t + t⁻¹ + 1)| ≤ C := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hC ⟨vm, hv_mem, htr_val⟩
  have hpos_inv : (0 : ℝ) < t⁻¹ := by positivity
  have hge : 6 * ((n : ℝ) + 1) ≤ |6 * (t + t⁻¹ + 1)| :=
    le_trans (by dsimp [t]; linarith) (le_abs_self _)
  have : C < (n : ℝ) := lt_of_le_of_lt (le_max_left C 0) hn
  linarith

/-! ### Section 5: $G_{18}$ is neither of type $D_4$ nor of exceptional type ($G_2, F_4, E_6, E_7, E_8$) -/

lemma not_directSum_equiv {K V W : Type} [Field K] [LieRing V] [LieAlgebra K V]
    [FiniteDimensional K V] [LieRing W] [LieAlgebra K W] {d m : ℕ} (hd : 0 < d)
    (hV : Module.finrank K V < m) (v : Fin m → W) (hli : LinearIndependent K v)
    (e : V ≃ₗ⁅K⁆ (⨁ _ : Fin d, W)) : False := by
  let i0 : Fin d := ⟨0, hd⟩
  let f : V →ₗ[K] W := DirectSum.component K (Fin d) (fun _ => W) i0 ∘ₗ e.toLinearEquiv.toLinearMap
  have hsurj : Function.Surjective f := fun w =>
    ⟨e.symm (DirectSum.lof K (Fin d) (fun _ => W) i0 w), by simp [f, DirectSum.component.lof_self]⟩
  let g : Fin m → V := fun i => (hsurj (v i)).choose
  have hgli : LinearIndependent K g := Fintype.linearIndependent_iff.mpr fun c hc =>
    Fintype.linearIndependent_iff.mp hli c
      (by simpa [map_sum, map_smul, g, fun i => (hsurj (v i)).choose_spec] using congrArg f hc)
  have hle := hgli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

theorem G18_not_typeD4 : ¬ G18.IsTypeD4 := by
  rintro ⟨d, hd, ⟨e⟩⟩
  let K := AlgebraicClosure ℚ
  obtain ⟨sd⟩ : Nonempty (SplitData K) := ⟨splitDataAlgClosure⟩
  have hfr : Module.finrank K (G18.lieAlgebra K) = 8 :=
    (LinearEquiv.finrank_eq (G18_lieEquiv_sl3 sd).toLinearEquiv).trans (finrank_sl3 K)
  have : FiniteDimensional K (G18.lieAlgebra K) :=
    Module.Finite.equiv (G18_lieEquiv_sl3 sd).symm.toLinearEquiv
  let pairs : Fin 9 → Fin 8 × Fin 8 :=
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3)]
  let sk : Fin 9 → LieAlgebra.Orthogonal.so (Fin 8) K := fun k =>
    ⟨Matrix.single (pairs k).1 (pairs k).2 (1 : K) - Matrix.single (pairs k).2 (pairs k).1 1, by
      show (Matrix.single (pairs k).1 (pairs k).2 (1 : K) -
          Matrix.single (pairs k).2 (pairs k).1 1) ∈ skewAdjointMatricesSubmodule (1 : Matrix (Fin 8) (Fin 8) K)
      simp only [mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair,
        Matrix.mul_one, Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]⟩
  have hli : LinearIndependent K sk := Fintype.linearIndependent_iff.mpr fun c hc k => by
    have := congrFun (congrFun (congrArg Subtype.val hc) (pairs k).1) (pairs k).2
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, sk, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at this
    fin_cases k <;> simp [Fin.sum_univ_succ, pairs, Matrix.single] at this <;> exact this
  exact not_directSum_equiv hd (show Module.finrank K (G18.lieAlgebra K) < 9 by rw [hfr]; norm_num)
    sk hli e

section SerreVerma
variable {r : ℕ} (CM : Matrix (Fin r) (Fin r) ℤ) (K : Type) [Field K]

abbrev FAlg (r : ℕ) (K : Type) [Field K] := List (Fin r) →₀ K

def vermaWt (i : Fin r) : List (Fin r) → ℤ
  | [] => 0
  | j :: w => -CM i j + vermaWt i w

noncomputable def opH (i : Fin r) : Module.End K (FAlg r K) :=
  Finsupp.lsum K fun w =>
    { toFun := fun c => Finsupp.single w (c * (vermaWt CM i w : K))
      map_add' := fun a b => by rw [add_mul, Finsupp.single_add]
      map_smul' := fun a b => by
        rw [smul_eq_mul, mul_assoc]; exact (Finsupp.smul_single a w _).symm }

noncomputable def opF (i : Fin r) : Module.End K (FAlg r K) :=
  Finsupp.lsum K fun w => Finsupp.lsingle (i :: w)

noncomputable def opEWord (i : Fin r) : List (Fin r) → FAlg r K
  | [] => 0
  | j :: w => opF K j (opEWord i w) +
      if i = j then Finsupp.single w (vermaWt CM i w : K) else 0

noncomputable def opE (i : Fin r) : Module.End K (FAlg r K) :=
  Finsupp.lsum K fun w =>
    { toFun := fun c => c • opEWord CM K i w
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => by simp [smul_smul] }

@[local simp] lemma opH_single (i : Fin r) (w : List (Fin r)) (c : K) :
    opH CM K i (Finsupp.single w c) = (vermaWt CM i w : K) • Finsupp.single w c := by
  simp [opH, mul_comm]

@[local simp] lemma opF_single (i : Fin r) (w : List (Fin r)) (c : K) :
    opF K i (Finsupp.single w c) = Finsupp.single (i :: w) c := by simp [opF]

@[local simp] lemma opE_single (i : Fin r) (w : List (Fin r)) (c : K) :
    opE CM K i (Finsupp.single w c) = c • opEWord CM K i w := by simp [opE]

lemma end_ext_single {f g : Module.End K (FAlg r K)}
    (h : ∀ w, f (Finsupp.single w 1) = g (Finsupp.single w 1)) : f = g :=
  Finsupp.lhom_ext' fun w => LinearMap.ext_ring (h w)

lemma end_add_zsmul (a b : ℤ) (A : Module.End K (FAlg r K)) :
    a • A + b • A = (a + b) • A :=
  (add_zsmul A a b).symm

lemma end_neg_zsmul (a : ℤ) (A : Module.End K (FAlg r K)) :
    -(a • A) = (-a) • A :=
  (neg_zsmul A a).symm

lemma end_lie_self (A : Module.End K (FAlg r K)) : ⁅A, A⁆ = 0 :=
  LinearMap.ext fun x => sub_self (A (A x))

lemma verma_HH (i j : Fin r) : ⁅opH CM K i, opH CM K j⁆ = 0 :=
  end_ext_single K fun w => by
    change opH CM K i (opH CM K j _) - opH CM K j (opH CM K i _) = 0
    simp [mul_comm]

lemma verma_HF (i j : Fin r) : ⁅opH CM K i, opF K j⁆ = (-CM i j) • opF K j :=
  end_ext_single K fun w => by
    change opH CM K i (opF K j _) - opF K j (opH CM K i _) = (-CM i j) • opF K j _
    simp only [opF_single, opH_single, map_smul, vermaWt, Int.cast_add, Int.cast_neg,
      ← sub_smul, ← Int.cast_smul_eq_zsmul K]
    congr 1; ring

lemma verma_HE (i j : Fin r) : ⁅opH CM K i, opE CM K j⁆ = (CM i j) • opE CM K j :=
  end_ext_single K fun w => by
    change opH CM K i (opE CM K j _) - opE CM K j (opH CM K i _) = (CM i j) • opE CM K j _
    simp only [opE_single, one_smul, opH_single, map_smul, ← Int.cast_smul_eq_zsmul K]
    induction w with
    | nil => simp [opEWord]
    | cons k w ih =>
      have hF : ∀ x, opH CM K i (opF K k x) = opF K k (opH CM K i x) - (CM i k : K) • opF K k x := fun x => by
        have := LinearMap.congr_fun (verma_HF CM K i k) x
        change opH CM K i (opF K k x) - opF K k (opH CM K i x) = (-CM i k) • opF K k x at this
        rw [eq_add_of_sub_eq this, ← Int.cast_smul_eq_zsmul K, Int.cast_neg, neg_smul,
          add_comm, sub_eq_add_neg]
      have hih : opH CM K i (opEWord CM K j w) =
          ((CM i j : K) + (vermaWt CM i w : K)) • opEWord CM K j w := by
        rw [eq_add_of_sub_eq ih, add_smul]
      simp only [opEWord, map_add, hF, hih, map_smul, vermaWt, Int.cast_add, Int.cast_neg, smul_add]
      by_cases hjk : j = k
      · subst hjk; simp only [↓reduceIte, opH_single]; module
      · simp only [hjk, ↓reduceIte, map_zero, smul_zero, add_zero]; module

lemma verma_EF (i j : Fin r) : ⁅opE CM K i, opF K j⁆ = if i = j then opH CM K i else 0 :=
  end_ext_single K fun w => by
    change opE CM K i (opF K j _) - opF K j (opE CM K i _) = _
    simp only [opF_single, opE_single, one_smul, opEWord, add_sub_cancel_left]
    by_cases hij : i = j <;> simp [hij, smul_eq_mul]

noncomputable def adF_iter (p q : Fin r) : ℕ → Module.End K (FAlg r K)
  | 0 => opF K q
  | t + 1 => ⁅opF K p, adF_iter p q t⁆

noncomputable def adE_iter (p q : Fin r) : ℕ → Module.End K (FAlg r K)
  | 0 => opE CM K q
  | t + 1 => ⁅opE CM K p, adE_iter p q t⁆

lemma end_zsmul_app {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (n : ℤ) (a : Module.End F V) (v : V) : (n • a) v = n • a v := rfl

lemma end_zsmul_lie {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (n : ℤ) (a b : Module.End F V) : ⁅n • a, b⁆ = n • ⁅a, b⁆ := by
  apply LinearMap.ext; intro v
  change (n • a) (b v) - b ((n • a) v) = n • (a (b v) - b (a v))
  simp [map_zsmul, zsmul_sub]

lemma end_lie_zsmul {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (n : ℤ) (a b : Module.End F V) : ⁅a, n • b⁆ = n • ⁅a, b⁆ := by
  apply LinearMap.ext; intro v
  change a ((n • b) v) - (n • b) (a v) = n • (a (b v) - b (a v))
  simp [map_zsmul, zsmul_sub]

lemma end_leibniz {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (a b c : Module.End F V) : ⁅a, ⁅b, c⁆⁆ = ⁅⁅a, b⁆, c⁆ + ⁅b, ⁅a, c⁆⁆ := by
  apply LinearMap.ext; intro v
  change a (b (c v) - c (b v)) - (b (c (a v)) - c (b (a v))) =
    ((a (b (c v)) - b (a (c v))) - c (a (b v) - b (a v))) +
    (b (a (c v) - c (a v)) - (a (c (b v)) - c (a (b v))))
  simp only [map_sub]; abel

lemma end_zero_lie {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (a : Module.End F V) : ⁅(0 : Module.End F V), a⁆ = 0 :=
  LinearMap.ext fun v => by change (0 : V) - a 0 = 0; simp

lemma end_lie_zero {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (a : Module.End F V) : ⁅a, (0 : Module.End F V)⁆ = 0 :=
  LinearMap.ext fun v => by change a 0 - 0 = 0; simp

lemma end_neg_lie {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (a b : Module.End F V) : ⁅-a, b⁆ = -⁅a, b⁆ :=
  LinearMap.ext fun v => by change -a (b v) - b (-a v) = -(a (b v) - b (a v)); simp; abel

lemma end_lie_neg {F V : Type} [CommRing F] [AddCommGroup V] [Module F V]
    (a b : Module.End F V) : ⁅a, -b⁆ = -⁅a, b⁆ :=
  LinearMap.ext fun v => by change a (-b v) - -b (a v) = -(a (b v) - b (a v)); simp; abel

lemma H_adF_iter (i p q : Fin r) (t : ℕ) :
    ⁅opH CM K i, adF_iter K p q t⁆ = (-(t : ℤ) * CM i p - CM i q) • adF_iter K p q t := by
  induction t with
  | zero => simp [adF_iter, verma_HF]
  | succ t ih =>
    simp only [adF_iter]; rw [end_leibniz, verma_HF, ih, end_zsmul_lie, end_lie_zsmul, ← add_smul]
    congr 1; push_cast; ring

lemma H_adE_iter (i p q : Fin r) (t : ℕ) :
    ⁅opH CM K i, adE_iter CM K p q t⁆ = ((t : ℤ) * CM i p + CM i q) • adE_iter CM K p q t := by
  induction t with
  | zero => simp [adE_iter, verma_HE]
  | succ t ih =>
    simp only [adE_iter]; rw [end_leibniz, verma_HE, ih, end_zsmul_lie, end_lie_zsmul, ← add_smul]
    congr 1; push_cast; ring

lemma E_comm_adF_serre (hdiag : ∀ i, CM i i = 2) (hsym0 : ∀ i j, CM i j = 0 → CM j i = 0)
    {p q : Fin r} (hpq : p ≠ q) (hneg : CM p q ≤ 0) (k : Fin r) :
    ⁅opE CM K k, adF_iter K p q (1 - CM p q).toNat⁆ = 0 := by
  set m : ℕ := (1 - CM p q).toNat
  have hm_eq : (m : ℤ) = 1 - CM p q := Int.toNat_of_nonneg (by omega)
  by_cases hkp : k = p
  · subst hkp
    have hstep : ∀ t : ℕ, ⁅opE CM K k, adF_iter K k q (t + 1)⁆ =
        (-((t : ℤ) + 1) * ((t : ℤ) + CM k q)) • adF_iter K k q t := fun t => by
      induction t with
      | zero =>
        simp only [adF_iter, end_leibniz, verma_EF, ↓reduceIte, hpq, end_lie_zero, add_zero,
          verma_HF, Nat.cast_zero, zero_add, neg_one_mul]
      | succ t ih =>
        have hs1 : adF_iter K k q (t + 1 + 1) = ⁅opF K k, adF_iter K k q (t + 1)⁆ := rfl
        have hs0 : ⁅opF K k, adF_iter K k q t⁆ = adF_iter K k q (t + 1) := rfl
        rw [hs1, end_leibniz, verma_EF, if_pos rfl, ih, H_adF_iter,
          hdiag, end_lie_zsmul, hs0, ← add_zsmul]
        congr 1; push_cast; ring
    obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [ht, hstep t, show (t : ℤ) + CM k q = 0 by omega, mul_zero, zero_smul]
  · by_cases hkq : k = q
    · subst hkq
      have h1 : ⁅opE CM K k, adF_iter K p k 1⁆ = (CM k p) • opF K p := by
        simp only [adF_iter, end_leibniz, verma_EF, Ne.symm hpq, ↓reduceIte, end_zero_lie, zero_add]
        rw [← lie_skew _ (opH CM K k), verma_HF, end_neg_zsmul, neg_neg]
      obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
      rw [hd]
      cases d with
      | zero => rw [zero_add, h1, hsym0 p k (by omega), zero_smul]
      | succ d =>
        clear hd
        induction d with
        | zero =>
          rw [adF_iter, end_leibniz, verma_EF, if_neg (Ne.symm hpq), end_zero_lie, zero_add,
            h1, end_lie_zsmul, end_lie_self, smul_zero]
        | succ d ih =>
          rw [adF_iter, end_leibniz, verma_EF, if_neg (Ne.symm hpq), end_zero_lie, zero_add, ih, end_lie_zero]
    · have : ∀ t, ⁅opE CM K k, adF_iter K p q t⁆ = 0 := fun t => by
        induction t with
        | zero => simp [adF_iter, verma_EF, hkq]
        | succ t ih => simp [adF_iter, end_leibniz, verma_EF, hkp, ih, end_zero_lie, end_lie_zero]
      exact this m

lemma adE_serre_eq_zero (hdiag : ∀ i, CM i i = 2) (hsym0 : ∀ i j, CM i j = 0 → CM j i = 0)
    {p q : Fin r} (hpq : p ≠ q) (hneg : CM p q ≤ 0) :
    adE_iter CM K p q (1 - CM p q).toNat = 0 := by
  set m : ℕ := (1 - CM p q).toNat
  have hm_eq : (m : ℤ) = 1 - CM p q := Int.toNat_of_nonneg (by omega)
  have hFE : ∀ a b, ⁅opF K a, opE CM K b⁆ = if a = b then -opH CM K a else 0 := fun a b => by
    rw [← lie_skew _ (opE CM K b), verma_EF]
    by_cases h : b = a
    · subst h; simp
    · have hab : a ≠ b := Ne.symm h; simp [h, hab]
  have hcommF : ∀ k : Fin r, ⁅opF K k, adE_iter CM K p q m⁆ = 0 := fun k => by
    by_cases hkp : k = p
    · subst hkp
      have hstep : ∀ t : ℕ, ⁅opF K k, adE_iter CM K k q (t + 1)⁆ =
          (-((t : ℤ) + 1) * ((t : ℤ) + CM k q)) • adE_iter CM K k q t := fun t => by
        induction t with
        | zero =>
          simp only [adE_iter, end_leibniz, hFE, ↓reduceIte, hpq, end_lie_zero, add_zero,
            end_neg_lie, verma_HE, Nat.cast_zero, zero_add]
          rw [end_neg_zsmul]
          congr 1; ring
        | succ t ih =>
          have hs1 : adE_iter CM K k q (t + 1 + 1) = ⁅opE CM K k, adE_iter CM K k q (t + 1)⁆ := rfl
          have hs0 : ⁅opE CM K k, adE_iter CM K k q t⁆ = adE_iter CM K k q (t + 1) := rfl
          rw [hs1, end_leibniz, hFE, if_pos rfl, end_neg_lie, H_adE_iter,
            hdiag, ih, end_lie_zsmul, hs0, end_neg_zsmul, ← add_zsmul]
          congr 1; push_cast; ring
      obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      rw [ht, hstep t, show (t : ℤ) + CM k q = 0 by omega, mul_zero, zero_smul]
    · by_cases hkq : k = q
      · subst hkq
        have h1 : ⁅opF K k, adE_iter CM K p k 1⁆ = (CM k p) • opE CM K p := by
          simp only [adE_iter, end_leibniz, hFE, Ne.symm hpq, ↓reduceIte, end_zero_lie, zero_add,
            end_lie_neg]
          rw [← lie_skew _ (opH CM K k), verma_HE]; exact neg_neg (CM k p • opE CM K p)
        obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
        rw [hd]
        cases d with
        | zero => rw [zero_add, h1, hsym0 p k (by omega), zero_smul]
        | succ d =>
          clear hd
          induction d with
          | zero =>
            rw [adE_iter, end_leibniz, hFE, if_neg (Ne.symm hpq), end_zero_lie, zero_add,
              h1, end_lie_zsmul, end_lie_self, smul_zero]
          | succ d ih =>
            rw [adE_iter, end_leibniz, hFE, if_neg (Ne.symm hpq), end_zero_lie, zero_add, ih, end_lie_zero]
      · have : ∀ t, ⁅opF K k, adE_iter CM K p q t⁆ = 0 := fun t => by
          induction t with
          | zero => simp [adE_iter, hFE, hkq]
          | succ t ih => simp [adE_iter, end_leibniz, hFE, hkp, ih, end_zero_lie, end_lie_zero]
        exact this m
  refine end_ext_single K fun w => ?_
  induction w with
  | nil =>
    have : ∀ t, adE_iter CM K p q t (Finsupp.single [] 1) = 0 := fun t => by
      induction t with
      | zero => simp [adE_iter, opEWord]
      | succ t ih =>
        change opE CM K p (adE_iter CM K p q t _) - adE_iter CM K p q t (opE CM K p _) = 0
        simp [ih, opEWord]
    exact this m
  | cons k w ih =>
    have hc := LinearMap.congr_fun (hcommF k) (Finsupp.single w 1)
    change opF K k (adE_iter CM K p q m (Finsupp.single w 1)) -
      adE_iter CM K p q m (opF K k (Finsupp.single w 1)) = 0 at hc
    rw [opF_single, ih] at hc; change (opF K k) 0 - _ = 0 at hc; rw [map_zero, zero_sub, neg_eq_zero] at hc; exact hc

noncomputable def prefixF : List (Fin r) → Module.End K (FAlg r K)
  | [] => LinearMap.id
  | k :: u => opF K k ∘ₗ prefixF u

def IsBadWord (w : List (Fin r)) : Prop :=
  ∃ p q : Fin r, p ≠ q ∧ (1 - CM p q).toNat ≤ w.count p ∧ 1 ≤ w.count q

lemma opF_support_mem (k : Fin r) (y : FAlg r K) {w : List (Fin r)} (hw : w ∈ (opF K k y).support) :
    ∃ z ∈ y.support, w = k :: z := by
  rw [← Finsupp.sum_single y, Finsupp.sum, map_sum] at hw
  obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  rw [opF_single] at hwz
  by_cases h : w = k :: z
  · exact ⟨z, hz, h⟩
  · rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne h] at hwz
    exact absurd rfl hwz

lemma adF_iter_counts {p q : Fin r} (hpq : p ≠ q) (n t : ℕ) (v : FAlg r K)
    (hv : ∀ z ∈ v.support, n ≤ z.count p) {w : List (Fin r)}
    (hw : w ∈ (adF_iter K p q t v).support) :
    t + n ≤ w.count p ∧ 1 ≤ w.count q := by
  induction t generalizing n v w with
  | zero =>
    obtain ⟨z, hz, rfl⟩ := opF_support_mem K q v hw
    have := hv z hz; exact ⟨by simp [Ne.symm hpq]; omega, by simp⟩
  | succ t ih =>
    rcases Finset.mem_union.mp (Finsupp.support_sub hw) with h1 | h2
    · obtain ⟨z, hz, rfl⟩ := opF_support_mem K p _ h1
      obtain ⟨hp', hq'⟩ := ih n v hv hz
      refine ⟨by simp; omega, ?_⟩
      rw [List.count_cons]; omega
    · obtain ⟨hp', hq'⟩ := ih (n + 1) (opF K p v) (fun z hz => by
        obtain ⟨z0, hz0, rfl⟩ := opF_support_mem K p v hz
        have := hv z0 hz0; simp; omega) h2
      exact ⟨by omega, hq'⟩

noncomputable def serreIdeal : Submodule K (FAlg r K) :=
  Submodule.span K {x | ∃ (u v : List (Fin r)) (p q : Fin r), p ≠ q ∧
    x = prefixF K u (adF_iter K p q (1 - CM p q).toNat (Finsupp.single v 1))}

lemma serreIdeal_coeff_zero_of_good {x : FAlg r K} (hx : x ∈ serreIdeal CM K)
    {w : List (Fin r)} (hw : ¬ IsBadWord CM w) : x w = 0 := by
  refine Submodule.span_induction (p := fun x _ => x w = 0) ?_ (by simp)
    (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun c _ _ h => by simp [h]) hx
  rintro _ ⟨u, v, p, q, hpq, rfl⟩
  by_contra hne; apply hw
  have hpre : ∀ (u' : List (Fin r)) (y : FAlg r K) {w' : List (Fin r)},
      w' ∈ (prefixF K u' y).support → ∃ z ∈ y.support, w' = u' ++ z := fun u' => by
    induction u' with
    | nil => intro y w' h; exact ⟨w', h, rfl⟩
    | cons k u' ih =>
      intro y w' h; obtain ⟨z1, hz1, rfl⟩ := opF_support_mem K k _ h
      obtain ⟨z, hz, rfl⟩ := ih y hz1; exact ⟨z, hz, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hpre u _ (Finsupp.mem_support_iff.mpr hne)
  obtain ⟨hp', hq'⟩ := adF_iter_counts K hpq 0 (1 - CM p q).toNat (Finsupp.single v 1)
    (fun _ _ => Nat.zero_le _) hz
  exact ⟨p, q, hpq, by rw [List.count_append]; omega, by rw [List.count_append]; omega⟩

lemma serreIdeal_inv_F (k : Fin r) {x : FAlg r K} (hx : x ∈ serreIdeal CM K) :
    opF K k x ∈ serreIdeal CM K :=
  Submodule.span_induction (p := fun x _ => opF K k x ∈ serreIdeal CM K)
    (by rintro _ ⟨u, v, p, q, hpq, rfl⟩; exact Submodule.subset_span ⟨k :: u, v, p, q, hpq, rfl⟩)
    (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (serreIdeal CM K).add_mem h1 h2)
    (fun c _ _ h => by rw [map_smul]; exact (serreIdeal CM K).smul_mem c h) hx

lemma serreIdeal_inv_H (k : Fin r) {x : FAlg r K} (hx : x ∈ serreIdeal CM K) :
    opH CM K k x ∈ serreIdeal CM K := by
  refine Submodule.span_induction (p := fun x _ => opH CM K k x ∈ serreIdeal CM K) ?_
    (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (serreIdeal CM K).add_mem h1 h2)
    (fun c _ _ h => by rw [map_smul]; exact (serreIdeal CM K).smul_mem c h) hx
  rintro _ ⟨u, v, p, q, hpq, rfl⟩
  induction u with
  | nil =>
    simp only [prefixF, LinearMap.id_apply]
    have hc := LinearMap.congr_fun (H_adF_iter CM K k p q (1 - CM p q).toNat) (Finsupp.single v 1)
    change opH CM K k _ - adF_iter K p q _ (opH CM K k _) = _ at hc
    have hz : ∀ (n : ℤ) (f : Module.End K (FAlg r K)) (y : FAlg r K),
        (n • f) y = (n : K) • f y :=
      fun n f y => (end_zsmul_app n f y).trans (Int.cast_smul_eq_zsmul K n (f y)).symm
    rw [eq_add_of_sub_eq hc, hz, opH_single, map_smul, ← add_smul]
    exact (serreIdeal CM K).smul_mem _ (Submodule.subset_span ⟨[], v, p, q, hpq, rfl⟩)
  | cons j u ih =>
    change opH CM K k (opF K j (prefixF K u _)) ∈ _
    have hc := LinearMap.congr_fun (verma_HF CM K k j)
      (prefixF K u (adF_iter K p q (1 - CM p q).toNat (Finsupp.single v 1)))
    change opH CM K k _ - opF K j (opH CM K k _) = _ at hc
    have hz : ∀ (n : ℤ) (f : Module.End K (FAlg r K)) (y : FAlg r K),
        (n • f) y = (n : K) • f y :=
      fun n f y => (end_zsmul_app n f y).trans (Int.cast_smul_eq_zsmul K n (f y)).symm
    rw [eq_add_of_sub_eq hc, hz]
    exact (serreIdeal CM K).add_mem
      ((serreIdeal CM K).smul_mem _ (Submodule.subset_span ⟨j :: u, v, p, q, hpq, rfl⟩))
      (serreIdeal_inv_F CM K j ih)

lemma serreIdeal_inv_E (hdiag : ∀ i, CM i i = 2) (hneg : ∀ i j, i ≠ j → CM i j ≤ 0)
    (hsym0 : ∀ i j, CM i j = 0 → CM j i = 0)
    (k : Fin r) {x : FAlg r K} (hx : x ∈ serreIdeal CM K) :
    opE CM K k x ∈ serreIdeal CM K := by
  refine Submodule.span_induction (p := fun x _ => opE CM K k x ∈ serreIdeal CM K) ?_
    (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact (serreIdeal CM K).add_mem h1 h2)
    (fun c _ _ h => by rw [map_smul]; exact (serreIdeal CM K).smul_mem c h) hx
  rintro _ ⟨u, v, p, q, hpq, rfl⟩
  induction u with
  | nil =>
    simp only [prefixF, LinearMap.id_apply]
    have hc := LinearMap.congr_fun
      (E_comm_adF_serre CM K hdiag hsym0 hpq (hneg p q hpq) k) (Finsupp.single v 1)
    change opE CM K k _ - adF_iter K p q _ (opE CM K k _) = 0 at hc
    rw [sub_eq_zero.mp hc, opE_single, one_smul, ← Finsupp.sum_single (opEWord CM K k v),
      Finsupp.sum, map_sum]
    refine (serreIdeal CM K).sum_mem fun z _ => ?_
    rw [show Finsupp.single z (opEWord CM K k v z) = (opEWord CM K k v z) • Finsupp.single z 1 by simp, map_smul]
    exact (serreIdeal CM K).smul_mem _ (Submodule.subset_span ⟨[], z, p, q, hpq, rfl⟩)
  | cons j u ih =>
    change opE CM K k (opF K j (prefixF K u _)) ∈ _
    have hc := LinearMap.congr_fun (verma_EF CM K k j)
      (prefixF K u (adF_iter K p q (1 - CM p q).toNat (Finsupp.single v 1)))
    change opE CM K k _ - opF K j (opE CM K k _) = _ at hc
    rw [eq_add_of_sub_eq hc]
    refine (serreIdeal CM K).add_mem ?_ (serreIdeal_inv_F CM K j ih)
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]
      exact serreIdeal_inv_H CM K k (Submodule.subset_span ⟨u, v, p, q, hpq, rfl⟩)
    · simp [hkj]

noncomputable def vermaRep (hdiag : ∀ i, CM i i = 2) (hneg : ∀ i j, i ≠ j → CM i j ≤ 0)
    (hsym0 : ∀ i j, CM i j = 0 → CM j i = 0) :
    Matrix.ToLieAlgebra K CM →ₗ⁅K⁆ Module.End K (FAlg r K ⧸ serreIdeal CM K) := by
  let J := serreIdeal CM K
  let desc : ∀ (f : Module.End K (FAlg r K)), (∀ x ∈ J, f x ∈ J) → Module.End K (FAlg r K ⧸ J) :=
    fun f hf => Submodule.mapQ J J f hf
  have desc_lie : ∀ f hf g hg,
      ⁅desc f hf, desc g hg⁆ = desc ⁅f, g⁆ (fun x hx => J.sub_mem (hf _ (hg x hx)) (hg _ (hf x hx))) := by
    intro f hf g hg; apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x; rfl
  have desc_zsmul : ∀ (n : ℤ) f hf, n • desc f hf = desc (n • f) (fun x hx => zsmul_mem (hf x hx) n) := by
    intro n f hf; apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x; rfl
  have desc_zero : ∀ (f : Module.End K (FAlg r K)) hf, (∀ x, f x ∈ J) → desc f hf = 0 := by
    intro f hf h; apply LinearMap.ext; intro x; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J x
    exact (Submodule.Quotient.mk_eq_zero J).mpr (h y)
  let gen : CartanMatrix.Generators (Fin r) → Module.End K (FAlg r K ⧸ J)
    | .H i => desc (opH CM K i) fun _ => serreIdeal_inv_H CM K i
    | .E i => desc (opE CM K i) fun _ => serreIdeal_inv_E CM K hdiag hneg hsym0 i
    | .F i => desc (opF K i) fun _ => serreIdeal_inv_F CM K i
  let Φ : FreeLieAlgebra K (CartanMatrix.Generators (Fin r)) →ₗ⁅K⁆ Module.End K (FAlg r K ⧸ J) :=
    FreeLieAlgebra.lift K gen
  have hof : ∀ g, Φ (FreeLieAlgebra.of K g) = gen g := fun g =>
    FreeLieAlgebra.lift_of_apply gen g
  have hkill : CartanMatrix.Relations.toIdeal K CM ≤ Φ.ker := by
    rw [CartanMatrix.Relations.toIdeal, LieSubmodule.lieSpan_le]
    rintro rel (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
      ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) <;> change Φ _ = 0
    · change Φ ⁅FreeLieAlgebra.of K (CartanMatrix.Generators.H i), FreeLieAlgebra.of K (CartanMatrix.Generators.H j)⁆ = 0
      rw [Φ.map_lie, hof, hof, desc_lie]
      exact desc_zero _ _ fun x => by
        rw [verma_HH]; exact J.zero_mem
    · simp only [CartanMatrix.Relations.EF, Function.uncurry_apply_pair]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, map_sub, Φ.map_lie]
        simp only [Function.comp_apply, hof, sub_eq_zero]
        dsimp only [gen]; rw [desc_lie]
        apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J q
        exact congrArg (Submodule.Quotient.mk (p := J))
          (by simpa using LinearMap.congr_fun (verma_EF CM K i i) x)
      · rw [if_neg hij, Φ.map_lie]; simp only [Function.comp_apply, hof]
        dsimp only [gen]; rw [desc_lie]
        exact desc_zero _ _ fun x => by
          have := LinearMap.congr_fun (verma_EF CM K i j) x
          rw [if_neg hij] at this; change (⁅opE CM K i, opF K j⁆) x ∈ J
          rw [this]; exact J.zero_mem
    · change Φ (⁅FreeLieAlgebra.of K (CartanMatrix.Generators.H i), FreeLieAlgebra.of K (CartanMatrix.Generators.E j)⁆ -
          CM i j • FreeLieAlgebra.of K (CartanMatrix.Generators.E j)) = 0
      rw [map_sub, Φ.map_lie, map_zsmul, hof, hof, desc_lie, desc_zsmul, sub_eq_zero]
      apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J q
      exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (verma_HE CM K i j) x)
    · change Φ (⁅FreeLieAlgebra.of K (CartanMatrix.Generators.H i), FreeLieAlgebra.of K (CartanMatrix.Generators.F j)⁆ +
          CM i j • FreeLieAlgebra.of K (CartanMatrix.Generators.F j)) = 0
      rw [map_add, Φ.map_lie, map_zsmul, hof, hof, desc_lie, desc_zsmul, add_eq_zero_iff_eq_neg]
      apply LinearMap.ext; intro q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J q
      change Submodule.Quotient.mk ((⁅opH CM K i, opF K j⁆) x) =
        -Submodule.Quotient.mk ((CM i j • opF K j) x)
      rw [verma_HF, ← Submodule.Quotient.mk_neg]; exact congrArg Submodule.Quotient.mk (by simp)
    · simp only [CartanMatrix.Relations.adE]
      have hiter : ∀ t : ℕ,
          Φ (((LieAlgebra.ad K _) (FreeLieAlgebra.of K (CartanMatrix.Generators.E i)))^[t] (FreeLieAlgebra.of K (CartanMatrix.Generators.E j))) =
            desc (adE_iter CM K i j t) (by
              induction t with
              | zero => intro x hx; exact serreIdeal_inv_E CM K hdiag hneg hsym0 j hx
              | succ t ih =>
                intro x hx
                exact J.sub_mem (serreIdeal_inv_E CM K hdiag hneg hsym0 i (ih x hx))
                  (ih _ (serreIdeal_inv_E CM K hdiag hneg hsym0 i hx))) := fun t => by
        induction t with
        | zero => simp [hof, gen, adE_iter]
        | succ t ih => rw [Function.iterate_succ_apply', LieAlgebra.ad_apply, Φ.map_lie, hof, ih, desc_lie]; rfl
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · have hfn : 1 - CM i j = (1 - CM i j).toNat := (Int.toNat_of_nonneg (by have := hneg i j hij; omega)).symm
        have heq_t : (-CM i j).toNat + 1 = (1 - CM i j).toNat := by have := hneg i j hij; omega
        let _ := hfn
        have hpow : ∀ (f : Module.End K (FreeLieAlgebra K (CartanMatrix.Generators (Fin r)))) (t : ℕ) y,
            (f ^ t) y = f^[t] y := fun f t y => by
          induction t with
          | zero => rfl
          | succ t ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
        have hstep : (((LieAlgebra.ad K _) (FreeLieAlgebra.of K (CartanMatrix.Generators.E i))) ^ (-CM i j).toNat)
            ⁅FreeLieAlgebra.of K (CartanMatrix.Generators.E i), FreeLieAlgebra.of K (CartanMatrix.Generators.E j)⁆ =
            (((LieAlgebra.ad K _) (FreeLieAlgebra.of K (CartanMatrix.Generators.E i)))^[(-CM i j).toNat + 1])
              (FreeLieAlgebra.of K (CartanMatrix.Generators.E j)) := by rw [hpow]; rfl
        simpa only [Function.uncurry_apply_pair, Function.comp_apply, hij, ↓reduceIte,
          hstep, heq_t, hiter] using
          desc_zero (adE_iter CM K i j (1 - CM i j).toNat) _ fun x => by
            rw [adE_serre_eq_zero CM K hdiag hsym0 hij (hneg i j hij)]; exact J.zero_mem
    · simp only [CartanMatrix.Relations.adF]
      have hiter : ∀ t : ℕ,
          Φ (((LieAlgebra.ad K _) (FreeLieAlgebra.of K (CartanMatrix.Generators.F i)))^[t] (FreeLieAlgebra.of K (CartanMatrix.Generators.F j))) =
            desc (adF_iter K i j t) (by
              induction t with
              | zero => intro x hx; exact serreIdeal_inv_F CM K j hx
              | succ t ih =>
                intro x hx
                exact J.sub_mem (serreIdeal_inv_F CM K i (ih x hx))
                  (ih _ (serreIdeal_inv_F CM K i hx))) := fun t => by
        induction t with
        | zero => simp [hof, gen, adF_iter]
        | succ t ih => rw [Function.iterate_succ_apply', LieAlgebra.ad_apply, Φ.map_lie, hof, ih, desc_lie]; rfl
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · have heq_t : (-CM i j).toNat + 1 = (1 - CM i j).toNat := by have := hneg i j hij; omega
        have hpow : ∀ (f : Module.End K (FreeLieAlgebra K (CartanMatrix.Generators (Fin r)))) (t : ℕ) y,
            (f ^ t) y = f^[t] y := fun f t y => by
          induction t with
          | zero => rfl
          | succ t ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
        have hstep : (((LieAlgebra.ad K _) (FreeLieAlgebra.of K (CartanMatrix.Generators.F i))) ^ (-CM i j).toNat)
            ⁅FreeLieAlgebra.of K (CartanMatrix.Generators.F i), FreeLieAlgebra.of K (CartanMatrix.Generators.F j)⁆ =
            (((LieAlgebra.ad K _) (FreeLieAlgebra.of K (CartanMatrix.Generators.F i)))^[(-CM i j).toNat + 1])
              (FreeLieAlgebra.of K (CartanMatrix.Generators.F j)) := by rw [hpow]; rfl
        simpa only [Function.uncurry_apply_pair, Function.comp_apply, hij, ↓reduceIte,
          hstep, heq_t, hiter] using
          desc_zero (adF_iter K i j (1 - CM i j).toNat) _ fun x => by
            rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
            refine J.sum_mem fun v _ => ?_
            rw [show Finsupp.single v (x v) = (x v) • Finsupp.single v 1 by simp, map_smul]
            exact J.smul_mem _ (Submodule.subset_span ⟨[], v, i, j, hij, rfl⟩)
  let Irel := CartanMatrix.Relations.toIdeal K CM
  let linMap : Matrix.ToLieAlgebra K CM →ₗ[K] Module.End K (FAlg r K ⧸ J) :=
    Submodule.liftQ Irel.toSubmodule Φ.toLinearMap hkill
  exact
    { linMap with
      map_lie' := fun {a b} => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Irel.toSubmodule a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Irel.toSubmodule b
        exact Φ.map_lie x y }

lemma vermaRep_mk (hdiag : ∀ i, CM i i = 2) (hneg : ∀ i j, i ≠ j → CM i j ≤ 0)
    (hsym0 : ∀ i j, CM i j = 0 → CM j i = 0)
    (g : CartanMatrix.Generators (Fin r)) (x : FAlg r K) :
    vermaRep CM K hdiag hneg hsym0
      (LieSubmodule.Quotient.mk (FreeLieAlgebra.of K g)) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (match g with
        | .H i => opH CM K i x | .E i => opE CM K i x | .F i => opF K i x) := by
  have hlift : ∀ g0 : CartanMatrix.Generators (Fin r),
      vermaRep CM K hdiag hneg hsym0 (LieSubmodule.Quotient.mk (FreeLieAlgebra.of K g0)) =
        match g0 with
        | .H i => Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) (opH CM K i)
            fun _ => serreIdeal_inv_H CM K i
        | .E i => Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) (opE CM K i)
            fun _ => serreIdeal_inv_E CM K hdiag hneg hsym0 i
        | .F i => Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) (opF K i)
            fun _ => serreIdeal_inv_F CM K i := fun g0 => by
    let gen : CartanMatrix.Generators (Fin r) → Module.End K (FAlg r K ⧸ serreIdeal CM K) := fun g1 =>
      match g1 with
      | .H i => Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) (opH CM K i)
          fun _ => serreIdeal_inv_H CM K i
      | .E i => Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) (opE CM K i)
          fun _ => serreIdeal_inv_E CM K hdiag hneg hsym0 i
      | .F i => Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) (opF K i)
          fun _ => serreIdeal_inv_F CM K i
    exact FreeLieAlgebra.lift_of_apply gen g0
  rw [hlift g]; cases g <;> rfl

lemma linIndep_3r_toLieAlgebra [CharZero K] (hdiag : ∀ i, CM i i = 2) (hneg : ∀ i j, i ≠ j → CM i j ≤ 0)
    (hsym0 : ∀ i j, CM i j = 0 → CM j i = 0) (hdet : CM.det ≠ 0) :
    ∃ v : Fin (3 * r) → Matrix.ToLieAlgebra K CM, LinearIndependent K v := by
  let ρ := vermaRep CM K hdiag hneg hsym0
  let mkG : CartanMatrix.Generators (Fin r) → Matrix.ToLieAlgebra K CM := fun g =>
    LieSubmodule.Quotient.mk (FreeLieAlgebra.of K g)
  have hgood1 : ∀ j : Fin r, ¬ IsBadWord CM [j] := by
    rintro j ⟨p, q, hpq, hp, hq⟩
    have h1p : 1 ≤ (1 - CM p q).toNat := by have := hneg p q hpq; omega
    have hcp : 1 ≤ [j].count p := le_trans h1p hp
    have hjp : j = p := by by_contra h; simp [h] at hcp
    have hjq : j = q := by by_contra h; simp [h] at hq
    exact hpq (hjp.symm.trans hjq)
  let e3 : Fin (3 * r) ≃ CartanMatrix.Generators (Fin r) :=
    finProdFinEquiv.symm.trans
      { toFun := fun ⟨t, i⟩ => match t with | 0 => CartanMatrix.Generators.H i | 1 => CartanMatrix.Generators.E i | 2 => CartanMatrix.Generators.F i
        invFun := fun g => match g with | .H i => (0, i) | .E i => (1, i) | .F i => (2, i)
        left_inv := fun ⟨t, _⟩ => by fin_cases t <;> rfl
        right_inv := fun g => by cases g <;> rfl }
  let _ : Fintype (CartanMatrix.Generators (Fin r)) := Fintype.ofEquiv _ e3
  have hli_g : LinearIndependent K (ρ ∘ mkG) := Fintype.linearIndependent_iff.mpr fun c hc => by
    have app : ∀ (v w : List (Fin r)), ¬ IsBadWord CM w →
        (∑ i : Fin r, (c (CartanMatrix.Generators.H i) • opH CM K i + c (CartanMatrix.Generators.E i) • opE CM K i + c (CartanMatrix.Generators.F i) • opF K i))
          (Finsupp.single v 1) w = 0 := fun v w hw => by
      have h0 := LinearMap.congr_fun hc (Submodule.Quotient.mk (Finsupp.single v 1))
      have hsplit : ∀ f : CartanMatrix.Generators (Fin r) → FAlg r K ⧸ serreIdeal CM K,
          ∑ g, f g = ∑ i : Fin r, (f (CartanMatrix.Generators.H i) + f (CartanMatrix.Generators.E i) + f (CartanMatrix.Generators.F i)) := fun f => by
        rw [← e3.sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three]
        simp [e3, Finset.sum_add_distrib]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, LinearMap.zero_apply] at h0
      rw [hsplit (fun g => c g • (ρ (mkG g)) (Submodule.Quotient.mk (Finsupp.single v 1)))] at h0
      have hterm_q : ∀ i : Fin r,
          c (CartanMatrix.Generators.H i) • (ρ (mkG (CartanMatrix.Generators.H i))) (Submodule.Quotient.mk (Finsupp.single v 1)) +
          c (CartanMatrix.Generators.E i) • (ρ (mkG (CartanMatrix.Generators.E i))) (Submodule.Quotient.mk (Finsupp.single v 1)) +
          c (CartanMatrix.Generators.F i) • (ρ (mkG (CartanMatrix.Generators.F i))) (Submodule.Quotient.mk (Finsupp.single v 1)) =
          (serreIdeal CM K).mkQ
            ((c (CartanMatrix.Generators.H i) • opH CM K i + c (CartanMatrix.Generators.E i) • opE CM K i + c (CartanMatrix.Generators.F i) • opF K i)
              (Finsupp.single v 1)) := fun i => by
        dsimp only [ρ, mkG]
        rw [vermaRep_mk, vermaRep_mk, vermaRep_mk, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          map_add, map_add, map_smul, map_smul, map_smul]
        rfl
      simp only [hterm_q] at h0
      rw [← map_sum (serreIdeal CM K).mkQ, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at h0
      convert serreIdeal_coeff_zero_of_good CM K h0 hw using 2
      simp [LinearMap.sum_apply]
    have hcF : ∀ j : Fin r, c (CartanMatrix.Generators.F j) = 0 := fun j => by
      simpa [LinearMap.sum_apply, opEWord, vermaWt, Finsupp.single_apply, eq_comm] using app [] [j] (hgood1 j)
    have hcH : ∀ i : Fin r, c (CartanMatrix.Generators.H i) = 0 := by
      have hvec : Matrix.vecMul (fun i => c (CartanMatrix.Generators.H i)) (CM.map (Int.castRingHom K)) = 0 := by
        ext j
        have := app [j] [j] (hgood1 j)
        simp [hcF, LinearMap.sum_apply, opEWord, vermaWt] at this
        simpa [Matrix.vecMul, dotProduct, mul_comm, neg_eq_zero, ← Finset.sum_neg_distrib] using this
      have hdetK : (CM.map (Int.castRingHom K)).det ≠ 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdet
      have := congrArg (fun u => Matrix.vecMul u (CM.map (Int.castRingHom K)).adjugate) hvec
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
        Matrix.zero_vecMul] at this
      exact fun i => (mul_eq_zero.mp (congrFun this i)).resolve_left hdetK
    have hcE : ∀ j : Fin r, c (CartanMatrix.Generators.E j) = 0 := fun j => by
      have := app [j, j] [j] (hgood1 j)
      simpa [hcF, hcH, LinearMap.sum_apply, opEWord, vermaWt, hdiag,
        apply_ite (opF K j)] using this
    intro g; cases g with | H i => exact hcH i | E i => exact hcE i | F i => exact hcF i
  exact ⟨mkG ∘ e3, (hli_g.comp e3 e3.injective).of_comp ρ.toLinearMap⟩

lemma linIndep_9_G2 [CharZero K] :
    ∃ v : Fin 9 → Matrix.ToLieAlgebra K CartanMatrix.G₂, LinearIndependent K v := by
  let CM := CartanMatrix.G₂
  have hdiag : ∀ i : Fin 2, CM i i = 2 := by intro i; fin_cases i <;> decide
  have hneg : ∀ i j : Fin 2, i ≠ j → CM i j ≤ 0 := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [CM, CartanMatrix.G₂]
  have hsym0 : ∀ i j : Fin 2, CM i j = 0 → CM j i = 0 := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp [CM, CartanMatrix.G₂] at h
  let ρ := vermaRep CM K hdiag hneg hsym0
  let mkG : CartanMatrix.Generators (Fin 2) → Matrix.ToLieAlgebra K CM := fun g =>
    LieSubmodule.Quotient.mk (FreeLieAlgebra.of K g)
  let f0 := mkG (CartanMatrix.Generators.F 0); let f1 := mkG (CartanMatrix.Generators.F 1)
  let v : Fin 9 → Matrix.ToLieAlgebra K CM :=
    ![mkG (CartanMatrix.Generators.H 0), mkG (CartanMatrix.Generators.H 1), mkG (CartanMatrix.Generators.E 0), mkG (CartanMatrix.Generators.E 1), f0, f1,
      ⁅f0, f1⁆, ⁅f0, ⁅f0, f1⁆⁆, ⁅f0, ⁅f0, ⁅f0, f1⁆⁆⁆]
  refine ⟨v, LinearIndependent.of_comp ρ.toLinearMap (Fintype.linearIndependent_iff.mpr fun c hc => ?_)⟩
  have hgood : ∀ w : List (Fin 2), w.count 0 ≤ 3 → w.count 1 ≤ 1 → ¬ IsBadWord CM w := by
    rintro w h0c h1c ⟨p, q, hpq, hp, hq⟩
    fin_cases p <;> fin_cases q <;> (try contradiction)
    · have h4 : (1 - CM 0 1).toNat = 4 := by decide
      have hp' : (1 - CM 0 1).toNat ≤ w.count 0 := hp
      omega
    · have h2 : (1 - CM 1 0).toNat = 2 := by decide
      have hp' : (1 - CM 1 0).toNat ≤ w.count 1 := hp
      omega
  let F0 := opF K (0 : Fin 2); let F1 := opF K (1 : Fin 2)
  let big : Module.End K (FAlg 2 K) :=
    c 0 • opH CM K 0 + c 1 • opH CM K 1 + c 2 • opE CM K 0 + c 3 • opE CM K 1 +
    c 4 • F0 + c 5 • F1 + c 6 • ⁅F0, F1⁆ + c 7 • ⁅F0, ⁅F0, F1⁆⁆ + c 8 • ⁅F0, ⁅F0, ⁅F0, F1⁆⁆⁆
  have app : ∀ (u w : List (Fin 2)), w.count 0 ≤ 3 → w.count 1 ≤ 1 →
      big (Finsupp.single u 1) w = 0 := fun u w hw0 hw1 => by
    have h0' := LinearMap.congr_fun hc (Submodule.Quotient.mk (Finsupp.single u 1))
    have hbrQ : ∀ (A B : Module.End K (FAlg 2 K)) hA hB (x : FAlg 2 K),
        (⁅Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) A hA,
          Submodule.mapQ (serreIdeal CM K) (serreIdeal CM K) B hB⁆) (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk ((⁅A, B⁆) x) := fun _ _ _ _ _ => rfl
    have heq : (∑ k : Fin 9, c k • ρ (v k)) (Submodule.Quotient.mk (Finsupp.single u 1)) =
        Submodule.Quotient.mk (big (Finsupp.single u 1)) := by
      have hH : ∀ i x, ρ (mkG (CartanMatrix.Generators.H i)) (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (opH CM K i x) :=
        fun i x => vermaRep_mk CM K hdiag hneg hsym0 (CartanMatrix.Generators.H i) x
      have hE : ∀ i x, ρ (mkG (CartanMatrix.Generators.E i)) (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (opE CM K i x) :=
        fun i x => vermaRep_mk CM K hdiag hneg hsym0 (CartanMatrix.Generators.E i) x
      have hF : ∀ i x, ρ (mkG (CartanMatrix.Generators.F i)) (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (opF K i x) :=
        fun i x => vermaRep_mk CM K hdiag hneg hsym0 (CartanMatrix.Generators.F i) x
      have hlie_app : ∀ (P Q : Module.End K (FAlg 2 K ⧸ serreIdeal CM K)) y,
          ⁅P, Q⁆ y = P (Q y) - Q (P y) := fun _ _ _ => rfl
      have hlie_a0 : ∀ (P Q : Module.End K (FAlg 2 K)) y,
          ⁅P, Q⁆ y = P (Q y) - Q (P y) := fun _ _ _ => rfl
      let _ := hbrQ
      have hsum9 : ∀ f : Fin 9 → Module.End K (FAlg 2 K ⧸ serreIdeal CM K),
          ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f => by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]; rfl
      rw [hsum9]
      simp only [Fin.isValue, LinearMap.add_apply, LinearMap.smul_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f0, f1,
        LieHom.map_lie, hlie_app, hH, hE, hF, big, F0, F1, hlie_a0,
        ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul,
        ← Submodule.Quotient.mk_add]
    change (∑ k : Fin 9, c k • ρ (v k)) (Submodule.Quotient.mk (Finsupp.single u 1)) = 0 at h0'
    rw [heq, Submodule.Quotient.mk_eq_zero] at h0'
    exact serreIdeal_coeff_zero_of_good CM K h0' (hgood w hw0 hw1)
  have ca : ∀ (A B : Module.End K (FAlg 2 K)) x, ⁅A, B⁆ x = A (B x) - B (A x) := fun _ _ _ => rfl
  have c4 : c 4 = 0 := by simpa [big, F0, F1, ca, opEWord, vermaWt] using app [] [0] (by decide) (by decide)
  have c5 : c 5 = 0 := by simpa [big, F0, F1, ca, opEWord, vermaWt] using app [] [1] (by decide) (by decide)
  have c6 : c 6 = 0 := by simpa [big, F0, F1, ca, opEWord, vermaWt] using app [] [0, 1] (by decide) (by decide)
  have c7 : c 7 = 0 := by simpa [big, F0, F1, ca, opEWord, vermaWt] using app [] [0, 0, 1] (by decide) (by decide)
  have c8 : c 8 = 0 := by simpa [big, F0, F1, ca, opEWord, vermaWt] using app [] [0, 0, 0, 1] (by decide) (by decide)
  have hcm00 : CM 0 0 = 2 := rfl
  have hcm01 : CM 0 1 = -3 := rfl
  have hcm10 : CM 1 0 = -1 := rfl
  have hcm11 : CM 1 1 = 2 := rfl
  have eH0 : -2 * c 0 + c 1 = 0 := by
    have h := app [0] [0] (by decide) (by decide)
    simp [big, c4, c5, c6, c7, c8, opEWord, vermaWt, hcm00, hcm10] at h
    linear_combination h
  have eH1 : 3 * c 0 - 2 * c 1 = 0 := by
    have h := app [1] [1] (by decide) (by decide)
    simp [big, c4, c5, c6, c7, c8, opEWord, vermaWt, hcm01, hcm11] at h
    linear_combination h
  have c0 : c 0 = 0 := by linear_combination -(2 * eH0 + eH1)
  have c1 : c 1 = 0 := by linear_combination -(3 * eH0 + 2 * eH1)
  have c2 : c 2 = 0 := by
    simpa [big, c0, c1, c4, c5, c6, c7, c8, opEWord, vermaWt, CM, CartanMatrix.G₂] using
      app [0, 0] [0] (by decide) (by decide)
  have c3 : c 3 = 0 := by
    simpa [big, c0, c1, c2, c4, c5, c6, c7, c8, opEWord, vermaWt, CM, CartanMatrix.G₂] using
      app [1, 1] [1] (by decide) (by decide)
  intro k; fin_cases k <;> assumption

end SerreVerma

theorem G18_not_exceptionalType : ¬ G18.IsExceptionalType := by
  let K := AlgebraicClosure ℚ
  obtain ⟨sd⟩ : Nonempty (SplitData K) := ⟨splitDataAlgClosure⟩
  have hfr : Module.finrank K (G18.lieAlgebra K) = 8 :=
    (LinearEquiv.finrank_eq (G18_lieEquiv_sl3 sd).toLinearEquiv).trans (finrank_sl3 K)
  have : FiniteDimensional K (G18.lieAlgebra K) :=
    Module.Finite.equiv (G18_lieEquiv_sl3 sd).symm.toLinearEquiv
  have hlt : ∀ m : ℕ, 8 < m → Module.finrank K (G18.lieAlgebra K) < m :=
    fun m hm => by rw [hfr]; exact hm
  rintro ⟨d, hd, hcases⟩
  rcases hcases with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨v, hli⟩ := linIndep_9_G2 K
    exact not_directSum_equiv hd (hlt 9 (by norm_num)) v hli e
  · obtain ⟨v, hli⟩ := linIndep_3r_toLieAlgebra CartanMatrix.F₄ K
      (by intro i; fin_cases i <;> rfl)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by decide)
    exact not_directSum_equiv hd (hlt 12 (by norm_num)) v hli e
  · obtain ⟨v, hli⟩ := linIndep_3r_toLieAlgebra CartanMatrix.E₆ K
      (by intro i; fin_cases i <;> rfl)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by
        let B : Matrix (Fin 6) (Fin 6) ℤ := !![4, 3, 5, 6, 4, 2; 3, 6, 6, 9, 6, 3; 5, 6, 10, 12, 8, 4; 6, 9, 12, 18, 12, 6; 4, 6, 8, 12, 10, 5; 2, 3, 4, 6, 5, 4]
        have hmul : CartanMatrix.E₆ * B = (3 : ℤ) • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> decide
        intro h0
        have := congrArg Matrix.det hmul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
        norm_num at this)
    exact not_directSum_equiv hd (hlt 18 (by norm_num)) v hli e
  · obtain ⟨v, hli⟩ := linIndep_3r_toLieAlgebra CartanMatrix.E₇ K
      (by intro i; fin_cases i <;> rfl)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by
        let B : Matrix (Fin 7) (Fin 7) ℤ := !![4, 4, 6, 8, 6, 4, 2; 4, 7, 8, 12, 9, 6, 3; 6, 8, 12, 16, 12, 8, 4; 8, 12, 16, 24, 18, 12, 6; 6, 9, 12, 18, 15, 10, 5; 4, 6, 8, 12, 10, 8, 4; 2, 3, 4, 6, 5, 4, 3]
        have hmul : CartanMatrix.E₇ * B = (2 : ℤ) • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> decide
        intro h0
        have := congrArg Matrix.det hmul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
        norm_num at this)
    exact not_directSum_equiv hd (hlt 21 (by norm_num)) v hli e
  · obtain ⟨v, hli⟩ := linIndep_3r_toLieAlgebra CartanMatrix.E₈ K
      (by intro i; fin_cases i <;> rfl)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by intro i j; fin_cases i <;> fin_cases j <;> decide)
      (by
        let B : Matrix (Fin 8) (Fin 8) ℤ := !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4; 10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3; 2, 3, 4, 6, 5, 4, 3, 2]
        have hmul : CartanMatrix.E₈ * B = (1 : ℤ) • 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> decide
        intro h0
        have := congrArg Matrix.det hmul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
        norm_num at this)
    exact not_directSum_equiv hd (hlt 24 (by norm_num)) v hli e

/-! ### Section 6: $G_{18}$ is not $\mathbb{Q}$-isogenous to $\mathrm{SL}_1(B)$ for any division algebra $B$ -/

lemma sl3_trace_cube {K : Type} [Field K] (Y : Matrix (Fin 3) (Fin 3) K) (htr : Y.trace = 0) :
    (Y ^ 3).trace = 3 * Y.det := by
  have h0 : Y 2 2 = -(Y 0 0 + Y 1 1) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr; linear_combination htr
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.det_fin_three, Fin.sum_univ_three, Fin.isValue, h0]
  ring

lemma exists_upperTriangular_conj3 {K : Type} [Field K] [IsAlgClosed K]
    (Y : Matrix (Fin 3) (Fin 3) K) :
    ∃ P : (Matrix (Fin 3) (Fin 3) K)ˣ,
      (P.inv * Y * P.val) 1 0 = 0 ∧ (P.inv * Y * P.val) 2 0 = 0 ∧ (P.inv * Y * P.val) 2 1 = 0 := by
  have eig : ∀ {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) K),
      ∃ (μ : K) (v : Fin n → K), v ≠ 0 ∧ A.mulVec v = μ • v := by
    intro n _ A
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A.charpoly (by
      rw [Matrix.charpoly_degree_eq_dim]; exact by simp [NeZero.ne n])
    have hdet : (A - μ • 1).det = 0 := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hμ
      have hneg : A - μ • 1 = -(Matrix.scalar (Fin n) μ - A) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hneg, Matrix.det_neg, hμ, mul_zero]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact ⟨μ, v, hv0, hv⟩
  have extend_col0 : ∀ {n : ℕ} (v : Fin (n + 1) → K), v ≠ 0 →
      ∃ Q : (Matrix (Fin (n + 1)) (Fin (n + 1)) K)ˣ, (fun i => Q.val i 0) = v := by
    intro n v hv
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hv
    let perm := Equiv.swap (0 : Fin (n + 1)) i0
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j =>
      if j = 0 then v i else if i = perm j then 1 else 0
    have hMdet : M.det ≠ 0 := by
      let P0 : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.of fun i j => if j = perm i then 1 else 0
      have hPM : (P0 * M).det = v i0 := by
        have htri : Matrix.BlockTriangular (P0 * M).transpose id := fun i j hij => by
          have hlt : j.1 < i.1 := hij
          have hi0' : i ≠ 0 := fun h => by rw [h] at hlt; exact Nat.not_lt_zero j.1 hlt
          have hji : perm j ≠ perm i := perm.injective.ne (Fin.ne_of_val_ne (Nat.ne_of_lt hlt))
          simp only [Matrix.transpose_apply, Matrix.mul_apply, P0, M, Matrix.of_apply, if_neg hi0']
          rw [Finset.sum_eq_single (perm j)
            (fun k _ hk => by rw [if_neg hk, zero_mul]) (by simp)]
          rw [if_pos rfl, if_neg hji, mul_zero]
        rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
        simp only [Matrix.transpose_apply]
        have hd0 : (P0 * M) 0 0 = v i0 := by simp [Matrix.mul_apply, P0, M, perm]
        have hdj : ∀ j : Fin n, (P0 * M) j.succ j.succ = 1 := fun j => by
          simp [Matrix.mul_apply, P0, M, Fin.succ_ne_zero]
        simp [hd0, hdj]
      intro h0; rw [Matrix.det_mul, h0, mul_zero] at hPM; exact hi0 hPM.symm
    exact ⟨Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hMdet),
      by ext i; change M i 0 = v i; simp [M]⟩
  obtain ⟨μ0, v0, hv0, hYv0⟩ := eig Y
  obtain ⟨Q1, hQ1⟩ := extend_col0 v0 hv0
  let Y1 := Q1.inv * Y * Q1.val
  have hY1_col0 : Y1 1 0 = 0 ∧ Y1 2 0 = 0 := by
    have hQ1v : Q1.val.mulVec (Pi.single 0 1) = v0 := by ext i; simp [Matrix.mulVec_single, ← hQ1]
    have hinv : Q1.inv.mulVec v0 = Pi.single 0 1 := by
      rw [← hQ1v, Matrix.mulVec_mulVec, Q1.inv_val, Matrix.one_mulVec]
    have hcol : (Q1.inv * (Y * Q1.val)).mulVec (Pi.single 0 1) = μ0 • Pi.single 0 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ1v, hYv0, Matrix.mulVec_smul, hinv]
    exact ⟨by simpa [Y1, Matrix.mul_assoc, Matrix.mulVec_single] using congrFun hcol 1,
           by simpa [Y1, Matrix.mul_assoc, Matrix.mulVec_single] using congrFun hcol 2⟩
  let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => Y1 i.succ j.succ
  obtain ⟨μ1, u1, hu1, hBu1⟩ := eig B
  obtain ⟨R2, hR2⟩ := extend_col0 u1 hu1
  let blk : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 3) (Fin 3) K := fun N =>
    !![1, 0, 0; 0, N 0 0, N 0 1; 0, N 1 0, N 1 1]
  have blk_mul : ∀ U V : Matrix (Fin 2) (Fin 2) K, blk U * blk V = blk (U * V) := fun U V => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [blk, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have blk_one : blk 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [blk]
  let Q2 : (Matrix (Fin 3) (Fin 3) K)ˣ :=
    { val := blk R2.val, inv := blk R2.inv,
      val_inv := by rw [blk_mul, R2.val_inv, blk_one],
      inv_val := by rw [blk_mul, R2.inv_val, blk_one] }
  have hmulQ : (Q1 * Q2).inv * Y * (Q1 * Q2).val = Q2.inv * Y1 * Q2.val := by
    change Q2.inv * Q1.inv * Y * (Q1.val * Q2.val) = _; simp only [Y1, Matrix.mul_assoc]
  refine ⟨Q1 * Q2, ?_, ?_, ?_⟩
  · rw [hmulQ]
    simp [Q2, blk, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      hY1_col0.1, hY1_col0.2]
  · rw [hmulQ]
    simp [Q2, blk, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      hY1_col0.1, hY1_col0.2]
  · rw [hmulQ]
    have hR2u : R2.val.mulVec (Pi.single 0 1) = u1 := by ext i; simp [Matrix.mulVec_single, ← hR2]
    have hinv : R2.inv.mulVec u1 = Pi.single 0 1 := by
      rw [← hR2u, Matrix.mulVec_mulVec, R2.inv_val, Matrix.one_mulVec]
    have hc : (R2.inv * (B * R2.val)).mulVec (Pi.single 0 1) = μ1 • Pi.single 0 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR2u, hBu1, Matrix.mulVec_smul, hinv]
    have hB10 : (R2.inv * B * R2.val) 1 0 = 0 := by
      simpa [Matrix.mul_assoc, Matrix.mulVec_single] using congrFun hc 1
    have hent : (Q2.inv * Y1 * Q2.val) 2 1 = (R2.inv * B * R2.val) 1 0 := by
      simp [Q2, blk, B, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_two]
    rw [hent, hB10]

lemma sl3_casimir_identity {K : Type} [Field K] [IsAlgClosed K]
    (Y : LieAlgebra.SpecialLinear.sl (Fin 3) K) :
    (144 : K) * LinearMap.trace K _ ((LieAlgebra.ad K _ Y) ^ 6) -
      (11 : K) * (LinearMap.trace K _ ((LieAlgebra.ad K _ Y) ^ 2)) ^ 3 =
      (-23328 : K) * Y.1.det ^ 2 := by
  obtain ⟨P, h10, h20, h21⟩ := exists_upperTriangular_conj3 Y.1
  let Tmat := P.inv * Y.1 * P.val
  have hT_tr : Tmat.trace = 0 := by
    rw [Matrix.trace_mul_cycle P.inv, P.val_inv, Matrix.one_mul]; exact Y.2
  let T : LieAlgebra.SpecialLinear.sl (Fin 3) K := ⟨Tmat, hT_tr⟩
  let conjP : LieAlgebra.SpecialLinear.sl (Fin 3) K ≃ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin 3) K :=
    { toFun := fun M => ⟨P.inv * M.1 * P.val, by
        change (P.inv * M.1 * P.val).trace = 0
        rw [Matrix.trace_mul_cycle P.inv, P.val_inv, Matrix.one_mul]; exact M.2⟩
      invFun := fun M => ⟨P.val * M.1 * P.inv, by
        change (P.val * M.1 * P.inv).trace = 0
        rw [Matrix.trace_mul_cycle P.val, P.inv_val, Matrix.one_mul]; exact M.2⟩
      left_inv := fun M => Subtype.ext (by
        change P.val * (P.inv * M.1 * P.val) * P.inv = M.1
        rw [← Matrix.mul_assoc P.val, ← Matrix.mul_assoc P.val, P.val_inv, Matrix.one_mul,
          Matrix.mul_assoc, P.val_inv, Matrix.mul_one])
      right_inv := fun M => Subtype.ext (by
        change P.inv * (P.val * M.1 * P.inv) * P.val = M.1
        rw [← Matrix.mul_assoc P.inv, ← Matrix.mul_assoc P.inv, P.inv_val, Matrix.one_mul,
          Matrix.mul_assoc, P.inv_val, Matrix.mul_one])
      map_add' := fun _ _ => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ => Subtype.ext (by simp)
      map_lie' := fun {M N} => Subtype.ext <| by
        change P.inv * (M.1 * N.1 - N.1 * M.1) * P.val =
          (P.inv * M.1 * P.val) * (P.inv * N.1 * P.val) - (P.inv * N.1 * P.val) * (P.inv * M.1 * P.val)
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        simp only [← Matrix.mul_assoc P.val P.inv, P.val_inv, Matrix.one_mul] }
  have had_pow : ∀ k : ℕ, LinearMap.trace K _ ((LieAlgebra.ad K _ Y) ^ k) =
      LinearMap.trace K _ ((LieAlgebra.ad K _ T) ^ k) := fun k => by
    have hpk : conjP.symm.toLinearEquiv.conj ((LieAlgebra.ad K _ T) ^ k) = (LieAlgebra.ad K _ Y) ^ k := by
      induction k with
      | zero => exact LinearMap.ext fun M => conjP.symm_apply_apply M
      | succ k ih =>
        apply LinearMap.ext; intro M; apply conjP.toLinearEquiv.injective
        have h1 : ((LieAlgebra.ad K _ T) ^ k) (conjP M) = conjP (((LieAlgebra.ad K _ Y) ^ k) M) := by
          have h0 := congrArg conjP (LinearMap.congr_fun ih M)
          change conjP (conjP.symm (((LieAlgebra.ad K _ T) ^ k) (conjP M))) = _ at h0
          rwa [conjP.apply_symm_apply] at h0
        have hT : conjP Y = T := Subtype.ext rfl
        calc conjP ((conjP.symm.toLinearEquiv.conj ((LieAlgebra.ad K _ T) ^ (k + 1))) M)
            = conjP (conjP.symm (((LieAlgebra.ad K _ T) ^ (k + 1)) (conjP M))) := rfl
          _ = ⁅T, ((LieAlgebra.ad K _ T) ^ k) (conjP M)⁆ := by
              rw [conjP.apply_symm_apply, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
          _ = ⁅conjP Y, conjP (((LieAlgebra.ad K _ Y) ^ k) M)⁆ := by rw [h1, hT]
          _ = conjP (((LieAlgebra.ad K _ Y) ^ (k + 1)) M) := by
              rw [← conjP.map_lie, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    rw [← hpk]; exact LinearMap.trace_conj' _ conjP.symm.toLinearEquiv
  have hdet : Y.1.det = Tmat.det := by
    calc Y.1.det = (P.inv * P.val).det * Y.1.det := by rw [P.inv_val, Matrix.det_one, one_mul]
      _ = Tmat.det := by dsimp [Tmat]; simp only [Matrix.det_mul]; ring
  rw [had_pow 6, had_pow 2, hdet]
  let b8 := (sl3Basis K).reindex (Equiv.swap (0 : Fin 8) 1)
  let A := LinearMap.toMatrix b8 b8 (LieAlgebra.ad K _ T)
  have h22 : Tmat 2 2 = -(Tmat 0 0 + Tmat 1 1) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at hT_tr; linear_combination hT_tr
  let crd : LieAlgebra.SpecialLinear.sl (Fin 3) K → Fin 8 → K := fun M =>
    ![M.1 0 2, M.1 0 1, M.1 1 2, M.1 0 0, M.1 1 1, M.1 1 0, M.1 2 1, M.1 2 0]
  have hA_eq : ∀ i j : Fin 8, A i j = crd ⁅T, b8 j⁆ i := fun i j => by
    dsimp only [A, b8]; rw [LinearMap.toMatrix_apply]; fin_cases i <;> rfl
  have hcomm_e : ∀ (M : Matrix (Fin 3) (Fin 3) K) (p q r s : Fin 3),
      (M * Matrix.single p q (1 : K) - Matrix.single p q (1 : K) * M) r s =
        (if q = s then M r p else 0) - (if p = r then M q s else 0) := fun M p q r s => by
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    congr 1
    · rw [Finset.sum_eq_single p
        (fun x _ hx => by rw [Matrix.single_apply, if_neg (fun h => hx h.1.symm), mul_zero])
        (fun h => absurd (Finset.mem_univ p) h), Matrix.single_apply]
      by_cases hqs : q = s
      · rw [if_pos ⟨rfl, hqs⟩, if_pos hqs, mul_one]
      · rw [if_neg (fun h => hqs h.2), if_neg hqs, mul_zero]
    · rw [Finset.sum_eq_single q
        (fun x _ hx => by rw [Matrix.single_apply, if_neg (fun h => hx h.2.symm), zero_mul])
        (fun h => absurd (Finset.mem_univ q) h), Matrix.single_apply]
      by_cases hpr : p = r
      · rw [if_pos ⟨hpr, rfl⟩, if_pos hpr, one_mul]
      · rw [if_neg (fun h => hpr h.1), if_neg hpr, zero_mul]
  let B8 : Fin 8 → Matrix (Fin 3) (Fin 3) K :=
    ![Matrix.single 0 2 1, Matrix.single 0 1 1, Matrix.single 1 2 1,
      Matrix.single 0 0 1 - Matrix.single 2 2 1, Matrix.single 1 1 1 - Matrix.single 2 2 1,
      Matrix.single 1 0 1, Matrix.single 2 1 1, Matrix.single 2 0 1]
  have hB_val : ∀ j : Fin 8, (b8 j).1 = B8 j := fun j => by
    have hsw : ∀ k : Fin 8, (Equiv.swap (0 : Fin 8) 1) k = ![1, 0, 2, 3, 4, 5, 6, 7] k := by
      decide
    rw [show b8 j = sl3Basis K ((Equiv.swap (0 : Fin 8) 1) j) from
      Module.Basis.reindex_apply _ _ _, hsw j]
    fin_cases j <;>
      simp [B8, sl3Basis, Fin.sum_univ_eight]
  have hA_ut : ∀ ⦃i j : Fin 8⦄, j < i → A i j = 0 := fun i j hij => by
    rw [hA_eq]
    have hbrj : (⁅T, b8 j⁆).1 = Tmat * B8 j - B8 j * Tmat := by rw [← hB_val j]; rfl
    have h1 : ∀ (p q r s : Fin 3), (q ≠ s ∨ Tmat r p = 0) → (p ≠ r ∨ Tmat q s = 0) →
        (Tmat * Matrix.single p q (1 : K) - Matrix.single p q (1 : K) * Tmat) r s = 0 :=
      fun p q r s hq hp => by
        rw [hcomm_e]
        have a1 : (if q = s then Tmat r p else 0) = 0 := by rcases hq with h | h <;> simp [h]
        have a2 : (if p = r then Tmat q s else 0) = 0 := by rcases hp with h | h <;> simp [h]
        rw [a1, a2, sub_self]
    have h2 : ∀ (p r s : Fin 3),
        (p ≠ s ∨ Tmat r p = 0) → (p ≠ r ∨ Tmat p s = 0) →
        ((2 : Fin 3) ≠ s ∨ Tmat r 2 = 0) → ((2 : Fin 3) ≠ r ∨ Tmat 2 s = 0) →
        (Tmat * (Matrix.single p p (1 : K) - Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : K)) -
          (Matrix.single p p (1 : K) - Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : K)) * Tmat) r s = 0 :=
      fun p r s a b c d => by
        have hs : Tmat * (Matrix.single p p 1 - Matrix.single 2 2 1) -
            (Matrix.single p p 1 - Matrix.single 2 2 1) * Tmat =
            (Tmat * Matrix.single p p 1 - Matrix.single p p 1 * Tmat) -
            (Tmat * Matrix.single 2 2 1 - Matrix.single 2 2 1 * Tmat) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hs, Matrix.sub_apply, h1 p p r s a b, h1 2 2 r s c d, sub_self]
    have h00 : ∀ (p r : Fin 3),
        (Tmat * Matrix.single p p (1 : K) - Matrix.single p p (1 : K) * Tmat) r r = 0 :=
      fun p r => by rw [hcomm_e]; by_cases h : p = r <;> simp [h]
    have h2d : ∀ (p r : Fin 3),
        (Tmat * (Matrix.single p p (1 : K) - Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : K)) -
          (Matrix.single p p (1 : K) - Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : K)) * Tmat) r r = 0 :=
      fun p r => by
        have hs : Tmat * (Matrix.single p p 1 - Matrix.single 2 2 1) -
            (Matrix.single p p 1 - Matrix.single 2 2 1) * Tmat =
            (Tmat * Matrix.single p p 1 - Matrix.single p p 1 * Tmat) -
            (Tmat * Matrix.single 2 2 1 - Matrix.single 2 2 1 * Tmat) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        rw [hs, Matrix.sub_apply, h00, h00, sub_self]
    let pairOf : Fin 8 → Fin 3 × Fin 3 :=
      ![(0, 2), (0, 1), (1, 2), (0, 0), (1, 1), (1, 0), (2, 1), (2, 0)]
    have hcr : crd ⁅T, b8 j⁆ i = (Tmat * B8 j - B8 j * Tmat) (pairOf i).1 (pairOf i).2 := by
      rw [← hbrj]; fin_cases i <;> rfl
    rw [hcr]
    have go1 : ∀ (p q : Fin 3), B8 j = Matrix.single p q 1 →
        (q ≠ (pairOf i).2 ∨ Tmat (pairOf i).1 p = 0) →
        (p ≠ (pairOf i).1 ∨ Tmat q (pairOf i).2 = 0) →
        (Tmat * B8 j - B8 j * Tmat) (pairOf i).1 (pairOf i).2 = 0 :=
      fun p q he a b => by rw [he]; exact h1 p q _ _ a b
    have chk : ∀ r s : Fin 3, (1 : Fin 3) = r ∧ (0 : Fin 3) = s ∨
        (2 : Fin 3) = r ∧ (0 : Fin 3) = s ∨ (2 : Fin 3) = r ∧ (1 : Fin 3) = s →
        Tmat r s = 0 := by
      rintro r s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact h10; exact h20; exact h21
    let _ := go1
    have sol : ∀ (p q r s : Fin 3),
        ((q ≠ s ∨ ((1 : Fin 3) = r ∧ (0 : Fin 3) = p ∨ (2 : Fin 3) = r ∧ (0 : Fin 3) = p ∨ (2 : Fin 3) = r ∧ (1 : Fin 3) = p)) ∧
         (p ≠ r ∨ ((1 : Fin 3) = q ∧ (0 : Fin 3) = s ∨ (2 : Fin 3) = q ∧ (0 : Fin 3) = s ∨ (2 : Fin 3) = q ∧ (1 : Fin 3) = s))) →
        (Tmat * Matrix.single p q (1 : K) - Matrix.single p q (1 : K) * Tmat) r s = 0 :=
      fun p q r s ⟨a, b⟩ => h1 p q r s (a.imp_right (chk r p)) (b.imp_right (chk q s))
    have sol2 : ∀ (p r s : Fin 3),
        (r = s ∨
          ((p ≠ s ∨ ((1 : Fin 3) = r ∧ (0 : Fin 3) = p ∨ (2 : Fin 3) = r ∧ (0 : Fin 3) = p ∨ (2 : Fin 3) = r ∧ (1 : Fin 3) = p)) ∧
           (p ≠ r ∨ ((1 : Fin 3) = p ∧ (0 : Fin 3) = s ∨ (2 : Fin 3) = p ∧ (0 : Fin 3) = s ∨ (2 : Fin 3) = p ∧ (1 : Fin 3) = s)) ∧
           ((2 : Fin 3) ≠ s ∨ ((1 : Fin 3) = r ∧ (0 : Fin 3) = 2 ∨ (2 : Fin 3) = r ∧ (0 : Fin 3) = 2 ∨ (2 : Fin 3) = r ∧ (1 : Fin 3) = 2)) ∧
           ((2 : Fin 3) ≠ r ∨ ((1 : Fin 3) = 2 ∧ (0 : Fin 3) = s ∨ (2 : Fin 3) = 2 ∧ (0 : Fin 3) = s ∨ (2 : Fin 3) = 2 ∧ (1 : Fin 3) = s)))) →
        (Tmat * (Matrix.single p p (1 : K) - Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : K)) -
          (Matrix.single p p (1 : K) - Matrix.single (2 : Fin 3) (2 : Fin 3) (1 : K)) * Tmat) r s = 0 := by
      rintro p r s (rfl | ⟨a, b, c, d⟩)
      · exact h2d p r
      · exact h2 p r s (a.imp_right (chk r p)) (b.imp_right (chk p s)) (c.imp_right (chk r 2)) (d.imp_right (chk 2 s))
    let Em : Fin 3 → Fin 3 → Matrix (Fin 3) (Fin 3) K := fun r s => Matrix.single r s (1 : K)
    fin_cases j
    · change (Tmat * Em 0 2 - Em 0 2 * Tmat) (pairOf i).1 (pairOf i).2 = 0
      fin_cases i <;> first | exact absurd hij (by decide) | exact sol 0 2 _ _ (by decide)
    · change (Tmat * Em 0 1 - Em 0 1 * Tmat) (pairOf i).1 (pairOf i).2 = 0
      fin_cases i <;> first | exact absurd hij (by decide) | exact sol 0 1 _ _ (by decide)
    · change (Tmat * Em 1 2 - Em 1 2 * Tmat) (pairOf i).1 (pairOf i).2 = 0
      fin_cases i <;> first | exact absurd hij (by decide) | exact sol 1 2 _ _ (by decide)
    · change (Tmat * (Em 0 0 - Em 2 2) - (Em 0 0 - Em 2 2) * Tmat) (pairOf i).1 (pairOf i).2 = 0
      fin_cases i <;> first | exact absurd hij (by decide) | exact sol2 0 _ _ (by decide)
    · change (Tmat * (Em 1 1 - Em 2 2) - (Em 1 1 - Em 2 2) * Tmat) (pairOf i).1 (pairOf i).2 = 0
      fin_cases i <;> first | exact absurd hij (by decide) | exact sol2 1 _ _ (by decide)
    · change (Tmat * Em 1 0 - Em 1 0 * Tmat) (pairOf i).1 (pairOf i).2 = 0
      fin_cases i <;> first | exact absurd hij (by decide) | exact sol 1 0 _ _ (by decide)
    · change (Tmat * Em 2 1 - Em 2 1 * Tmat) (pairOf i).1 (pairOf i).2 = 0
      fin_cases i <;> first | exact absurd hij (by decide) | exact sol 2 1 _ _ (by decide)
    · fin_cases i <;> exact absurd hij (by decide)
  have hpow_ut : ∀ k : ℕ, (∀ ⦃i j : Fin 8⦄, j < i → (A ^ k) i j = 0) ∧ ∀ i, (A ^ k) i i = (A i i) ^ k := fun k => by
    induction k with
    | zero => exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_gt hij),
        fun _ => by rw [pow_zero, pow_zero, Matrix.one_apply_eq]⟩
    | succ k ih =>
      refine ⟨fun i j hij => by
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases hlt : j < t
        · rw [hA_ut hlt, mul_zero]
        · rw [ih.1 (lt_of_le_of_lt (not_lt.mp hlt) hij), zero_mul], fun i => ?_⟩
      rw [pow_succ, pow_succ, Matrix.mul_apply,
        Finset.sum_eq_single i (fun t _ hti => ?_) (by simp), ih.2 i]
      by_cases hlt : i < t
      · rw [hA_ut hlt, mul_zero]
      · rw [ih.1 (lt_of_le_of_ne (not_lt.mp hlt) hti), zero_mul]
  have htr_pow : ∀ k : ℕ, LinearMap.trace K _ ((LieAlgebra.ad K _ T) ^ k) = ∑ i : Fin 8, (A i i) ^ k := fun k => by
    rw [LinearMap.trace_eq_matrix_trace K b8]
    have hmp : LinearMap.toMatrix b8 b8 ((LieAlgebra.ad K _ T) ^ k) = A ^ k :=
      map_pow (LinearMap.toMatrixAlgEquiv b8) (LieAlgebra.ad K _ T) k
    rw [hmp]
    exact Finset.sum_congr rfl fun i _ => (hpow_ut k).2 i
  rw [htr_pow 6, htr_pow 2]
  set a := Tmat 0 0; set b := Tmat 1 1
  have hbr : ∀ j, (⁅T, b8 j⁆).1 = Tmat * (b8 j).1 - (b8 j).1 * Tmat := fun _ => rfl
  have d0 : A 0 0 = 2 * a + b := by rw [hA_eq]; simp [crd, hbr, hB_val, B8, hcomm_e, h22, a, b]; ring
  have d1 : A 1 1 = a - b := by rw [hA_eq]; simp [crd, hbr, hB_val, B8, hcomm_e, a, b]
  have d2 : A 2 2 = a + 2 * b := by rw [hA_eq]; simp [crd, hbr, hB_val, B8, hcomm_e, h22, a, b]; ring
  have d3 : A 3 3 = 0 := by
    rw [hA_eq]; simp [crd, hbr, hB_val, B8, Matrix.mul_sub, Matrix.sub_mul]
  have d4 : A 4 4 = 0 := by
    rw [hA_eq]; simp [crd, hbr, hB_val, B8, Matrix.mul_sub, Matrix.sub_mul]
  have d5 : A 5 5 = b - a := by rw [hA_eq]; simp [crd, hbr, hB_val, B8, hcomm_e, a, b]
  have d6 : A 6 6 = -(a + 2 * b) := by rw [hA_eq]; simp [crd, hbr, hB_val, B8, hcomm_e, h22, a, b]; ring
  have d7 : A 7 7 = -(2 * a + b) := by rw [hA_eq]; simp [crd, hbr, hB_val, B8, hcomm_e, h22, a, b]; ring
  have hdetT : Tmat.det = a * b * (-(a + b)) := by
    have e10 : Tmat 1 0 = 0 := h10
    have e20 : Tmat 2 0 = 0 := h20
    have e21 : Tmat 2 1 = 0 := h21
    rw [Matrix.det_fin_three]; simp only [Fin.isValue, e10, e20, e21, h22, a, b]; ring
  rw [hdetT, Fin.sum_univ_eight, Fin.sum_univ_eight, d0, d1, d2, d3, d4, d5, d6, d7]; ring

lemma derivedSeries_baseChange_equiv_aux (K B : Type) [Field K] [Algebra ℚ K]
    [Ring B] [Algebra ℚ B] :
    ∃ iD : TensorProduct ℚ K (LieAlgebra.derivedSeries ℚ B 1) ≃ₗ[K]
        LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1,
      ∀ (k : K) (b : LieAlgebra.derivedSeries ℚ B 1),
        (iD (TensorProduct.tmul ℚ k b)).1 = TensorProduct.tmul ℚ k b.1 := by
  let A := TensorProduct ℚ K B
  let D1B := LieAlgebra.derivedSeries ℚ B 1
  let D1A := LieAlgebra.derivedSeries K A 1
  have hbr_A : ∀ u v : A, ⁅u, v⁆ = u * v - v * u := fun u v => by
    induction u using TensorProduct.induction_on with
    | zero => rw [zero_lie, zero_mul, mul_zero, sub_self]
    | add u1 u2 ih1 ih2 => rw [add_lie, ih1, ih2, add_mul, mul_add]; abel
    | tmul k1 b1 =>
      let u0 : A := TensorProduct.tmul ℚ k1 b1
      change ⁅u0, v⁆ = u0 * v - v * u0
      induction v using TensorProduct.induction_on with
      | zero => rw [lie_zero u0, mul_zero, zero_mul, sub_self]
      | add v1 v2 ih1 ih2 => rw [lie_add u0, ih1, ih2, mul_add, add_mul]; abel
      | tmul k2 b2 =>
        change TensorProduct.tmul ℚ (k1 * k2) ⁅b1, b2⁆ = _
        rw [Ring.lie_def, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm k2 k1]
  have mem_D1A : ∀ x : A,
      x ∈ D1A ↔ x ∈ Submodule.span K {z : A | ∃ u v : A, z = u * v - v * u} := fun x => by
    let SA := Submodule.span K {z : A | ∃ u v : A, z = u * v - v * u}
    refine ⟨fun hx => ?_, fun hx => Submodule.span_induction (p := fun z _ => z ∈ D1A)
      (by rintro _ ⟨u, v, rfl⟩; rw [← hbr_A]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v))
      D1A.zero_mem (fun _ _ _ _ => D1A.add_mem) (fun c _ _ => D1A.smul_mem c) hx⟩
    let JA : LieIdeal K A :=
      { SA with lie_mem := fun {u v} _ => by rw [hbr_A]; exact Submodule.subset_span ⟨u, v, rfl⟩ }
    have hle : D1A ≤ JA := by
      change ⁅(⊤ : LieIdeal K A), (⊤ : LieIdeal K A)⁆ ≤ JA
      rw [LieSubmodule.lie_le_iff]
      intro u _ v _; change ⁅u, v⁆ ∈ SA; rw [hbr_A]; exact Submodule.subset_span ⟨u, v, rfl⟩
    exact hle hx
  have mem_D1B : ∀ x : B,
      x ∈ D1B ↔ x ∈ Submodule.span ℚ {z : B | ∃ u v : B, z = u * v - v * u} := fun x => by
    let SB := Submodule.span ℚ {z : B | ∃ u v : B, z = u * v - v * u}
    refine ⟨fun hx => ?_, fun hx => Submodule.span_induction (p := fun z _ => z ∈ D1B)
      (by rintro _ ⟨u, v, rfl⟩; rw [← Ring.lie_def]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v))
      D1B.zero_mem (fun _ _ _ _ => D1B.add_mem) (fun c _ _ => D1B.smul_mem c) hx⟩
    let JB : LieIdeal ℚ B :=
      { SB with lie_mem := fun {u v} _ => by rw [Ring.lie_def]; exact Submodule.subset_span ⟨u, v, rfl⟩ }
    have hle : D1B ≤ JB := by
      change ⁅(⊤ : LieIdeal ℚ B), (⊤ : LieIdeal ℚ B)⁆ ≤ JB
      rw [LieSubmodule.lie_le_iff]
      intro u _ v _; change ⁅u, v⁆ ∈ SB; rw [Ring.lie_def]; exact Submodule.subset_span ⟨u, v, rfl⟩
    exact hle hx
  have tmul_mem_D1A : ∀ (k : K) (b : D1B), TensorProduct.tmul ℚ k b.1 ∈ D1A := fun k b => by
    rw [mem_D1A]
    have h1 : TensorProduct.tmul ℚ (1 : K) b.1 ∈
        Submodule.span K {z : A | ∃ u v : A, z = u * v - v * u} :=
      Submodule.span_induction (p := fun z _ => TensorProduct.tmul ℚ (1 : K) z ∈ _)
        (by rintro _ ⟨u, v, rfl⟩; rw [TensorProduct.tmul_sub]
            exact Submodule.subset_span ⟨TensorProduct.tmul ℚ 1 u, TensorProduct.tmul ℚ 1 v, by
              rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩)
        (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => by rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ h1 h2)
        (fun q a _ h => by
          have hq : TensorProduct.tmul ℚ (1 : K) (q • a) =
              (algebraMap ℚ K q) • (TensorProduct.tmul ℚ (1 : K) a : A) := by
            symm
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              Algebra.algebraMap_eq_smul_one q, TensorProduct.smul_tmul]
          rw [hq]; exact Submodule.smul_mem _ (algebraMap ℚ K q) h) ((mem_D1B b.1).mp b.2)
    have hk : k • (TensorProduct.tmul ℚ (1 : K) b.1 : A) = TensorProduct.tmul ℚ k b.1 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← hk]; exact Submodule.smul_mem _ k h1
  let iD0 : K →ₗ[ℚ] D1B →ₗ[ℚ] D1A :=
    { toFun := fun k =>
        { toFun := fun b => ⟨TensorProduct.tmul ℚ k b.1, tmul_mem_D1A k b⟩
          map_add' := fun b1 b2 => Subtype.ext (TensorProduct.tmul_add k b1.1 b2.1)
          map_smul' := fun q b => Subtype.ext
            ((TensorProduct.smul_tmul q k b.1).symm.trans (TensorProduct.smul_tmul' q k b.1).symm) }
      map_add' := fun k1 k2 => LinearMap.ext fun b => Subtype.ext (TensorProduct.add_tmul k1 k2 b.1)
      map_smul' := fun q k => LinearMap.ext fun b => Subtype.ext (TensorProduct.smul_tmul' q k b.1).symm }
  let iD : TensorProduct ℚ K D1B →ₗ[K] D1A :=
    { toFun := TensorProduct.lift iD0
      map_add' := map_add _
      map_smul' := fun c z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul k b => apply Subtype.ext; change (c * k) ⊗ₜ[ℚ] b.1 = c • (k ⊗ₜ[ℚ] b.1); simp [TensorProduct.smul_tmul']
        | add u v hu hv => simp [smul_add, map_add, hu, hv] }
  have hiD_bij : Function.Bijective iD := by
    refine ⟨fun u v h => Module.Flat.lTensor_preserves_injective_linearMap
      (M := K) D1B.toSubmodule.subtype Subtype.val_injective ?_, fun ⟨a, ha⟩ => ?_⟩
    · have hc : ∀ z, LinearMap.lTensor K D1B.toSubmodule.subtype z = (iD z).1 := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul _ _ => rfl
        | add _ _ h1 h2 => simp [map_add, h1, h2]
      rw [hc, hc, h]
    · have hsp : a ∈ Submodule.span K (Set.range fun b : D1B => TensorProduct.tmul ℚ (1 : K) b.1) :=
        Submodule.span_induction (p := fun a _ => a ∈ Submodule.span K _)
          (by rintro _ ⟨u, v, rfl⟩
              induction u using TensorProduct.induction_on with
              | zero => simp
              | add u1 u2 h1 h2 =>
                rw [show (u1 + u2) * v - v * (u1 + u2) = (u1 * v - v * u1) + (u2 * v - v * u2) by noncomm_ring]
                exact Submodule.add_mem _ h1 h2
              | tmul k1 b1 =>
                induction v using TensorProduct.induction_on with
                | zero => simp
                | add v1 v2 h1 h2 =>
                  rw [show _ * (v1 + v2) - (v1 + v2) * _ = (_ * v1 - v1 * _) + (_ * v2 - v2 * _) by noncomm_ring]
                  exact Submodule.add_mem _ h1 h2
                | tmul k2 b2 =>
                  have heq : TensorProduct.tmul ℚ k1 b1 * TensorProduct.tmul ℚ k2 b2 -
                      TensorProduct.tmul ℚ k2 b2 * TensorProduct.tmul ℚ k1 b1 =
                      (k1 * k2) • TensorProduct.tmul ℚ (1 : K) (b1 * b2 - b2 * b1) := by
                    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                      mul_comm k2 k1, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
                      TensorProduct.tmul_sub]
                  have hb_mem : b1 * b2 - b2 * b1 ∈ D1B := by
                    rw [← Ring.lie_def]
                    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b1) (LieSubmodule.mem_top b2)
                  rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span
                    ⟨⟨_, hb_mem⟩, rfl⟩))
          (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
          (fun c _ _ => Submodule.smul_mem _ c) ((mem_D1A a).mp ha)
      obtain ⟨z, hz⟩ : ∃ z, (iD z).1 = a :=
        Submodule.span_induction (p := fun a _ => ∃ z, (iD z).1 = a)
          (by rintro _ ⟨b, rfl⟩; exact ⟨TensorProduct.tmul ℚ 1 b, rfl⟩) ⟨0, by simp⟩
          (by rintro _ _ _ _ ⟨z1, rfl⟩ ⟨z2, rfl⟩; exact ⟨z1 + z2, by simp [map_add]⟩)
          (by rintro c _ _ ⟨z, rfl⟩; exact ⟨c • z, by simp [map_smul]⟩) hsp
      exact ⟨z, Subtype.ext hz⟩
  exact ⟨LinearEquiv.ofBijective iD hiD_bij, fun _ _ => rfl⟩

noncomputable def matToTensor (K n : Type) [Field K] [Algebra ℚ K] [Fintype n] [DecidableEq n] :
    Matrix n n K →ₗ[ℚ] TensorProduct ℚ K (Matrix n n ℚ) where
  toFun M := ∑ ij : n × n, TensorProduct.tmul ℚ (M ij.1 ij.2) (Matrix.single ij.1 ij.2 (1 : ℚ))
  map_add' M N := by simp only [Matrix.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' q M := by
    change (∑ ij : n × n, TensorProduct.tmul ℚ ((q • M) ij.1 ij.2)
      (Matrix.single ij.1 ij.2 (1 : ℚ))) = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Matrix.smul_apply, TensorProduct.smul_tmul']; rfl

lemma matrix_tmul_expand {K n : Type} [Field K] [Algebra ℚ K] [Fintype n] [DecidableEq n]
    (c : K) (M : Matrix n n ℚ) :
    matToTensor K n (c • M.map (algebraMap ℚ K)) = TensorProduct.tmul ℚ c M := by
  change (∑ ij : n × n, TensorProduct.tmul ℚ (c * algebraMap ℚ K (M ij.1 ij.2))
    (Matrix.single ij.1 ij.2 (1 : ℚ))) = _
  have hM : M = ∑ ij : n × n, M ij.1 ij.2 • Matrix.single ij.1 ij.2 (1 : ℚ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (i, j)
      (fun p _ hp => if_neg fun h : p.1 = i ∧ p.2 = j => hp (Prod.ext h.1 h.2))
      (fun h => absurd (Finset.mem_univ (i, j)) h), if_pos ⟨rfl, rfl⟩]
  conv_rhs => rw [hM]
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  have h1 : c * algebraMap ℚ K (M ij.1 ij.2) = M ij.1 ij.2 • c := by
    rw [Algebra.smul_def, mul_comm]
  rw [h1]
  exact TensorProduct.smul_tmul (M ij.1 ij.2) c (Matrix.single ij.1 ij.2 (1 : ℚ))

lemma G18_lie_baseChange_equiv (K : Type) [Field K] [Algebra ℚ K]
    (hfrQ : Module.finrank ℚ (G18.lieAlgebra ℚ) = 8)
    (hfrK : Module.finrank K (G18.lieAlgebra K) = 8)
    [FiniteDimensional ℚ (G18.lieAlgebra ℚ)] [FiniteDimensional K (G18.lieAlgebra K)] :
    ∃ eG : TensorProduct ℚ K (G18.lieAlgebra ℚ) ≃ₗ[K] G18.lieAlgebra K,
      ∀ (c : K) (X : G18.lieAlgebra ℚ),
        (eG (TensorProduct.tmul ℚ c X)).1 = c • X.1.map (algebraMap ℚ K) := by
  let emb : G18.lieAlgebra ℚ → G18.lieAlgebra K := fun X =>
    ⟨X.1.map (algebraMap ℚ K), mapQ_mem_lie K X.1 X.2⟩
  have hemb_add : ∀ X Y : G18.lieAlgebra ℚ, emb (X + Y) = emb X + emb Y := fun X Y =>
    Subtype.ext (Matrix.ext fun i j => map_add (algebraMap ℚ K) (X.1 i j) (Y.1 i j))
  have hemb_smul : ∀ (q : ℚ) (X : G18.lieAlgebra ℚ),
      emb (q • X) = algebraMap ℚ K q • emb X := fun q X =>
    Subtype.ext (Matrix.ext fun i j => by
      change algebraMap ℚ K (q * X.1 i j) = algebraMap ℚ K q * algebraMap ℚ K (X.1 i j)
      exact map_mul (algebraMap ℚ K) q (X.1 i j))
  let iG0 : K →ₗ[ℚ] G18.lieAlgebra ℚ →ₗ[ℚ] G18.lieAlgebra K :=
    { toFun := fun c =>
        { toFun := fun X => c • emb X
          map_add' := fun X Y => by rw [hemb_add, smul_add]
          map_smul' := fun q X => by
            change c • emb (q • X) = q • (c • emb X)
            rw [hemb_smul, smul_smul, mul_comm, ← smul_smul, ← algebraMap_smul K q] }
      map_add' := fun c1 c2 => LinearMap.ext fun X => add_smul c1 c2 (emb X)
      map_smul' := fun q c => LinearMap.ext fun X => by
        change (q • c) • emb X = q • (c • emb X)
        exact smul_assoc q c (emb X) }
  let iG : TensorProduct ℚ K (G18.lieAlgebra ℚ) →ₗ[K] G18.lieAlgebra K :=
    { toFun := TensorProduct.lift iG0
      map_add' := map_add _
      map_smul' := fun c z => by
        change TensorProduct.lift iG0 (c • z) = c • TensorProduct.lift iG0 z
        induction z using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul d X =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul,
            TensorProduct.lift.tmul]
          exact mul_smul c d (emb X)
        | add u v h1 h2 => rw [smul_add, map_add, map_add, smul_add, h1, h2] }
  have hiG_tmul : ∀ (c : K) (X : G18.lieAlgebra ℚ),
      (iG (TensorProduct.tmul ℚ c X)).1 = c • X.1.map (algebraMap ℚ K) := fun _ _ => rfl
  have hiG_inj : Function.Injective iG := fun u v huv => by
    let fromM := matToTensor K (Fin 18)
    have hret : ∀ z, fromM (iG z).1 =
        LinearMap.lTensor K (G18.lieAlgebra ℚ).toSubmodule.subtype z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, ZeroMemClass.coe_zero, map_zero, map_zero]
      | add a b ha hb => rw [map_add, AddMemClass.coe_add, map_add, map_add, ha, hb]
      | tmul c X =>
        rw [hiG_tmul, LinearMap.lTensor_tmul, Submodule.coe_subtype]
        exact matrix_tmul_expand c X.1
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (G18.lieAlgebra ℚ).toSubmodule.subtype Subtype.val_injective (by rw [← hret, ← hret, huv])
  have hfr_eq : Module.finrank K (TensorProduct ℚ K (G18.lieAlgebra ℚ)) =
      Module.finrank K (G18.lieAlgebra K) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hfrQ, hfrK]
  exact ⟨LinearEquiv.ofBijective iG
    ⟨hiG_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp hiG_inj⟩,
    hiG_tmul⟩

lemma tensor_lie_eq (K B : Type) [Field K] [Algebra ℚ K] [Ring B] [Algebra ℚ B]
    (u v : TensorProduct ℚ K B) : ⁅u, v⁆ = u * v - v * u := by
  induction u using TensorProduct.induction_on with
  | zero => rw [zero_lie, zero_mul, mul_zero, sub_self]
  | add u1 u2 ih1 ih2 => rw [add_lie, ih1, ih2, add_mul, mul_add]; abel
  | tmul k1 b1 =>
    let u0 : TensorProduct ℚ K B := TensorProduct.tmul ℚ k1 b1
    change ⁅u0, v⁆ = u0 * v - v * u0
    induction v using TensorProduct.induction_on with
    | zero => rw [lie_zero u0, mul_zero, zero_mul, sub_self]
    | add v1 v2 ih1 ih2 => rw [lie_add u0, ih1, ih2, mul_add, add_mul]; abel
    | tmul k2 b2 =>
      change TensorProduct.tmul ℚ (k1 * k2) ⁅b1, b2⁆ = _
      rw [Ring.lie_def, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm k2 k1]

lemma divAlg_derivedSeries_lieEquiv (K B : Type) [Field K] [Algebra ℚ K]
    [Ring B] [Algebra ℚ B] (sd : SplitData K)
    (φ : G18.lieAlgebra ℚ ≃ₗ⁅ℚ⁆ LieAlgebra.derivedSeries ℚ B 1) :
    Nonempty (G18.lieAlgebra K ≃ₗ⁅K⁆
        LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1) ∧
      (∀ (k : K) (b : LieAlgebra.derivedSeries ℚ B 1),
        TensorProduct.tmul ℚ k b.1 ∈ LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1) := by
  let D1B := LieAlgebra.derivedSeries ℚ B 1
  let D1A := LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1
  obtain ⟨eD, heD_tmul⟩ := derivedSeries_baseChange_equiv_aux K B
  have hmem : ∀ (k : K) (b : D1B), TensorProduct.tmul ℚ k b.1 ∈ D1A := fun k b => by
    rw [← heD_tmul k b]; exact (eD (TensorProduct.tmul ℚ k b)).2
  let eK := G18_lieEquiv_sl3 sd
  have : FiniteDimensional K (G18.lieAlgebra K) := Module.Finite.equiv eK.symm.toLinearEquiv
  have hfrK : Module.finrank K (G18.lieAlgebra K) = 8 :=
    (LinearEquiv.finrank_eq eK.toLinearEquiv).trans (finrank_sl3 K)
  have hspan := G18_lie_span_top K
  -- G18.lieAlgebra ℚ has finrank 8 (checked via G18_lie_span_top over K):
  have hfgQ : FiniteDimensional ℚ (G18.lieAlgebra ℚ) :=
    FiniteDimensional.of_injective (G18.lieAlgebra ℚ).toSubmodule.subtype Subtype.val_injective
  let emb : G18.lieAlgebra ℚ → G18.lieAlgebra K := fun X =>
    ⟨X.1.map (algebraMap ℚ K), mapQ_mem_lie K X.1 X.2⟩
  let iG0 : K →ₗ[ℚ] G18.lieAlgebra ℚ →ₗ[ℚ] G18.lieAlgebra K :=
    { toFun := fun c =>
        { toFun := fun X => c • emb X
          map_add' := fun X Y => by
            have h : emb (X + Y) = emb X + emb Y :=
              Subtype.ext (Matrix.ext fun i j => map_add (algebraMap ℚ K) (X.1 i j) (Y.1 i j))
            rw [h, smul_add]
          map_smul' := fun q X => by
            change c • emb (q • X) = q • (c • emb X)
            have h : emb (q • X) = algebraMap ℚ K q • emb X :=
              Subtype.ext (Matrix.ext fun i j => map_mul (algebraMap ℚ K) q (X.1 i j))
            rw [h, smul_smul, mul_comm, ← smul_smul, ← algebraMap_smul K q] }
      map_add' := fun c1 c2 => LinearMap.ext fun X => add_smul c1 c2 (emb X)
      map_smul' := fun q c => LinearMap.ext fun X => smul_assoc q c (emb X) }
  let iG : TensorProduct ℚ K (G18.lieAlgebra ℚ) →ₗ[K] G18.lieAlgebra K :=
    { toFun := TensorProduct.lift iG0
      map_add' := map_add _
      map_smul' := fun c z => by
        change TensorProduct.lift iG0 (c • z) = c • TensorProduct.lift iG0 z
        induction z using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul d X =>
          rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul,
            TensorProduct.lift.tmul]
          exact mul_smul c d (emb X)
        | add u v h1 h2 => rw [smul_add, map_add, map_add, smul_add, h1, h2] }
  have hiG_surj : Function.Surjective iG := fun Z => by
    have hsp : ∀ W ∈ Submodule.span K (Set.range emb), ∃ u, iG u = W := fun W hW =>
      Submodule.span_induction (p := fun W _ => ∃ u, iG u = W)
        (by rintro _ ⟨X, rfl⟩; exact ⟨TensorProduct.tmul ℚ (1 : K) X, one_smul K (emb X)⟩)
        ⟨0, map_zero iG⟩
        (by rintro _ _ _ _ ⟨u1, rfl⟩ ⟨u2, rfl⟩; exact ⟨u1 + u2, map_add iG u1 u2⟩)
        (by rintro c _ _ ⟨u, rfl⟩; exact ⟨c • u, map_smul iG c u⟩) hW
    exact hsp Z (hspan Z)
  have hfrQ : Module.finrank ℚ (G18.lieAlgebra ℚ) = 8 := by
    have hle : Module.finrank K (G18.lieAlgebra K) ≤
        Module.finrank K (TensorProduct ℚ K (G18.lieAlgebra ℚ)) :=
      LinearMap.finrank_le_finrank_of_surjective hiG_surj
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hfrK] at hle
    have hinj : Function.Injective iG := fun u v huv => by
      let fromM := matToTensor K (Fin 18)
      have hret : ∀ z, fromM (iG z).1 =
          LinearMap.lTensor K (G18.lieAlgebra ℚ).toSubmodule.subtype z := fun z => by
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, ZeroMemClass.coe_zero, map_zero, map_zero]
        | add a b ha hb => rw [map_add, AddMemClass.coe_add, map_add, map_add, ha, hb]
        | tmul c X =>
          rw [LinearMap.lTensor_tmul, Submodule.coe_subtype]
          have hv : (iG (TensorProduct.tmul ℚ c X)).1 = c • X.1.map (algebraMap ℚ K) := rfl
          rw [hv]; exact matrix_tmul_expand c X.1
      exact Module.Flat.lTensor_preserves_injective_linearMap
        (G18.lieAlgebra ℚ).toSubmodule.subtype Subtype.val_injective (by rw [← hret, ← hret, huv])
    have hge : Module.finrank K (TensorProduct ℚ K (G18.lieAlgebra ℚ)) ≤
        Module.finrank K (G18.lieAlgebra K) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hfrK] at hge
    exact le_antisymm hge hle
  obtain ⟨eG, heG_tmul⟩ := G18_lie_baseChange_equiv K hfrQ hfrK
  let eφK : TensorProduct ℚ K (G18.lieAlgebra ℚ) ≃ₗ[K] TensorProduct ℚ K D1B :=
    LinearEquiv.baseChange ℚ K (G18.lieAlgebra ℚ) D1B φ.toLinearEquiv
  refine ⟨⟨mkLieEquiv (eG.symm.trans (eφK.trans eD)) fun a b => ?_⟩, hmem⟩
  obtain ⟨ua, rfl⟩ := eG.surjective a
  obtain ⟨ub, rfl⟩ := eG.surjective b
  change eD (eφK (eG.symm ⁅eG ua, eG ub⁆)) =
    ⁅eD (eφK (eG.symm (eG ua))), eD (eφK (eG.symm (eG ub)))⁆
  rw [eG.symm_apply_apply, eG.symm_apply_apply]
  induction ua using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_lie]
  | add x y hx hy =>
    simp only [map_add, add_lie] at hx hy ⊢
    rw [hx, hy]
  | tmul k1 X1 =>
    induction ub using TensorProduct.induction_on with
    | zero => simp only [map_zero, lie_zero]
    | add x y hx hy =>
      simp only [map_add, lie_add] at hx hy ⊢
      rw [hx, hy]
    | tmul k2 X2 =>
      have hbrG : ⁅eG (TensorProduct.tmul ℚ k1 X1), eG (TensorProduct.tmul ℚ k2 X2)⁆ =
          eG (TensorProduct.tmul ℚ (k1 * k2) ⁅X1, X2⁆) := by
        apply Subtype.ext
        change (eG (TensorProduct.tmul ℚ k1 X1)).1 * (eG (TensorProduct.tmul ℚ k2 X2)).1 -
            (eG (TensorProduct.tmul ℚ k2 X2)).1 * (eG (TensorProduct.tmul ℚ k1 X1)).1 = _
        rw [heG_tmul, heG_tmul, heG_tmul]
        change (k1 • X1.1.map (algebraMap ℚ K)) * (k2 • X2.1.map (algebraMap ℚ K)) -
            (k2 • X2.1.map (algebraMap ℚ K)) * (k1 • X1.1.map (algebraMap ℚ K)) =
          (k1 * k2) • (X1.1 * X2.1 - X2.1 * X1.1).map (algebraMap ℚ K)
        ext i j
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply,
          map_sub, map_sum, map_mul, smul_eq_mul, mul_sub, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hbrG, eG.symm_apply_apply]
      have he1 : eφK (TensorProduct.tmul ℚ (k1 * k2) ⁅X1, X2⁆) =
          TensorProduct.tmul ℚ (k1 * k2) (φ ⁅X1, X2⁆) := rfl
      have he2 : eφK (TensorProduct.tmul ℚ k1 X1) = TensorProduct.tmul ℚ k1 (φ X1) := rfl
      have he3 : eφK (TensorProduct.tmul ℚ k2 X2) = TensorProduct.tmul ℚ k2 (φ X2) := rfl
      rw [he1, he2, he3]
      have hval : (eD (TensorProduct.tmul ℚ (k1 * k2) (φ ⁅X1, X2⁆))).1 =
          ⁅(eD (TensorProduct.tmul ℚ k1 (φ X1))).1,
            (eD (TensorProduct.tmul ℚ k2 (φ X2))).1⁆ := by
        rw [tensor_lie_eq K B, heD_tmul, heD_tmul, heD_tmul, φ.map_lie]
        have hlieB : (⁅φ X1, φ X2⁆ : D1B).1 = (φ X1).1 * (φ X2).1 - (φ X2).1 * (φ X1).1 := rfl
        rw [hlieB, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm k2 k1]
      exact Subtype.ext hval

lemma jacobson_density_algClosed {K A SK : Type} [Field K] [IsAlgClosed K]
    [Ring A] [Algebra K A] [AddCommGroup SK] [Module K SK] [FiniteDimensional K SK]
    [Nontrivial SK] (ρ : A →ₐ[K] Module.End K SK)
    (hSK_irr : ∀ v : SK, v ≠ 0 → ∀ w : SK, ∃ a : A, ρ a v = w) :
    ∀ (k : ℕ) (v : Fin k → SK), LinearIndependent K v →
      ∀ w : Fin k → SK, ∃ a : A, ∀ j, ρ a (v j) = w j := by
  classical
  have hschur : ∀ T : Module.End K SK, (∀ a : A, T ∘ₗ ρ a = ρ a ∘ₗ T) →
      ∃ c : K, T = c • LinearMap.id := by
    intro T hT
    let bS := Module.Basis.ofVectorSpace K SK
    let M_T := LinearMap.toMatrix bS bS T
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root M_T.charpoly (by
      rw [Matrix.charpoly_degree_eq_dim, ← Module.finrank_eq_card_basis bS]
      exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := SK)).ne')
    have hdet : (M_T - c • 1).det = 0 := by
      have hcp : Polynomial.eval c M_T.charpoly = 0 := hc
      rw [Matrix.eval_charpoly M_T c] at hcp
      have heq : Matrix.scalar _ c - M_T = -(M_T - c • 1) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        ring
      rw [heq, Matrix.det_neg, mul_eq_zero] at hcp
      exact hcp.resolve_left (pow_ne_zero _ (by norm_num))
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : SK := ∑ j, u j • bS j
    have hbv : ∀ j, bS.repr v j = u j := fun j => by
      simp [v, bS.repr_self, Finsupp.single_apply]
    have hv0 : v ≠ 0 := fun h => hu0 <| funext fun j => by
      simpa [hbv j] using congrArg (fun f => bS.repr f j) h
    have hTv : (T - c • (LinearMap.id : Module.End K SK)) v = 0 := bS.repr.injective <| by
      rw [map_zero]; ext i
      have hui : ((M_T - c • 1).mulVec u) i = 0 := congrFun hu i
      simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [← hui]
      simp only [v, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, M_T,
        LinearMap.toMatrix_apply, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        bS.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [if_neg hij, if_neg (Ne.symm hij)]; ring
    refine ⟨c, LinearMap.ext fun w => ?_⟩
    obtain ⟨a, rfl⟩ := hSK_irr v hv0 w
    have hcm := LinearMap.congr_fun (hT a) v
    exact sub_eq_zero.mp (by change T (ρ a v) - c • ρ a v = 0; simp [show T (ρ a v) = ρ a (T v) from hcm,
      show T v = c • v from sub_eq_zero.mp hTv])
  intro k
  induction k with
  | zero => intro _ _ _; exact ⟨0, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro v hli w
    have hli_k : LinearIndependent K (v ∘ Fin.castSucc) := hli.comp _ (Fin.castSucc_injective k)
    have hsep : ∃ a₀ : A, (∀ j : Fin k, ρ a₀ (v j.castSucc) = 0) ∧ ρ a₀ (v (Fin.last k)) ≠ 0 := by
      by_contra hns; push Not at hns
      cases k with
      | zero => exact hli.ne_zero 0 (by simpa using hns 1 fun j => Fin.elim0 j)
      | succ m =>
        let ann0 := {a : A | ∀ j : Fin m, ρ a (v j.castSucc.castSucc) = 0}
        let u1 := v (Fin.last m).castSucc
        let u2 := v (Fin.last (m + 1))
        have hex_a : ∀ x : SK, ∃ a ∈ ann0, ρ a u1 = x := fun x => by
          obtain ⟨a, ha⟩ := ih (v ∘ Fin.castSucc) hli_k (fun j => if j = Fin.last m then x else 0)
          exact ⟨a, fun j => by simpa [Fin.castSucc_ne_last] using ha j.castSucc, by simpa using ha (Fin.last m)⟩
        have hwd : ∀ a1 ∈ ann0, ∀ a2 ∈ ann0, ρ a1 u1 = ρ a2 u1 → ρ a1 u2 = ρ a2 u2 := by
          intro a1 h1 a2 h2 heq; apply sub_eq_zero.mp
          rw [← LinearMap.sub_apply, ← map_sub]
          exact hns (a1 - a2) fun j => Fin.lastCases (by simp [map_sub, u1, heq])
            (fun i => by simp [map_sub, (h1 i).trans (h2 i).symm]) j
        let T : Module.End K SK :=
          { toFun := fun x => ρ (hex_a x).choose u2
            map_add' := fun x y =>
              let ax := (hex_a x).choose; let ay := (hex_a y).choose; let axy := (hex_a (x + y)).choose
              have hx1 : ∀ j : Fin m, ρ ax (v j.castSucc.castSucc) = 0 := (hex_a x).choose_spec.1
              have hy1 : ∀ j : Fin m, ρ ay (v j.castSucc.castSucc) = 0 := (hex_a y).choose_spec.1
              have hx2 : ρ ax u1 = x := (hex_a x).choose_spec.2
              have hy2 : ρ ay u1 = y := (hex_a y).choose_spec.2
              (hwd axy (hex_a (x + y)).choose_spec.1 (ax + ay)
                (fun j => by rw [map_add, LinearMap.add_apply, hx1 j, hy1 j, add_zero])
                (by rw [map_add, LinearMap.add_apply, (hex_a (x + y)).choose_spec.2, hx2, hy2])).trans
                (by rw [map_add, LinearMap.add_apply])
            map_smul' := fun c x =>
              let ax := (hex_a x).choose; let acx := (hex_a (c • x)).choose
              have hx1 : ∀ j : Fin m, ρ ax (v j.castSucc.castSucc) = 0 := (hex_a x).choose_spec.1
              have hx2 : ρ ax u1 = x := (hex_a x).choose_spec.2
              (hwd acx (hex_a (c • x)).choose_spec.1 (c • ax)
                (fun j => by rw [map_smul, LinearMap.smul_apply, hx1 j, smul_zero])
                (by rw [map_smul, LinearMap.smul_apply, (hex_a (c • x)).choose_spec.2, hx2])).trans
                (by rw [map_smul, LinearMap.smul_apply]; rfl) }
        obtain ⟨c, hc⟩ := hschur T fun b => LinearMap.ext fun x =>
          let ax := (hex_a x).choose; let abx := (hex_a (ρ b x)).choose
          have hx1 : ∀ j : Fin m, ρ ax (v j.castSucc.castSucc) = 0 := (hex_a x).choose_spec.1
          have hx2 : ρ ax u1 = x := (hex_a x).choose_spec.2
          (hwd abx (hex_a (ρ b x)).choose_spec.1 (b * ax)
            (fun j => by rw [map_mul, Module.End.mul_apply, hx1 j, map_zero])
            (by rw [map_mul, Module.End.mul_apply, (hex_a (ρ b x)).choose_spec.2, hx2])).trans
            (by rw [map_mul, Module.End.mul_apply]; rfl)
        have hkill : ∀ b ∈ ann0, ρ b (u2 - c • u1) = 0 := fun b hb => by
          have hTb : T (ρ b u1) = ρ b u2 := hwd _ (hex_a (ρ b u1)).choose_spec.1 b hb (hex_a (ρ b u1)).choose_spec.2
          have hTc : T (ρ b u1) = c • ρ b u1 := by simpa using LinearMap.congr_fun hc (ρ b u1)
          rw [map_sub, map_smul, ← hTb, hTc, sub_self]
        let v' : Fin (m + 1) → SK := Fin.snoc (fun j : Fin m => v j.castSucc.castSucc) (u2 - c • u1)
        have hli' : LinearIndependent K v' := Fintype.linearIndependent_iff.mpr fun g hg => by
          rw [Fin.sum_univ_castSucc] at hg
          simp only [v', Fin.snoc_castSucc, Fin.snoc_last, smul_sub, smul_smul] at hg
          let g2 : Fin (m + 2) → K := fun t =>
            if ht1 : t = Fin.last (m + 1) then g (Fin.last m)
            else if ht2 : t = (Fin.last m).castSucc then -(g (Fin.last m) * c)
            else g ⟨t.1, by
              have h1 : t.1 ≠ m + 1 := fun h => ht1 (Fin.ext h)
              have h2 : t.1 ≠ m := fun h => ht2 (Fin.ext h)
              omega⟩
          have hgv : ∑ t : Fin (m + 2), g2 t • v t = 0 := by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have e1 : g2 (Fin.last (m + 1)) = g (Fin.last m) := by simp [g2]
            have e2 : g2 (Fin.last m).castSucc = -(g (Fin.last m) * c) := by simp [g2, Fin.castSucc_ne_last]
            have e3 : ∀ j : Fin m, g2 j.castSucc.castSucc = g j.castSucc := fun j => by
              have n1 : j.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
              have n2 : j.castSucc.castSucc ≠ (Fin.last m).castSucc :=
                (Fin.castSucc_injective _).ne (Fin.castSucc_ne_last j)
              simp [g2, n1, n2]; rfl
            simp only [e1, e2, e3, neg_smul]; dsimp [u1, u2] at hg; rw [← hg]; abel
          have hg2 := Fintype.linearIndependent_iff.mp hli g2 hgv
          intro t; refine Fin.lastCases (by simpa [g2] using hg2 (Fin.last (m + 1))) (fun j => ?_) t
          have := hg2 j.castSucc.castSucc
          have n1 : j.castSucc.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last _
          have n2 : j.castSucc.castSucc ≠ (Fin.last m).castSucc :=
            (Fin.castSucc_injective _).ne (Fin.castSucc_ne_last j)
          simp only [g2, dif_neg n1, dif_neg n2] at this; exact this
        obtain ⟨vnz, hvnz⟩ := exists_ne (0 : SK)
        obtain ⟨b, hb⟩ := ih v' hli' (fun t => if t = Fin.last m then vnz else 0)
        exact hvnz ((by simpa [v', Fin.snoc_last] using hb (Fin.last m) : ρ b (u2 - c • u1) = vnz).symm.trans
          (hkill b fun j => by simpa [v', Fin.snoc_castSucc, Fin.castSucc_ne_last] using hb j.castSucc))
    obtain ⟨a₀, ha₀0, ha₀_ne⟩ := hsep
    obtain ⟨ap, hap⟩ := ih (v ∘ Fin.castSucc) hli_k (fun j => w j.castSucc)
    obtain ⟨bc, hbc⟩ := hSK_irr _ ha₀_ne (w (Fin.last k) - ρ ap (v (Fin.last k)))
    exact ⟨ap + bc * a₀, fun j => Fin.lastCases
      (by rw [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hbc, add_sub_cancel])
      (fun i => by rw [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply,
        ha₀0 i, map_zero, add_zero]; exact hap i) j⟩

lemma divAlg_tensor_simple_inj (B : Type) [DivisionRing B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    (K : Type) [Field K] [Algebra ℚ K] {m : ℕ} (hm_pos : 0 < m)
    (toM : TensorProduct ℚ K B →ₐ[K] Matrix (Fin m) (Fin m) K)
    (hcenter : ∀ z : B, (∀ b : B, z * b = b * z) → ∃ q : ℚ, z = algebraMap ℚ B q) :
    Function.Injective toM := by
  classical
  let A := TensorProduct ℚ K B
  let _ := hm_pos
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  by_contra hne
  let J := RingHom.ker toM.toRingHom
  have hJ1 : (1 : A) ∉ J := fun h => (one_ne_zero : (1 : K) ≠ 0) <| by
    change toM 1 = 0 at h; rw [map_one] at h; simpa using congrFun (congrFun h ⟨0, hm_pos⟩) ⟨0, hm_pos⟩
  obtain ⟨x0, hx0J, hx0_ne⟩ : ∃ x0 ∈ J, x0 ≠ 0 := by
    by_contra h; push Not at h
    exact hne fun x hx => show x ∈ (⊥ : Ideal A) by rw [h x hx]; exact Submodule.zero_mem ⊥
  have min_len : ∀ n : ℕ, (∃ (x : A) (k : Fin n → K) (b : Fin n → B),
      x ∈ J ∧ x ≠ 0 ∧ x = ∑ t, TensorProduct.tmul ℚ (k t) (b t)) → False := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro ⟨x, k, b, hxJ, hx0, hxeq⟩
      cases n with
      | zero => simp at hxeq; exact hx0 hxeq
      | succ n =>
        by_cases hall_b : ∀ t : Fin (n + 1), b t ≠ 0
        · have hb0 : b 0 ≠ 0 := hall_b 0
          have hk0 : k 0 ≠ 0 := fun h => ih n (Nat.lt_succ_self n)
            ⟨x, k ∘ Fin.succ, b ∘ Fin.succ, hxJ, hx0,
              by rw [hxeq, Fin.sum_univ_succ, h, TensorProduct.zero_tmul, zero_add]; rfl⟩
          let y : A := TensorProduct.tmul ℚ (k 0)⁻¹ 1 * x * TensorProduct.tmul ℚ 1 (b 0)⁻¹
          have hyJ : y ∈ J := J.mul_mem_right _ (J.mul_mem_left _ hxJ)
          have hy_rec : TensorProduct.tmul ℚ (k 0) 1 * y * TensorProduct.tmul ℚ 1 (b 0) = x := by
            dsimp [y]
            calc TensorProduct.tmul ℚ (k 0) (1 : B) *
                  (TensorProduct.tmul ℚ (k 0)⁻¹ 1 * x * TensorProduct.tmul ℚ 1 (b 0)⁻¹) *
                  TensorProduct.tmul ℚ 1 (b 0)
                = (TensorProduct.tmul ℚ (k 0) 1 * TensorProduct.tmul ℚ (k 0)⁻¹ 1) * x *
                  (TensorProduct.tmul ℚ 1 (b 0)⁻¹ * TensorProduct.tmul ℚ 1 (b 0)) := by
                    simp only [mul_assoc]
              _ = x := by
                  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                    mul_inv_cancel₀ hk0, one_mul, inv_mul_cancel₀ hb0, one_mul]
                  change (1 : A) * x * (1 : A) = x
                  rw [one_mul, mul_one]
          have hy_ne : y ≠ 0 := fun h0 => hx0 (by rw [← hy_rec, h0, mul_zero, zero_mul])
          let k' : Fin n → K := fun j => (k 0)⁻¹ * k j.succ
          let b' : Fin n → B := fun j => b j.succ * (b 0)⁻¹
          have hyeq : y = TensorProduct.tmul ℚ 1 1 + ∑ j : Fin n, TensorProduct.tmul ℚ (k' j) (b' j) := by
            dsimp [y]; rw [hxeq, Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_succ]
            simp [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hk0, mul_inv_cancel₀ hb0, k', b']
          have hk'_li : LinearIndependent ℚ k' := by
            by_contra hdep
            rw [Fintype.not_linearIndependent_iff] at hdep
            obtain ⟨g, hg0, j0, hj0⟩ := hdep
            have hkj0 : k' j0 = ∑ j ∈ Finset.univ.erase j0, (-(g j0)⁻¹ * g j) • k' j := by
              have h1 : g j0 • k' j0 = -(∑ j ∈ Finset.univ.erase j0, g j • k' j) :=
                eq_neg_of_add_eq_zero_left
                  (by rw [Finset.add_sum_erase _ (fun i => g i • k' i) (Finset.mem_univ j0)]; exact hg0)
              have h2 := congrArg ((g j0)⁻¹ • ·) h1
              have hneg : (g j0)⁻¹ • -(∑ j ∈ Finset.univ.erase j0, g j • k' j) =
                  ∑ j ∈ Finset.univ.erase j0, (-(g j0)⁻¹ * g j) • k' j := by
                simp only [Algebra.smul_def, mul_neg, Finset.mul_sum, map_mul, map_neg,
                  ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [smul_smul, inv_mul_cancel₀ hj0, one_smul, hneg] at h2
              exact h2
            let k'' : Fin n → K := fun t => if t = j0 then 1 else k' t
            let b'' : Fin n → B := fun t => if t = j0 then 1 else b' t + (-(g j0)⁻¹ * g t) • b' j0
            refine ih n (Nat.lt_succ_self n) ⟨y, k'', b'', hyJ, hy_ne, ?_⟩
            rw [hyeq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hkj0, TensorProduct.sum_tmul]
            simp only [TensorProduct.smul_tmul, ← Finset.sum_add_distrib, ← TensorProduct.tmul_add]
            rw [← Finset.add_sum_erase _ (fun t => TensorProduct.tmul ℚ (k'' t) (b'' t)) (Finset.mem_univ j0)]
            simp only [k'', b'', ↓reduceIte]; congr 1
            refine Finset.sum_congr rfl fun t ht => ?_
            have hne_t : t ≠ j0 := Finset.ne_of_mem_erase ht
            rw [if_neg hne_t, if_neg hne_t, add_comm (b' t)]
          have hb'_c : ∀ j : Fin n, ∃ q : ℚ, b' j = algebraMap ℚ B q := fun j =>
            hcenter (b' j) fun u => by
              by_cases hu : u = 0
              · simp [hu]
              · let zu : A := TensorProduct.tmul ℚ 1 u * y * TensorProduct.tmul ℚ 1 u⁻¹ - y
                have hzuJ : zu ∈ J := J.sub_mem (J.mul_mem_right _ (J.mul_mem_left _ hyJ)) hyJ
                let bu : Fin n → B := fun t => u * b' t * u⁻¹ - b' t
                have hzueq : zu = ∑ t : Fin n, TensorProduct.tmul ℚ (k' t) (bu t) := by
                  dsimp [zu]; rw [hyeq]
                  simp [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
                    Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hu, bu,
                    TensorProduct.tmul_sub, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
                have hzu0 : zu = 0 := by
                  by_contra hne'; exact ih n (Nat.lt_succ_self n) ⟨zu, k', bu, hzuJ, hne', hzueq⟩
                have hbu0 : bu j = 0 := by
                  by_contra hbn
                  let bB := Module.Basis.ofVectorSpace ℚ B
                  obtain ⟨idx, hidx⟩ : ∃ idx, bB.repr (bu j) idx ≠ 0 := by
                    by_contra h; push Not at h; exact hbn (bB.repr.injective (by ext l; simp [h l]))
                  let gB : B →ₗ[ℚ] ℚ := Finsupp.lapply idx ∘ₗ bB.repr.toLinearMap
                  let fB : A →ₗ[ℚ] K :=
                    (TensorProduct.rid ℚ K).toLinearMap ∘ₗ
                      TensorProduct.map (LinearMap.id : K →ₗ[ℚ] K) gB
                  have h0f : ∑ t : Fin n, (bB.repr (bu t) idx) • k' t = 0 := by
                    have h1 := congrArg fB (hzueq.symm.trans hzu0)
                    rw [map_sum, map_zero] at h1
                    exact h1
                  exact hidx (Fintype.linearIndependent_iff.mp hk'_li _ h0f j)
                have hub : u * b' j * u⁻¹ = b' j := sub_eq_zero.mp hbu0
                have hres : u * b' j = b' j * u := by
                  calc u * b' j = (u * b' j * u⁻¹) * u := by
                        rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]
                    _ = b' j * u := by rw [hub]
                exact hres.symm
          let cy : K := 1 + ∑ j : Fin n, (hb'_c j).choose • k' j
          have hy_sc : y = TensorProduct.tmul ℚ cy 1 := by
            have htm : ∀ j : Fin n, TensorProduct.tmul ℚ (k' j) (b' j) =
                TensorProduct.tmul ℚ ((hb'_c j).choose • k' j) (1 : B) := fun j =>
              (congrArg (TensorProduct.tmul ℚ (k' j))
                ((hb'_c j).choose_spec.trans
                  (Algebra.algebraMap_eq_smul_one (hb'_c j).choose))).trans
                (TensorProduct.smul_tmul (hb'_c j).choose (k' j) (1 : B)).symm
            rw [hyeq, show cy = 1 + ∑ j : Fin n, (hb'_c j).choose • k' j from rfl,
              TensorProduct.add_tmul, TensorProduct.sum_tmul]
            congr 1; exact Finset.sum_congr rfl fun j _ => htm j
          have hcy : cy ≠ 0 := fun h0 => hy_ne (by rw [hy_sc, h0, TensorProduct.zero_tmul])
          exact hJ1 (show (1 : A) ∈ J by
            have : (1 : A) = TensorProduct.tmul ℚ cy⁻¹ 1 * y := by
              rw [hy_sc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hcy, one_mul]; rfl
            rw [this]; exact J.mul_mem_left _ hyJ)
        · push Not at hall_b; obtain ⟨t0, ht0⟩ := hall_b
          exact ih n (Nat.lt_succ_self n) ⟨x, k ∘ t0.succAbove, b ∘ t0.succAbove, hxJ, hx0,
            by rw [hxeq, Fin.sum_univ_succAbove _ t0, ht0, TensorProduct.tmul_zero, zero_add]; rfl⟩
  let bB := Module.Basis.ofVectorSpace ℚ B
  let eB : Fin (Module.finrank ℚ B) ≃ Module.Basis.ofVectorSpaceIndex ℚ B :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis bB])
  have hx0_exp : ∀ w : A, ∃ k : Fin (Module.finrank ℚ B) → K,
      w = ∑ t, TensorProduct.tmul ℚ (k t) (bB (eB t)) := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨ku, rfl⟩ := hu; obtain ⟨kv, rfl⟩ := hv
      exact ⟨ku + kv, by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
    | tmul k b =>
      refine ⟨fun t => (bB.repr b (eB t)) • k, ?_⟩
      conv_lhs => rw [← bB.sum_repr b, ← eB.sum_comp]
      simp only [TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
  obtain ⟨k0, hk0⟩ := hx0_exp x0
  exact min_len _ ⟨x0, k0, bB ∘ eB, hx0J, hx0_ne, hk0⟩

lemma exists_simple_D1A_subquot (B : Type) [DivisionRing B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    (K : Type) [Field K] [Algebra ℚ K]
    (b0 : LieAlgebra.derivedSeries ℚ B 1) (hb0 : b0 ≠ 0)
    (hb0_mem : TensorProduct.tmul ℚ (1 : K) b0.1 ∈
      LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1) :
    ∃ (M I : Submodule (TensorProduct ℚ K B) (TensorProduct ℚ K B)),
      M < I ∧ (∀ N : Submodule (TensorProduct ℚ K B) (TensorProduct ℚ K B),
        M ≤ N → N ≤ I → N = M ∨ N = I) ∧
      ∃ d : LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1, ∃ x ∈ I, d.1 * x ∉ M := by
  classical
  let A := TensorProduct ℚ K B
  let D1A := LieAlgebra.derivedSeries K A 1
  by_contra hno; push Not at hno
  have hnil : ∀ (n : ℕ) (V : Submodule A A), Module.finrank K (V.restrictScalars K) ≤ n →
      ∀ d : D1A, ∃ t : ℕ, ∀ x ∈ V, d.1 ^ t * x = 0 := fun n => by
    induction n with
    | zero =>
      intro V hV _; refine ⟨1, fun x hx => ?_⟩
      have hb : V.restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hV)
      have hx0 : x ∈ (⊥ : Submodule K A) := hb ▸ (hx : x ∈ V.restrictScalars K)
      rw [Submodule.mem_bot K] at hx0; rw [hx0, mul_zero]
    | succ n ih =>
      intro V hV d
      by_cases hVb : V = ⊥
      · exact ⟨1, fun x hx => by rw [hVb, Submodule.mem_bot] at hx; simp [hx]⟩
      · let Sset := Set.image (fun N : Submodule A A => Module.finrank K (N.restrictScalars K)) {N | N < V}
        have hbot0 : Module.finrank K ((⊥ : Submodule A A).restrictScalars K) = 0 :=
          finrank_bot K A
        have hne : Sset.Nonempty := ⟨0, ⊥, bot_lt_iff_ne_bot.mpr hVb, hbot0⟩
        have hbdd : BddAbove Sset := ⟨n + 1, by
          rintro _ ⟨N, hN, rfl⟩
          have hNV : N < V := hN
          exact (Submodule.finrank_mono (show N.restrictScalars K ≤ V.restrictScalars K from
            fun _ hx => hNV.le hx)).trans hV⟩
        obtain ⟨M, hMV, hMmax⟩ : ∃ M < V, Module.finrank K (M.restrictScalars K) = sSup Sset := by
          simpa [Sset] using Nat.sSup_mem hne hbdd
        have hsimp : ∀ N : Submodule A A, M ≤ N → N ≤ V → N = M ∨ N = V := fun N hMN hNV => by
          by_cases hNV' : N = V
          · exact Or.inr hNV'
          · left; by_contra hNM
            have hlt : Module.finrank K (M.restrictScalars K) < Module.finrank K (N.restrictScalars K) :=
              Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx => hMN hx)
                fun h => hNM (SetLike.ext fun x => (SetLike.ext_iff.mp h x).symm))
            have hle : Module.finrank K (N.restrictScalars K) ≤ sSup Sset :=
              le_csSup hbdd ⟨N, lt_of_le_of_ne hNV hNV', rfl⟩
            omega
        have hMlt : Module.finrank K (M.restrictScalars K) < Module.finrank K (V.restrictScalars K) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx => hMV.le hx)
            fun h => hMV.ne (SetLike.ext fun x => SetLike.ext_iff.mp h x))
        obtain ⟨t, ht⟩ := ih M (by omega) d
        exact ⟨t + 1, fun x hx => by rw [pow_succ, mul_assoc]; exact ht _ (hno M V hMV hsimp d x hx)⟩
  obtain ⟨t, ht⟩ := hnil _ ⊤ le_rfl ⟨TensorProduct.tmul ℚ 1 b0.1, hb0_mem⟩
  have hp : ∀ s : ℕ, (TensorProduct.tmul ℚ (1 : K) b0.1 : A) ^ s = TensorProduct.tmul ℚ (1 : K) (b0.1 ^ s) := fun s => by
    induction s with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ s ih => rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
  have h0 : TensorProduct.tmul ℚ (1 : K) (b0.1 ^ t) = (0 : A) := by
    have ht1 := ht 1 trivial
    rwa [mul_one, hp t] at ht1
  have hbt : b0.1 ^ t ≠ 0 := pow_ne_zero t fun h => hb0 (Subtype.ext h)
  let bB := Module.Basis.ofVectorSpace ℚ B
  obtain ⟨idx, hidx⟩ : ∃ idx, bB.repr (b0.1 ^ t) idx ≠ 0 := by
    by_contra h; push Not at h; exact hbt (bB.repr.injective (by ext j; simp [h j]))
  let gB : B →ₗ[ℚ] ℚ := Finsupp.lapply idx ∘ₗ bB.repr.toLinearMap
  let evB : A →ₗ[ℚ] K :=
    (TensorProduct.rid ℚ K).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.id : K →ₗ[ℚ] K) gB
  have hev0 : (bB.repr (b0.1 ^ t) idx) • (1 : K) = 0 := by
    have h' := congrArg evB h0
    rw [map_zero] at h'; exact h'
  rw [Algebra.smul_def, mul_one, map_eq_zero] at hev0
  exact hidx hev0

lemma mat_trace_zero_mem_comm_span {K : Type} [Field K] {m : ℕ} (hm_pos : 0 < m)
    (N : Matrix (Fin m) (Fin m) K) (htr0 : N.trace = 0)
    (S : Set (Matrix (Fin m) (Fin m) K))
    (hcomm : ∀ X Y : Matrix (Fin m) (Fin m) K, X * Y - Y * X ∈ S) :
    N ∈ Submodule.span K S := by
  classical
  let i0 : Fin m := ⟨0, hm_pos⟩
  let Em : Fin m → Fin m → Matrix (Fin m) (Fin m) K := fun a b => Matrix.single a b (1 : K)
  have hEm_same : ∀ a b c : Fin m, Em a b * Em b c = Em a c := fun a b c => by
    ext i j
    simp only [Em, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single b
      (fun x _ hx => by rw [if_neg (fun h : a = i ∧ b = x => hx h.2.symm), zero_mul])
      (fun h => absurd (Finset.mem_univ b) h)]
    by_cases hai : a = i <;> by_cases hcj : c = j <;> simp [hai, hcj]
  have hEm_ne : ∀ a b c d : Fin m, b ≠ c → Em a b * Em c d = 0 := fun a b c d h => by
    ext i j; simp only [Em, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ => by
      by_cases h1 : a = i ∧ b = x
      · rw [if_neg (fun h2 : c = x ∧ d = j => h (h1.2.trans h2.1.symm)), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hdec : N = (∑ ij : Fin m × Fin m, if ij.1 ≠ ij.2 then N ij.1 ij.2 •
      (Em ij.1 ij.1 * Em ij.1 ij.2 - Em ij.1 ij.2 * Em ij.1 ij.1) else 0) +
    (∑ i : Fin m, N i i • (Em i i0 * Em i0 i - Em i0 i * Em i i0)) := by
    ext r s
    simp only [Matrix.add_apply, Matrix.sum_apply,
      apply_ite (fun X : Matrix (Fin m) (Fin m) K => X r s),
      Matrix.zero_apply, Matrix.smul_apply, Matrix.sub_apply, hEm_same, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      have h1 : (∑ x : Fin m × Fin m, if x.1 ≠ x.2 then N x.1 x.2 *
          (Em x.1 x.2 r r - (Em x.1 x.2 * Em x.1 x.1) r r) else 0) = 0 :=
        Finset.sum_eq_zero fun ⟨a, b⟩ _ => by
          split_ifs with hab
          · rw [hEm_ne a b a a (Ne.symm hab)]
            simp only [Em, Matrix.single_apply, Matrix.zero_apply, sub_zero]
            rw [if_neg (fun h : a = r ∧ b = r => hab (h.1.trans h.2.symm)), mul_zero]
          · rfl
      rw [h1, zero_add]
      have hs : (∑ i : Fin m, N i i * (Em i i r r - Em i0 i0 r r)) =
          (∑ i : Fin m, N i i * Em i i r r) - (∑ i : Fin m, N i i) * Em i0 i0 r r := by
        have hms : ∀ i : Fin m, N i i * (Em i i r r - Em i0 i0 r r) =
            N i i * Em i i r r - N i i * Em i0 i0 r r := fun i => mul_sub _ _ _
        simp only [hms, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hs, show (∑ i : Fin m, N i i) = N.trace from rfl, htr0, zero_mul, sub_zero]
      simp [Em, Matrix.single]
    · have h2 : (∑ i : Fin m, N i i * (Em i i r s - Em i0 i0 r s)) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          simp only [Em, Matrix.single_apply]
          rw [if_neg (fun h : i = r ∧ i = s => hrs (h.1.symm.trans h.2)),
              if_neg (fun h : i0 = r ∧ i0 = s => hrs (h.1.symm.trans h.2)), sub_zero, mul_zero]
      rw [h2, add_zero, Finset.sum_eq_single (r, s) (fun ⟨a, b⟩ _ hne => by
        split_ifs with hab
        · rw [hEm_ne a b a a (Ne.symm hab)]
          simp only [Em, Matrix.single_apply, Matrix.zero_apply, sub_zero]
          rw [if_neg (fun h : a = r ∧ b = s => hne (Prod.ext h.1 h.2)), mul_zero]
        · rfl) (by simp), if_pos hrs, hEm_ne r s r r (Ne.symm hrs)]
      simp [Em, Matrix.single]
  rw [hdec]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun ij _ => ?_)
    (Submodule.sum_mem _ fun i _ => ?_)
  · split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (hcomm _ _))
    · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (hcomm _ _))

lemma divAlg_center_trivial (B K : Type) [DivisionRing B] [Algebra ℚ B]
    [Field K] [Algebra ℚ K] {m : ℕ} (hm_pos : 0 < m)
    (toM : TensorProduct ℚ K B →ₐ[K] Matrix (Fin m) (Fin m) K)
    (htoM_surj : Function.Surjective toM)
    (htoM_inj_D1 : ∀ x y : LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1,
      toM x.1 = toM y.1 → x = y)
    (tmul_mem_D1A : ∀ (k : K) (b : LieAlgebra.derivedSeries ℚ B 1),
      TensorProduct.tmul ℚ k b.1 ∈ LieAlgebra.derivedSeries K (TensorProduct ℚ K B) 1)
    (y : LieAlgebra.derivedSeries ℚ B 1) (hy0 : y ≠ 0) :
    ∀ z : B, (∀ b : B, z * b = b * z) → ∃ q : ℚ, z = algebraMap ℚ B q := fun z hz => by
  classical
  let A := TensorProduct ℚ K B
  let D1B := LieAlgebra.derivedSeries ℚ B 1
  have mem_D1B : ∀ x : B, x ∈ D1B ↔
      x ∈ Submodule.span ℚ {w : B | ∃ u v : B, w = u * v - v * u} := fun x => by
    constructor
    · intro hx
      let S : Submodule ℚ B := Submodule.span ℚ {w : B | ∃ u v : B, w = u * v - v * u}
      let J : LieIdeal ℚ B :=
        { S with lie_mem := fun {u v} _ => Submodule.subset_span ⟨u, v, rfl⟩ }
      have hle : D1B ≤ J := LieSubmodule.lieSpan_le.mpr <| by
        rintro _ ⟨⟨u, _⟩, ⟨v, _⟩, rfl⟩; exact Submodule.subset_span ⟨u, v, rfl⟩
      exact hle hx
    · exact fun hx => Submodule.span_induction
        (by rintro _ ⟨u, v, rfl⟩; rw [← Ring.lie_def]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v))
        D1B.zero_mem (fun _ _ _ _ => D1B.add_mem) (fun c _ _ => D1B.smul_mem c) hx
  let Z0 := toM (TensorProduct.tmul ℚ 1 z)
  have hcomm : ∀ X : Matrix (Fin m) (Fin m) K, Z0 * X = X * Z0 := fun X => by
    obtain ⟨a, rfl⟩ := htoM_surj X; dsimp [Z0]; rw [← map_mul, ← map_mul]; congr 1
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [mul_add, add_mul, hu, hv]
    | tmul k b => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, hz b]
  let i0 : Fin m := ⟨0, hm_pos⟩
  let c : K := Z0 i0 i0
  have hZ0 : Z0 = c • 1 := Matrix.ext fun i j => by
    by_cases hij : i = j
    · subst hij
      have := congrFun (congrFun (hcomm (Matrix.single i0 i 1)) i0) i
      simpa [Matrix.mul_apply, Matrix.single, c] using this.symm
    · have hcj := congrFun (congrFun (hcomm (Matrix.single j j (1 : K))) i) j
      simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, ite_mul, mul_one, mul_zero,
        one_mul, zero_mul] at hcj
      simp only [and_true, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcj
      rw [hcj, Finset.sum_eq_zero (fun x _ => if_neg fun h : j = i ∧ j = x => hij h.1.symm),
        Matrix.smul_apply, Matrix.one_apply, if_neg hij, smul_zero]
  have hzy_mem : z * y.1 ∈ D1B := (mem_D1B _).mpr <|
    Submodule.span_induction
      (by rintro _ ⟨u, v, rfl⟩
          have he : z * (u * v - v * u) = (z * u) * v - v * (z * u) := by
            rw [mul_sub, ← mul_assoc z u v, ← mul_assoc z v u, hz v, mul_assoc v z u]
          rw [he]; exact Submodule.subset_span ⟨z * u, v, rfl⟩)
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
      (fun q w _ h => by
        rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes q z, mul_assoc, ← Algebra.smul_def]
        exact Submodule.smul_mem _ q h) ((mem_D1B y.1).mp y.2)
  have h1 : toM (TensorProduct.tmul ℚ (1 : K) (z * y.1)) =
      toM (TensorProduct.tmul ℚ c y.1) := by
    have htm1 : TensorProduct.tmul ℚ (1 : K) (z * y.1) =
        TensorProduct.tmul ℚ (1 : K) z * TensorProduct.tmul ℚ (1 : K) y.1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have htm2 : TensorProduct.tmul ℚ c y.1 = c • TensorProduct.tmul ℚ (1 : K) y.1 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htm1, htm2, map_mul, map_smul, show toM (TensorProduct.tmul ℚ 1 z) = Z0 from rfl,
      hZ0, Matrix.smul_mul, Matrix.one_mul]
  have h2 : TensorProduct.tmul ℚ (1 : K) (z * y.1) = TensorProduct.tmul ℚ c y.1 :=
    congrArg Subtype.val (htoM_inj_D1
      ⟨TensorProduct.tmul ℚ 1 (z * y.1), tmul_mem_D1A 1 ⟨z * y.1, hzy_mem⟩⟩
      ⟨TensorProduct.tmul ℚ c y.1, tmul_mem_D1A c y⟩ h1)
  let bK := Module.Basis.ofVectorSpace ℚ K
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, bK.repr 1 α₀ ≠ 0 := by
    by_contra h; push Not at h; exact one_ne_zero (bK.repr.injective (by ext α; simp [h α]))
  let π0 : K →ₗ[ℚ] ℚ := (bK.repr 1 α₀)⁻¹ • (Finsupp.lapply α₀ ∘ₗ bK.repr.toLinearMap)
  let pB : A →ₗ[ℚ] B :=
    (TensorProduct.lid ℚ B).toLinearMap ∘ₗ
      TensorProduct.map π0 (LinearMap.id : B →ₗ[ℚ] B)
  have hπ1 : π0 1 = 1 := by simp [π0, inv_mul_cancel₀ hα₀]
  have hzy : z * y.1 = algebraMap ℚ B (π0 c) * y.1 := by
    have hp := congrArg pB h2
    change π0 1 • (z * y.1) = π0 c • y.1 at hp
    rwa [hπ1, one_smul, Algebra.smul_def] at hp
  exact ⟨π0 c, mul_right_cancel₀ (fun h => hy0 (Subtype.ext h)) hzy⟩

lemma divAlg_tensor_equiv_mat3 (B : Type) [DivisionRing B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    (φ : G18.lieAlgebra ℚ ≃ₗ⁅ℚ⁆ LieAlgebra.derivedSeries ℚ B 1) :
    Nonempty (TensorProduct ℚ (AlgebraicClosure ℚ) B ≃ₐ[AlgebraicClosure ℚ]
      Matrix (Fin 3) (Fin 3) (AlgebraicClosure ℚ)) := by
  classical
  let K := AlgebraicClosure ℚ
  let A := TensorProduct ℚ K B
  let D1B := LieAlgebra.derivedSeries ℚ B 1
  let D1A := LieAlgebra.derivedSeries K A 1
  obtain ⟨⟨lieEquivDA⟩, tmul_mem_D1A⟩ := divAlg_derivedSeries_lieEquiv K B splitDataAlgClosure φ
  let eSl3 := lieEquivDA.symm.trans (G18_lieEquiv_sl3 splitDataAlgClosure)
  have hD1A_dim : Module.finrank K D1A = 8 :=
    (LinearEquiv.finrank_eq eSl3.toLinearEquiv).trans (finrank_sl3 K)
  have hD1A_simple : LieAlgebra.IsSimple K D1A := by
    let e0 := eSl3.symm
    have hna : ¬ IsLieAbelian D1A := fun hab => by
      have : IsLieAbelian (LieAlgebra.SpecialLinear.sl (Fin 3) K) :=
        ⟨fun x y => by
          obtain ⟨a, rfl⟩ := eSl3.surjective x; obtain ⟨b, rfl⟩ := eSl3.surjective y
          change ⁅eSl3 a, eSl3 b⁆ = 0
          rw [← eSl3.map_lie, LieModule.IsTrivial.trivial, map_zero]⟩
      exact (sl3_isSimple K).non_abelian this
    refine { eq_bot_or_eq_top := fun I => ?_, non_abelian := hna }
    rcases (sl3_isSimple K).eq_bot_or_eq_top (I.map eSl3.toLieHom) with hb | ht
    · left; rw [eq_bot_iff]; intro x hx
      have hmx : eSl3 x ∈ (⊥ : LieIdeal K _) := hb ▸ LieIdeal.mem_map hx
      rw [LieSubmodule.mem_bot] at hmx
      exact eSl3.injective (hmx.trans (map_zero eSl3).symm)
    · right; rw [eq_top_iff]; intro x _
      have hmx : eSl3 x ∈ I.map eSl3.toLieHom := ht.symm ▸ trivial
      have hle : I.map eSl3.toLieHom ≤ LieIdeal.comap e0.toLieHom I :=
        LieIdeal.map_le_iff_le_comap.mpr fun y hy => by simpa [e0] using hy
      simpa [e0] using hle hmx
  have exists_b0 : ∃ b0 : D1B, b0 ≠ 0 := by
    have hnt : Nontrivial (G18.lieAlgebra ℚ) := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      exact G18_isSemisimpleAlmostSimple.1 ⟨fun _ _ => Subsingleton.elim _ _⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : G18.lieAlgebra ℚ)
    exact ⟨φ x, fun h => hx (φ.injective (h.trans (map_zero φ).symm))⟩
  obtain ⟨b0_w, hb0_w⟩ := exists_b0
  have exists_simple := exists_simple_D1A_subquot B K b0_w hb0_w (tmul_mem_D1A 1 b0_w)
  obtain ⟨M, I, hMI, hM_max, d_wit, x_wit, hx_wit, hdx_wit⟩ := exists_simple
  let IK : Submodule K A := I.restrictScalars K
  let MK' : Submodule K IK := (M.restrictScalars K).comap IK.subtype
  let SK := IK ⧸ MK'
  let ρ : A →ₐ[K] Module.End K SK :=
    { toFun := fun a => Submodule.mapQ MK' MK'
        { toFun := fun y => ⟨a * y.1, I.smul_mem a y.2⟩
          map_add' := fun u v => Subtype.ext (mul_add a u.1 v.1)
          map_smul' := fun c u => Subtype.ext (mul_smul_comm c a u.1) }
        (fun _ hy => M.smul_mem a hy)
      map_one' := LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective MK' z
        exact congrArg (Submodule.Quotient.mk (p := MK')) (Subtype.ext (one_mul y.1))
      map_mul' := fun a b => LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective MK' z
        exact congrArg (Submodule.Quotient.mk (p := MK')) (Subtype.ext (mul_assoc a b y.1))
      map_zero' := LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective MK' z
        exact congrArg (Submodule.Quotient.mk (p := MK')) (Subtype.ext (zero_mul y.1))
      map_add' := fun a b => LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective MK' z
        exact congrArg (Submodule.Quotient.mk (p := MK')) (Subtype.ext (add_mul a b y.1))
      commutes' := fun c => LinearMap.ext fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective MK' z
        exact congrArg (Submodule.Quotient.mk (p := MK')) (Subtype.ext (Algebra.smul_def c y.1).symm) }
  have hSK_irr : ∀ v : SK, v ≠ 0 → ∀ w : SK, ∃ a : A, ρ a v = w := by
    intro v hv w
    obtain ⟨⟨yv, hyv⟩, rfl⟩ := Submodule.Quotient.mk_surjective MK' v
    obtain ⟨⟨yw, hyw⟩, rfl⟩ := Submodule.Quotient.mk_surjective MK' w
    have hyvM : yv ∉ M := fun h => hv ((Submodule.Quotient.mk_eq_zero MK').mpr h)
    let N : Submodule A A := M ⊔ Submodule.span A {yv}
    have hN : N = I := (hM_max N le_sup_left
      (sup_le hMI.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyv)))).resolve_left
      fun h => hyvM (h ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hywN : yw ∈ N := by rw [hN]; exact hyw
    obtain ⟨m0, hm0, z, hz, hmz⟩ := Submodule.mem_sup.mp hywN
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨a, (Submodule.Quotient.eq MK').mpr ?_⟩
    change a * yv - yw ∈ M
    have : a * yv - yw = -m0 := by change m0 + a * yv = yw at hmz; rw [← hmz]; abel
    rw [this]; exact M.neg_mem hm0
  have hSK_nt : Nontrivial SK :=
    ⟨⟨Submodule.Quotient.mk ⟨d_wit.1 * x_wit, I.smul_mem d_wit.1 hx_wit⟩, 0,
      fun h => hdx_wit ((Submodule.Quotient.mk_eq_zero MK').mp h)⟩⟩
  have hdensity := jacobson_density_algClosed ρ hSK_irr
  have hbr_A : ∀ u v : A, ⁅u, v⁆ = u * v - v * u := fun u v => by
    induction u using TensorProduct.induction_on with
    | zero => rw [zero_lie, zero_mul, mul_zero, sub_self]
    | add u1 u2 ih1 ih2 => rw [add_lie, ih1, ih2, add_mul, mul_add]; abel
    | tmul k1 b1 =>
      let u0 : A := TensorProduct.tmul ℚ k1 b1
      change ⁅u0, v⁆ = u0 * v - v * u0
      induction v using TensorProduct.induction_on with
      | zero => rw [lie_zero u0, mul_zero, zero_mul, sub_self]
      | add v1 v2 ih1 ih2 => rw [lie_add u0, ih1, ih2, mul_add, add_mul]; abel
      | tmul k2 b2 =>
        change TensorProduct.tmul ℚ (k1 * k2) ⁅b1, b2⁆ = _
        rw [Ring.lie_def, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm k2 k1]
  have mem_D1A : ∀ x : A, x ∈ D1A ↔ x ∈ Submodule.span K {z : A | ∃ u v : A, z = u * v - v * u} := fun x => by
    constructor
    · intro hx
      let S : Submodule K A := Submodule.span K {z : A | ∃ u v : A, z = u * v - v * u}
      let J : LieIdeal K A :=
        { S with lie_mem := fun {u v} _ => by rw [hbr_A]; exact Submodule.subset_span ⟨u, v, rfl⟩ }
      have hle : D1A ≤ J := LieSubmodule.lieSpan_le.mpr <| by
        rintro _ ⟨⟨u, _⟩, ⟨v, _⟩, rfl⟩; rw [hbr_A]; exact Submodule.subset_span ⟨u, v, rfl⟩
      exact hle hx
    · exact fun hx => Submodule.span_induction
        (by rintro _ ⟨u, v, rfl⟩; rw [← hbr_A]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v))
        D1A.zero_mem (fun _ _ _ _ => D1A.add_mem) (fun c _ _ => D1A.smul_mem c) hx
  have mem_D1B : ∀ x : B, x ∈ D1B ↔ x ∈ Submodule.span ℚ {z : B | ∃ u v : B, z = u * v - v * u} := fun x => by
    constructor
    · intro hx
      let S : Submodule ℚ B := Submodule.span ℚ {z : B | ∃ u v : B, z = u * v - v * u}
      let J : LieIdeal ℚ B :=
        { S with lie_mem := fun {u v} _ => Submodule.subset_span ⟨u, v, rfl⟩ }
      have hle : D1B ≤ J := LieSubmodule.lieSpan_le.mpr <| by
        rintro _ ⟨⟨u, _⟩, ⟨v, _⟩, rfl⟩; exact Submodule.subset_span ⟨u, v, rfl⟩
      exact hle hx
    · exact fun hx => Submodule.span_induction
        (by rintro _ ⟨u, v, rfl⟩; rw [← Ring.lie_def]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v))
        D1B.zero_mem (fun _ _ _ _ => D1B.add_mem) (fun c _ _ => D1B.smul_mem c) hx
  have toM_trace_zero : ∀ (m : ℕ) (f : A →ₐ[K] Matrix (Fin m) (Fin m) K) (d : D1A),
      (f d.1).trace = 0 := fun m f d =>
    Submodule.span_induction
      (by rintro _ ⟨u, v, rfl⟩; rw [map_sub, map_mul, map_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
      (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add, Matrix.trace_add, h1, h2, add_zero])
      (fun c _ _ h => by rw [map_smul, Matrix.trace_smul, h, smul_zero]) ((mem_D1A d.1).mp d.2)
  set m := Module.finrank K SK
  have hm_pos : 0 < m := Module.finrank_pos
  let bS0 := Module.Basis.ofVectorSpace K SK
  let eF : Fin m ≃ Module.Basis.ofVectorSpaceIndex K SK :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ← Module.finrank_eq_card_basis bS0])
  let bS := bS0.reindex eF.symm
  have hρ_surj : Function.Surjective ρ := fun f => by
    obtain ⟨a, ha⟩ := hdensity m bS bS.linearIndependent (fun j => f (bS j))
    exact ⟨a, bS.ext ha⟩
  let toM : A →ₐ[K] Matrix (Fin m) (Fin m) K := (LinearMap.toMatrixAlgEquiv bS).toAlgHom.comp ρ
  have htoM_surj : Function.Surjective toM := (LinearMap.toMatrixAlgEquiv bS).surjective.comp hρ_surj
  let ρL : D1A →ₗ⁅K⁆ LieAlgebra.SpecialLinear.sl (Fin m) K :=
    { toFun := fun d => ⟨toM d.1, show (toM d.1).trace = 0 from
        toM_trace_zero m toM d⟩
      map_add' := fun _ _ => Subtype.ext (map_add toM _ _)
      map_smul' := fun c _ => Subtype.ext (map_smul toM c _)
      map_lie' := fun {x y} => Subtype.ext (by
        change toM ⁅x.1, y.1⁆ = toM x.1 * toM y.1 - toM y.1 * toM x.1
        rw [hbr_A, map_sub, map_mul, map_mul]) }
  have hρL_ne : ρL d_wit ≠ 0 := fun h => by
    have h0 : ρ d_wit.1 = 0 := (LinearMap.toMatrixAlgEquiv bS).injective
      ((congrArg Subtype.val h).trans (map_zero (LinearMap.toMatrixAlgEquiv bS)).symm)
    have hq0 : ρ d_wit.1 (Submodule.Quotient.mk ⟨x_wit, hx_wit⟩) = 0 := by rw [h0]; rfl
    exact hdx_wit ((Submodule.Quotient.mk_eq_zero MK').mp hq0)
  have hρL_inj : Function.Injective ρL := by
    have hk : ρL.ker = ⊥ := (hD1A_simple.eq_bot_or_eq_top ρL.ker).resolve_right
      fun ht => hρL_ne (show d_wit ∈ ρL.ker by rw [ht]; trivial)
    intro x y h
    have hxy : x - y ∈ (⊥ : LieIdeal K D1A) := hk ▸ show ρL (x - y) = 0 by rw [map_sub, h, sub_self]
    rw [LieSubmodule.mem_bot] at hxy; exact sub_eq_zero.mp hxy
  have hρL_surj : Function.Surjective ρL := fun ⟨N, hN⟩ => by
    have hcomm : ∀ X Y : Matrix (Fin m) (Fin m) K,
        X * Y - Y * X ∈ Set.range (fun d : D1A => toM d.1) := fun X Y => by
      obtain ⟨a, rfl⟩ := htoM_surj X; obtain ⟨b, rfl⟩ := htoM_surj Y
      exact ⟨⟨a * b - b * a, (mem_D1A _).mpr (Submodule.subset_span ⟨a, b, rfl⟩)⟩, by
        change toM (a * b - b * a) = _; rw [map_sub, map_mul, map_mul]⟩
    have hsp : N ∈ Submodule.span K (Set.range fun d : D1A => toM d.1) :=
      mat_trace_zero_mem_comm_span hm_pos N hN _ hcomm
    obtain ⟨d, hd⟩ : ∃ d : D1A, toM d.1 = N :=
      Submodule.span_induction
        (by rintro _ ⟨d, rfl⟩; exact ⟨d, rfl⟩) ⟨0, map_zero toM⟩
        (by rintro _ _ _ _ ⟨d1, rfl⟩ ⟨d2, rfl⟩; exact ⟨d1 + d2, map_add toM _ _⟩)
        (by rintro c _ _ ⟨d, rfl⟩; exact ⟨c • d, map_smul toM c _⟩) hsp
    exact ⟨d, Subtype.ext hd⟩
  have hm3 : m = 3 := by
    have hfr_slm : Module.finrank K (LieAlgebra.SpecialLinear.sl (Fin m) K) = 8 :=
      (LinearEquiv.finrank_eq (LinearEquiv.ofBijective ρL.toLinearMap ⟨hρL_inj, hρL_surj⟩)).symm.trans hD1A_dim
    let trMap := Matrix.traceLinearMap (Fin m) K K
    have hrr := LinearMap.finrank_range_add_finrank_ker trMap
    have hker : LinearMap.ker trMap = (LieAlgebra.SpecialLinear.sl (Fin m) K).toSubmodule := by
      ext X; simp [trMap]; rfl
    have hran : LinearMap.range trMap = ⊤ := eq_top_iff.mpr fun c _ =>
      ⟨Matrix.single ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ c, by simp [trMap, Matrix.trace, Matrix.single]⟩
    have hfrM : Module.finrank K (Matrix (Fin m) (Fin m) K) = m * m := by
      rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    have hfrK1 : Module.finrank K K = 1 := Module.finrank_self K
    have hfrT : Module.finrank K (⊤ : Submodule K K) = 1 := (finrank_top K K).trans hfrK1
    have hfr_slm' : Module.finrank K (LieAlgebra.SpecialLinear.sl (Fin m) K).toSubmodule = 8 := hfr_slm
    rw [hker, hfr_slm', hran, hfrT, hfrM] at hrr
    nlinarith
  have hcenter : ∀ z : B, (∀ b : B, z * b = b * z) → ∃ q : ℚ, z = algebraMap ℚ B q :=
    divAlg_center_trivial B K hm_pos toM htoM_surj
      (fun x y h => hρL_inj (Subtype.ext h)) tmul_mem_D1A b0_w hb0_w
  have htoM_inj : Function.Injective toM := divAlg_tensor_simple_inj B K hm_pos toM hcenter
  have hbij : Function.Bijective toM := ⟨htoM_inj, htoM_surj⟩
  exact ⟨(AlgEquiv.ofBijective toM hbij).trans (Matrix.reindexAlgEquiv K K (finCongr hm3))⟩

lemma trace_ad_pow_lieEquiv {F L₁ L₂ : Type} [Field F] [LieRing L₁] [LieAlgebra F L₁]
    [LieRing L₂] [LieAlgebra F L₂] (e : L₁ ≃ₗ⁅F⁆ L₂) (x : L₁) (k : ℕ) :
    LinearMap.trace F L₁ ((LieAlgebra.ad F L₁ x) ^ k) =
      LinearMap.trace F L₂ ((LieAlgebra.ad F L₂ (e x)) ^ k) := by
  have hpow : (LieAlgebra.ad F L₁ x) ^ k =
      e.symm.toLinearEquiv.toLinearMap ∘ₗ ((LieAlgebra.ad F L₂ (e x)) ^ k) ∘ₗ e.toLinearEquiv.toLinearMap := by
    induction k with
    | zero => ext; simp
    | succ k ih => rw [pow_succ, pow_succ, ih]; ext y; apply e.injective; simp [LieAlgebra.ad_apply, e.map_lie]
  have hc : e.symm.toLinearEquiv.conj ((LieAlgebra.ad F L₂ (e x)) ^ k) = (LieAlgebra.ad F L₁ x) ^ k := by
    rw [hpow]; rfl
  rw [← hc]; exact LinearMap.trace_conj' _ e.symm.toLinearEquiv

lemma trace_lTensor_pow {K V : Type} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (f : Module.End ℚ V) (k : ℕ) :
    algebraMap ℚ K (LinearMap.trace ℚ V (f ^ k)) =
      LinearMap.trace K (TensorProduct ℚ K V) ((LinearMap.baseChange K f) ^ k) := by
  have hpow : (LinearMap.baseChange K f) ^ k = LinearMap.baseChange K (f ^ k) := by
    induction k with
    | zero => ext; simp
    | succ k ih => rw [pow_succ, pow_succ, ih]; ext; simp
  rw [hpow]
  let := Classical.decEq (Module.Basis.ofVectorSpaceIndex ℚ V)
  let b := Module.Basis.ofVectorSpace ℚ V
  rw [LinearMap.trace_eq_matrix_trace ℚ b, LinearMap.trace_eq_matrix_trace K (b.baseChange K),
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
  have hrep : (b.baseChange K).repr ((1 : K) ⊗ₜ[ℚ] (f ^ k) (b i)) i =
      algebraMap ℚ K ((b.repr ((f ^ k) (b i))) i) := by
    conv_lhs => rw [← b.sum_repr ((f ^ k) (b i))]
    rw [TensorProduct.tmul_sum, map_sum]
    have hterm : ∀ j,
        (b.baseChange K).repr ((b.repr ((f ^ k) (b i))) j • ((1 : K) ⊗ₜ[ℚ] b j)) i =
          if j = i then algebraMap ℚ K ((b.repr ((f ^ k) (b i))) j) else 0 := fun j => by
      set q : ℚ := (b.repr ((f ^ k) (b i))) j
      rw [← algebraMap_smul K q ((1 : K) ⊗ₜ[ℚ] b j), ← Module.Basis.baseChange_apply,
        map_smul, Module.Basis.repr_self]
      by_cases h : j = i <;> simp [h]
    simp only [TensorProduct.tmul_smul, Finsupp.coe_finsetSum, Finset.sum_apply, hterm,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hrep.symm

lemma tensor_comm_baseChange (K B : Type) [Field K] [Algebra ℚ K] [Ring B] [Algebra ℚ B]
    (u v : TensorProduct ℚ K B) :
    ∃ z : TensorProduct ℚ K (LieAlgebra.derivedSeries ℚ B 1),
      LinearMap.baseChange K (LieAlgebra.derivedSeries ℚ B 1).toSubmodule.subtype z =
        u * v - v * u := by
  let subL := (LieAlgebra.derivedSeries ℚ B 1).toSubmodule.subtype
  have htm : ∀ (k1 k2 : K) (b1 b2 : B),
      ∃ z, LinearMap.baseChange K subL z =
        TensorProduct.tmul ℚ k1 b1 * TensorProduct.tmul ℚ k2 b2 -
        TensorProduct.tmul ℚ k2 b2 * TensorProduct.tmul ℚ k1 b1 := fun k1 k2 b1 b2 => by
    have hmem : b1 * b2 - b2 * b1 ∈ LieAlgebra.derivedSeries ℚ B 1 := by
      rw [← Ring.lie_def]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b1) (LieSubmodule.mem_top b2)
    refine ⟨TensorProduct.tmul ℚ (k1 * k2) ⟨b1 * b2 - b2 * b1, hmem⟩, ?_⟩
    have h1 : (LinearMap.baseChange K subL)
        (TensorProduct.tmul ℚ (k1 * k2) ⟨b1 * b2 - b2 * b1, hmem⟩) =
        TensorProduct.tmul ℚ (k1 * k2) (b1 * b2 - b2 * b1) := rfl
    rw [h1, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_comm k2 k1]
  have haddL : ∀ u1 u2,
      (∃ z, LinearMap.baseChange K subL z = u1 * v - v * u1) →
      (∃ z, LinearMap.baseChange K subL z = u2 * v - v * u2) →
      ∃ z, LinearMap.baseChange K subL z = (u1 + u2) * v - v * (u1 + u2) := by
    rintro u1 u2 ⟨w1, h1⟩ ⟨w2, h2⟩
    exact ⟨w1 + w2, by rw [map_add, h1, h2, add_mul, mul_add]; abel⟩
  refine TensorProduct.induction_on u
    ⟨0, by rw [map_zero, zero_mul, mul_zero, sub_self]⟩
    (fun k1 b1 => TensorProduct.induction_on v
      ⟨0, by rw [map_zero, mul_zero, zero_mul, sub_self]⟩
      (fun k2 b2 => htm k1 k2 b1 b2)
      (by rintro v1 v2 ⟨w1, h1⟩ ⟨w2, h2⟩
          exact ⟨w1 + w2, by rw [map_add, h1, h2, mul_add, add_mul]; abel⟩))
    haddL

lemma exists_G18_lie_det_sq_392 (K : Type) [Field K] [Algebra ℚ K] (sd : SplitData K) :
    ∃ X₀ : G18.lieAlgebra ℚ,
      ((G18_lieEquiv_sl3 sd ⟨X₀.1.map (algebraMap ℚ K), mapQ_mem_lie K X₀.1 X₀.2⟩).1.det) ^ 2 =
        392 := by
  let x₀ : CycD ℚ := ⟨⟨⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩⟩, 0, 0⟩
  have hx₀_su : x₀ + CycD.tau x₀ = 0 ∧ CycD.trd x₀ = 0 :=
    ⟨by apply CycD.ext <;> apply K3.ext <;> apply E2.ext <;>
          simp [x₀, CycD.ltau, E2.conjHom, E2.conj, K3.rho],
     by apply E2.ext
        · simp only [x₀, CycD.trd, K3.tr, E2.add_c, E2.sub_c, E2.mul_c, E2.zero_c]
          change (3 : ℚ) * 0 + 2 * (0 : ℚ) * 1 - 0 + ((5 : ℚ) * 0 + 2 * (0 : ℚ) * 0) = 0
          norm_num
        · simp only [x₀, CycD.trd, K3.tr, E2.add_c, E2.sub_c, E2.mul_c, E2.zero_c]
          change (3 : ℚ) * 1 + (0 : ℚ) * 0 - 3 + ((5 : ℚ) * 0 + (0 : ℚ) * 0) = 0
          norm_num⟩
  let X₀ : G18.lieAlgebra ℚ :=
    ⟨leftReg ℚ x₀, by rw [G18_lieAlgebra_eq]; exact ⟨x₀, rfl, hx₀_su⟩⟩
  refine ⟨X₀, ?_⟩
  let X₀K : G18.lieAlgebra K := ⟨X₀.1.map (algebraMap ℚ K), mapQ_mem_lie K X₀.1 X₀.2⟩
  let eK := G18_lieEquiv_sl3 sd
  have hdet_X₀ : (eK X₀K).1.det ^ 2 = 392 := by
    have hev : (eK X₀K).1 = sd.splitPos (CycD.map_func (Algebra.ofId ℚ K) x₀) := by
      have hxk : X₀K.1 = leftReg K (CycD.map_func (Algebra.ofId ℚ K) x₀) := map_leftReg (Algebra.ofId ℚ K) x₀
      change sd.splitPos (elemOfMat K X₀K.1) = _
      rw [hxk, elemOfMat_leftReg]
    have hnrd0 : CycD.nrd x₀ = ⟨0, 14⟩ := by
      have h1 : CycD.nrd x₀ = x₀.d0.norm := by
        have hp : CycD.phiL x₀ = Matrix.diagonal ![x₀.d0, x₀.d0.rho.rho, x₀.d0.rho] := by
          ext i j
          have hd0 : x₀.d1 = 0 ∧ x₀.d2 = 0 := ⟨rfl, rfl⟩
          fin_cases i <;> fin_cases j <;> simp [CycD.phiL, hd0.1, hd0.2, K3.rho_zero]
        rw [CycD.nrd, hp, Matrix.det_diagonal, Fin.prod_univ_three, mul_right_comm]; rfl
      have hrho_pure : ∀ p q r : ℚ,
          (K3.mk (⟨0, p⟩ : E2 ℚ) ⟨0, q⟩ ⟨0, r⟩).rho = ⟨⟨0, p - 2 * q + 3 * r⟩, ⟨0, -r⟩, ⟨0, q - r⟩⟩ :=
        fun p q r => by
          have h2e : (2 : E2 ℚ) = ⟨2, 0⟩ := rfl
          have h3e : (3 : E2 ℚ) = ⟨3, 0⟩ := rfl
          apply K3.ext <;> apply E2.ext <;>
            simp only [K3.rho, h2e, h3e, E2.add_c, E2.sub_c, E2.neg_c, E2.mul_c] <;> ring
      have hr1 : x₀.d0.rho = ⟨⟨0, -5⟩, ⟨0, 0⟩, ⟨0, 3⟩⟩ := by
        refine (hrho_pure 1 3 0).trans ?_
        apply K3.ext <;> apply E2.ext <;> norm_num
      have hr2 : x₀.d0.rho.rho = ⟨⟨0, 4⟩, ⟨0, -3⟩, ⟨0, -3⟩⟩ := by
        rw [hr1]; refine (hrho_pure (-5) 0 3).trans ?_
        apply K3.ext <;> apply E2.ext <;> norm_num
      have hmul_pure : ∀ (p1 q1 r1 p2 q2 r2 : ℚ),
          (K3.mk (⟨0, p1⟩ : E2 ℚ) ⟨0, q1⟩ ⟨0, r1⟩) * ⟨⟨0, p2⟩, ⟨0, q2⟩, ⟨0, r2⟩⟩ =
            ⟨⟨2 * (p1 * p2 + q1 * r2 + r1 * q2 - r1 * r2), 0⟩,
             ⟨2 * (p1 * q2 + q1 * p2 + 2 * (q1 * r2 + r1 * q2) - r1 * r2), 0⟩,
             ⟨2 * (p1 * r2 + q1 * q2 + r1 * p2 - (q1 * r2 + r1 * q2) + 3 * (r1 * r2)), 0⟩⟩ :=
        fun p1 q1 r1 p2 q2 r2 => by
          have h2e : (2 : E2 ℚ) = ⟨2, 0⟩ := rfl
          have h3e : (3 : E2 ℚ) = ⟨3, 0⟩ := rfl
          apply K3.ext <;> apply E2.ext <;>
            simp only [K3.mul_c, h2e, h3e, E2.add_c, E2.sub_c, E2.mul_c] <;> ring
      have h12 : x₀.d0 * x₀.d0.rho = ⟨⟨8, 0⟩, ⟨6, 0⟩, ⟨-12, 0⟩⟩ := by
        rw [hr1]; refine (hmul_pure 1 3 0 (-5) 0 3).trans ?_
        apply K3.ext <;> apply E2.ext <;> norm_num
      have hc0 : (x₀.d0 * x₀.d0.rho * x₀.d0.rho.rho).c0 = ⟨0, 14⟩ := by
        rw [hr2, h12]; apply E2.ext <;> simp only [K3.mul_c, E2.add_c, E2.sub_c, E2.mul_c] <;> norm_num
      exact h1.trans hc0
    rw [hev, sd.det_splitPos, ← map_nrd, hnrd0]
    simp [SplitData.ePos]; rw [mul_pow, sd.hs]; norm_num
  exact hdet_X₀

lemma derivedSeries_tensor_equiv_sl3 (K B : Type) [Field K] [Algebra ℚ K]
    [Ring B] [Algebra ℚ B]
    (ψ : TensorProduct ℚ K B ≃ₐ[K] Matrix (Fin 3) (Fin 3) K) :
    ∃ eB : TensorProduct ℚ K (LieAlgebra.derivedSeries ℚ B 1) ≃ₗ[K]
        LieAlgebra.SpecialLinear.sl (Fin 3) K,
      ∀ (c : K) (b : LieAlgebra.derivedSeries ℚ B 1),
        (eB (TensorProduct.tmul ℚ c b)).1 = ψ (TensorProduct.tmul ℚ c b.1) := by
  have htr_br : ∀ u v : B, (ψ (TensorProduct.tmul ℚ (1 : K) ⁅u, v⁆)).trace = 0 := fun u v => by
    have h1 : TensorProduct.tmul ℚ (1 : K) ⁅u, v⁆ =
        TensorProduct.tmul ℚ 1 u * TensorProduct.tmul ℚ 1 v -
        TensorProduct.tmul ℚ 1 v * TensorProduct.tmul ℚ 1 u := by
      rw [Ring.lie_def, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [h1, map_sub, map_mul, map_mul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have htr_D1 : ∀ b ∈ LieAlgebra.derivedSeries ℚ B 1,
      (ψ (TensorProduct.tmul ℚ (1 : K) b)).trace = 0 := by
    let S : Submodule ℚ B :=
      { carrier := {b | (ψ (TensorProduct.tmul ℚ (1 : K) b)).trace = 0}
        zero_mem' := by change (ψ _).trace = 0; rw [TensorProduct.tmul_zero, map_zero, Matrix.trace_zero]
        add_mem' := fun {a b} ha hb => by
          change (ψ _).trace = 0
          rw [TensorProduct.tmul_add, map_add, Matrix.trace_add, ha, hb, add_zero]
        smul_mem' := fun q {a} ha => by
          have hq : TensorProduct.tmul ℚ (1 : K) (q • a) =
              (algebraMap ℚ K q) • TensorProduct.tmul ℚ (1 : K) a := by
            symm
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
              Algebra.algebraMap_eq_smul_one q, TensorProduct.smul_tmul]
          change (ψ _).trace = 0; rw [hq, map_smul, Matrix.trace_smul, ha, smul_zero] }
    let J : LieIdeal ℚ B := { S with lie_mem := fun {u v} _ => htr_br u v }
    have hle : LieAlgebra.derivedSeries ℚ B 1 ≤ J := by
      change ⁅(⊤ : LieIdeal ℚ B), (⊤ : LieIdeal ℚ B)⁆ ≤ J
      rw [LieSubmodule.lie_le_iff]; intro u _ v _; exact htr_br u v
    exact fun b hb => hle hb
  let incK : TensorProduct ℚ K (LieAlgebra.derivedSeries ℚ B 1) →ₗ[K] TensorProduct ℚ K B :=
    LinearMap.baseChange K (LieAlgebra.derivedSeries ℚ B 1).toSubmodule.subtype
  have hinc_eq : ∀ z, incK z =
      LinearMap.lTensor K (LieAlgebra.derivedSeries ℚ B 1).toSubmodule.subtype z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul c b => rfl
  have htr_inc : ∀ z, (ψ (incK z)).trace = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Matrix.trace_zero]
    | add u v hu hv => rw [map_add, map_add, Matrix.trace_add, hu, hv, add_zero]
    | tmul c b =>
      have htm : incK (TensorProduct.tmul ℚ c b) = c • TensorProduct.tmul ℚ (1 : K) b.1 := by
        rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
      rw [htm, map_smul, Matrix.trace_smul, htr_D1 b.1 b.2, smul_zero]
  let jB : TensorProduct ℚ K (LieAlgebra.derivedSeries ℚ B 1) →ₗ[K]
      LieAlgebra.SpecialLinear.sl (Fin 3) K :=
    { toFun := fun z => ⟨ψ (incK z), htr_inc z⟩
      map_add' := fun u v => Subtype.ext (by
        change ψ (incK (u + v)) = ψ (incK u) + ψ (incK v); rw [map_add, map_add])
      map_smul' := fun c z => Subtype.ext (by
        change ψ (incK (c • z)) = c • ψ (incK z); rw [map_smul, map_smul]) }
  have hjB_bij : Function.Bijective jB := by
    refine ⟨fun u v h => ?_, fun M => ?_⟩
    · have h0 : incK u = incK v := ψ.injective (congrArg Subtype.val h)
      rw [hinc_eq, hinc_eq] at h0
      exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective h0
    have hcomm : ∀ U V : Matrix (Fin 3) (Fin 3) K, ∃ z, (jB z).1 = U * V - V * U := fun U V => by
      obtain ⟨a, rfl⟩ := ψ.surjective U; obtain ⟨b, rfl⟩ := ψ.surjective V
      rw [← map_mul, ← map_mul, ← map_sub]
      obtain ⟨z, hz⟩ := tensor_comm_baseChange K B a b; exact ⟨z, congrArg ψ hz⟩
    have eqE : ∀ i j : Fin 3, i ≠ j → Matrix.single i j (1 : K) =
        Matrix.single i i 1 * Matrix.single i j 1 - Matrix.single i j 1 * Matrix.single i i 1 := fun i j hij => by
      have hz : (Matrix.single i j (1 : K)) * Matrix.single i i 1 = 0 := Matrix.ext fun r t => by
        rw [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun u _ => by
          simp only [Matrix.single_apply]
          by_cases hu : u = j
          · subst hu; simp [hij]
          · simp [Ne.symm hu]
      rw [Matrix.single_mul_single_same, one_mul, hz, sub_zero]
    have eqH : ∀ i j : Fin 3, Matrix.single i i (1 : K) - Matrix.single j j 1 =
        Matrix.single i j 1 * Matrix.single j i 1 - Matrix.single j i 1 * Matrix.single i j 1 := fun i j => by
      simp [Matrix.single_mul_single_same]
    have hbas : ∀ t : Fin 8, ∃ z, jB z = sl3Basis K t := fun t => by
      suffices ∃ z, (jB z).1 = (sl3Basis K t).1 from let ⟨z, hz⟩ := this; ⟨z, Subtype.ext hz⟩
      rw [sl3Basis_val K t]
      fin_cases t <;> dsimp only [Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one]
      · rw [eqE 0 1 (by decide)]; exact hcomm _ _
      · rw [eqE 0 2 (by decide)]; exact hcomm _ _
      · rw [eqE 1 2 (by decide)]; exact hcomm _ _
      · rw [eqH 0 2]; exact hcomm _ _
      · rw [eqH 1 2]; exact hcomm _ _
      · rw [eqE 1 0 (by decide)]; exact hcomm _ _
      · rw [eqE 2 1 (by decide)]; exact hcomm _ _
      · rw [eqE 2 0 (by decide)]; exact hcomm _ _
    refine ⟨∑ t : Fin 8, (sl3Basis K).repr M t • (hbas t).choose, ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun t _ => by
      rw [map_smul, (hbas t).choose_spec]).trans ((sl3Basis K).sum_repr M)
  exact ⟨LinearEquiv.ofBijective jB hjB_bij, fun _ _ => rfl⟩

lemma conj_pow_of_intertwine {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h1 : ∀ z, e (f z) = g (e z)) (k : ℕ) :
    f ^ k = e.symm.toLinearMap ∘ₗ (g ^ k) ∘ₗ e.toLinearMap := by
  induction k with
  | zero => exact LinearMap.ext fun z => (e.symm_apply_apply z).symm
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    refine LinearMap.ext fun z => e.injective ?_
    simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e.apply_symm_apply, h1]

lemma G18_not_normOneDiv_aux (B : Type) [DivisionRing B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    (φ : G18.lieAlgebra ℚ ≃ₗ⁅ℚ⁆ LieAlgebra.derivedSeries ℚ B 1) : False := by
  let K := AlgebraicClosure ℚ
  obtain ⟨sd⟩ : Nonempty (SplitData K) := ⟨splitDataAlgClosure⟩
  obtain ⟨ψ⟩ := divAlg_tensor_equiv_mat3 B φ
  let eK := G18_lieEquiv_sl3 sd
  obtain ⟨X₀, hdet_X₀⟩ := exists_G18_lie_det_sq_392 K sd
  let X₀K : G18.lieAlgebra K := ⟨X₀.1.map (algebraMap ℚ K), mapQ_mem_lie K X₀.1 X₀.2⟩
  obtain ⟨eB, heB_tmul⟩ := derivedSeries_tensor_equiv_sl3 K B ψ
  have hfrD8 : Module.finrank ℚ (LieAlgebra.derivedSeries ℚ B 1) = 8 := by
    have := (LinearEquiv.finrank_eq eB).trans (finrank_sl3 K)
    rwa [Module.finrank_tensorProduct, Module.finrank_self, one_mul] at this
  have : FiniteDimensional ℚ (G18.lieAlgebra ℚ) := Module.Finite.equiv φ.symm.toLinearEquiv
  have : FiniteDimensional K (G18.lieAlgebra K) := Module.Finite.equiv eK.symm.toLinearEquiv
  have hfrQ8 : Module.finrank ℚ (G18.lieAlgebra ℚ) = 8 :=
    (LinearEquiv.finrank_eq φ.toLinearEquiv).trans hfrD8
  have hfrK8 : Module.finrank K (G18.lieAlgebra K) = 8 :=
    (LinearEquiv.finrank_eq eK.toLinearEquiv).trans (finrank_sl3 K)
  obtain ⟨eG, heG_tmul⟩ := G18_lie_baseChange_equiv K hfrQ8 hfrK8
  have htrace_G : ∀ k : ℕ,
      algebraMap ℚ K (LinearMap.trace ℚ (G18.lieAlgebra ℚ) ((LieAlgebra.ad ℚ _ X₀) ^ k)) =
        LinearMap.trace K _ ((LieAlgebra.ad K _ (eK X₀K)) ^ k) := fun k => by
    rw [trace_lTensor_pow, ← trace_ad_pow_lieEquiv eK X₀K k]
    have h1 : ∀ z, eG (LinearMap.baseChange K (LieAlgebra.ad ℚ _ X₀) z) =
        LieAlgebra.ad K _ X₀K (eG z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul c X =>
        apply Subtype.ext
        rw [LinearMap.baseChange_tmul, heG_tmul]
        change c • (X₀.1 * X.1 - X.1 * X₀.1).map (algebraMap ℚ K) =
          X₀K.1 * (eG (TensorProduct.tmul ℚ c X)).1 - (eG (TensorProduct.tmul ℚ c X)).1 * X₀K.1
        rw [heG_tmul]
        ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply,
          map_sub, map_sum, map_mul, smul_eq_mul, mul_sub, Finset.mul_sum, X₀K]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    have hc : eG.symm.conj ((LieAlgebra.ad K _ X₀K) ^ k) =
        (LinearMap.baseChange K (LieAlgebra.ad ℚ _ X₀)) ^ k :=
      (conj_pow_of_intertwine eG _ _ h1 k).symm
    rw [← hc]; exact LinearMap.trace_conj' _ eG.symm
  let y₀ : B := (φ X₀).1
  let M₀ : LieAlgebra.SpecialLinear.sl (Fin 3) K := eB (TensorProduct.tmul ℚ (1 : K) (φ X₀))
  have hM₀ : M₀.1 = ψ (TensorProduct.tmul ℚ (1 : K) y₀) := heB_tmul 1 (φ X₀)
  have htrace_B : ∀ k : ℕ,
      algebraMap ℚ K (LinearMap.trace ℚ _ ((LieAlgebra.ad ℚ _ (φ X₀)) ^ k)) =
        LinearMap.trace K _ ((LieAlgebra.ad K _ M₀) ^ k) := fun k => by
    rw [trace_lTensor_pow]
    have h1 : ∀ z, eB (LinearMap.baseChange K (LieAlgebra.ad ℚ _ (φ X₀)) z) =
        LieAlgebra.ad K _ M₀ (eB z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul c b =>
        apply Subtype.ext
        rw [LinearMap.baseChange_tmul]
        have hl : (eB (TensorProduct.tmul ℚ c ⁅φ X₀, b⁆)).1 =
            ψ (TensorProduct.tmul ℚ c (y₀ * b.1 - b.1 * y₀)) :=
          heB_tmul c ⁅φ X₀, b⁆
        have hr : (LieAlgebra.ad K _ M₀ (eB (TensorProduct.tmul ℚ c b))).1 =
            M₀.1 * ψ (TensorProduct.tmul ℚ c b.1) - ψ (TensorProduct.tmul ℚ c b.1) * M₀.1 := by
          change M₀.1 * (eB (TensorProduct.tmul ℚ c b)).1 -
            (eB (TensorProduct.tmul ℚ c b)).1 * M₀.1 = _
          rw [heB_tmul c b]
        rw [LieAlgebra.ad_apply, hl, hr, hM₀, TensorProduct.tmul_sub, map_sub, ← map_mul,
          ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one]
    have hc : eB.symm.conj ((LieAlgebra.ad K _ M₀) ^ k) =
        (LinearMap.baseChange K (LieAlgebra.ad ℚ _ (φ X₀))) ^ k :=
      (conj_pow_of_intertwine eB _ _ h1 k).symm
    rw [← hc]; exact LinearMap.trace_conj' _ eB.symm
  have hM₀_det2 : M₀.1.det ^ 2 = 392 := by
    have ht : ∀ k, LinearMap.trace K _ ((LieAlgebra.ad K _ M₀) ^ k) =
        LinearMap.trace K _ ((LieAlgebra.ad K _ (eK X₀K)) ^ k) := fun k => by
      rw [← htrace_B, ← trace_ad_pow_lieEquiv φ, htrace_G]
    have c1 := sl3_casimir_identity M₀
    rw [ht 6, ht 2, sl3_casimir_identity (eK X₀K), hdet_X₀] at c1
    exact mul_left_cancel₀ (by norm_num : (-23328 : K) ≠ 0) c1.symm
  let r : ℚ := LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (y₀ ^ 3))
  have hrK : algebraMap ℚ K r = 9 * M₀.1.det := by
    have h1 := trace_lTensor_pow (K := K) (LinearMap.mulLeft ℚ (y₀ ^ 3)) 1
    rw [pow_one, pow_one] at h1
    have hconj : LinearMap.baseChange K (LinearMap.mulLeft ℚ (y₀ ^ 3)) =
        ψ.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.mulLeft K (M₀.1 ^ 3) ∘ₗ
          ψ.toLinearEquiv.toLinearMap := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul c b =>
        apply ψ.injective
        rw [LinearMap.baseChange_tmul, LinearMap.comp_apply, LinearMap.comp_apply]
        change ψ (TensorProduct.tmul ℚ c (y₀ ^ 3 * b)) =
          ψ (ψ.symm (M₀.1 ^ 3 * ψ (TensorProduct.tmul ℚ c b)))
        rw [ψ.apply_symm_apply]
        have hp3 : TensorProduct.tmul ℚ (1 : K) (y₀ ^ 3) =
            (TensorProduct.tmul ℚ (1 : K) y₀) ^ 3 := by
          simp only [pow_succ, pow_zero, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have hm : TensorProduct.tmul ℚ c (y₀ ^ 3 * b) =
            TensorProduct.tmul ℚ (1 : K) (y₀ ^ 3) * TensorProduct.tmul ℚ c b := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hm, map_mul, hp3, map_pow, hM₀]
    change algebraMap ℚ K r = _ at h1
    have hc : ψ.symm.toLinearEquiv.conj (LinearMap.mulLeft K (M₀.1 ^ 3)) =
        LinearMap.baseChange K (LinearMap.mulLeft ℚ (y₀ ^ 3)) := hconj.symm
    rw [h1, ← hc, LinearMap.trace_conj', trace_mulLeft_mat3, sl3_trace_cube M₀.1 M₀.2]; ring
  have hr2 : r ^ 2 = 31752 := (algebraMap ℚ K).injective <| by
    rw [map_pow, hrK, mul_pow, hM₀_det2]; norm_num
  refine E2.rat_sq_ne_two (r / 126) ?_
  rw [div_pow, hr2]; norm_num

theorem G18_not_normOneDivisionAlgebra : ¬ G18.IsNormOneDivisionAlgebra := by
  rintro ⟨B, hDiv, hAlg, hFin, ⟨φ⟩⟩
  exact @G18_not_normOneDiv_aux B hDiv hAlg hFin φ

/-- Counterexample to MathOverflow 464648: $G_{18} = \mathrm{SU}_1(D, \tau)$ over $\mathbb{Q}$. -/
theorem disproof_main :
    ¬ (∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (G : LinearAlgGroup F n),
      G.IsConnected →
      G.IsSemisimpleAlmostSimple →
      G.IsAnisotropic →
      G.NonCompactAtInfinitePlaces →
      G.IsExceptionalType ∨ G.IsTypeD4 ∨ G.IsNormOneDivisionAlgebra) := by
  intro h
  rcases h ℚ 18 G18 G18_isConnected G18_isSemisimpleAlmostSimple
      G18_isAnisotropic G18_nonCompactAtInfinitePlaces with hE | hD | hN
  · exact G18_not_exceptionalType hE
  · exact G18_not_typeD4 hD
  · exact G18_not_normOneDivisionAlgebra hN

end OMA.P_mo_464648

/-- Top-level disproof of `OMA.S_mo_464648.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464648.main) :=
  OMA.P_mo_464648.disproof_main
