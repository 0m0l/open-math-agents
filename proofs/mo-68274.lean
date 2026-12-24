import OMAStatements.S_mo_68274
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Morita.Matrix
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped TensorProduct
open OMA.S_mo_68274

namespace QuantumBlock
noncomputable section

-- Sparse Gaussian-integer structure constants, evaluated in complex vector spaces.
private abbrev Terms (J : Type) := List (GaussianInt × J)
private def atom {J : Type} (i : J) : Terms J := [(1, i)]

private def eval {J W : Type} [AddCommGroup W] [Module ℂ W] (v : J → W) :
    Terms J → W
  | [] => 0
  | (a, i) :: t => GaussianInt.toComplex a • v i + eval v t

@[simp] private theorem eval_nil {J W : Type} [AddCommGroup W] [Module ℂ W]
    (v : J → W) : eval v [] = 0 := rfl

@[simp] private theorem eval_atom {J W : Type} [AddCommGroup W] [Module ℂ W]
    (v : J → W) (i : J) : eval v (atom i) = v i := by
  simp [atom, eval]

@[simp] private theorem eval_append {J W : Type} [AddCommGroup W] [Module ℂ W]
    (v : J → W) (s t : Terms J) : eval v (s ++ t) = eval v s + eval v t := by
  induction s with
  | nil => simp
  | cons ai s ih =>
    obtain ⟨a, i⟩ := ai
    simp [eval, ih, add_assoc]

private def scale {J : Type} (a : GaussianInt) (t : Terms J) : Terms J :=
  t.map fun (b, j) => (a * b, j)

@[simp] private theorem eval_scale {J W : Type} [AddCommGroup W] [Module ℂ W]
    (v : J → W) (a : GaussianInt) (t : Terms J) :
    eval v (scale a t) = GaussianInt.toComplex a • eval v t := by
  induction t with
  | nil => simp [scale]
  | cons bi t ih =>
    obtain ⟨b, i⟩ := bi
    simp [scale, eval, smul_add, mul_smul, ← ih]

private def bind {J K : Type} (t : Terms J) (f : J → Terms K) : Terms K :=
  t.flatMap fun (a, i) => scale a (f i)

@[simp] private theorem eval_bind {J K W : Type} [AddCommGroup W] [Module ℂ W]
    (v : K → W) (t : Terms J) (f : J → Terms K) :
    eval v (bind t f) = eval (fun i => eval v (f i)) t := by
  induction t with
  | nil => rfl
  | cons ai t ih =>
    obtain ⟨a, i⟩ := ai
    change eval v (scale a (f i) ++ bind t f) = _
    simp [eval, ih]

@[simp] private theorem map_eval {J W X : Type}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (f : W →ₗ[ℂ] X) (v : J → W) (t : Terms J) :
    f (eval v t) = eval (fun i => f (v i)) t := by
  induction t with
  | nil => simp
  | cons ai t ih =>
    obtain ⟨a, i⟩ := ai
    simp [eval, ih]

private def insertTerm {J : Type} [DecidableEq J] (a : GaussianInt) (i : J) :
    Terms J → Terms J
  | [] => if a = 0 then [] else [(a, i)]
  | (b, j) :: t =>
    if i = j then
      if a + b = 0 then t else (a + b, j) :: t
    else
      (b, j) :: insertTerm a i t

private theorem eval_insertTerm {J W : Type} [DecidableEq J] [AddCommGroup W] [Module ℂ W]
    (v : J → W) (a : GaussianInt) (i : J) (t : Terms J) :
    eval v (insertTerm a i t) = GaussianInt.toComplex a • v i + eval v t := by
  induction t with
  | nil =>
    by_cases h : a = 0 <;> simp [insertTerm, h, eval]
  | cons bj t ih =>
    obtain ⟨b, j⟩ := bj
    by_cases h : i = j
    · subst j
      have eq : GaussianInt.toComplex (a + b) • v i =
          GaussianInt.toComplex a • v i + GaussianInt.toComplex b • v i := by
        simp [add_smul]
      by_cases hz : a + b = 0
      · simp [insertTerm, hz, eval, ← add_assoc, ← eq]
      · simp [insertTerm, hz, eval, add_smul, add_assoc]
    · simp [insertTerm, h, eval, ih, add_left_comm]

private def normalize {J : Type} [DecidableEq J] : Terms J → Terms J
  | [] => []
  | (a, i) :: t => insertTerm a i (normalize t)

private theorem eval_normalize {J W : Type} [DecidableEq J] [AddCommGroup W] [Module ℂ W]
    (v : J → W) (t : Terms J) : eval v (normalize t) = eval v t := by
  induction t with
  | nil => rfl
  | cons ai t ih =>
    obtain ⟨a, i⟩ := ai
    simp [normalize, eval_insertTerm, eval, ih]

private def agree {J : Type} [DecidableEq J] (s t : Terms J) : Bool :=
  (normalize (s ++ scale (-1) t)).isEmpty

private theorem eval_agree {J W : Type} [DecidableEq J] [AddCommGroup W] [Module ℂ W]
    {s t : Terms J} (h : agree s t = true) (v : J → W) : eval v s = eval v t := by
  have hn : normalize (s ++ scale (-1) t) = [] := List.isEmpty_iff.mp h
  have he := congrArg (eval v) hn
  simpa [eval_normalize, ← sub_eq_add_neg, sub_eq_zero] using he

private abbrev Bits := Bool × Bool
private abbrev Label := Bool × Bool × Bool × Bool × Bool

private instance labelDecidableEq : DecidableEq Label := inferInstance

private def flags : List Bool := [false, true]
private def sign (b : Bool) : GaussianInt := if b then -1 else 1
private def imaginary : GaussianInt := ⟨0, 1⟩

-- The Hopf algebra is the rank-two exterior extension of the Kac–Paljutkin
-- algebra. We use the parameters with two identical odd generators and zero
-- lifting terms in Shi, Finite dimensional Hopf algebras over the Kac–Paljutkin
-- algebra H₈, Definition 5.4. The basis label (a,b,z,u,v) is for U^u V^v e_(a,b) Z^z.
private def prodTable : Label → Label → Terms Label
  | (a,b,z,u,v), (c,d,w,p,q) =>
    let odd := p ^^ q
    let A := a ^^ odd
    let B := b ^^ odd
    if (u && p) || (v && q) || A != (if z then d else c) || B != (if z then c else d)
    then []
    else [(sign ((v && p) ^^ (z && w && A && B) ^^ (z && odd && A)) *
      (if z && odd then imaginary else 1), (A, B, z ^^ w, u ^^ p, v ^^ q))]

private def unitTable : Terms Label :=
  flags.flatMap fun a => flags.map fun b => (1, (a,b,false,false,false))

private def deltaTable : Label → Terms (Label × Label)
  | (a,b,z,u,v) =>
    flags.flatMap fun A => flags.flatMap fun B =>
    (if u then flags else [false]).flatMap fun l =>
    (if v then flags else [false]).map fun k =>
      let q := u ^^ l
      let m := v ^^ k
      (sign ((B && (a ^^ A) && z) ^^ (q && k) ^^ (A && (q ^^ m))),
        (A,B,z,l,k), (a ^^ A,b ^^ B,z,q,m))

private def epsTable : Label → Terms Unit
  | (a,b,_,u,v) => if a || b || u || v then [] else atom ()

private def antiTable : Label → Terms Label
  | (a,b,z,u,v) =>
    let odd := u ^^ v
    scale (sign (odd && (a ^^ odd)))
      (prodTable (if z then b else a, if z then a else b, z, false, false)
        (a ^^ odd, b ^^ odd, false, u, v))

private def extTable : Bits → Bits → Terms Bits
  | (u,v), (p,q) =>
    if (u && p) || (v && q) then [] else [(sign (v && p), (u ^^ p, v ^^ q))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem prodAssoc (i j k : Label) :
    agree (bind (prodTable i j) (fun a => prodTable a k))
      (bind (prodTable j k) (prodTable i)) = true := by
  have h : ∀ i j k : Label, agree (bind (prodTable i j) (fun a => prodTable a k))
      (bind (prodTable j k) (prodTable i)) = true := by decide +kernel
  exact h i j k


private class Table (J : Type) [DecidableEq J] where
  product : J → J → Terms J
  unit : Terms J
  assocCert : ∀ i j k : J, agree (bind (product i j) (fun a => product a k))
    (bind (product j k) (product i)) = true
  leftCert : ∀ i : J, agree (bind unit (fun a => product a i)) (atom i) = true
  rightCert : ∀ i : J, agree (bind unit (product i)) (atom i) = true

private instance : Table Label where
  product := prodTable
  unit := unitTable
  assocCert := prodAssoc
  leftCert := by decide
  rightCert := by decide

private instance : Table Bits where
  product := extTable
  unit := atom (false,false)
  assocCert := by decide
  leftCert := by decide
  rightCert := by decide

private def Vec (J : Type) : Type := J → ℂ
private instance (J : Type) : AddCommGroup (Vec J) :=
  inferInstanceAs (AddCommGroup (J → ℂ))
private instance (J : Type) : Module ℂ (Vec J) := inferInstanceAs (Module ℂ (J → ℂ))
private def basis (J : Type) [Fintype J] : Module.Basis J ℂ (Vec J) :=
  Pi.basisFun ℂ J

private def lin {J W : Type} [Fintype J] [AddCommGroup W] [Module ℂ W] (f : J → W) :
    Vec J →ₗ[ℂ] W :=
  (basis J).constr ℂ f

@[simp] private theorem lin_basis {J W : Type} [Fintype J] [AddCommGroup W] [Module ℂ W]
    (f : J → W) (i : J) : lin f (basis J i) = f i :=
  (basis J).constr_basis ℂ f i

private theorem extBasis {J W : Type} [Fintype J] [AddCommGroup W] [Module ℂ W]
    {f g : Vec J →ₗ[ℂ] W} (h : ∀ i, f (basis J i) = g (basis J i)) : f = g :=
  (basis J).ext h

private def productLinear (J : Type) [Fintype J] [DecidableEq J] [Table J] :
    Vec J →ₗ[ℂ] Vec J →ₗ[ℂ] Vec J :=
  lin fun i => lin fun j => eval (basis J) (Table.product i j)

@[simp] private theorem productLinear_basis {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (i j : J) : productLinear J (basis J i) (basis J j) =
      eval (basis J) (Table.product i j) := by
  simp [productLinear]

private theorem productLinear_eval {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (s t : Terms J) :
    productLinear J (eval (basis J) s) (eval (basis J) t) =
      eval (basis J) (bind s (fun i => bind t (Table.product i))) := by
  calc
    _ = eval (fun i => productLinear J (basis J i) (eval (basis J) t)) s :=
      map_eval ((productLinear J).flip (eval (basis J) t)) _ _
    _ = _ := by simp only [map_eval, productLinear_basis, eval_bind]

private theorem productLinear_eval_left {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (s : Terms J) (j : J) :
    productLinear J (eval (basis J) s) (basis J j) =
      eval (basis J) (bind s (fun i => Table.product i j)) := by
  simpa only [eval_atom, eval_bind] using productLinear_eval s (atom j)

private theorem productLinear_eval_right {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (i : J) (s : Terms J) :
    productLinear J (basis J i) (eval (basis J) s) =
      eval (basis J) (bind s (Table.product i)) := by
  simpa only [eval_atom, eval_bind] using productLinear_eval (atom i) s

private theorem productLinear_assoc {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (x y z : Vec J) :
    productLinear J (productLinear J x y) z = productLinear J x (productLinear J y z) := by
  let p := productLinear J
  have h₁ (i j k : J) : p (p (basis J i) (basis J j)) (basis J k) =
      p (basis J i) (p (basis J j) (basis J k)) := by
    have h := eval_agree (Table.assocCert i j k) (basis J)
    change productLinear J (productLinear J (basis J i) (basis J j)) (basis J k) =
      productLinear J (basis J i) (productLinear J (basis J j) (basis J k))
    rw [productLinear_basis, productLinear_basis, productLinear_eval_left,
      productLinear_eval_right]
    exact h
  have h₂ (i j : J) : p (p (basis J i) (basis J j)) z =
      p (basis J i) (p (basis J j) z) :=
    LinearMap.congr_fun (extBasis (f := p (p (basis J i) (basis J j)))
      (g := (p (basis J i)).comp (p (basis J j))) (h₁ i j)) z
  have h₃ (i : J) : p (p (basis J i) y) z = p (basis J i) (p y z) :=
    LinearMap.congr_fun (extBasis (f := (p.flip z).comp (p (basis J i)))
      (g := (p (basis J i)).comp (p.flip z)) (fun j => h₂ i j)) y
  exact LinearMap.congr_fun (extBasis (f := (p.flip z).comp (p.flip y))
    (g := p.flip (p y z)) h₃) x

private theorem productLinear_left {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (x : Vec J) : productLinear J (eval (basis J) (Table.unit (J := J))) x = x := by
  apply LinearMap.congr_fun (extBasis (g := LinearMap.id) _)
  intro i
  rw [productLinear_eval_left]
  simpa only [eval_atom, LinearMap.id_apply] using eval_agree (Table.leftCert i) (basis J)

private theorem productLinear_right {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (x : Vec J) : productLinear J x (eval (basis J) (Table.unit (J := J))) = x := by
  change (productLinear J).flip _ x = x
  apply LinearMap.congr_fun (extBasis (g := LinearMap.id) _)
  intro i
  change productLinear J (basis J i) _ = basis J i
  rw [productLinear_eval_right]
  simpa only [eval_atom, LinearMap.id_apply] using eval_agree (Table.rightCert i) (basis J)

private instance vecRing (J : Type) [Fintype J] [DecidableEq J] [Table J] : Ring (Vec J) where
  toAddCommGroup := inferInstance
  mul x y := productLinear J x y
  one := eval (basis J) (Table.unit (J := J))
  mul_assoc := productLinear_assoc
  one_mul := productLinear_left
  mul_one := productLinear_right
  left_distrib a := (productLinear J a).map_add
  right_distrib a b c := ((productLinear J).flip c).map_add a b
  zero_mul a := ((productLinear J).flip a).map_zero
  mul_zero a := (productLinear J a).map_zero

private instance vecAlgebra (J : Type) [Fintype J] [DecidableEq J] [Table J] :
    Algebra ℂ (Vec J) := by
  refine Algebra.ofModule ?_ ?_
  · intro c x y
    change (productLinear J).flip y (c • x) = c • (productLinear J).flip y x
    exact LinearMap.map_smul _ _ _
  · intro c x y
    change productLinear J x (c • y) = c • productLinear J x y
    exact LinearMap.map_smul _ _ _

@[simp] private theorem mul_basis {J : Type} [Fintype J] [DecidableEq J] [Table J]
    (i j : J) : basis J i * basis J j = eval (basis J) (Table.product i j) :=
  productLinear_basis i j

private theorem mul_eval {J : Type} [Fintype J] [DecidableEq J] [Table J] (s t : Terms J) :
    eval (basis J) s * eval (basis J) t =
      eval (basis J) (bind s (fun i => bind t (Table.product i))) :=
  productLinear_eval s t

private theorem one_eval {J : Type} [Fintype J] [DecidableEq J] [Table J] :
    (1 : Vec J) = eval (basis J) Table.unit := rfl


private theorem eval_mul_generic {J K W : Type} [Ring W] [Algebra ℂ W]
    (v : J → W) (w : K → W) (s : Terms J) (t : Terms K) :
    eval v s * eval w t = eval (fun i => eval (fun j => v i * w j) t) s := by
  calc
    _ = eval (fun i => v i * eval w t) s :=
      map_eval ((LinearMap.mul ℂ W).flip (eval w t)) v s
    _ = _ := by
      congr 1
      funext i
      exact map_eval (LinearMap.mul ℂ W (v i)) w t

private theorem mul_of_basis {J W : Type} [Fintype J] [DecidableEq J] [Table J]
    [Ring W] [Algebra ℂ W] (f : Vec J →ₗ[ℂ] W)
    (h : ∀ i j, f (basis J i * basis J j) = f (basis J i) * f (basis J j))
    (x y : Vec J) : f (x * y) = f x * f y := by
  have h' (i : J) : f.comp (productLinear J (basis J i)) =
      (LinearMap.mul ℂ W (f (basis J i))).comp f :=
    extBasis (h i)
  have h'' : f.comp ((productLinear J).flip y) =
      ((LinearMap.mul ℂ W).flip (f y)).comp f :=
    extBasis (fun i => LinearMap.congr_fun (h' i) y)
  exact LinearMap.congr_fun h'' x

private def pairs {J K : Type} (s : Terms J) (t : Terms K) : Terms (J × K) :=
  bind s fun i => bind t fun j => atom (i,j)

private theorem tmul_eval {J K X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (v : J → X) (w : K → Y) (s : Terms J) (t : Terms K) :
    eval v s ⊗ₜ[ℂ] eval w t =
      eval (fun ij => v ij.1 ⊗ₜ[ℂ] w ij.2) (pairs s t) := by
  calc
    _ = eval (fun i => v i ⊗ₜ[ℂ] eval w t) s :=
      map_eval ((TensorProduct.mk ℂ X Y).flip (eval w t)) _ _
    _ = _ := by
      simp only [pairs, eval_bind, eval_atom]
      congr 1
      funext i
      exact map_eval (TensorProduct.mk ℂ X Y (v i)) _ _

private theorem tmul_eval_left {J X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (v : J → X) (s : Terms J) (y : Y) :
    eval v s ⊗ₜ[ℂ] y = eval (fun k => v k ⊗ₜ[ℂ] y) s :=
  map_eval ((TensorProduct.mk ℂ X Y).flip y) _ _

private theorem tmul_eval_right {J X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (x : X) (v : J → Y) (s : Terms J) :
    x ⊗ₜ[ℂ] eval v s = eval (fun k => x ⊗ₜ[ℂ] v k) s :=
  map_eval (TensorProduct.mk ℂ X Y x) _ _

@[simp] private theorem label_product (i j : Label) :
    Table.product i j = prodTable i j := rfl

@[simp] private theorem label_unit : Table.unit (J := Label) = unitTable := rfl

private abbrev H := Vec Label
private abbrev A := Vec Bits

private def pairBasis (ij : Label × Label) : H ⊗[ℂ] H :=
  basis Label ij.1 ⊗ₜ[ℂ] basis Label ij.2

private def delta : H →ₗ[ℂ] H ⊗[ℂ] H :=
  lin fun i => eval pairBasis (deltaTable i)

private def counit : H →ₗ[ℂ] ℂ :=
  lin fun i => eval (fun _ : Unit => (1 : ℂ)) (epsTable i)

private def antipode : H →ₗ[ℂ] H :=
  lin fun i => eval (basis Label) (antiTable i)

@[simp] private theorem delta_basis (i : Label) :
    delta (basis Label i) = eval pairBasis (deltaTable i) := lin_basis _ _

@[simp] private theorem counit_basis (i : Label) :
    counit (basis Label i) = eval (fun _ : Unit => (1 : ℂ)) (epsTable i) := lin_basis _ _

@[simp] private theorem antipode_basis (i : Label) :
    antipode (basis Label i) = eval (basis Label) (antiTable i) := lin_basis _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem delta_coassoc_cert : ∀ i : Label,
    agree (bind (deltaTable i) (fun (a,b) => bind (deltaTable a)
      (fun (c,d) => atom (c,d,b))))
      (bind (deltaTable i) (fun (a,b) => bind (deltaTable b)
        (fun (c,d) => atom (a,c,d)))) = true := by decide +kernel

private theorem delta_eps_left_cert : ∀ i : Label,
    agree (bind (deltaTable i) (fun (a,b) => bind (epsTable a) (fun _ => atom b)))
      (atom i) = true := by decide

private theorem delta_eps_right_cert : ∀ i : Label,
    agree (bind (deltaTable i) (fun (a,b) => bind (epsTable b) (fun _ => atom a)))
      (atom i) = true := by decide

private instance : Coalgebra ℂ H where
  comul := delta
  counit := counit
  coassoc := by
    apply extBasis
    intro i
    have h := eval_agree (delta_coassoc_cert i)
      (fun (a,b,c) => basis Label a ⊗ₜ[ℂ] (basis Label b ⊗ₜ[ℂ] basis Label c))
    simpa only [LinearMap.comp_apply, delta_basis, map_eval, pairBasis, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, tmul_eval_left, tmul_eval_right, TensorProduct.assoc_tmul,
      LinearEquiv.coe_coe, eval_bind, eval_atom] using h
  rTensor_counit_comp_comul := by
    apply extBasis
    intro i
    have h := eval_agree (delta_eps_left_cert i)
      (fun j => (1 : ℂ) ⊗ₜ[ℂ] basis Label j)
    simpa only [LinearMap.comp_apply, delta_basis, map_eval, pairBasis, LinearMap.rTensor_tmul,
      counit_basis, tmul_eval_left, eval_bind, eval_atom, TensorProduct.mk_apply] using h
  lTensor_counit_comp_comul := by
    apply extBasis
    intro i
    have h := eval_agree (delta_eps_right_cert i)
      (fun j => basis Label j ⊗ₜ[ℂ] (1 : ℂ))
    simpa only [LinearMap.comp_apply, delta_basis, map_eval, pairBasis, LinearMap.lTensor_tmul,
      counit_basis, tmul_eval_right, eval_bind, eval_atom, LinearMap.flip_apply,
      TensorProduct.mk_apply] using h

private def tensorProdTable (ij kl : Label × Label) : Terms (Label × Label) :=
  pairs (prodTable ij.1 kl.1) (prodTable ij.2 kl.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem delta_mul_cert : ∀ i j : Label,
    agree (bind (prodTable i j) deltaTable)
      (bind (deltaTable i) (fun a => bind (deltaTable j) (tensorProdTable a))) = true := by
  decide +kernel

private theorem eps_mul_cert : ∀ i j : Label,
    agree (bind (prodTable i j) epsTable)
      (bind (epsTable i) (fun _ => epsTable j)) = true := by decide

private theorem delta_one_cert :
    agree (bind unitTable deltaTable) (pairs unitTable unitTable) = true := by decide

private theorem eps_one_cert : agree (bind unitTable epsTable) (atom ()) = true := by decide

private theorem pairBasis_mul (a b : Label × Label) :
    pairBasis a * pairBasis b = eval pairBasis (tensorProdTable a b) := by
  unfold pairBasis tensorProdTable
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_basis, mul_basis, tmul_eval]
  rfl

private theorem delta_mul (x y : H) : delta (x * y) = delta x * delta y := by
  apply mul_of_basis delta _ x y
  intro i j
  rw [mul_basis, map_eval, delta_basis, delta_basis, eval_mul_generic]
  simpa only [delta_basis, pairBasis_mul, eval_bind, label_product] using
    eval_agree (delta_mul_cert i j) pairBasis

private theorem counit_mul (x y : H) : counit (x * y) = counit x * counit y := by
  apply mul_of_basis counit _ x y
  intro i j
  rw [mul_basis, map_eval, counit_basis, counit_basis, eval_mul_generic]
  simpa only [counit_basis, one_mul, eval_bind, label_product] using
    eval_agree (eps_mul_cert i j) (fun _ : Unit => (1 : ℂ))

private instance : Bialgebra ℂ H :=
  Bialgebra.mk' ℂ H (by
    change counit _ = _
    rw [one_eval, map_eval]
    simpa only [eval_bind, eval_atom, counit_basis, label_unit] using
      eval_agree eps_one_cert (fun _ : Unit => (1 : ℂ)))
    (fun {x y} => counit_mul x y)
    (by
      change delta _ = _
      rw [Algebra.TensorProduct.one_def, one_eval, map_eval, tmul_eval]
      simp only [delta_basis, label_unit]
      change eval (fun i => eval pairBasis (deltaTable i)) unitTable =
        eval pairBasis (pairs unitTable unitTable)
      simpa only [eval_bind] using eval_agree delta_one_cert pairBasis)
    (fun {x y} => delta_mul x y)

private theorem anti_left_cert : ∀ i : Label,
    agree (bind (deltaTable i) (fun (a,b) => bind (antiTable a) (fun c => prodTable c b)))
      (bind (epsTable i) (fun _ => unitTable)) = true := by decide

private theorem anti_right_cert : ∀ i : Label,
    agree (bind (deltaTable i) (fun (a,b) => bind (antiTable b) (prodTable a)))
      (bind (epsTable i) (fun _ => unitTable)) = true := by decide

private theorem antipode_left_term (ij : Label × Label) :
    LinearMap.mul' ℂ H ((antipode.rTensor H) (pairBasis ij)) =
      eval (basis Label) (bind (antiTable ij.1) (fun c => prodTable c ij.2)) := by
  rw [pairBasis, LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipode_basis]
  exact productLinear_eval_left _ _

private theorem antipode_right_term (ij : Label × Label) :
    LinearMap.mul' ℂ H ((antipode.lTensor H) (pairBasis ij)) =
      eval (basis Label) (bind (antiTable ij.2) (prodTable ij.1)) := by
  rw [pairBasis, LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipode_basis]
  exact productLinear_eval_right _ _

private theorem algebra_counit_basis (i : Label) :
    Algebra.linearMap ℂ H (counit (basis Label i)) =
      eval (basis Label) (bind (epsTable i) (fun _ => unitTable)) := by
  rw [counit_basis]
  calc
    _ = eval (fun _ : Unit => Algebra.linearMap ℂ H 1) (epsTable i) :=
      map_eval (Algebra.linearMap ℂ H) _ _
    _ = _ := by
      simp only [Algebra.linearMap_apply, map_one, eval_bind]
      rfl

private instance : HopfAlgebra ℂ H where
  antipode := antipode
  mul_antipode_rTensor_comul := by
    change LinearMap.mul' ℂ H ∘ₗ antipode.rTensor H ∘ₗ delta =
      Algebra.linearMap ℂ H ∘ₗ counit
    apply extBasis
    intro i
    have h := eval_agree (anti_left_cert i) (basis Label)
    simpa only [LinearMap.comp_apply, algebra_counit_basis, delta_basis, map_eval,
      antipode_left_term, eval_bind] using h
  mul_antipode_lTensor_comul := by
    change LinearMap.mul' ℂ H ∘ₗ antipode.lTensor H ∘ₗ delta =
      Algebra.linearMap ℂ H ∘ₗ counit
    apply extBasis
    intro i
    have h := eval_agree (anti_right_cert i) (basis Label)
    simpa only [LinearMap.comp_apply, algebra_counit_basis, delta_basis, map_eval,
      antipode_right_term, eval_bind] using h


@[simp] private theorem bits_product (i j : Bits) :
    Table.product i j = extTable i j := rfl

@[simp] private theorem bits_one : (1 : A) = basis Bits (false,false) := by
  change eval (basis Bits) (atom (false,false)) = _
  simp

private def X : A := basis Bits (true,false)
private def Y : A := basis Bits (false,true)

@[simp] private theorem ext_xx : X * X = 0 := by simp [X, extTable]
@[simp] private theorem ext_yy : Y * Y = 0 := by simp [Y, extTable]
@[simp] private theorem ext_xy : X * Y = basis Bits (true,true) := by
  simp [X, Y, extTable, sign, eval]
@[simp] private theorem ext_yx : Y * X = -basis Bits (true,true) := by
  simp [X, Y, extTable, sign, eval]

private def monomial {W : Type} [Ring W] (x y : W) : Bits → W
  | (false,false) => 1
  | (true,false) => x
  | (false,true) => y
  | (true,true) => x * y

private theorem monomial_mul {W : Type} [Ring W] [Algebra ℂ W] (x y : W)
    (xx : x * x = 0) (yy : y * y = 0) (yx : y * x = -(x * y)) (i j : Bits) :
    monomial x y i * monomial x y j = eval (monomial x y) (extTable i j) := by
  have xxy : x * (x * y) = 0 := by rw [← mul_assoc, xx, zero_mul]
  have xyx : (x * y) * x = 0 := by rw [mul_assoc, yx, mul_neg, xxy, neg_zero]
  have xyy : (x * y) * y = 0 := by rw [mul_assoc, yy, mul_zero]
  have yxy : y * (x * y) = 0 := by rw [← mul_assoc, yx, neg_mul, xyy, neg_zero]
  have xyxy : (x * y) * (x * y) = 0 := by rw [← mul_assoc, xyx, zero_mul]
  obtain ⟨i₁,i₂⟩ := i
  obtain ⟨j₁,j₂⟩ := j
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
    simp [monomial, eval, extTable, sign, xx, yy, yx, xxy, xyx, xyy, yxy, xyxy]

private def exteriorLift {W : Type} [Ring W] [Algebra ℂ W] (x y : W)
    (xx : x * x = 0) (yy : y * y = 0) (yx : y * x = -(x * y)) : A →ₐ[ℂ] W :=
  AlgHom.ofLinearMap (lin (monomial x y))
    (by rw [bits_one, lin_basis]; rfl)
    (mul_of_basis _ (fun i j => by
      rw [mul_basis, map_eval, lin_basis, lin_basis, bits_product]
      simpa only [lin_basis] using (monomial_mul x y xx yy yx i j).symm))

private theorem exteriorLift_basis {W : Type} [Ring W] [Algebra ℂ W] {x y : W}
    {xx : x * x = 0} {yy : y * y = 0} {yx : y * x = -(x * y)} (i : Bits) :
    exteriorLift x y xx yy yx (basis Bits i) = monomial x y i :=
  lin_basis _ _

private theorem ringCon_ker {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    (TwoSidedIdeal.ker f).ringCon = RingCon.ker f := by
  apply RingCon.ext
  intro x y
  rw [TwoSidedIdeal.ker_ringCon, RingCon.ker_apply]

private theorem quotientCondition {R S : Type} [Ring R] [Ring S] (I : TwoSidedIdeal R)
    (f : R →+* S) (h : I ≤ TwoSidedIdeal.ker f) :
    I.ringCon ≤ RingCon.ker f := by
  rw [← ringCon_ker]
  exact TwoSidedIdeal.ringCon_le_iff.mp h

private theorem quotientGeneratorZero {R : Type} [Ring R] [Algebra ℂ R]
    (I : TwoSidedIdeal R) {x : R} (hx : x ∈ I) : I.ringCon.mkₐ ℂ x = 0 := by
  change I.ringCon.mk' x = 0
  apply (TwoSidedIdeal.mem_ker I.ringCon.mk').mp
  rwa [TwoSidedIdeal.ker_ringCon_mk']

private abbrev Free := FreeAlgebra ℂ (Fin 2)
private def freeX : Free := FreeAlgebra.ι ℂ (0 : Fin 2)
private def freeY : Free := FreeAlgebra.ι ℂ (1 : Fin 2)

private def exteriorIdeal : TwoSidedIdeal Free :=
  TwoSidedIdeal.span ({freeX * freeX, freeY * freeY,
    freeX * freeY - (-1 : ℂ) • (freeY * freeX)} : Set Free)

private abbrev Plane := QuantumPlane (-1)

private def planeMk : Free →ₐ[ℂ] Plane := exteriorIdeal.ringCon.mkₐ ℂ
private def planeX : Plane := planeMk freeX
private def planeY : Plane := planeMk freeY

private theorem planeXX : planeX * planeX = 0 := by
  rw [planeX, ← map_mul]
  exact quotientGeneratorZero exteriorIdeal (TwoSidedIdeal.subset_span (by simp))

private theorem planeYY : planeY * planeY = 0 := by
  rw [planeY, ← map_mul]
  exact quotientGeneratorZero exteriorIdeal (TwoSidedIdeal.subset_span (by simp))

private theorem planeYX : planeY * planeX = -(planeX * planeY) := by
  have h : planeMk (freeX * freeY - (-1 : ℂ) • (freeY * freeX)) = 0 :=
    quotientGeneratorZero exteriorIdeal (TwoSidedIdeal.subset_span (by simp))
  simp only [neg_one_smul, sub_neg_eq_add] at h
  rw [map_add, map_mul, map_mul] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

private def toExteriorFree : Free →ₐ[ℂ] A :=
  FreeAlgebra.lift ℂ (fun i : Fin 2 => if i = 0 then X else Y)

@[simp] private theorem toExteriorFree_x : toExteriorFree freeX = X := by
  simp [toExteriorFree, freeX, FreeAlgebra.lift_ι_apply]

@[simp] private theorem toExteriorFree_y : toExteriorFree freeY = Y := by
  simp [toExteriorFree, freeY, FreeAlgebra.lift_ι_apply]

private def planeToExterior : Plane →ₐ[ℂ] A :=
  exteriorIdeal.ringCon.liftₐ toExteriorFree <| quotientCondition exteriorIdeal
    toExteriorFree.toRingHom <| by
      apply TwoSidedIdeal.span_le.mpr
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl <;>
        simp [TwoSidedIdeal.mem_ker]

@[simp] private theorem planeToExterior_x : planeToExterior planeX = X :=
  toExteriorFree_x

@[simp] private theorem planeToExterior_y : planeToExterior planeY = Y :=
  toExteriorFree_y

private def exteriorToPlane : A →ₐ[ℂ] Plane :=
  exteriorLift planeX planeY planeXX planeYY planeYX

private def planeEquiv : Plane ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom planeToExterior exteriorToPlane
    (by
      apply AlgHom.toLinearMap_injective
      apply extBasis
      intro i
      change planeToExterior (exteriorToPlane (basis Bits i)) = basis Bits i
      rw [exteriorToPlane, exteriorLift_basis]
      obtain ⟨u,v⟩ := i
      cases u <;> cases v <;>
        simp only [monomial, map_one, map_mul, planeToExterior_x, planeToExterior_y,
          ext_xy, bits_one]
      all_goals rfl)
    (by
      apply RingCon.Quotient.hom_extₐ (c := exteriorIdeal.ringCon)
      apply FreeAlgebra.hom_ext
      funext i
      fin_cases i
      · change exteriorToPlane (planeToExterior planeX) = planeX
        rw [planeToExterior_x]
        exact exteriorLift_basis (true,false)
      · change exteriorToPlane (planeToExterior planeY) = planeY
        rw [planeToExterior_y]
        exact exteriorLift_basis (false,true))


private abbrev MatrixLabel := Bool × Bool × Bits
private abbrev BlockMatrix := Matrix Bool Bool A

private def matrixLin : Vec MatrixLabel ≃ₗ[ℂ] BlockMatrix where
  toFun f := Matrix.of fun i j => (fun d => f (i,j,d) : A)
  invFun M := fun (i,j,d) => M i j d
  left_inv f := by
    funext t
    obtain ⟨i,j,d⟩ := t
    rfl
  right_inv M := by
    ext i j : 2
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def matrixBasis (t : MatrixLabel) : BlockMatrix :=
  Matrix.single t.1 t.2.1 (basis Bits t.2.2)

private theorem basis_apply {J : Type} [Fintype J] [DecidableEq J] (i j : J) :
    (basis J i : J → ℂ) j = if i = j then 1 else 0 := by
  change Pi.basisFun ℂ J i j = _
  simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

@[simp] private theorem matrixLin_basis (t : MatrixLabel) :
    matrixLin (basis MatrixLabel t) = matrixBasis t := by
  obtain ⟨i,j,d⟩ := t
  ext r c : 2
  funext k
  change (basis MatrixLabel (i,j,d) : MatrixLabel → ℂ) (r,c,k) =
    (Matrix.single i j (basis Bits d) r c : Bits → ℂ) k
  have h : Matrix.single i j (basis Bits d : A) r c =
      if i = r ∧ j = c then basis Bits d else 0 :=
    Matrix.single_apply i j (basis Bits d) r c
  calc
    _ = if i = r ∧ j = c then (basis Bits d : Bits → ℂ) k else 0 := by
      rw [basis_apply, basis_apply]
      simp only [Prod.mk.injEq]
      by_cases hi : i = r <;> by_cases hj : j = c <;> simp [hi, hj]
    _ = ((if i = r ∧ j = c then (basis Bits d : A) else 0 : A) : Bits → ℂ) k := by
      split <;> rfl
    _ = _ := (congrArg (fun x : A => (x : Bits → ℂ) k) h).symm

private def matrixTable : MatrixLabel → MatrixLabel → Terms MatrixLabel
  | (i,j,d), (k,l,e) =>
    if j = k then bind (extTable d e) (fun s => atom (i,l,s)) else []

private def matrixOne : Terms MatrixLabel :=
  [(1,(false,false,false,false)),(1,(true,true,false,false))]

private theorem matrixBasis_mul (a b : MatrixLabel) :
    matrixBasis a * matrixBasis b = eval matrixBasis (matrixTable a b) := by
  obtain ⟨i,j,d⟩ := a
  obtain ⟨k,l,e⟩ := b
  by_cases h : j = k
  · subst k
    rw [matrixTable, if_pos rfl, eval_bind]
    change Matrix.single i j (basis Bits d : A) * Matrix.single j l (basis Bits e : A) = _
    rw [Matrix.single_mul_single_same, mul_basis, bits_product]
    simp only [eval_atom]
    let f : A →ₗ[ℂ] BlockMatrix := Matrix.singleLinearMap ℂ i l
    change f (eval (basis Bits) (extTable d e)) =
      eval (fun s => f (basis Bits s)) (extTable d e)
    exact map_eval f _ _
  · simp [matrixBasis, matrixTable, h]

private theorem matrix_eval_one : eval matrixBasis matrixOne = (1 : BlockMatrix) := by
  ext i j : 2
  cases i <;> cases j <;>
    simp [matrixOne, matrixBasis, eval]

-- On the mixed-sign sector, the winding of Z is conjugation by the same
-- off-diagonal matrix for both exterior generators.
private def projectTable : Label → Terms MatrixLabel
  | (a,b,z,u,v) =>
    if a = b then [] else
    let c := a ^^ z
    if u && v then [(-imaginary,(a,c,u,v))]
    else if u ^^ v then [(if a then 1 else -imaginary,(!a,c,u,v))]
    else atom (a,c,u,v)

private def includeTable : MatrixLabel → Terms Label
  | (r,c,u,v) =>
    let a := r ^^ (u ^^ v)
    let coeff := if (u && v) || ((u ^^ v) && !a) then imaginary else 1
    [(coeff,(a,!a,a ^^ c,u,v))]

private def centralTable : Terms Label :=
  [(1,(false,true,false,false,false)),(1,(true,false,false,false,false))]

private def central : H := eval (basis Label) centralTable

private def projectV : H →ₗ[ℂ] Vec MatrixLabel :=
  lin fun i => eval (basis MatrixLabel) (projectTable i)

private def includeV : Vec MatrixLabel →ₗ[ℂ] H :=
  lin fun i => eval (basis Label) (includeTable i)

@[simp] private theorem projectV_basis (i : Label) :
    projectV (basis Label i) = eval (basis MatrixLabel) (projectTable i) := lin_basis _ _

@[simp] private theorem includeV_basis (i : MatrixLabel) :
    includeV (basis MatrixLabel i) = eval (basis Label) (includeTable i) := lin_basis _ _

private def projectM : H →ₗ[ℂ] BlockMatrix := matrixLin.toLinearMap.comp projectV

@[simp] private theorem projectM_basis (i : Label) :
    projectM (basis Label i) = eval matrixBasis (projectTable i) := by
  change matrixLin.toLinearMap (projectV (basis Label i)) = _
  rw [projectV_basis, map_eval]
  simp only [LinearEquiv.coe_coe, matrixLin_basis]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem project_mul_cert : ∀ i j : Label,
    agree (bind (prodTable i j) projectTable)
      (bind (projectTable i) (fun s => bind (projectTable j) (matrixTable s))) = true := by
  decide +kernel

private theorem project_one_cert :
    agree (bind unitTable projectTable) matrixOne = true := by decide

private def project : H →ₐ[ℂ] BlockMatrix :=
  AlgHom.ofLinearMap projectM
    (by
      rw [one_eval, map_eval]
      have h := eval_agree project_one_cert matrixBasis
      simpa only [eval_bind, projectM_basis, label_unit, matrix_eval_one] using h)
    (mul_of_basis projectM (by
      intro i j
      rw [mul_basis, map_eval, projectM_basis, projectM_basis, eval_mul_generic]
      simpa only [eval_bind, projectM_basis, matrixBasis_mul, label_product] using
        eval_agree (project_mul_cert i j) matrixBasis))

private theorem project_include_cert : ∀ i : MatrixLabel,
    agree (bind (includeTable i) projectTable) (atom i) = true := by decide

private theorem include_project_cert : ∀ i : Label,
    agree (bind (projectTable i) includeTable)
      (bind centralTable (prodTable i)) = true := by decide

private theorem central_cert : ∀ i : Label,
    agree (bind centralTable (fun j => prodTable j i))
      (bind centralTable (prodTable i)) = true := by decide

private theorem project_include (x : Vec MatrixLabel) : projectV (includeV x) = x := by
  have h : projectV.comp includeV = LinearMap.id := by
    apply extBasis
    intro i
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, includeV_basis, projectV_basis,
      map_eval, eval_bind, eval_atom] using eval_agree (project_include_cert i) (basis MatrixLabel)
  exact LinearMap.congr_fun h x

private theorem include_project (x : H) : includeV (projectV x) = x * central := by
  have h : includeV.comp projectV = (productLinear Label).flip central := by
    apply extBasis
    intro i
    rw [LinearMap.comp_apply, projectV_basis, map_eval, LinearMap.flip_apply, central,
      productLinear_eval_right]
    simpa only [eval_bind, includeV_basis, label_product] using
      eval_agree (include_project_cert i) (basis Label)
  exact LinearMap.congr_fun h x

private theorem central_commutes (x : H) : central * x = x * central := by
  have h : productLinear Label central = (productLinear Label).flip central := by
    apply extBasis
    intro i
    rw [LinearMap.flip_apply, central, productLinear_eval_left, productLinear_eval_right]
    change eval (basis Label) (bind centralTable (fun j => prodTable j i)) =
      eval (basis Label) (bind centralTable (prodTable i))
    exact eval_agree (central_cert i) (basis Label)
  exact LinearMap.congr_fun h x

private theorem project_surjective : Function.Surjective project := by
  intro x
  refine ⟨includeV (matrixLin.symm x), ?_⟩
  change matrixLin (projectV (includeV (matrixLin.symm x))) = x
  rw [project_include, LinearEquiv.apply_symm_apply]

private theorem project_fix (x : H) : project (x * central) = project x := by
  change matrixLin (projectV (x * central)) = matrixLin (projectV x)
  rw [← include_project, project_include]

private theorem project_central : project central = 1 := by
  simpa using project_fix 1

private theorem central_idempotent : central * central = central := by
  have h : projectV central = projectV 1 := matrixLin.injective (by
    change project central = project 1
    rw [project_central, map_one])
  rw [← include_project, h, include_project, one_mul]

private theorem project_zero_iff (x : H) : project x = 0 ↔ x * central = 0 := by
  constructor
  · intro h
    have h' : projectV x = 0 := matrixLin.injective (by
      change matrixLin (projectV x) = matrixLin 0
      rw [map_zero]
      exact h)
    rw [← include_project, h', map_zero]
  · intro h
    rw [← project_fix x, h, map_zero]


private theorem exterior_coords (x : A) :
    x = x (false,false) • (1 : A) + x (true,false) • X +
      x (false,true) • Y + x (true,true) • basis Bits (true,true) := by
  have hre (i : Bits) : (basis Bits).repr x i = x i := by
    change (Pi.basisFun ℂ Bits).repr (x : Bits → ℂ) i = (x : Bits → ℂ) i
    exact Pi.basisFun_repr ℂ Bits _ i
  have h := (basis Bits).sum_repr x
  simp only [hre, Fintype.sum_prod_type, Fintype.sum_bool] at h
  simpa [X, Y, add_assoc, add_comm, add_left_comm] using h.symm

private theorem exterior_radical_sq (x : A) (hx : x (false,false) = 0) : x * x = 0 := by
  have e := exterior_coords x
  rw [hx, zero_smul, zero_add] at e
  conv_lhs => rw [e]
  have hXZ : X * basis Bits (true,true) = 0 := by simp [X, extTable]
  have hYZ : Y * basis Bits (true,true) = 0 := by simp [Y, extTable]
  have hZX : basis Bits (true,true) * X = 0 := by simp [X, extTable]
  have hZY : basis Bits (true,true) * Y = 0 := by simp [Y, extTable]
  have hZZ : basis Bits (true,true) * basis Bits (true,true) = 0 := by simp [extTable]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ext_xx, ext_yy,
    ext_xy, ext_yx, hXZ, hYZ, hZX, hZY, hZZ, smul_zero, zero_add, add_zero, smul_neg, smul_smul]
  rw [mul_comm (x (false,true)) (x (true,false)), neg_add_cancel]

private def augmentation : A →ₐ[ℂ] ℂ :=
  exteriorLift 0 0 (mul_zero _) (mul_zero _) (by simp)

private theorem augmentation_apply (x : A) : augmentation x = x (false,false) := by
  have h := congrArg augmentation (exterior_coords x)
  simp only [map_add, map_smul, bits_one, X, Y, exteriorLift_basis, augmentation, monomial,
    smul_eq_mul, mul_zero, mul_one, add_zero] at h
  exact h

private theorem exterior_idempotents (x : A) (hx : x * x = x) : x = 0 ∨ x = 1 := by
  have h : augmentation x * augmentation x = augmentation x := by rw [← map_mul, hx]
  have hz : augmentation x * (augmentation x - 1) = 0 := by
    rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · left
    exact hx.symm.trans (exterior_radical_sq x ((augmentation_apply x).symm.trans h0))
  · right
    have h0 : augmentation (1 - x) = 0 := by
      rw [map_sub, map_one, sub_eq_zero.mp h1, sub_self]
    have hi : (1 - x) * (1 - x) = 1 - x := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hx, sub_self, sub_zero]
    have hz' : 1 - x = 0 := hi.symm.trans
      (exterior_radical_sq (1 - x) ((augmentation_apply (1 - x)).symm.trans h0))
    exact (sub_eq_zero.mp hz').symm

private theorem matrix_central_idempotents (M : BlockMatrix) (hm : IsCentralIdempotent M) :
    M = 0 ∨ M = 1 := by
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 (fun i j => (hm.2 _).symm)
  subst M
  have h := hm.1
  rw [← map_mul] at h
  have h' : a * a = a := by
    have he := congrArg (fun m : BlockMatrix => m false false) h
    simpa [Matrix.scalar, Matrix.diagonal_apply_eq] using he
  rcases exterior_idempotents a h' with ha | ha
  · exact Or.inl (by rw [ha, map_zero])
  · exact Or.inr (by rw [ha, map_one])

private instance : Nontrivial A := inferInstanceAs (Nontrivial (Bits → ℂ))

private theorem primitive_central : IsPrimitiveCentralIdempotent central := by
  refine ⟨?_, ⟨central_idempotent, central_commutes⟩, ?_⟩
  · intro h
    have hz := project_central
    rw [h, map_zero] at hz
    exact zero_ne_one hz
  · intro f hf hfe
    have hp : IsCentralIdempotent (project f) := by
      constructor
      · rw [← map_mul, hf.1]
      · intro a
        obtain ⟨b, rfl⟩ := project_surjective a
        rw [← map_mul, ← map_mul, hf.2 b]
    rcases matrix_central_idempotents _ hp with h0 | h1
    · exact Or.inl (hfe.symm.trans ((project_zero_iff f).mp h0))
    · have h : project (f - central) = 0 := by
        rw [map_sub, h1, project_central, sub_self]
      have hh := (project_zero_iff (f - central)).mp h
      rw [sub_mul, hfe, central_idempotent] at hh
      exact Or.inr (sub_eq_zero.mp hh)

private def blockIdeal : TwoSidedIdeal H := TwoSidedIdeal.span ({1 - central} : Set H)

private theorem block_kernel : blockIdeal = TwoSidedIdeal.ker project.toRingHom := by
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.mpr
    intro x hx
    have he : x = 1 - central := hx
    subst x
    change (1 - central) ∈ TwoSidedIdeal.ker project.toRingHom
    apply (TwoSidedIdeal.mem_ker project.toRingHom).mpr
    change project (1 - central) = 0
    rw [map_sub, map_one, project_central, sub_self]
  · intro x hx
    have hx0 : project x = 0 := (TwoSidedIdeal.mem_ker _).mp hx
    have hh : x * (1 - central) = x := by
      rw [mul_sub, mul_one, (project_zero_iff x).mp hx0, sub_zero]
    rw [← hh]
    exact blockIdeal.mul_mem_left _ _ (TwoSidedIdeal.subset_span (by simp))

private def blockEquiv : Block central ≃ₐ[ℂ] BlockMatrix := by
  have h : blockIdeal.ringCon = RingCon.ker project.toRingHom := by
    rw [block_kernel, ringCon_ker]
  refine AlgEquiv.ofBijective (blockIdeal.ringCon.liftₐ project h.le) ?_
  apply RingCon.lift_bijective_iff.mpr
  exact ⟨h, project_surjective⟩


end
end QuantumBlock

open QuantumBlock in
theorem OMA.solution : type_of% @OMA.S_mo_68274.main := by
  refine ⟨(-1 : ℂ), by norm_num, ⟨2, by decide, by norm_num⟩, H,
    inferInstance, inferInstance, (basis Label).finiteDimensional_of_finite,
    ⟨inferInstance⟩, central, primitive_central, ?_⟩
  exact ⟨MoritaEquivalence.trans ℂ (MoritaEquivalence.ofAlgEquiv planeEquiv)
    (MoritaEquivalence.trans ℂ (moritaEquivalenceMatrix A ℂ false)
      (MoritaEquivalence.ofAlgEquiv blockEquiv.symm))⟩
