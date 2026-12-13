import OMAStatements.S_mo_123053

/-!
# A rank-four candidate for the Hopf–Borel question

Source https://mathoverflow.net/questions/123053

The algebra is `R[x,y]/(x² - t y, y²)` for `R = 𝔽₂[t]`. Its proposed
grading gives `x` degree two and `y` degree four.
-/

namespace OMA.S_mo_123053

open Polynomial
open scoped TensorProduct QuadraticAlgebra
noncomputable section

abbrev R := Polynomial (ZMod 2)
abbrev B := QuadraticAlgebra R 0 0
def t : R := X
def yB : B := ⟨0, 1⟩
abbrev A := QuadraticAlgebra B (t • yB) 0
def x : A := ⟨0, 1⟩
def y : A := ⟨yB, 0⟩

@[simp] lemma re_x : x.re = 0 := rfl
@[simp] lemma im_x : x.im = 1 := rfl
@[simp] lemma re_y : y.re = yB := rfl
@[simp] lemma im_y : y.im = 0 := rfl
@[simp] lemma re_yB : yB.re = 0 := rfl
@[simp] lemma im_yB : yB.im = 1 := rfl

@[simp] lemma a_re_mul (u v : A) :
    (u * v).re = u.re * v.re + (t • yB) * u.im * v.im := rfl

@[simp] lemma a_im_mul (u v : A) : (u * v).im = u.re * v.im + u.im * v.re := by
  rw [QuadraticAlgebra.im_mul]
  simp

@[simp] lemma a_re_smul (r : R) (u : A) : (r • u).re = r • u.re := rfl
@[simp] lemma a_im_smul (r : R) (u : A) : (r • u).im = r • u.im := rfl
@[simp] lemma b_re_smul (r : R) (u : B) : (r • u).re = r * u.re := rfl
@[simp] lemma b_im_smul (r : R) (u : B) : (r • u).im = r * u.im := rfl

@[simp] lemma b_y_sq : yB * yB = 0 := by
  apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

@[simp] lemma y_sq : y * y = 0 := by
  apply QuadraticAlgebra.ext <;> simp

@[simp] lemma x_sq : x * x = t • y := by
  apply QuadraticAlgebra.ext <;> simp

lemma expanded (z : A) :
    z = z.re.re • (1 : A) + z.im.re • x + z.re.im • y + z.im.im • (x * y) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp

variable {C : Type} [CommRing C] [Algebra R C]

/-- Evaluate with any two elements satisfying the two defining relations. -/
def evaluate (u v : C) (hu : u * u = t • v) (hv : v * v = 0) : A →ₐ[R] C where
  toFun z := z.re.re • 1 + z.im.re • u + z.re.im • v + z.im.im • (u * v)
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_smul]; abel
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add, yB, QuadraticAlgebra.algebraMap_re, zero_mul, mul_zero, add_zero, zero_add,
      Algebra.smul_def, map_add, map_mul, map_one]
    have hcu : u * u = algebraMap R C t * v := by simpa [Algebra.smul_def] using hu
    linear_combination
      (algebraMap R C z.im.re * algebraMap R C w.im.re +
        (algebraMap R C z.im.re * algebraMap R C w.im.im +
          algebraMap R C z.im.im * algebraMap R C w.im.re) * v +
        algebraMap R C z.im.im * algebraMap R C w.im.im * v^2) * (-hcu) +
      (algebraMap R C z.re.im * algebraMap R C w.re.im +
        (algebraMap R C z.re.im * algebraMap R C w.im.im +
          algebraMap R C z.im.im * algebraMap R C w.re.im) * u +
        algebraMap R C t * algebraMap R C z.im.im * algebraMap R C w.im.im * v +
        algebraMap R C t * (algebraMap R C z.im.re * algebraMap R C w.im.im +
          algebraMap R C z.im.im * algebraMap R C w.im.re)) * (-hv)
  commutes' r := by change r • (1 : C) + (0 : R) • u + (0 : R) • v + (0 : R) • (u * v) = _; simp [Algebra.algebraMap_eq_smul_one]

@[simp] lemma evaluate_x (u v : C) (hu : u * u = t • v) (hv : v * v = 0) :
    evaluate u v hu hv x = u := by
  change (0 : R) • (1 : C) + (1 : R) • u + (0 : R) • v + (0 : R) • (u * v) = _
  simp

@[simp] lemma evaluate_y (u v : C) (hu : u * u = t • v) (hv : v * v = 0) :
    evaluate u v hu hv y = v := by
  change (0 : R) • (1 : C) + (0 : R) • u + (1 : R) • v + (0 : R) • (u * v) = _
  simp

lemma algHom_ext {f g : A →ₐ[R] C} (hx : f x = g x) (hy : f y = g y) : f = g := by
  ext z
  rw [expanded z]
  simp [hx, hy]

/-- In characteristic two, the sum of the two tensor copies squares without cross terms. -/
private lemma add_self_zero (u : C) : u + u = 0 := by
  have h : (2 : C) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap R C) (CharTwo.two_eq_zero : (2 : R) = 0)
  rw [← two_mul, h, zero_mul]

private lemma add_mul_self (u v : C) :
    (u + v) * (u + v) = u * u + v * v := by
  have h := add_self_zero (u * v)
  calc
    (u + v) * (u + v) = u * u + v * v + (u * v + u * v) := by ring
    _ = _ := by rw [h, add_zero]

def primitive (u : A) : A ⊗[R] A := u ⊗ₜ[R] 1 + 1 ⊗ₜ[R] u

lemma primitive_sq (u : A) : primitive u * primitive u = primitive (u * u) := by
  simp [primitive, add_mul_self, Algebra.TensorProduct.tmul_mul_tmul]

lemma primitive_smul (r : R) (u : A) : primitive (r • u) = r • primitive u := by
  simp [primitive, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

def comultiplication : A →ₐ[R] A ⊗[R] A :=
  evaluate (primitive x) (primitive y)
    (by rw [primitive_sq, x_sq, primitive_smul])
    (by rw [primitive_sq, y_sq]; simp [primitive])

def augmentation : A →ₐ[R] R := evaluate 0 0 (by simp) (by simp)

@[simp] lemma comul_x : comultiplication x = primitive x := by simp [comultiplication]
@[simp] lemma comul_y : comultiplication y = primitive y := by simp [comultiplication]
@[simp] lemma aug_x : augmentation x = 0 := by simp [augmentation]
@[simp] lemma aug_y : augmentation y = 0 := by simp [augmentation]

local instance : Bialgebra R A := Bialgebra.ofAlgHom comultiplication augmentation
  (by apply algHom_ext <;> simp [primitive, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc, Algebra.TensorProduct.one_def])
  (by apply algHom_ext <;> simp [primitive])
  (by apply algHom_ext <;> simp [primitive])

@[simp] lemma comul_algHom : Bialgebra.comulAlgHom R A = comultiplication := rfl
@[simp] lemma counit_algHom : Bialgebra.counitAlgHom R A = augmentation := rfl

private lemma lift_id_tmul (u v : A) :
    Algebra.TensorProduct.lift (AlgHom.id R A) (AlgHom.id R A)
      (fun _ _ => Commute.all _ _) (u ⊗ₜ[R] v) = u * v := rfl

local instance : HopfAlgebra R A :=
  HopfAlgebra.ofAlgHom (AlgHom.id R A)
    (by apply algHom_ext <;> simp [primitive, lift_id_tmul, add_self_zero])
    (by apply algHom_ext <;> simp [primitive, lift_id_tmul, add_self_zero])

local instance : Coalgebra.IsCocomm R A := by
  have h : (Algebra.TensorProduct.comm R A A).toAlgHom.comp comultiplication =
      comultiplication := by
    apply algHom_ext <;> simp [primitive, add_comm]
  exact ⟨congrArg AlgHom.toLinearMap h⟩

/-- The coordinates are taken in the order `1, x, y, xy`. -/
def coordinates : A ≃ₗ[R] (Fin 4 → R) where
  toFun z := ![z.re.re, z.im.re, z.re.im, z.im.im]
  invFun f := ⟨⟨f 0, f 2⟩, ⟨f 1, f 3⟩⟩
  left_inv z := by cases z; rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' z w := by funext i; fin_cases i <;> rfl
  map_smul' r z := by funext i; fin_cases i <;> rfl

def homogeneousBasis : Module.Basis (Fin 4) R A :=
  (Pi.basisFun R (Fin 4)).map coordinates.symm

local instance : Module.Free R A := Module.Free.of_basis homogeneousBasis
local instance : Module.Finite R A := Module.Finite.of_basis homogeneousBasis

abbrev K := ZMod 2
abbrev D := QuadraticAlgebra K 0 0
local instance : Algebra R K := (Polynomial.evalRingHom 0).toAlgebra
def η : D := ⟨0, 1⟩

private lemma parameter_specialization (z : D) : t • z = 0 := by
  apply QuadraticAlgebra.ext <;>
    change (Polynomial.eval 0 t) * _ = 0 <;>
    simp [t]

def specialized (i j : K) : A →ₐ[R] D :=
  evaluate (i • η) (j • η)
    (by rw [parameter_specialization]; apply QuadraticAlgebra.ext <;> simp [η])
    (by apply QuadraticAlgebra.ext <;> simp [η])

@[simp] lemma specialized_x (i j : K) : specialized i j x = i • η := by
  simp [specialized]

@[simp] lemma specialized_y (i j : K) : specialized i j y = j • η := by
  simp [specialized]

private lemma smul_specialization (r : R) (i : K) :
    r • i = r.coeff 0 * i := by
  change Polynomial.eval 0 r * i = _
  rw [Polynomial.coeff_zero_eq_eval_zero]

lemma im_specialized (u : A) (i j : K) :
    (specialized i j u).im = u.im.re.coeff 0 * i + u.re.im.coeff 0 * j := by
  simp [specialized, evaluate, smul_specialization, η]

lemma not_monogenic (u : A) : Algebra.adjoin R ({u} : Set A) ≠ ⊤ := by
  intro h
  obtain ⟨i, j, hne, hkill⟩ : ∃ i j : K,
      (i = 1 ∨ j = 1) ∧ u.im.re.coeff 0 * i + u.re.im.coeff 0 * j = 0 := by
    generalize u.im.re.coeff 0 = ai
    generalize u.re.im.coeff 0 = aj
    fin_cases ai <;> fin_cases aj <;>
      first
      | exact ⟨1, 0, Or.inl rfl, by decide⟩
      | exact ⟨0, 1, Or.inr rfl, by decide⟩
      | exact ⟨1, 1, Or.inl rfl, by decide⟩
  let f := specialized i j
  let S := (Algebra.ofId R D).range
  have hs : f u ∈ S := by
    refine ⟨Polynomial.C (f u).re, ?_⟩
    apply QuadraticAlgebra.ext
    · change (Polynomial.eval 0 (Polynomial.C (f u).re)) = (f u).re
      simp
    · change 0 = (specialized i j u).im
      rw [im_specialized, hkill]
  have hle : Algebra.adjoin R ({u} : Set A) ≤ S.comap f :=
    Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hs)
  have hz : ∀ z : A, (f z).im = 0 := by
    intro z
    obtain ⟨r, hr⟩ := hle (h.symm ▸ (show z ∈ (⊤ : Subalgebra R A) from trivial))
    exact (congrArg (fun a : D => a.im) hr).symm
  rcases hne with hi | hj
  · simpa [f, hi, η] using hz x
  · simpa [f, hj, η] using hz y

lemma augmentation_apply (z : A) : augmentation z = z.re.re := by
  simp [augmentation, evaluate]

lemma augmented_idempotents (f : A →ₐ[R] A)
    (haug : augmentation.comp f = augmentation) (hid : f.comp f = f) :
    f = AlgHom.id R A ∨ f = (Algebra.ofId R A).comp augmentation := by
  let a := (f x).im.re
  let b := (f x).re.im
  let c := (f x).im.im
  have hzero : (f x).re.re = 0 := by
    simpa [augmentation_apply, x] using DFunLike.congr_fun haug x
  have hx : f x = a • x + b • y + c • (x * y) := by
    simpa only [hzero, zero_smul, zero_add] using expanded (f x)
  have hxy : (x * y) * (x * y) = 0 := by
    rw [show (x * y) * (x * y) = x * x * (y * y) by ring, y_sq, mul_zero]
  have hfy : f y = (a * a) • y := by
    apply smul_right_injective A (r := t) (show t ≠ 0 by simp [t])
    calc
      t • f y = f x * f x := by rw [← map_mul, x_sq, map_smul]
      _ = t • ((a * a) • y) := by
        rw [hx, add_mul_self, add_mul_self]
        simp [Algebra.mul_smul_comm, smul_smul, mul_comm, mul_left_comm, hxy]
        apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [smul_eq_mul]
  have hfxy : (f (x * y)).im.re = 0 := by
    rw [map_mul, hfy, hx]
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  have hxx : f (f x) = f x := DFunLike.congr_fun hid x
  have hax : a * a = a := by
    calc
      a * a = (f (f x)).im.re := by
        conv_rhs => arg 1; arg 1; arg 2; rw [hx]
        simp only [map_add, map_smul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
          QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul, hfy, hfxy]
        simp [a, y, yB]
      _ = a := congrArg (fun w : A => w.im.re) hxx
  rcases (mul_eq_zero.mp (show a * (a - 1) = 0 by rw [mul_sub, hax, mul_one, sub_self]))
    with ha | ha
  · have hyf : f y = 0 := by simp [hfy, ha]
    have hxf : f x = 0 := by
      rw [← hxx]
      conv_lhs => arg 2; rw [hx]
      simp [ha, hyf]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [smul_eq_mul]
    right
    apply algHom_ext <;> simp [hxf, hyf]
  · have ha1 : a = 1 := sub_eq_zero.mp ha
    have hyf : f y = y := by simp [hfy, ha1]
    have hxyf : f (x * y) = x * y := by
      rw [map_mul, hyf, hx]
      simp [ha1, add_mul, Algebra.smul_mul_assoc, mul_assoc]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp [smul_eq_mul]
    have hxf : f x = x := by
      rw [← hxx]
      conv_lhs => arg 2; rw [hx]
      simp only [ha1, map_add, map_smul, hyf, hxyf, one_smul]
      rw [hx, ha1, one_smul]
      have hb := add_self_zero (b • y)
      have hc := add_self_zero (c • (x * y))
      abel_nf at hb hc ⊢
      rw [hb, hc]
      simp
    left
    apply algHom_ext <;> simp [hxf, hyf]

/-- The projection onto a tensor factor is an idempotent whose image is
the factor embedded via the unit of the other factor. -/
lemma tensor_indecomposable : TensorIndecomposable R A augmentation := by
  intro B C _ _ _ _ augB augC e he
  let iB : B →ₐ[R] B ⊗[R] C := Algebra.TensorProduct.includeLeft
  let pB : B ⊗[R] C →ₐ[R] B :=
    Algebra.TensorProduct.lift (AlgHom.id R B) ((Algebra.ofId R B).comp augC)
      (fun _ _ => Commute.all _ _)
  let pC : B ⊗[R] C →ₐ[R] C :=
    Algebra.TensorProduct.lift ((Algebra.ofId R C).comp augB) (AlgHom.id R C)
      (fun _ _ => Commute.all _ _)
  let f : A →ₐ[R] A := e.toAlgHom.comp (iB.comp (pB.comp e.symm.toAlgHom))
  have hp (b : B) : pB (iB b) = b := by
    simp [iB, pB, Algebra.TensorProduct.includeLeft_apply]
  have hleft (b : B) : augmentation (e (iB b)) = augB b := by
    simpa [iB, Algebra.TensorProduct.includeLeft_apply] using DFunLike.congr_fun he (iB b)
  have ha : augmentation.comp f = augmentation := by
    have hproj : augB.comp pB = augmentation.comp e.toAlgHom := by
      rw [he]
      apply Algebra.TensorProduct.ext'
      intro b c
      simp [pB, AlgHom.commutes]
    apply AlgHom.ext
    intro z
    change augmentation (e (iB (pB (e.symm z)))) = augmentation z
    rw [hleft]
    simpa using DFunLike.congr_fun hproj (e.symm z)
  have hi : f.comp f = f := by
    apply AlgHom.ext
    intro z
    change e (iB (pB (e.symm (e (iB (pB (e.symm z))))))) = e (iB (pB (e.symm z)))
    rw [e.symm_apply_apply, hp]
  rcases augmented_idempotents f ha hi with h | h
  · right
    intro c
    refine ⟨augC c, ?_⟩
    have h' : iB (algebraMap R B (augC c)) = (1 : B) ⊗ₜ[R] c := by
      apply e.injective
      simpa [f, pB] using DFunLike.congr_fun h (e ((1 : B) ⊗ₜ[R] c))
    simpa [iB, pC, Algebra.TensorProduct.includeLeft_apply] using congrArg pC h'
  · left
    intro b
    refine ⟨augB b, ?_⟩
    have h' : iB b = algebraMap R (B ⊗[R] C) (augB b) := by
      apply e.injective
      rw [AlgEquiv.commutes]
      have hb := DFunLike.congr_fun h (e (iB b))
      change f (e (iB b)) = algebraMap R A (augmentation (e (iB b))) at hb
      simpa only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        e.symm_apply_apply, hp, hleft] using hb
    have hb := congrArg pB h'
    rw [hp, pB.commutes] at hb
    exact hb.symm

@[simp] lemma basis_zero : homogeneousBasis 0 = 1 := by
  simp [homogeneousBasis, Pi.basisFun_apply, coordinates, Pi.single]
  rfl

@[simp] lemma basis_one : homogeneousBasis 1 = x := by
  simp [homogeneousBasis, Pi.basisFun_apply, coordinates, Pi.single]
  rfl

@[simp] lemma basis_two : homogeneousBasis 2 = y := by
  simp [homogeneousBasis, Pi.basisFun_apply, coordinates, Pi.single]
  rfl

@[simp] lemma basis_three : homogeneousBasis 3 = x * y := by
  simp [homogeneousBasis, Pi.basisFun_apply, coordinates, Pi.single]
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;> simp

lemma repr_apply (z : A) (i : Fin 4) :
    homogeneousBasis.repr z i = ![z.re.re, z.im.re, z.re.im, z.im.im] i := by
  change _ = coordinates z i
  simp [homogeneousBasis]

def connectedGrading : Grading R A where
  basis := homogeneousBasis
  one_eq := basis_zero
  mul_homogeneous i j k h := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [repr_apply, t]
  comul_homogeneous i j k h := by
    change (homogeneousBasis.tensorProduct homogeneousBasis).repr
      (Coalgebra.comul (R := R) (homogeneousBasis i)) (j, k) = 0
    have h0 : Coalgebra.comul (R := R) (1 : A) = 1 := map_one comultiplication
    have h1 : Coalgebra.comul (R := R) x = primitive x := comul_x
    have h2 : Coalgebra.comul (R := R) y = primitive y := comul_y
    have h3 : Coalgebra.comul (R := R) (x * y) = primitive x * primitive y := by
      change comultiplication (x * y) = _
      rw [map_mul, comul_x, comul_y]
    fin_cases i
    · change (homogeneousBasis.tensorProduct homogeneousBasis).repr
        (Coalgebra.comul (R := R) (homogeneousBasis 0)) (j, k) = 0
      rw [basis_zero, h0]
      fin_cases j <;> fin_cases k <;>
        simp_all [Algebra.TensorProduct.one_def, repr_apply]
    · change (homogeneousBasis.tensorProduct homogeneousBasis).repr
        (Coalgebra.comul (R := R) (homogeneousBasis 1)) (j, k) = 0
      rw [basis_one, h1]
      fin_cases j <;> fin_cases k <;>
        simp_all [primitive, repr_apply]
    · change (homogeneousBasis.tensorProduct homogeneousBasis).repr
        (Coalgebra.comul (R := R) (homogeneousBasis 2)) (j, k) = 0
      rw [basis_two, h2]
      fin_cases j <;> fin_cases k <;>
        simp_all [primitive, repr_apply]
    · change (homogeneousBasis.tensorProduct homogeneousBasis).repr
        (Coalgebra.comul (R := R) (homogeneousBasis 3)) (j, k) = 0
      rw [basis_three, h3]
      fin_cases j <;> fin_cases k <;>
        simp_all [primitive, repr_apply, add_mul, mul_add,
          Algebra.TensorProduct.tmul_mul_tmul]
  counit_homogeneous i h := by fin_cases i <;> simp_all [show
    (Coalgebra.counit : A →ₗ[R] R) = augmentation.toLinearMap from rfl]
  antipode_eq _ := rfl

def witness : Counterexample where
  carrier := A
  ring := inferInstance
  hopf := inferInstance
  cocomm := inferInstance
  free := inferInstance
  finite := inferInstance
  grading := connectedGrading
  not_monogenic := not_monogenic
  indecomposable := tensor_indecomposable

end
end OMA.S_mo_123053

theorem OMA.solution : type_of% @OMA.S_mo_123053.main :=
  ⟨OMA.S_mo_123053.witness⟩
