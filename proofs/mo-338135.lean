import OMAStatements.S_mo_338135

/-!
# Disproof of MathOverflow 338135

We construct a 12-dimensional connected selfinjective (Frobenius) algebra A over C
with a 2-dimensional indecomposable uniserial module M satisfying Ext_A^1(M, M) != 0,
and prove that no finite-dimensional C-algebra B derived equivalent to A has a loop
in its Gabriel quiver (every simple B-module S satisfies Ext_B^1(S, S) = 0).
-/

namespace MO338135Disproof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject
open OMA.S_mo_338135

/-! ## Section 1: The 12-dimensional Frobenius algebra A12 over C -/

/-- Elements of our 12-dimensional algebra A12 over C are functions Fin 3 x Fin 4 -> C,
where for each vertex i : Fin 3, the 4 basis coordinates are:
  0: idempotent e_i
  1: arrow a_i : i -> i + 1
  2: arrow b_i : i -> i + 1
  3: socle path s_i : i -> i + 2 (with a_i * a_{i+1} = b_i * b_{i+1} = s_i). -/
structure A12 where
  val : Fin 3 × Fin 4 → ℂ

lemma A12.ext {x y : A12} (h : ∀ i t, x.val (i, t) = y.val (i, t)) : x = y := by
  cases x; cases y; congr 1; funext ⟨i, t⟩; exact h i t

def A12.equivFun : A12 ≃ (Fin 3 × Fin 4 → ℂ) where
  toFun := A12.val
  invFun := A12.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup A12 :=
  A12.equivFun.addCommGroup

@[simp] lemma A12.val_zero (p : Fin 3 × Fin 4) : (0 : A12).val p = 0 := rfl
@[simp] lemma A12.val_add (x y : A12) (p : Fin 3 × Fin 4) : (x + y).val p = x.val p + y.val p := rfl
@[simp] lemma A12.val_neg (x : A12) (p : Fin 3 × Fin 4) : (-x).val p = -x.val p := rfl
@[simp] lemma A12.val_sub (x y : A12) (p : Fin 3 × Fin 4) : (x - y).val p = x.val p - y.val p := rfl

def algOne : Fin 3 × Fin 4 → ℂ := fun p => if p.2 = 0 then 1 else 0

def algMul (f g : Fin 3 × Fin 4 → ℂ) : Fin 3 × Fin 4 → ℂ := fun ⟨i, t⟩ =>
  match t with
  | 0 => f (i, 0) * g (i, 0)
  | 1 => f (i, 0) * g (i, 1) + f (i, 1) * g (i + 1, 0)
  | 2 => f (i, 0) * g (i, 2) + f (i, 2) * g (i + 1, 0)
  | 3 => f (i, 0) * g (i, 3) + f (i, 3) * g (i + 2, 0) +
         f (i, 1) * g (i + 1, 1) + f (i, 2) * g (i + 1, 2)

instance : Ring A12 where
  one := ⟨algOne⟩
  mul x y := ⟨algMul x.val y.val⟩
  mul_assoc x y z := by
    apply A12.ext; intro i t
    have h1 : (i + 1 : Fin 3) + 1 = i + 2 := by fin_cases i <;> decide
    fin_cases t
    · change (x.val (i, 0) * y.val (i, 0)) * z.val (i, 0) =
        x.val (i, 0) * (y.val (i, 0) * z.val (i, 0))
      ring
    · change (x.val (i, 0) * y.val (i, 0)) * z.val (i, 1) +
        (x.val (i, 0) * y.val (i, 1) + x.val (i, 1) * y.val (i + 1, 0)) * z.val (i + 1, 0) =
        x.val (i, 0) * (y.val (i, 0) * z.val (i, 1) + y.val (i, 1) * z.val (i + 1, 0)) +
        x.val (i, 1) * (y.val (i + 1, 0) * z.val (i + 1, 0))
      ring
    · change (x.val (i, 0) * y.val (i, 0)) * z.val (i, 2) +
        (x.val (i, 0) * y.val (i, 2) + x.val (i, 2) * y.val (i + 1, 0)) * z.val (i + 1, 0) =
        x.val (i, 0) * (y.val (i, 0) * z.val (i, 2) + y.val (i, 2) * z.val (i + 1, 0)) +
        x.val (i, 2) * (y.val (i + 1, 0) * z.val (i + 1, 0))
      ring
    · change (x.val (i, 0) * y.val (i, 0)) * z.val (i, 3) +
        (x.val (i, 0) * y.val (i, 3) + x.val (i, 3) * y.val (i + 2, 0) +
          x.val (i, 1) * y.val (i + 1, 1) + x.val (i, 2) * y.val (i + 1, 2)) * z.val (i + 2, 0) +
        (x.val (i, 0) * y.val (i, 1) + x.val (i, 1) * y.val (i + 1, 0)) * z.val (i + 1, 1) +
        (x.val (i, 0) * y.val (i, 2) + x.val (i, 2) * y.val (i + 1, 0)) * z.val (i + 1, 2) =
        x.val (i, 0) * (y.val (i, 0) * z.val (i, 3) + y.val (i, 3) * z.val (i + 2, 0) +
          y.val (i, 1) * z.val (i + 1, 1) + y.val (i, 2) * z.val (i + 1, 2)) +
        x.val (i, 3) * (y.val (i + 2, 0) * z.val (i + 2, 0)) +
        x.val (i, 1) * (y.val (i + 1, 0) * z.val (i + 1, 1) +
          y.val (i + 1, 1) * z.val (i + 1 + 1, 0)) +
        x.val (i, 2) * (y.val (i + 1, 0) * z.val (i + 1, 2) +
          y.val (i + 1, 2) * z.val (i + 1 + 1, 0))
      rw [h1]
      ring
  one_mul x := by
    apply A12.ext; intro i t
    fin_cases t
    · change 1 * x.val (i, 0) = x.val (i, 0); ring
    · change 1 * x.val (i, 1) + 0 * x.val (i + 1, 0) = x.val (i, 1); ring
    · change 1 * x.val (i, 2) + 0 * x.val (i + 1, 0) = x.val (i, 2); ring
    · change 1 * x.val (i, 3) + 0 * x.val (i + 2, 0) + 0 * x.val (i + 1, 1) + 0 * x.val (i + 1, 2) =
        x.val (i, 3); ring
  mul_one x := by
    apply A12.ext; intro i t
    fin_cases t
    · change x.val (i, 0) * 1 = x.val (i, 0); ring
    · change x.val (i, 0) * 0 + x.val (i, 1) * 1 = x.val (i, 1); ring
    · change x.val (i, 0) * 0 + x.val (i, 2) * 1 = x.val (i, 2); ring
    · change x.val (i, 0) * 0 + x.val (i, 3) * 1 + x.val (i, 1) * 0 + x.val (i, 2) * 0 =
        x.val (i, 3); ring
  left_distrib x y z := by
    apply A12.ext; intro i t
    fin_cases t
    · change x.val (i, 0) * (y.val (i, 0) + z.val (i, 0)) =
        x.val (i, 0) * y.val (i, 0) + x.val (i, 0) * z.val (i, 0); ring
    · change x.val (i, 0) * (y.val (i, 1) + z.val (i, 1)) +
        x.val (i, 1) * (y.val (i + 1, 0) + z.val (i + 1, 0)) =
        (x.val (i, 0) * y.val (i, 1) + x.val (i, 1) * y.val (i + 1, 0)) +
        (x.val (i, 0) * z.val (i, 1) + x.val (i, 1) * z.val (i + 1, 0)); ring
    · change x.val (i, 0) * (y.val (i, 2) + z.val (i, 2)) +
        x.val (i, 2) * (y.val (i + 1, 0) + z.val (i + 1, 0)) =
        (x.val (i, 0) * y.val (i, 2) + x.val (i, 2) * y.val (i + 1, 0)) +
        (x.val (i, 0) * z.val (i, 2) + x.val (i, 2) * z.val (i + 1, 0)); ring
    · change x.val (i, 0) * (y.val (i, 3) + z.val (i, 3)) +
        x.val (i, 3) * (y.val (i + 2, 0) + z.val (i + 2, 0)) +
        x.val (i, 1) * (y.val (i + 1, 1) + z.val (i + 1, 1)) +
        x.val (i, 2) * (y.val (i + 1, 2) + z.val (i + 1, 2)) =
        (x.val (i, 0) * y.val (i, 3) + x.val (i, 3) * y.val (i + 2, 0) +
          x.val (i, 1) * y.val (i + 1, 1) + x.val (i, 2) * y.val (i + 1, 2)) +
        (x.val (i, 0) * z.val (i, 3) + x.val (i, 3) * z.val (i + 2, 0) +
          x.val (i, 1) * z.val (i + 1, 1) + x.val (i, 2) * z.val (i + 1, 2)); ring
  right_distrib x y z := by
    apply A12.ext; intro i t
    fin_cases t
    · change (x.val (i, 0) + y.val (i, 0)) * z.val (i, 0) =
        x.val (i, 0) * z.val (i, 0) + y.val (i, 0) * z.val (i, 0); ring
    · change (x.val (i, 0) + y.val (i, 0)) * z.val (i, 1) +
        (x.val (i, 1) + y.val (i, 1)) * z.val (i + 1, 0) =
        (x.val (i, 0) * z.val (i, 1) + x.val (i, 1) * z.val (i + 1, 0)) +
        (y.val (i, 0) * z.val (i, 1) + y.val (i, 1) * z.val (i + 1, 0)); ring
    · change (x.val (i, 0) + y.val (i, 0)) * z.val (i, 2) +
        (x.val (i, 2) + y.val (i, 2)) * z.val (i + 1, 0) =
        (x.val (i, 0) * z.val (i, 2) + x.val (i, 2) * z.val (i + 1, 0)) +
        (y.val (i, 0) * z.val (i, 2) + y.val (i, 2) * z.val (i + 1, 0)); ring
    · change (x.val (i, 0) + y.val (i, 0)) * z.val (i, 3) +
        (x.val (i, 3) + y.val (i, 3)) * z.val (i + 2, 0) +
        (x.val (i, 1) + y.val (i, 1)) * z.val (i + 1, 1) +
        (x.val (i, 2) + y.val (i, 2)) * z.val (i + 1, 2) =
        (x.val (i, 0) * z.val (i, 3) + x.val (i, 3) * z.val (i + 2, 0) +
          x.val (i, 1) * z.val (i + 1, 1) + x.val (i, 2) * z.val (i + 1, 2)) +
        (y.val (i, 0) * z.val (i, 3) + y.val (i, 3) * z.val (i + 2, 0) +
          y.val (i, 1) * z.val (i + 1, 1) + y.val (i, 2) * z.val (i + 1, 2)); ring
  zero_mul x := by
    apply A12.ext; intro i t
    fin_cases t
    · change 0 * x.val (i, 0) = 0; ring
    · change 0 * x.val (i, 1) + 0 * x.val (i + 1, 0) = 0; ring
    · change 0 * x.val (i, 2) + 0 * x.val (i + 1, 0) = 0; ring
    · change 0 * x.val (i, 3) + 0 * x.val (i + 2, 0) + 0 * x.val (i + 1, 1) + 0 * x.val (i + 1, 2) = 0; ring
  mul_zero x := by
    apply A12.ext; intro i t
    fin_cases t
    · change x.val (i, 0) * 0 = 0; ring
    · change x.val (i, 0) * 0 + x.val (i, 1) * 0 = 0; ring
    · change x.val (i, 0) * 0 + x.val (i, 2) * 0 = 0; ring
    · change x.val (i, 0) * 0 + x.val (i, 3) * 0 + x.val (i, 1) * 0 + x.val (i, 2) * 0 = 0; ring

@[simp] lemma A12.val_one_0 (i : Fin 3) : (1 : A12).val (i, 0) = 1 := rfl
@[simp] lemma A12.val_one_1 (i : Fin 3) : (1 : A12).val (i, 1) = 0 := rfl
@[simp] lemma A12.val_one_2 (i : Fin 3) : (1 : A12).val (i, 2) = 0 := rfl
@[simp] lemma A12.val_one_3 (i : Fin 3) : (1 : A12).val (i, 3) = 0 := rfl

@[simp] lemma A12.val_mul_0 (x y : A12) (i : Fin 3) :
    (x * y).val (i, 0) = x.val (i, 0) * y.val (i, 0) := rfl
@[simp] lemma A12.val_mul_1 (x y : A12) (i : Fin 3) :
    (x * y).val (i, 1) = x.val (i, 0) * y.val (i, 1) + x.val (i, 1) * y.val (i + 1, 0) := rfl
@[simp] lemma A12.val_mul_2 (x y : A12) (i : Fin 3) :
    (x * y).val (i, 2) = x.val (i, 0) * y.val (i, 2) + x.val (i, 2) * y.val (i + 1, 0) := rfl
@[simp] lemma A12.val_mul_3 (x y : A12) (i : Fin 3) :
    (x * y).val (i, 3) = x.val (i, 0) * y.val (i, 3) + x.val (i, 3) * y.val (i + 2, 0) +
      x.val (i, 1) * y.val (i + 1, 1) + x.val (i, 2) * y.val (i + 1, 2) := rfl

instance : Module ℂ A12 where
  smul c x := ⟨fun p => c * x.val p⟩
  one_smul x := by apply A12.ext; intro i t; exact one_mul _
  mul_smul c d x := by apply A12.ext; intro i t; exact mul_assoc _ _ _
  smul_zero c := by apply A12.ext; intro i t; exact mul_zero _
  smul_add c x y := by apply A12.ext; intro i t; exact mul_add _ _ _
  add_smul c d x := by apply A12.ext; intro i t; exact add_mul _ _ _
  zero_smul x := by apply A12.ext; intro i t; exact zero_mul _

@[simp] lemma A12.val_smul (c : ℂ) (x : A12) (p : Fin 3 × Fin 4) :
    (c • x).val p = c * x.val p := rfl

instance : Algebra ℂ A12 where
  algebraMap :=
    { toFun := fun c => ⟨fun p => if p.2 = 0 then c else 0⟩
      map_one' := by apply A12.ext; intro i t; fin_cases t <;> simp
      map_mul' := fun c d => by apply A12.ext; intro i t; fin_cases t <;> simp
      map_zero' := by apply A12.ext; intro i t; fin_cases t <;> simp
      map_add' := fun c d => by apply A12.ext; intro i t; fin_cases t <;> simp }
  commutes' c x := by
    apply A12.ext; intro i t
    fin_cases t <;> simp <;> ring
  smul_def' c x := by
    apply A12.ext; intro i t
    fin_cases t <;> simp

def A12.toFunEquiv : A12 ≃ₗ[ℂ] (Fin 3 × Fin 4 → ℂ) where
  toFun x := x.val
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite ℂ A12 :=
  Module.Finite.equiv A12.toFunEquiv.symm

/-- Standard basis elements of A12. -/
def basisA (i : Fin 3) (t : Fin 4) : A12 :=
  ⟨fun p => if p = (i, t) then 1 else 0⟩

@[simp] lemma basisA_val (i j : Fin 3) (t s : Fin 4) :
    (basisA i t).val (j, s) = if (j, s) = (i, t) then 1 else 0 := rfl

lemma A12_isConnected : IsConnected A12 := by
  refine ⟨⟨⟨0, 1, fun h => ?_⟩⟩, fun e he hcent => ?_⟩
  · have h0 : (0 : A12).val (0, 0) = (1 : A12).val (0, 0) := congrArg (fun x => x.val (0, 0)) h
    simp at h0
  · have hconst : ∀ i : Fin 3, e.val (i, 0) = e.val (i + 1, 0) := fun i => by
      have hcomm := congrArg (fun x => x.val (i, 1)) (hcent (basisA i 1))
      simp at hcomm
      exact hcomm
    have h01 : e.val (0, 0) = e.val (1, 0) := hconst 0
    have h12 : e.val (1, 0) = e.val (2, 0) := hconst 1
    have hall0 : ∀ i : Fin 3, e.val (i, 0) = e.val (0, 0) := fun i => by
      fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    have hid0 : e.val (0, 0) * e.val (0, 0) = e.val (0, 0) := by
      have h := congrArg (fun x => x.val (0, 0)) he
      simpa using h
    have hc : e.val (0, 0) = 0 ∨ e.val (0, 0) = 1 := by
      have : e.val (0, 0) * (e.val (0, 0) - 1) = 0 := by linear_combination hid0
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hc with hc0 | hc1
    · left
      apply A12.ext; intro i t
      have hi0 : ∀ j : Fin 3, e.val (j, 0) = 0 := fun j => (hall0 j).trans hc0
      have hi1 : ∀ j : Fin 3, e.val (j, 1) = 0 := fun j => by
        have h := congrArg (fun x => x.val (j, 1)) he
        simp [hi0] at h
        exact h.symm
      have hi2 : ∀ j : Fin 3, e.val (j, 2) = 0 := fun j => by
        have h := congrArg (fun x => x.val (j, 2)) he
        simp [hi0] at h
        exact h.symm
      fin_cases t
      · simp [hi0]
      · simp [hi1]
      · simp [hi2]
      · have h := congrArg (fun x => x.val (i, 3)) he
        simp [hi0, hi1, hi2] at h
        exact h.symm
    · right
      apply A12.ext; intro i t
      have hi0 : ∀ j : Fin 3, e.val (j, 0) = 1 := fun j => (hall0 j).trans hc1
      have hi1 : ∀ j : Fin 3, e.val (j, 1) = 0 := fun j => by
        have h := congrArg (fun x => x.val (j, 1)) he
        simp [hi0] at h
        linear_combination h
      have hi2 : ∀ j : Fin 3, e.val (j, 2) = 0 := fun j => by
        have h := congrArg (fun x => x.val (j, 2)) he
        simp [hi0] at h
        linear_combination h
      fin_cases t
      · simp [hi0]
      · simp [hi1]
      · simp [hi2]
      · have h := congrArg (fun x => x.val (i, 3)) he
        simp [hi0, hi1, hi2] at h
        simp
        linear_combination h

/-! ## Section 2: Frobenius form, Nakayama automorphism, and selfinjectivity of A12 -/

/-- The Frobenius linear functional on A12: sum of the 3 socle coordinates. -/
def frob : A12 →ₗ[ℂ] ℂ where
  toFun x := x.val (0, 3) + x.val (1, 3) + x.val (2, 3)
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- The cyclic Nakayama automorphism sigma : A12 ≃ₐ[ℂ] A12 shifting vertices i ↦ i + 1. -/
def sigmaA : A12 ≃ₐ[ℂ] A12 where
  toFun x := ⟨fun ⟨i, t⟩ => x.val (i + 1, t)⟩
  invFun x := ⟨fun ⟨i, t⟩ => x.val (i + 2, t)⟩
  left_inv x := by
    apply A12.ext; intro i t
    have h : (i + 2 : Fin 3) + 1 = i := by fin_cases i <;> decide
    change x.val (i + 2 + 1, t) = x.val (i, t)
    rw [h]
  right_inv x := by
    apply A12.ext; intro i t
    have h : (i + 1 : Fin 3) + 2 = i := by fin_cases i <;> decide
    change x.val (i + 1 + 2, t) = x.val (i, t)
    rw [h]
  map_mul' x y := by
    apply A12.ext; intro i t
    have h1 : (i + 1 : Fin 3) + 1 = i + 2 := by fin_cases i <;> decide
    have h2 : (i + 1 : Fin 3) + 2 = i := by fin_cases i <;> decide
    have h3 : (i + 2 : Fin 3) + 1 = i := by fin_cases i <;> decide
    fin_cases t <;> simp [h1, h2, h3]
  map_add' _ _ := rfl
  commutes' c := by
    apply A12.ext; intro i t
    fin_cases t <;> rfl

lemma frob_mul_sigma (x y : A12) : frob (x * y) = frob (y * sigmaA x) := by
  simp only [frob, LinearMap.coe_mk, AddHom.coe_mk, A12.val_mul_3]
  change x.val (0, 0) * y.val (0, 3) + x.val (0, 3) * y.val (2, 0) +
      x.val (0, 1) * y.val (1, 1) + x.val (0, 2) * y.val (1, 2) +
    (x.val (1, 0) * y.val (1, 3) + x.val (1, 3) * y.val (0, 0) +
      x.val (1, 1) * y.val (2, 1) + x.val (1, 2) * y.val (2, 2)) +
    (x.val (2, 0) * y.val (2, 3) + x.val (2, 3) * y.val (1, 0) +
      x.val (2, 1) * y.val (0, 1) + x.val (2, 2) * y.val (0, 2)) =
    y.val (0, 0) * x.val (1, 3) + y.val (0, 3) * x.val (0, 0) +
      y.val (0, 1) * x.val (2, 1) + y.val (0, 2) * x.val (2, 2) +
    (y.val (1, 0) * x.val (2, 3) + y.val (1, 3) * x.val (1, 0) +
      y.val (1, 1) * x.val (0, 1) + y.val (1, 2) * x.val (0, 2)) +
    (y.val (2, 0) * x.val (0, 3) + y.val (2, 3) * x.val (2, 0) +
      y.val (2, 1) * x.val (1, 1) + y.val (2, 2) * x.val (1, 2))
  ring

/-- The left A12-module structure on the C-dual Hom_C(A12, C), given by (a • φ)(y) = φ(y * a). -/
structure DualA12 where
  toLinear : A12 →ₗ[ℂ] ℂ

lemma DualA12.ext {φ ψ : DualA12} (h : ∀ y, φ.toLinear y = ψ.toLinear y) : φ = ψ := by
  cases φ; cases ψ; congr 1; ext y; exact h y

def DualA12.equivLin : DualA12 ≃ (A12 →ₗ[ℂ] ℂ) where
  toFun := DualA12.toLinear
  invFun := DualA12.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup DualA12 :=
  DualA12.equivLin.addCommGroup

@[simp] lemma DualA12.toLinear_zero : (0 : DualA12).toLinear = 0 := rfl
@[simp] lemma DualA12.toLinear_add (φ ψ : DualA12) :
    (φ + ψ).toLinear = φ.toLinear + ψ.toLinear := rfl

instance : Module A12 DualA12 where
  smul a φ := ⟨{
    toFun := fun y => φ.toLinear (y * a)
    map_add' := fun y₁ y₂ => by simp [add_mul]
    map_smul' := fun c y => by
      have : (c • y) * a = c • (y * a) := smul_mul_assoc c y a
      simp [this] }⟩
  one_smul φ := by apply DualA12.ext; intro y; change φ.toLinear (y * 1) = φ.toLinear y; rw [mul_one]
  mul_smul a b φ := by apply DualA12.ext; intro y; change φ.toLinear (y * (a * b)) = φ.toLinear ((y * a) * b); rw [mul_assoc]
  smul_zero a := by apply DualA12.ext; intro y; change (0 : A12 →ₗ[ℂ] ℂ) (y * a) = 0; simp
  smul_add a φ ψ := by
    apply DualA12.ext; intro y
    change (φ.toLinear + ψ.toLinear) (y * a) = φ.toLinear (y * a) + ψ.toLinear (y * a)
    rfl
  add_smul a b φ := by
    apply DualA12.ext; intro y
    change φ.toLinear (y * (a + b)) = φ.toLinear (y * a) + φ.toLinear (y * b)
    rw [mul_add, map_add]
  zero_smul φ := by apply DualA12.ext; intro y; change φ.toLinear (y * 0) = 0; rw [mul_zero, map_zero]

/-- Explicit left A12-module isomorphism A12 ≃ₗ[A12] DualA12. -/
def frobIso : A12 ≃ₗ[A12] DualA12 where
  toFun x := ⟨{
    toFun := fun y => frob (y * x)
    map_add' := fun y₁ y₂ => by simp [add_mul]
    map_smul' := fun c y => by
      have : (c • y) * x = c • (y * x) := smul_mul_assoc c y x
      simp [this] }⟩
  invFun φ := ⟨fun ⟨j, t⟩ =>
    match t with
    | 0 => φ.toLinear (basisA (j + 1) 3)
    | 1 => φ.toLinear (basisA (j + 2) 1)
    | 2 => φ.toLinear (basisA (j + 2) 2)
    | 3 => φ.toLinear (basisA j 0)⟩
  left_inv x := by
    apply A12.ext; intro j t
    fin_cases j <;> fin_cases t <;> simp [frob]
  right_inv φ := by
    apply DualA12.ext; intro y
    have hy : y = ∑ i : Fin 3, (y.val (i, 0) • basisA i 0 + y.val (i, 1) • basisA i 1 +
        y.val (i, 2) • basisA i 2 + y.val (i, 3) • basisA i 3) := by
      apply A12.ext; intro j t
      fin_cases j <;> fin_cases t <;> simp [Fin.sum_univ_three]
    conv_rhs => rw [hy]
    simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_three]
    change frob (y * _) = _
    simp only [frob, LinearMap.coe_mk, AddHom.coe_mk, A12.val_mul_3]
    change y.val (0, 0) * φ.toLinear (basisA 0 0) + y.val (0, 3) * φ.toLinear (basisA 0 3) +
        y.val (0, 1) * φ.toLinear (basisA 0 1) + y.val (0, 2) * φ.toLinear (basisA 0 2) +
      (y.val (1, 0) * φ.toLinear (basisA 1 0) + y.val (1, 3) * φ.toLinear (basisA 1 3) +
        y.val (1, 1) * φ.toLinear (basisA 1 1) + y.val (1, 2) * φ.toLinear (basisA 1 2)) +
      (y.val (2, 0) * φ.toLinear (basisA 2 0) + y.val (2, 3) * φ.toLinear (basisA 2 3) +
        y.val (2, 1) * φ.toLinear (basisA 2 1) + y.val (2, 2) * φ.toLinear (basisA 2 2)) = _
    ring
  map_add' x₁ x₂ := by
    apply DualA12.ext; intro y
    change frob (y * (x₁ + x₂)) = frob (y * x₁) + frob (y * x₂)
    rw [mul_add, map_add]
  map_smul' a x := by
    apply DualA12.ext; intro y
    change frob (y * (a * x)) = frob ((y * a) * x)
    rw [mul_assoc]

lemma dualA12_injective : Injective (ModuleCat.of A12 DualA12) := by
  constructor
  intro X Y f g hg
  let _ : Module ℂ X := Module.compHom X (algebraMap ℂ A12)
  let _ : Module ℂ Y := Module.compHom Y (algebraMap ℂ A12)
  have hg_inj : Function.Injective g := (ModuleCat.mono_iff_injective g).mp hg
  let gC : X →ₗ[ℂ] Y :=
    { toFun := g
      map_add' := fun x₁ x₂ => map_add g.hom x₁ x₂
      map_smul' := fun c x => by
        change g (algebraMap ℂ A12 c • x) = algebraMap ℂ A12 c • g x
        exact map_smul g.hom (algebraMap ℂ A12 c) x }
  let ev : X →ₗ[ℂ] ℂ :=
    { toFun := fun x => (f x).toLinear 1
      map_add' := fun x₁ x₂ => by
        have h := map_add f.hom x₁ x₂
        change (f (x₁ + x₂)).toLinear 1 = (f x₁).toLinear 1 + (f x₂).toLinear 1
        rw [show f (x₁ + x₂) = f x₁ + f x₂ from h]
        rfl
      map_smul' := fun c x => by
        have h : f (algebraMap ℂ A12 c • x) = algebraMap ℂ A12 c • f x :=
          map_smul f.hom (algebraMap ℂ A12 c) x
        change (f (algebraMap ℂ A12 c • x)).toLinear 1 = c * (f x).toLinear 1
        rw [h]
        change (f x).toLinear (1 * algebraMap ℂ A12 c) = c * (f x).toLinear 1
        rw [one_mul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range gC)
  let eRange : X ≃ₗ[ℂ] LinearMap.range gC := LinearEquiv.ofInjective gC hg_inj
  let evRange : LinearMap.range gC →ₗ[ℂ] ℂ := ev.comp eRange.symm.toLinearMap
  let extLin : Y →ₗ[ℂ] ℂ :=
    (evRange.coprod (0 : U →ₗ[ℂ] ℂ)).comp (Submodule.prodEquivOfIsCompl _ _ hU).symm.toLinearMap
  have hext : ∀ x : X, extLin (g x) = (f x).toLinear 1 := fun x => by
    have hmem : g x ∈ LinearMap.range gC := ⟨x, rfl⟩
    have hpair : (Submodule.prodEquivOfIsCompl _ _ hU).symm (g x) = (⟨g x, hmem⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl _ _ hU).injective
      rw [LinearEquiv.apply_symm_apply]
      change g x = g x + 0
      rw [add_zero]
    change (evRange.coprod (0 : U →ₗ[ℂ] ℂ)) ((Submodule.prodEquivOfIsCompl _ _ hU).symm (g x)) = _
    rw [hpair]
    simp only [LinearMap.coprod_apply, LinearMap.zero_apply, add_zero, evRange, LinearMap.comp_apply]
    have hsymm : eRange.symm ⟨g x, hmem⟩ = x := by
      apply eRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change ev (eRange.symm ⟨g x, hmem⟩) = (f x).toLinear 1
    rw [hsymm]
    rfl
  let liftHom : Y →ₗ[A12] DualA12 :=
    { toFun := fun y => ⟨{
        toFun := fun a => extLin (a • y)
        map_add' := fun a₁ a₂ => by rw [add_smul, map_add]
        map_smul' := fun c a => by
          have h1 : (c • a) • y = c • (a • y) := by
            rw [Algebra.smul_def, mul_smul]
            rfl
          rw [h1, map_smul]
          rfl }⟩
      map_add' := fun y₁ y₂ => by
        apply DualA12.ext; intro a
        change extLin (a • (y₁ + y₂)) = extLin (a • y₁) + extLin (a • y₂)
        rw [smul_add, map_add]
      map_smul' := fun r y => by
        apply DualA12.ext; intro a
        change extLin (a • (r • y)) = extLin ((a * r) • y)
        rw [mul_smul] }
  refine ⟨ModuleCat.ofHom liftHom, ?_⟩
  ext x
  apply DualA12.ext; intro a
  change extLin (a • g x) = (f x).toLinear a
  have h1 : a • g x = g (a • x) := (map_smul g.hom a x).symm
  rw [h1, hext (a • x)]
  have h2 : f (a • x) = a • f x := map_smul f.hom a x
  rw [h2]
  change (f x).toLinear (1 * a) = (f x).toLinear a
  rw [one_mul]

lemma A12_isSelfinjective : IsSelfinjective A12 :=
  Injective.of_iso frobIso.toModuleIso.symm dualA12_injective

/-! ## Section 3: The 2-dimensional indecomposable uniserial module with Ext^1 != 0 -/

/-- Uniserial module M = C x C with top S_1 and socle S_0, where a_0 maps (0,1) to (1,0). -/
structure UniMod where
  x : ℂ
  y : ℂ

lemma UniMod.ext {u v : UniMod} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; congr

def UniMod.equivProd : UniMod ≃ ℂ × ℂ where
  toFun u := (u.x, u.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup UniMod :=
  UniMod.equivProd.addCommGroup

@[simp] lemma UniMod.zero_x : (0 : UniMod).x = 0 := rfl
@[simp] lemma UniMod.zero_y : (0 : UniMod).y = 0 := rfl
@[simp] lemma UniMod.add_x (u v : UniMod) : (u + v).x = u.x + v.x := rfl
@[simp] lemma UniMod.add_y (u v : UniMod) : (u + v).y = u.y + v.y := rfl

def uniSmul (f : A12) (u : UniMod) : UniMod :=
  ⟨f.val (0, 0) * u.x + f.val (0, 1) * u.y, f.val (1, 0) * u.y⟩

instance : Module A12 UniMod where
  smul := uniSmul
  one_smul u := by
    apply UniMod.ext
    · change (1 : A12).val (0, 0) * u.x + (1 : A12).val (0, 1) * u.y = u.x; simp
    · change (1 : A12).val (1, 0) * u.y = u.y; simp
  mul_smul f g u := by
    apply UniMod.ext
    · change (f * g).val (0, 0) * u.x + (f * g).val (0, 1) * u.y =
        f.val (0, 0) * (g.val (0, 0) * u.x + g.val (0, 1) * u.y) +
        f.val (0, 1) * (g.val (1, 0) * u.y)
      simp; ring
    · change (f * g).val (1, 0) * u.y = f.val (1, 0) * (g.val (1, 0) * u.y)
      simp; ring
  smul_zero f := by
    apply UniMod.ext
    · change f.val (0, 0) * 0 + f.val (0, 1) * 0 = 0; ring
    · change f.val (1, 0) * 0 = 0; ring
  smul_add f u v := by
    apply UniMod.ext
    · change f.val (0, 0) * (u.x + v.x) + f.val (0, 1) * (u.y + v.y) =
        (f.val (0, 0) * u.x + f.val (0, 1) * u.y) + (f.val (0, 0) * v.x + f.val (0, 1) * v.y)
      ring
    · change f.val (1, 0) * (u.y + v.y) = f.val (1, 0) * u.y + f.val (1, 0) * v.y; ring
  add_smul f g u := by
    apply UniMod.ext
    · change (f.val (0, 0) + g.val (0, 0)) * u.x + (f.val (0, 1) + g.val (0, 1)) * u.y =
        (f.val (0, 0) * u.x + f.val (0, 1) * u.y) + (g.val (0, 0) * u.x + g.val (0, 1) * u.y)
      ring
    · change (f.val (1, 0) + g.val (1, 0)) * u.y = f.val (1, 0) * u.y + g.val (1, 0) * u.y; ring
  zero_smul u := by
    apply UniMod.ext
    · change 0 * u.x + 0 * u.y = 0; ring
    · change 0 * u.y = 0; ring

@[simp] lemma UniMod.smul_x (f : A12) (u : UniMod) :
    (f • u).x = f.val (0, 0) * u.x + f.val (0, 1) * u.y := rfl
@[simp] lemma UniMod.smul_y (f : A12) (u : UniMod) :
    (f • u).y = f.val (1, 0) * u.y := rfl

lemma uniMod_finite : Module.Finite A12 UniMod := by
  rw [Module.finite_def]
  refine ⟨{⟨0, 1⟩}, ?_⟩
  rw [eq_top_iff]
  intro u _
  have h1 : u = (u.x • basisA 0 1 + u.y • basisA 1 0) • (⟨0, 1⟩ : UniMod) := by
    apply UniMod.ext <;> simp
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma uniMod_submodules (U : Submodule A12 UniMod) :
    U = ⊥ ∨ U = Submodule.span A12 {⟨1, 0⟩} ∨ U = ⊤ := by
  by_cases hy : ∃ u ∈ U, u.y ≠ 0
  · right; right
    rcases hy with ⟨u, hu, huy⟩
    rw [eq_top_iff]
    intro v _
    have h01 : (⟨0, 1⟩ : UniMod) ∈ U := by
      have : (u.y⁻¹ • basisA 1 0) • u = ⟨0, 1⟩ := by
        apply UniMod.ext <;> simp [inv_mul_cancel₀ huy]
      rw [← this]
      exact U.smul_mem _ hu
    have h10 : (⟨1, 0⟩ : UniMod) ∈ U := by
      have : basisA 0 1 • (⟨0, 1⟩ : UniMod) = ⟨1, 0⟩ := by apply UniMod.ext <;> simp
      rw [← this]
      exact U.smul_mem _ h01
    have hv : v = (v.x • basisA 0 0) • (⟨1, 0⟩ : UniMod) +
        (v.y • basisA 1 0) • (⟨0, 1⟩ : UniMod) := by apply UniMod.ext <;> simp
    rw [hv]
    exact U.add_mem (U.smul_mem _ h10) (U.smul_mem _ h01)
  · push Not at hy
    by_cases hx : ∃ u ∈ U, u.x ≠ 0
    · right; left
      rcases hx with ⟨u, hu, hux⟩
      apply le_antisymm
      · intro v hv
        have hvy : v.y = 0 := hy v hv
        have h1 : v = (v.x • basisA 0 0) • (⟨1, 0⟩ : UniMod) := by apply UniMod.ext <;> simp [hvy]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [Submodule.span_singleton_le_iff_mem]
        have : (u.x⁻¹ • basisA 0 0) • u = ⟨1, 0⟩ := by
          apply UniMod.ext <;> simp [inv_mul_cancel₀ hux]
        rw [← this]
        exact U.smul_mem _ hu
    · push Not at hx
      left
      rw [eq_bot_iff]
      intro v hv
      change v = 0
      apply UniMod.ext
      · exact hx v hv
      · exact hy v hv

lemma uniMod_isUniserial : IsUniserial A12 UniMod := by
  intro U V
  rcases uniMod_submodules U with rfl | rfl | rfl <;>
    rcases uniMod_submodules V with rfl | rfl | rfl <;> simp

lemma uniMod_isIndecomposable : IsIndecomposable A12 UniMod := by
  refine ⟨⟨⟨0, ⟨1, 0⟩, fun h => ?_⟩⟩, fun U V hUV => ?_⟩
  · have : (0 : ℂ) = 1 := congrArg UniMod.x h
    exact zero_ne_one this
  · rcases uniMod_isUniserial U V with h | h
    · left
      rw [← hUV.inf_eq_bot, inf_eq_left.mpr h]
    · right
      rw [← hUV.inf_eq_bot, inf_eq_right.mpr h]

/-- Non-split self-extension E of UniMod by UniMod (using arrow b_0 to couple the two copies). -/
structure ExtMod where
  u : UniMod
  v : UniMod

lemma ExtMod.ext {p q : ExtMod} (hu : p.u = q.u) (hv : p.v = q.v) : p = q := by
  cases p; cases q; congr

def ExtMod.equivProd : ExtMod ≃ UniMod × UniMod where
  toFun p := (p.u, p.v)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup ExtMod :=
  ExtMod.equivProd.addCommGroup

@[simp] lemma ExtMod.zero_u : (0 : ExtMod).u = 0 := rfl
@[simp] lemma ExtMod.zero_v : (0 : ExtMod).v = 0 := rfl
@[simp] lemma ExtMod.add_u (p q : ExtMod) : (p + q).u = p.u + q.u := rfl
@[simp] lemma ExtMod.add_v (p q : ExtMod) : (p + q).v = p.v + q.v := rfl

def extSmul (f : A12) (p : ExtMod) : ExtMod :=
  ⟨⟨f.val (0, 0) * p.u.x + f.val (0, 1) * p.u.y + f.val (0, 2) * p.v.y, f.val (1, 0) * p.u.y⟩,
   ⟨f.val (0, 0) * p.v.x + f.val (0, 1) * p.v.y, f.val (1, 0) * p.v.y⟩⟩

instance : Module A12 ExtMod where
  smul := extSmul
  one_smul p := by
    apply ExtMod.ext <;> apply UniMod.ext
    · change (1 : A12).val (0, 0) * p.u.x + (1 : A12).val (0, 1) * p.u.y +
        (1 : A12).val (0, 2) * p.v.y = p.u.x; simp
    · change (1 : A12).val (1, 0) * p.u.y = p.u.y; simp
    · change (1 : A12).val (0, 0) * p.v.x + (1 : A12).val (0, 1) * p.v.y = p.v.x; simp
    · change (1 : A12).val (1, 0) * p.v.y = p.v.y; simp
  mul_smul f g p := by
    apply ExtMod.ext <;> apply UniMod.ext
    · change (f * g).val (0, 0) * p.u.x + (f * g).val (0, 1) * p.u.y +
        (f * g).val (0, 2) * p.v.y =
        f.val (0, 0) * (g.val (0, 0) * p.u.x + g.val (0, 1) * p.u.y + g.val (0, 2) * p.v.y) +
        f.val (0, 1) * (g.val (1, 0) * p.u.y) + f.val (0, 2) * (g.val (1, 0) * p.v.y)
      simp; ring
    · change (f * g).val (1, 0) * p.u.y = f.val (1, 0) * (g.val (1, 0) * p.u.y); simp; ring
    · change (f * g).val (0, 0) * p.v.x + (f * g).val (0, 1) * p.v.y =
        f.val (0, 0) * (g.val (0, 0) * p.v.x + g.val (0, 1) * p.v.y) +
        f.val (0, 1) * (g.val (1, 0) * p.v.y)
      simp; ring
    · change (f * g).val (1, 0) * p.v.y = f.val (1, 0) * (g.val (1, 0) * p.v.y); simp; ring
  smul_zero f := by
    apply ExtMod.ext <;> apply UniMod.ext
    · change f.val (0, 0) * 0 + f.val (0, 1) * 0 + f.val (0, 2) * 0 = 0; ring
    · change f.val (1, 0) * 0 = 0; ring
    · change f.val (0, 0) * 0 + f.val (0, 1) * 0 = 0; ring
    · change f.val (1, 0) * 0 = 0; ring
  smul_add f p q := by
    apply ExtMod.ext <;> apply UniMod.ext
    · change f.val (0, 0) * (p.u.x + q.u.x) + f.val (0, 1) * (p.u.y + q.u.y) +
        f.val (0, 2) * (p.v.y + q.v.y) =
        (f.val (0, 0) * p.u.x + f.val (0, 1) * p.u.y + f.val (0, 2) * p.v.y) +
        (f.val (0, 0) * q.u.x + f.val (0, 1) * q.u.y + f.val (0, 2) * q.v.y)
      ring
    · change f.val (1, 0) * (p.u.y + q.u.y) = f.val (1, 0) * p.u.y + f.val (1, 0) * q.u.y; ring
    · change f.val (0, 0) * (p.v.x + q.v.x) + f.val (0, 1) * (p.v.y + q.v.y) =
        (f.val (0, 0) * p.v.x + f.val (0, 1) * p.v.y) +
        (f.val (0, 0) * q.v.x + f.val (0, 1) * q.v.y)
      ring
    · change f.val (1, 0) * (p.v.y + q.v.y) = f.val (1, 0) * p.v.y + f.val (1, 0) * q.v.y; ring
  add_smul f g p := by
    apply ExtMod.ext <;> apply UniMod.ext
    · change (f.val (0, 0) + g.val (0, 0)) * p.u.x + (f.val (0, 1) + g.val (0, 1)) * p.u.y +
        (f.val (0, 2) + g.val (0, 2)) * p.v.y =
        (f.val (0, 0) * p.u.x + f.val (0, 1) * p.u.y + f.val (0, 2) * p.v.y) +
        (g.val (0, 0) * p.u.x + g.val (0, 1) * p.u.y + g.val (0, 2) * p.v.y)
      ring
    · change (f.val (1, 0) + g.val (1, 0)) * p.u.y =
        f.val (1, 0) * p.u.y + g.val (1, 0) * p.u.y; ring
    · change (f.val (0, 0) + g.val (0, 0)) * p.v.x + (f.val (0, 1) + g.val (0, 1)) * p.v.y =
        (f.val (0, 0) * p.v.x + f.val (0, 1) * p.v.y) +
        (g.val (0, 0) * p.v.x + g.val (0, 1) * p.v.y)
      ring
    · change (f.val (1, 0) + g.val (1, 0)) * p.v.y =
        f.val (1, 0) * p.v.y + g.val (1, 0) * p.v.y; ring
  zero_smul p := by
    apply ExtMod.ext <;> apply UniMod.ext
    · change 0 * p.u.x + 0 * p.u.y + 0 * p.v.y = 0; ring
    · change 0 * p.u.y = 0; ring
    · change 0 * p.v.x + 0 * p.v.y = 0; ring
    · change 0 * p.v.y = 0; ring

@[simp] lemma ExtMod.smul_u_x (f : A12) (p : ExtMod) :
    (f • p).u.x = f.val (0, 0) * p.u.x + f.val (0, 1) * p.u.y + f.val (0, 2) * p.v.y := rfl
@[simp] lemma ExtMod.smul_u_y (f : A12) (p : ExtMod) :
    (f • p).u.y = f.val (1, 0) * p.u.y := rfl
@[simp] lemma ExtMod.smul_v (f : A12) (p : ExtMod) :
    (f • p).v = f • p.v := rfl

def extInl : UniMod →ₗ[A12] ExtMod where
  toFun u := ⟨u, 0⟩
  map_add' _ _ := by apply ExtMod.ext <;> simp
  map_smul' f u := by apply ExtMod.ext <;> apply UniMod.ext <;> simp

def extSnd : ExtMod →ₗ[A12] UniMod where
  toFun p := p.v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma uniMod_hasNontrivialSelfExt : HasNontrivialSelfExt A12 (ModuleCat.of A12 UniMod) := by
  unfold HasNontrivialSelfExt
  have : HasExt.{0} (ModuleCat.{0} A12) := hasExt_of_enoughProjectives (ModuleCat.{0} A12)
  let S : ShortComplex (ModuleCat.{0} A12) :=
    ShortComplex.mk (ModuleCat.ofHom extInl) (ModuleCat.ofHom extSnd) (by
      ext u; rfl)
  have hS : S.ShortExact := by
    refine
      { exact := ?_
        mono_f := (ModuleCat.mono_iff_injective S.f).mpr (fun u₁ u₂ h => by
          exact congrArg ExtMod.u h)
        epi_g := (ModuleCat.epi_iff_surjective S.g).mpr (fun v => ⟨⟨0, v⟩, rfl⟩) }
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    refine ⟨p.u, ?_⟩
    apply ExtMod.ext
    · rfl
    · exact hp.symm
  refine ⟨⟨hS.extClass, 0, fun hzero => ?_⟩⟩
  have h0 : (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A12 UniMod))).comp hS.extClass (zero_add 1) = 0 := by
    rw [hzero, Abelian.Ext.comp_zero]
  obtain ⟨s, hs⟩ := Abelian.Ext.covariant_sequence_exact₃ (ModuleCat.of A12 UniMod) hS
    (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A12 UniMod))) (zero_add 1) h0
  obtain ⟨sec, rfl⟩ : ∃ sec : ModuleCat.of A12 UniMod ⟶ ModuleCat.of A12 ExtMod,
      Abelian.Ext.mk₀ sec = s :=
    ⟨(Abelian.Ext.homEquiv₀ (X := ModuleCat.of A12 UniMod) (Y := ModuleCat.of A12 ExtMod)) s,
      (Abelian.Ext.homEquiv₀).symm_apply_apply s⟩
  have hsec : sec ≫ S.g = 𝟙 (ModuleCat.of A12 UniMod) := by
    apply (Abelian.Ext.homEquiv₀ (X := ModuleCat.of A12 UniMod) (Y := ModuleCat.of A12 UniMod)).symm.injective
    simpa [Abelian.Ext.mk₀_comp_mk₀] using hs
  have hv : (sec ⟨0, 1⟩).v = ⟨0, 1⟩ := by
    have := congrArg (fun f => f (⟨0, 1⟩ : UniMod)) hsec
    exact this
  have hb1 : basisA 0 2 • (⟨0, 1⟩ : UniMod) = 0 := by apply UniMod.ext <;> simp
  have hb2 : basisA 0 2 • sec ⟨0, 1⟩ = sec (basisA 0 2 • ⟨0, 1⟩) :=
    (map_smul sec.hom (basisA 0 2) ⟨0, 1⟩).symm
  rw [hb1, map_zero] at hb2
  have hx := congrArg (fun p : ExtMod => p.u.x) hb2
  simp [hv] at hx

/-! ## Section 4: The cyclic Nakayama twist functor on ModuleCat A12 and BoundedProj A12 -/

/-- Wrapper twisting a left A12-module by sigmaA.symm: a •_Twist x = sigmaA.symm a • x. -/
structure TwistObj (X : Type) where
  ofTwist : X

lemma TwistObj.ext {X : Type} {x y : TwistObj X} (h : x.ofTwist = y.ofTwist) : x = y := by
  cases x; cases y; congr

def TwistObj.equiv (X : Type) : TwistObj X ≃ X where
  toFun := TwistObj.ofTwist
  invFun := TwistObj.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (X : Type) [AddCommGroup X] : AddCommGroup (TwistObj X) :=
  (TwistObj.equiv X).addCommGroup

@[simp] lemma TwistObj.ofTwist_zero {X : Type} [AddCommGroup X] :
    (0 : TwistObj X).ofTwist = 0 := rfl
@[simp] lemma TwistObj.ofTwist_add {X : Type} [AddCommGroup X] (x y : TwistObj X) :
    (x + y).ofTwist = x.ofTwist + y.ofTwist := rfl
@[simp] lemma TwistObj.ofTwist_neg {X : Type} [AddCommGroup X] (x : TwistObj X) :
    (-x).ofTwist = -x.ofTwist := rfl

instance (X : Type) [AddCommGroup X] [Module A12 X] : Module A12 (TwistObj X) where
  smul a x := ⟨sigmaA.symm a • x.ofTwist⟩
  one_smul x := by apply TwistObj.ext; change sigmaA.symm 1 • x.ofTwist = x.ofTwist; simp
  mul_smul a b x := by
    apply TwistObj.ext
    change sigmaA.symm (a * b) • x.ofTwist = sigmaA.symm a • (sigmaA.symm b • x.ofTwist)
    rw [map_mul, mul_smul]
  smul_zero a := by apply TwistObj.ext; change sigmaA.symm a • (0 : X) = 0; simp
  smul_add a x y := by
    apply TwistObj.ext
    change sigmaA.symm a • (x.ofTwist + y.ofTwist) =
      sigmaA.symm a • x.ofTwist + sigmaA.symm a • y.ofTwist
    rw [smul_add]
  add_smul a b x := by
    apply TwistObj.ext
    change sigmaA.symm (a + b) • x.ofTwist =
      sigmaA.symm a • x.ofTwist + sigmaA.symm b • x.ofTwist
    rw [map_add, add_smul]
  zero_smul x := by apply TwistObj.ext; change sigmaA.symm 0 • x.ofTwist = 0; simp

@[simp] lemma TwistObj.ofTwist_smul {X : Type} [AddCommGroup X] [Module A12 X]
    (a : A12) (x : TwistObj X) : (a • x).ofTwist = sigmaA.symm a • x.ofTwist := rfl

/-- The Nakayama twist endofunctor on ModuleCat A12. -/
def twistMod : ModuleCat.{0} A12 ⥤ ModuleCat.{0} A12 where
  obj X := ModuleCat.of A12 (TwistObj X)
  map f := ModuleCat.ofHom
    { toFun := fun x => ⟨f x.ofTwist⟩
      map_add' := fun x y => by apply TwistObj.ext; exact map_add f.hom x.ofTwist y.ofTwist
      map_smul' := fun a x => by
        apply TwistObj.ext
        exact map_smul f.hom (sigmaA.symm a) x.ofTwist }
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

instance : twistMod.Additive where
  map_add := by intro X Y f g; ext x; rfl

instance : twistMod.Linear ℂ where
  map_smul f c := by
    ext x
    apply TwistObj.ext
    change sigmaA.symm (algebraMap ℂ A12 c) • f x.ofTwist =
      algebraMap ℂ A12 c • f x.ofTwist
    rw [AlgEquiv.commutes]

lemma sigmaA_symm_cube (a : A12) : sigmaA.symm (sigmaA.symm (sigmaA.symm a)) = a := by
  apply A12.ext; intro i t
  have h : ((i + 2 : Fin 3) + 2) + 2 = i := by fin_cases i <;> decide
  change a.val (((i + 2) + 2) + 2, t) = a.val (i, t)
  rw [h]

lemma sigmaA_cube (a : A12) : sigmaA (sigmaA (sigmaA a)) = a := by
  apply A12.ext; intro i t
  have h : ((i + 1 : Fin 3) + 1) + 1 = i := by fin_cases i <;> decide
  change a.val (((i + 1) + 1) + 1, t) = a.val (i, t)
  rw [h]

/-- Natural isomorphism twistMod^3 ≅ 𝟭 (ModuleCat A12). -/
def twistModCubeIso : twistMod ⋙ twistMod ⋙ twistMod ≅ 𝟭 (ModuleCat.{0} A12) :=
  NatIso.ofComponents
    (fun X =>
      { hom := ModuleCat.ofHom
          { toFun := fun x => x.ofTwist.ofTwist.ofTwist
            map_add' := fun _ _ => rfl
            map_smul' := fun a x => by
              change sigmaA.symm (sigmaA.symm (sigmaA.symm a)) • x.ofTwist.ofTwist.ofTwist =
                a • x.ofTwist.ofTwist.ofTwist
              rw [sigmaA_symm_cube] }
        inv := ModuleCat.ofHom
          { toFun := fun x => ⟨⟨⟨x⟩⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun a x => by
              apply TwistObj.ext; apply TwistObj.ext; apply TwistObj.ext
              change a • x = sigmaA.symm (sigmaA.symm (sigmaA.symm a)) • x
              rw [sigmaA_symm_cube] }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
    (fun _ => by ext x; rfl)

lemma twistMod_preserves_epi {Y Z : ModuleCat.{0} A12} (e : Z ⟶ Y) [Epi e] :
    Epi (twistMod.map e) := by
  rw [ModuleCat.epi_iff_surjective] at *
  intro y
  obtain ⟨z, hz⟩ := ‹Function.Surjective e› y.ofTwist
  exact ⟨⟨z⟩, TwistObj.ext hz⟩

lemma twistMod_preserves_projective (X : ModuleCat.{0} A12) [Projective X] :
    Projective (twistMod.obj X) := by
  constructor
  intro E Y f e he
  have _ : Epi (twistMod.map e) := twistMod_preserves_epi e
  have _ : Epi (twistMod.map (twistMod.map e)) := twistMod_preserves_epi (twistMod.map e)
  let f' : X ⟶ twistMod.obj (twistMod.obj Y) :=
    (twistModCubeIso.app X).inv ≫ twistMod.map (twistMod.map f)
  let g' : X ⟶ twistMod.obj (twistMod.obj E) :=
    Projective.factorThru f' (twistMod.map (twistMod.map e))
  refine ⟨twistMod.map g' ≫ (twistModCubeIso.app E).hom, ?_⟩
  have h1 : g' ≫ twistMod.map (twistMod.map e) = f' := Projective.factorThru_comp _ _
  have h2 := congrArg (fun u => twistMod.map u ≫ (twistModCubeIso.app Y).hom) h1
  have hnat : twistMod.map (twistMod.map (twistMod.map e)) ≫ (twistModCubeIso.app Y).hom =
      (twistModCubeIso.app E).hom ≫ e := twistModCubeIso.hom.naturality e
  have hleft : (twistMod.map g' ≫ (twistModCubeIso.app E).hom) ≫ e =
      twistMod.map (g' ≫ twistMod.map (twistMod.map e)) ≫ (twistModCubeIso.app Y).hom := by
    rw [Category.assoc, ← hnat, ← Category.assoc, twistMod.map_comp]
  rw [hleft, h2]
  ext x
  rfl

lemma twistMod_preserves_finite (X : ModuleCat.{0} A12) [hX : Module.Finite A12 X] :
    Module.Finite A12 (twistMod.obj X) := by
  classical
  obtain ⟨S, hS⟩ := Module.finite_def.mp hX
  rw [Module.finite_def]
  refine ⟨S.image TwistObj.mk, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hx : x.ofTwist ∈ Submodule.span A12 (S : Set X) := by rw [hS]; trivial
  refine Submodule.span_induction (p := fun y _ => (⟨y⟩ : TwistObj X) ∈
      Submodule.span A12 ((S.image TwistObj.mk : Finset (TwistObj X)) : Set (TwistObj X)))
    (fun y hy => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
    (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
    (fun a y _ hy => by
      have : (⟨a • y⟩ : TwistObj X) = sigmaA a • (⟨y⟩ : TwistObj X) := by
        apply TwistObj.ext; simp
      rw [this]
      exact Submodule.smul_mem _ _ hy)
    hx

/-- The twist endofunctor on BoundedProj A12 = K^b(proj A12). -/
noncomputable def twistK : BoundedProj A12 ⥤ BoundedProj A12 :=
  ObjectProperty.lift _ ((boundedProjProp A12).ι ⋙ twistMod.mapHomotopyCategory (ComplexShape.up ℤ))
    (fun X => by
      rcases X with ⟨Xobj, ⟨a, b, hab⟩, hpf⟩
      obtain ⟨K : CochainComplex (ModuleCat.{0} A12) ℤ, rfl⟩ := Xobj.quotient_obj_surjective
      refine ⟨⟨a, b, fun n hn => ?_⟩, fun n => ?_⟩
      · exact twistMod.map_isZero (hab n hn)
      · have _ : Projective (K.X n) := (hpf n).1
        have _ : Module.Finite A12 (K.X n) := (hpf n).2
        exact ⟨twistMod_preserves_projective (K.X n), twistMod_preserves_finite (K.X n)⟩)

/-- Natural isomorphism twistK^3 ≅ 𝟭 (BoundedProj A12). -/
noncomputable def twistKCubeIso : twistK ⋙ twistK ⋙ twistK ≅ 𝟭 (BoundedProj A12) :=
  NatIso.ofComponents
    (fun X =>
      ObjectProperty.isoMk _
        ((HomotopyCategory.quotient _ _).mapIso
          (HomologicalComplex.Hom.isoOfComponents
            (fun n => twistModCubeIso.app (X.obj.as.X n))
            (fun i j _ => (twistModCubeIso.hom.naturality (X.obj.as.d i j)).symm))))
    (fun {X Y} f => by
      rcases X with ⟨Xobj, hX⟩
      rcases Y with ⟨Yobj, hY⟩
      obtain ⟨KX : CochainComplex (ModuleCat.{0} A12) ℤ, rfl⟩ := Xobj.quotient_obj_surjective
      obtain ⟨KY : CochainComplex (ModuleCat.{0} A12) ℤ, rfl⟩ := Yobj.quotient_obj_surjective
      obtain ⟨g : KX ⟶ KY, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective f.hom
      apply ObjectProperty.hom_ext
      let q := HomotopyCategory.quotient (ModuleCat.{0} A12) (ComplexShape.up ℤ)
      let cX : ((twistMod.mapHomologicalComplex _).obj
          ((twistMod.mapHomologicalComplex _).obj
            ((twistMod.mapHomologicalComplex _).obj KX))) ⟶ KX :=
        (HomologicalComplex.Hom.isoOfComponents (fun n => twistModCubeIso.app (KX.X n))
          (fun i j _ => (twistModCubeIso.hom.naturality (KX.d i j)).symm)).hom
      let cY : ((twistMod.mapHomologicalComplex _).obj
          ((twistMod.mapHomologicalComplex _).obj
            ((twistMod.mapHomologicalComplex _).obj KY))) ⟶ KY :=
        (HomologicalComplex.Hom.isoOfComponents (fun n => twistModCubeIso.app (KY.X n))
          (fun i j _ => (twistModCubeIso.hom.naturality (KY.d i j)).symm)).hom
      have hcomm :
          (twistMod.mapHomologicalComplex _).map
            ((twistMod.mapHomologicalComplex _).map
              ((twistMod.mapHomologicalComplex _).map g)) ≫ cY = cX ≫ g := by
        ext n x; rfl
      have hq := congrArg q.map hcomm
      rw [q.map_comp, q.map_comp] at hq
      change (twistMod.mapHomotopyCategory _).map
          ((twistMod.mapHomotopyCategory _).map
            ((twistMod.mapHomotopyCategory _).map f.hom)) ≫ q.map cY =
        q.map cX ≫ f.hom
      rw [← hg]
      exact hq)

/-! ## Section 5: Indecomposable projectives P_i, simples S_i, and Cartan matrix of A12 -/

/-- The left ideal P_i = A12 * e_i (4-dimensional indecomposable projective A12-module). -/
def PAlgSub (i : Fin 3) : Submodule A12 A12 where
  carrier := {x : A12 | x * basisA i 0 = x}
  add_mem' {x y} hx hy := by show (x + y) * basisA i 0 = x + y; rw [add_mul, hx, hy]
  zero_mem' := by show (0 : A12) * basisA i 0 = 0; rw [zero_mul]
  smul_mem' a {x} hx := by show (a * x) * basisA i 0 = a * x; rw [mul_assoc, hx]

abbrev PAlg (i : Fin 3) : ModuleCat.{0} A12 := ModuleCat.of A12 (PAlgSub i)

lemma basisA_idemp (i : Fin 3) : basisA i 0 * basisA i 0 = basisA i 0 := by
  apply A12.ext; intro j t; fin_cases j <;> fin_cases t <;> fin_cases i <;> simp

lemma basisA_ortho (i j : Fin 3) (h : i ≠ j) : basisA i 0 * basisA j 0 = 0 := by
  apply A12.ext; intro r t; fin_cases r <;> fin_cases t <;> fin_cases i <;> fin_cases j <;> simp at h ⊢

lemma basisA_sum_one : basisA 0 0 + basisA 1 0 + basisA 2 0 = 1 := by
  apply A12.ext; intro j t; fin_cases j <;> fin_cases t <;> simp

def projInclP (i : Fin 3) : PAlg i ⟶ ModuleCat.of A12 A12 :=
  ModuleCat.ofHom (PAlgSub i).subtype

def projRetrP (i : Fin 3) : ModuleCat.of A12 A12 ⟶ PAlg i :=
  ModuleCat.ofHom
    { toFun := fun x => ⟨x * basisA i 0, by show (x * basisA i 0) * basisA i 0 = x * basisA i 0; rw [mul_assoc, basisA_idemp]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y (basisA i 0))
      map_smul' := fun a x => Subtype.ext (mul_assoc a x (basisA i 0)) }

lemma projInclP_comp_retrP (i : Fin 3) : projInclP i ≫ projRetrP i = 𝟙 (PAlg i) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  exact Subtype.ext x.2

instance (i : Fin 3) : Projective (PAlg i) := by
  constructor
  intro E X f e he
  refine ⟨projInclP i ≫ Projective.factorThru (projRetrP i ≫ f) e, ?_⟩
  rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, projInclP_comp_retrP,
    Category.id_comp]

instance (i : Fin 3) : Module.Finite A12 (PAlg i) :=
  Module.Finite.of_surjective (projRetrP i).hom (fun x => ⟨x.1, Subtype.ext x.2⟩)

/-- Natural isomorphism twistMod (PAlg i) ≅ PAlg (i + 2). -/
def twistModPAlgIso (i : Fin 3) : twistMod.obj (PAlg i) ≅ PAlg (i + 2) where
  hom := ModuleCat.ofHom
    { toFun := fun x => ⟨sigmaA x.ofTwist.1, by
        show sigmaA x.ofTwist.1 * basisA (i + 2) 0 = sigmaA x.ofTwist.1
        have hs : sigmaA (basisA i 0) = basisA (i + 2) 0 := by
          apply A12.ext; intro j t
          change (basisA i 0).val (j + 1, t) = (basisA (i + 2) 0).val (j, t)
          fin_cases i <;> fin_cases j <;> fin_cases t <;> simp
        rw [← hs, ← map_mul, x.ofTwist.2]⟩
      map_add' := fun x y => Subtype.ext (map_add sigmaA x.ofTwist.1 y.ofTwist.1)
      map_smul' := fun a x => Subtype.ext (by
        change sigmaA (sigmaA.symm a * x.ofTwist.1) = a * sigmaA x.ofTwist.1
        rw [map_mul, AlgEquiv.apply_symm_apply]) }
  inv := ModuleCat.ofHom
    { toFun := fun y => ⟨⟨sigmaA.symm y.1, by
        show sigmaA.symm y.1 * basisA i 0 = sigmaA.symm y.1
        have hs : sigmaA.symm (basisA (i + 2) 0) = basisA i 0 := by
          apply A12.ext; intro j t
          change (basisA (i + 2) 0).val (j + 2, t) = (basisA i 0).val (j, t)
          fin_cases i <;> fin_cases j <;> fin_cases t <;> simp
        rw [← hs, ← map_mul, y.2]⟩⟩
      map_add' := fun x y => TwistObj.ext (Subtype.ext (map_add sigmaA.symm x.1 y.1))
      map_smul' := fun a x => TwistObj.ext (Subtype.ext (by
        change sigmaA.symm (a * x.1) = sigmaA.symm a * sigmaA.symm x.1
        rw [map_mul])) }
  hom_inv_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact TwistObj.ext (Subtype.ext (sigmaA.symm_apply_apply x.ofTwist.1))
  inv_hom_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    exact Subtype.ext (sigmaA.apply_symm_apply y.1)

/-- The simple A12-module S_i (1-dimensional C with action f • z = f.val (i, 0) * z). -/
structure SAlgObj (i : Fin 3) where
  val : ℂ

lemma SAlgObj.ext {i : Fin 3} {x y : SAlgObj i} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

def SAlgObj.equiv (i : Fin 3) : SAlgObj i ≃ ℂ where
  toFun := SAlgObj.val
  invFun := SAlgObj.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (i : Fin 3) : AddCommGroup (SAlgObj i) := (SAlgObj.equiv i).addCommGroup

@[simp] lemma SAlgObj.add_val {i : Fin 3} (u v : SAlgObj i) : (u + v).val = u.val + v.val := rfl

instance (i : Fin 3) : Module A12 (SAlgObj i) where
  smul f z := ⟨f.val (i, 0) * z.val⟩
  one_smul z := by apply SAlgObj.ext; change (1 : A12).val (i, 0) * z.val = z.val; simp
  mul_smul f g z := by
    apply SAlgObj.ext
    change (f * g).val (i, 0) * z.val = f.val (i, 0) * (g.val (i, 0) * z.val)
    simp; ring
  smul_zero f := by apply SAlgObj.ext; change f.val (i, 0) * 0 = 0; ring
  smul_add f u v := by
    apply SAlgObj.ext
    change f.val (i, 0) * (u.val + v.val) = f.val (i, 0) * u.val + f.val (i, 0) * v.val; ring
  add_smul f g u := by
    apply SAlgObj.ext
    change (f.val (i, 0) + g.val (i, 0)) * u.val = f.val (i, 0) * u.val + g.val (i, 0) * u.val; ring
  zero_smul u := by apply SAlgObj.ext; change 0 * u.val = 0; ring

abbrev SAlg (i : Fin 3) : ModuleCat.{0} A12 := ModuleCat.of A12 (SAlgObj i)

/-- Every Hom_A12(PAlg i, SAlg j) has C-dimension delta_{i, j}. -/
lemma finrank_PAlg_SAlg (i j : Fin 3) :
    Module.finrank ℂ (PAlg i ⟶ SAlg j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    let e : (PAlg i ⟶ SAlg i) ≃ₗ[ℂ] ℂ :=
      { toFun := fun φ => (φ ⟨basisA i 0, basisA_idemp i⟩).val
        invFun := fun c => ModuleCat.ofHom
          { toFun := fun x => ⟨x.1.val (i, 0) * c⟩
            map_add' := fun x y => by
              apply SAlgObj.ext
              change (x.1.val (i, 0) + y.1.val (i, 0)) * c =
                x.1.val (i, 0) * c + y.1.val (i, 0) * c
              ring
            map_smul' := fun a x => by
              apply SAlgObj.ext
              change (a * x.1).val (i, 0) * c = a.val (i, 0) * (x.1.val (i, 0) * c)
              simp; ring }
        left_inv := fun φ => by
          ext x
          have hx : x = x.1 • (⟨basisA i 0, basisA_idemp i⟩ : PAlgSub i) :=
            Subtype.ext x.2.symm
          conv_rhs => rw [hx, map_smul φ.hom]
          rfl
        right_inv := fun c => by change (basisA i 0).val (i, 0) * c = c; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun c φ => by
          change (algebraMap ℂ A12 c • φ ⟨basisA i 0, basisA_idemp i⟩).val =
            c * (φ ⟨basisA i 0, basisA_idemp i⟩).val
          rfl }
    rw [e.finrank_eq, Module.finrank_self]
  · rw [if_neg hij]
    have hsub : Subsingleton (PAlg i ⟶ SAlg j) := by
      constructor
      intro φ ψ
      ext x
      have h0 : ∀ f : PAlg i ⟶ SAlg j, (f x).val = 0 := fun f => by
        have hx : x = (x.1 * basisA i 0) • (⟨basisA i 0, basisA_idemp i⟩ : PAlgSub i) := by
          apply Subtype.ext
          change x.1 = (x.1 * basisA i 0) * basisA i 0
          rw [mul_assoc, basisA_idemp, x.2]
        rw [hx, map_smul f.hom]
        change (x.1 * basisA i 0).val (j, 0) * _ = 0
        have : (basisA i 0).val (j, 0) = 0 := by simp [Ne.symm hij]
        simp [this]
      exact SAlgObj.ext ((h0 φ).trans (h0 ψ).symm)
    exact Module.finrank_zero_of_subsingleton

/-- Cartan matrix of A12: C_A i j = finrank_C Hom(PAlg i, PAlg j). -/
def cartanA (i j : Fin 3) : ℤ :=
  if j = i + 1 then 2 else 1

lemma hom_PAlg_eval {i j : Fin 3} (φ : PAlg i ⟶ PAlg j) (x : PAlgSub i) :
    (φ x).1 = x.1 * (φ ⟨basisA i 0, basisA_idemp i⟩).1 := by
  have hx : x = x.1 • (⟨basisA i 0, basisA_idemp i⟩ : PAlgSub i) := Subtype.ext x.2.symm
  conv_lhs => rw [hx, map_smul φ.hom]
  rfl

lemma mul_basisA_left (i r : Fin 3) (t : Fin 4) (z : A12) :
    (basisA i 0 * z).val (r, t) = if r = i then z.val (r, t) else 0 := by
  fin_cases t <;> simp

lemma mul_basisA_right (j r : Fin 3) (t : Fin 4) (z : A12) :
    (z * basisA j 0).val (r, t) =
      match t with
      | 0 => if r = j then z.val (r, 0) else 0
      | 1 => if r + 1 = j then z.val (r, 1) else 0
      | 2 => if r + 1 = j then z.val (r, 2) else 0
      | 3 => if r + 2 = j then z.val (r, 3) else 0 := by
  fin_cases t <;> simp

lemma finrank_PAlg_PAlg (i j : Fin 3) :
    (Module.finrank ℂ (PAlg i ⟶ PAlg j) : ℤ) = cartanA i j := by
  have hcases : j = i ∨ j = i + 1 ∨ j = i + 2 := by fin_cases i <;> fin_cases j <;> decide
  have hsmul : ∀ (c : ℂ) (φ : PAlg i ⟶ PAlg j) (r : Fin 3) (t : Fin 4),
      ((c • φ) ⟨basisA i 0, basisA_idemp i⟩).1.val (r, t) =
      c * (φ ⟨basisA i 0, basisA_idemp i⟩).1.val (r, t) := fun c φ r t => by
    change (c • (φ ⟨basisA i 0, basisA_idemp i⟩).1).val (r, t) = _
    rfl
  rcases hcases with hj | hj | hj
  · subst j
    have hcart : cartanA i i = 1 := by fin_cases i <;> decide
    rw [hcart]
    let e : (PAlg i ⟶ PAlg i) ≃ₗ[ℂ] ℂ :=
      { toFun := fun φ => (φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 0)
        invFun := fun c => ModuleCat.ofHom
          { toFun := fun x => ⟨x.1 * (c • basisA i 0), by
              show (x.1 * (c • basisA i 0)) * basisA i 0 = x.1 * (c • basisA i 0)
              rw [mul_assoc, smul_mul_assoc, basisA_idemp]⟩
            map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
            map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 _) }
        left_inv := fun φ => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          apply Subtype.ext
          change x.1 * ((φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 0) • basisA i 0) = (φ x).1
          rw [hom_PAlg_eval φ x]
          congr 1
          set z := (φ ⟨basisA i 0, basisA_idemp i⟩).1
          have hL : basisA i 0 * z = z := (hom_PAlg_eval φ ⟨basisA i 0, basisA_idemp i⟩).symm
          have hR : z * basisA i 0 = z := (φ ⟨basisA i 0, basisA_idemp i⟩).2
          apply A12.ext; intro r t
          have h1 := (mul_basisA_left i r t z).symm.trans (congrArg (fun u => u.val (r, t)) hL)
          have h2 := (mul_basisA_right i r t z).symm.trans (congrArg (fun u => u.val (r, t)) hR)
          have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
          have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
          by_cases hri : r = i
          · subst hri
            fin_cases t
            · simp
            · simp [hne1] at h2 ⊢; exact h2
            · simp [hne1] at h2 ⊢; exact h2
            · simp [hne2] at h2 ⊢; exact h2
          · simp [hri] at h1 ⊢; exact h1
        right_inv := fun c => by
          change (basisA i 0 * (c • basisA i 0)).val (i, 0) = c
          simp
        map_add' := fun _ _ => rfl
        map_smul' := fun c φ => hsmul c φ i 0 }
    rw [e.finrank_eq, Module.finrank_self]; rfl
  · subst j
    have hcart : cartanA i (i + 1) = 2 := by simp [cartanA]
    rw [hcart]
    let e : (PAlg i ⟶ PAlg (i + 1)) ≃ₗ[ℂ] (ℂ × ℂ) :=
      { toFun := fun φ =>
          ((φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 1),
           (φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 2))
        invFun := fun p => ModuleCat.ofHom
          { toFun := fun x => ⟨x.1 * (p.1 • basisA i 1 + p.2 • basisA i 2), by
              show (x.1 * (p.1 • basisA i 1 + p.2 • basisA i 2)) * basisA (i + 1) 0 = _
              rw [mul_assoc]; congr 1
              apply A12.ext; intro r t
              rw [mul_basisA_right (i + 1) r t]
              fin_cases t <;> simp
              · intro h; simp [h]
              · intro h; simp [h]⟩
            map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
            map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 _) }
        left_inv := fun φ => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          apply Subtype.ext
          change x.1 * ((φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 1) • basisA i 1 +
            (φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 2) • basisA i 2) = (φ x).1
          rw [hom_PAlg_eval φ x]
          congr 1
          set z := (φ ⟨basisA i 0, basisA_idemp i⟩).1
          have hL : basisA i 0 * z = z := (hom_PAlg_eval φ ⟨basisA i 0, basisA_idemp i⟩).symm
          have hR : z * basisA (i + 1) 0 = z := (φ ⟨basisA i 0, basisA_idemp i⟩).2
          apply A12.ext; intro r t
          have h1 := (mul_basisA_left i r t z).symm.trans (congrArg (fun u => u.val (r, t)) hL)
          have h2 := (mul_basisA_right (i + 1) r t z).symm.trans (congrArg (fun u => u.val (r, t)) hR)
          have hne0 : i ≠ i + 1 := by fin_cases i <;> decide
          have hne2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
          by_cases hri : r = i
          · subst hri
            fin_cases t
            · simp [hne0] at h2 ⊢; exact h2
            · simp
            · simp
            · simp [hne2] at h2 ⊢; exact h2
          · simp [hri] at h1 ⊢; exact h1
        right_inv := fun p => by
          ext
          · change (basisA i 0 * (p.1 • basisA i 1 + p.2 • basisA i 2)).val (i, 1) = p.1
            rw [mul_basisA_left]; simp
          · change (basisA i 0 * (p.1 • basisA i 1 + p.2 • basisA i 2)).val (i, 2) = p.2
            rw [mul_basisA_left]; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun c φ => by
          ext
          · exact hsmul c φ i 1
          · exact hsmul c φ i 2 }
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]; rfl
  · subst j
    have hcart : cartanA i (i + 2) = 1 := by fin_cases i <;> decide
    rw [hcart]
    let e : (PAlg i ⟶ PAlg (i + 2)) ≃ₗ[ℂ] ℂ :=
      { toFun := fun φ => (φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 3)
        invFun := fun c => ModuleCat.ofHom
          { toFun := fun x => ⟨x.1 * (c • basisA i 3), by
              show (x.1 * (c • basisA i 3)) * basisA (i + 2) 0 = x.1 * (c • basisA i 3)
              rw [mul_assoc]; congr 1
              apply A12.ext; intro r t
              rw [mul_basisA_right (i + 2) r t]
              fin_cases t <;> simp
              intro h; simp [h]⟩
            map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
            map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 _) }
        left_inv := fun φ => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          apply Subtype.ext
          change x.1 * ((φ ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 3) • basisA i 3) = (φ x).1
          rw [hom_PAlg_eval φ x]
          congr 1
          set z := (φ ⟨basisA i 0, basisA_idemp i⟩).1
          have hL : basisA i 0 * z = z := (hom_PAlg_eval φ ⟨basisA i 0, basisA_idemp i⟩).symm
          have hR : z * basisA (i + 2) 0 = z := (φ ⟨basisA i 0, basisA_idemp i⟩).2
          apply A12.ext; intro r t
          have h1 := (mul_basisA_left i r t z).symm.trans (congrArg (fun u => u.val (r, t)) hL)
          have h2 := (mul_basisA_right (i + 2) r t z).symm.trans (congrArg (fun u => u.val (r, t)) hR)
          have hne0 : i ≠ i + 2 := by fin_cases i <;> decide
          have hne1 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
          by_cases hri : r = i
          · subst hri
            fin_cases t
            · simp [hne0] at h2 ⊢; exact h2
            · simp [hne1] at h2 ⊢; exact h2
            · simp [hne1] at h2 ⊢; exact h2
            · simp
          · simp [hri] at h1 ⊢; exact h1
        right_inv := fun c => by
          change (basisA i 0 * (c • basisA i 3)).val (i, 3) = c
          rw [mul_basisA_left]; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun c φ => hsmul c φ i 3 }
    rw [e.finrank_eq, Module.finrank_self]; rfl

/-! ## Section 6: Serre duality on BoundedProj A12 -/

/-- Free left A12-module of rank n. -/
abbrev FreeA (n : ℕ) : ModuleCat.{0} A12 := ModuleCat.of A12 (Fin n → A12)

/-- Standard basis vector of FreeA n. -/
def stdVec {n : ℕ} (r : Fin n) : Fin n → A12 := fun s => if s = r then 1 else 0

lemma freeA_decomp {n : ℕ} (v : Fin n → A12) : v = ∑ r : Fin n, v r • stdVec r := by
  funext s
  simp [stdVec, Finset.sum_apply]

/-- Trace of an A12-linear map h : FreeA n ⟶ twistMod.obj (FreeA n). -/
def trFree {n : ℕ} (h : FreeA n ⟶ twistMod.obj (FreeA n)) : ℂ :=
  ∑ r : Fin n, frob (sigmaA ((h (stdVec r)).ofTwist r))

lemma trFree_add {n : ℕ} (h₁ h₂ : FreeA n ⟶ twistMod.obj (FreeA n)) :
    trFree (h₁ + h₂) = trFree h₁ + trFree h₂ := by
  simp only [trFree, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  change frob (sigmaA ((h₁ (stdVec r)).ofTwist r + (h₂ (stdVec r)).ofTwist r)) = _
  rw [map_add, map_add]

lemma trFree_smul {n : ℕ} (c : ℂ) (h : FreeA n ⟶ twistMod.obj (FreeA n)) :
    trFree (c • h) = c * trFree h := by
  simp only [trFree, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ((c • h) (stdVec r)).ofTwist r = c • (h (stdVec r)).ofTwist r := by
    change (algebraMap ℂ A12 c • h (stdVec r)).ofTwist r = _
    change (sigmaA.symm (algebraMap ℂ A12 c) • (h (stdVec r)).ofTwist) r = _
    rw [AlgEquiv.commutes]
    change algebraMap ℂ A12 c * (h (stdVec r)).ofTwist r = _
    rw [← Algebra.smul_def]
  rw [h1, map_smul, map_smul, smul_eq_mul]

lemma twistObj_sum_ofTwist {X : Type} [AddCommGroup X] {ι : Type*}
    (S : Finset ι) (u : ι → TwistObj X) :
    (∑ r ∈ S, u r).ofTwist = ∑ r ∈ S, (u r).ofTwist := by
  classical
  induction S using Finset.induction with
  | empty => rfl
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

lemma trFree_cyclic {m n : ℕ} (f : FreeA m ⟶ FreeA n) (g : FreeA n ⟶ twistMod.obj (FreeA m)) :
    trFree (f ≫ g) = trFree (g ≫ twistMod.map f) := by
  have hLHS : trFree (f ≫ g) =
      ∑ s : Fin m, ∑ r : Fin n,
        frob (f (stdVec s) r * sigmaA ((g (stdVec r)).ofTwist s)) := by
    simp only [trFree]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hf : f (stdVec s) = ∑ r : Fin n, f (stdVec s) r • stdVec r := freeA_decomp _
    change frob (sigmaA ((g (f (stdVec s))).ofTwist s)) = _
    conv_lhs => rw [hf, map_sum g.hom]
    have hsum : (∑ r : Fin n, (g (f (stdVec s) r • stdVec r) : TwistObj (Fin m → A12))).ofTwist =
        ∑ r : Fin n, (g (f (stdVec s) r • stdVec r)).ofTwist :=
      twistObj_sum_ofTwist Finset.univ _
    rw [hsum, Finset.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul g.hom]
    change frob (sigmaA (sigmaA.symm (f (stdVec s) r) * (g (stdVec r)).ofTwist s)) = _
    rw [map_mul, AlgEquiv.apply_symm_apply]
  have hRHS : trFree (g ≫ twistMod.map f) =
      ∑ r : Fin n, ∑ s : Fin m,
        frob (sigmaA ((g (stdVec r)).ofTwist s) * sigmaA (f (stdVec s) r)) := by
    simp only [trFree]
    refine Finset.sum_congr rfl fun r _ => ?_
    change frob (sigmaA ((f (g (stdVec r)).ofTwist) r)) = _
    have hg : (g (stdVec r)).ofTwist = ∑ s : Fin m, (g (stdVec r)).ofTwist s • stdVec s :=
      freeA_decomp _
    conv_lhs => rw [hg, map_sum f.hom]
    rw [Finset.sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul f.hom]
    change frob (sigmaA ((g (stdVec r)).ofTwist s * f (stdVec s) r)) = _
    rw [map_mul]
  rw [hLHS, hRHS, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact frob_mul_sigma _ _

/-- Every finitely generated projective A12-module is a retract of some FreeA n. -/
lemma exists_free_retract (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V] :
    ∃ (n : ℕ) (ι : V ⟶ FreeA n) (π : FreeA n ⟶ V), ι ≫ π = 𝟙 V := by
  obtain ⟨S, hS⟩ := Module.finite_def.mp ‹Module.Finite A12 V›
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let π : FreeA S.card ⟶ V := ModuleCat.ofHom
    { toFun := fun v => ∑ r : Fin S.card, v r • (e r : V)
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
        rfl }
  have hπ : Epi π := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    have hy : y ∈ Submodule.span A12 (S : Set V) := by rw [hS]; trivial
    refine Submodule.span_induction (p := fun z _ => ∃ v : Fin S.card → A12, π v = z)
      (fun z hz => by
        refine ⟨stdVec (e.symm ⟨z, hz⟩), ?_⟩
        change ∑ r : Fin S.card, stdVec (e.symm ⟨z, hz⟩) r • (e r : V) = z
        rw [Finset.sum_eq_single (e.symm ⟨z, hz⟩)]
        · simp [stdVec]
        · intro r _ hr; simp [stdVec, hr]
        · intro h; exact (h (Finset.mem_univ _)).elim)
      ⟨0, map_zero π.hom⟩
      (fun _ _ _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ => ⟨v₁ + v₂, by rw [map_add π.hom, h₁, h₂]⟩)
      (fun a _ _ ⟨v, hv⟩ => ⟨a • v, by rw [map_smul π.hom, hv]⟩)
      hy
  refine ⟨S.card, Projective.factorThru (𝟙 V) π, π, Projective.factorThru_comp (𝟙 V) π⟩

/-- Chosen retract data for a finitely generated projective A12-module. -/
noncomputable def chosenFreeRank (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V] : ℕ :=
  (exists_free_retract V).choose

noncomputable def chosenIncl (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V] :
    V ⟶ FreeA (chosenFreeRank V) :=
  (exists_free_retract V).choose_spec.choose

noncomputable def chosenProj (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V] :
    FreeA (chosenFreeRank V) ⟶ V :=
  (exists_free_retract V).choose_spec.choose_spec.choose

lemma chosenIncl_comp_proj (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V] :
    chosenIncl V ≫ chosenProj V = 𝟙 V :=
  (exists_free_retract V).choose_spec.choose_spec.choose_spec

/-- Canonical trace trP on Hom_A12(V, twistMod V) for any f.g. projective V. -/
noncomputable def trP (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V]
    (h : V ⟶ twistMod.obj V) : ℂ :=
  trFree (chosenProj V ≫ h ≫ twistMod.map (chosenIncl V))

lemma trP_add (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V]
    (h₁ h₂ : V ⟶ twistMod.obj V) : trP V (h₁ + h₂) = trP V h₁ + trP V h₂ := by
  simp only [trP, Preadditive.add_comp, Preadditive.comp_add, trFree_add]

lemma trP_smul (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V]
    (c : ℂ) (h : V ⟶ twistMod.obj V) : trP V (c • h) = c * trP V h := by
  simp only [trP, Linear.smul_comp, Linear.comp_smul, trFree_smul]

lemma trP_zero (V : ModuleCat.{0} A12) [Projective V] [Module.Finite A12 V] :
    trP V 0 = 0 := by
  have := trP_smul V 0 0
  simpa using this

lemma trP_cyclic (U V : ModuleCat.{0} A12)
    [Projective U] [Module.Finite A12 U] [Projective V] [Module.Finite A12 V]
    (f : U ⟶ V) (g : V ⟶ twistMod.obj U) :
    trP U (f ≫ g) = trP V (g ≫ twistMod.map f) := by
  unfold trP
  have h1 : chosenProj U ≫ (f ≫ g) ≫ twistMod.map (chosenIncl U) =
      (chosenProj U ≫ f ≫ chosenIncl V) ≫ (chosenProj V ≫ g ≫ twistMod.map (chosenIncl U)) := by
    simp only [Category.assoc]
    rw [← Category.assoc (chosenIncl V) (chosenProj V), chosenIncl_comp_proj, Category.id_comp]
  rw [h1, trFree_cyclic]
  congr 1
  simp only [Category.assoc, twistMod.map_comp]
  rw [← Category.assoc (twistMod.map (chosenIncl U)) (twistMod.map (chosenProj U)),
    ← twistMod.map_comp, chosenIncl_comp_proj, twistMod.map_id, Category.id_comp]

lemma trP_nondeg_left (U V : ModuleCat.{0} A12)
    [Projective U] [Module.Finite A12 U] [Projective V] [Module.Finite A12 V]
    (f : U ⟶ V) (hf : ∀ g : V ⟶ twistMod.obj U, trP U (f ≫ g) = 0) : f = 0 := by
  let f' : FreeA (chosenFreeRank U) ⟶ FreeA (chosenFreeRank V) :=
    chosenProj U ≫ f ≫ chosenIncl V
  have hf' : ∀ s r, f' (stdVec s) r = 0 := fun s r => by
    have hmul : ∀ y : A12, frob (f' (stdVec s) r * y) = 0 := fun y => by
      let g' : FreeA (chosenFreeRank V) ⟶ twistMod.obj (FreeA (chosenFreeRank U)) :=
        ModuleCat.ofHom
          { toFun := fun w => ⟨fun t => if t = s then sigmaA.symm (w r) * sigmaA.symm y else 0⟩
            map_add' := fun w₁ w₂ => by
              apply TwistObj.ext; funext t
              change (if t = s then sigmaA.symm (w₁ r + w₂ r) * sigmaA.symm y else 0) =
                (if t = s then sigmaA.symm (w₁ r) * sigmaA.symm y else 0) +
                (if t = s then sigmaA.symm (w₂ r) * sigmaA.symm y else 0)
              split_ifs <;> simp [map_add, add_mul]
            map_smul' := fun a w => by
              apply TwistObj.ext; funext t
              change (if t = s then sigmaA.symm (a * w r) * sigmaA.symm y else 0) =
                sigmaA.symm a * (if t = s then sigmaA.symm (w r) * sigmaA.symm y else 0)
              split_ifs <;> simp [map_mul, mul_assoc] }
      let g : V ⟶ twistMod.obj U := chosenIncl V ≫ g' ≫ twistMod.map (chosenProj U)
      have h0 : trP U (f ≫ g) = 0 := hf g
      have htr : trP U (f ≫ g) = trFree (f' ≫ g') := by
        unfold trP
        have h2 : chosenProj U ≫ (f ≫ g) ≫ twistMod.map (chosenIncl U) =
            (f' ≫ g') ≫ twistMod.map (chosenProj U ≫ chosenIncl U) := by
          simp only [f', g, Category.assoc, twistMod.map_comp]
        rw [h2, ← trFree_cyclic]
        congr 1
        simp only [f', Category.assoc]
        rw [← Category.assoc (chosenIncl U) (chosenProj U), chosenIncl_comp_proj, Category.id_comp]
      rw [htr] at h0
      have hval : trFree (f' ≫ g') = frob (f' (stdVec s) r * y) := by
        simp only [trFree]
        rw [Finset.sum_eq_single s]
        · change frob (sigmaA ((if s = s then sigmaA.symm (f' (stdVec s) r) * sigmaA.symm y else 0))) = _
          simp [map_mul]
        · intro t _ hts
          change frob (sigmaA ((if t = s then sigmaA.symm (f' (stdVec t) r) * sigmaA.symm y else 0))) = 0
          simp [hts]
        · intro h; exact (h (Finset.mem_univ s)).elim
      rw [← hval, h0]
    have hdual : frobIso (f' (stdVec s) r) = 0 := by
      apply DualA12.ext; intro y
      change frob (y * f' (stdVec s) r) = 0
      rw [frob_mul_sigma, hmul (sigmaA y)]
    exact frobIso.injective (hdual.trans (map_zero frobIso).symm)
  have hf'0 : f' = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    change f' v = 0
    rw [freeA_decomp v, map_sum f'.hom]
    funext r
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [map_smul f'.hom]
    change v s * f' (stdVec s) r = 0
    rw [hf' s r, mul_zero]
  have hrec : chosenIncl U ≫ f' ≫ chosenProj V = f := by
    simp only [f', ← Category.assoc, chosenIncl_comp_proj, Category.id_comp]
    rw [Category.assoc, chosenIncl_comp_proj, Category.comp_id]
  rw [← hrec, hf'0, zero_comp, comp_zero]

lemma trP_nondeg_right (U V : ModuleCat.{0} A12)
    [Projective U] [Module.Finite A12 U] [Projective V] [Module.Finite A12 V]
    (g : V ⟶ twistMod.obj U) (hg : ∀ f : U ⟶ V, trP U (f ≫ g) = 0) : g = 0 := by
  have : Projective (twistMod.obj U) := twistMod_preserves_projective U
  have : Module.Finite A12 (twistMod.obj U) := twistMod_preserves_finite U
  apply trP_nondeg_left V (twistMod.obj U) g
  intro h
  let f : U ⟶ V :=
    (twistModCubeIso.app U).inv ≫ twistMod.map (twistMod.map h) ≫ (twistModCubeIso.app V).hom
  have hf : twistMod.map f = h := by
    ext x
    rfl
  rw [← hf, ← trP_cyclic U V f g]
  exact hg f

/-- Finite-dimensionality of Hom(U, V) over C for finite-dimensional modules over any f.d. C-algebra. -/
lemma finite_hom_alg {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (U V : ModuleCat.{0} R) [Module.Finite R U] [Module.Finite R V] :
    Module.Finite ℂ (U ⟶ V) := by
  let _ : Module ℂ U := Module.compHom U (algebraMap ℂ R)
  let _ : Module ℂ V := Module.compHom V (algebraMap ℂ R)
  have _ : IsScalarTower ℂ R U :=
    { smul_assoc := fun c r x => by
        change (c • r) • x = algebraMap ℂ R c • (r • x)
        rw [Algebra.smul_def, mul_smul] }
  have _ : IsScalarTower ℂ R V :=
    { smul_assoc := fun c r x => by
        change (c • r) • x = algebraMap ℂ R c • (r • x)
        rw [Algebra.smul_def, mul_smul] }
  have _ : Module.Finite ℂ U := Module.Finite.trans R U
  have _ : Module.Finite ℂ V := Module.Finite.trans R V
  let toLin : (U ⟶ V) →ₗ[ℂ] (U →ₗ[ℂ] V) :=
    { toFun := fun f =>
        { toFun := f
          map_add' := fun x y => map_add f.hom x y
          map_smul' := fun c x => by
            change f (algebraMap ℂ R c • x) = algebraMap ℂ R c • f x
            exact map_smul f.hom (algebraMap ℂ R c) x }
      map_add' := fun _ _ => rfl
      map_smul' := fun c f => by
        apply LinearMap.ext
        intro x
        change algebraMap ℂ R c • f x = algebraMap ℂ R c • f x
        rfl }
  have hinj : Function.Injective toLin := fun f g h => by
    ext x
    exact LinearMap.congr_fun h x
  exact Module.Finite.of_injective toLin hinj

/-- Linear algebra lemma: in a C-vector space, an element outside a subspace U is separated
from U by a linear functional vanishing on U. -/
lemma exists_functional_separating {E : Type*} [AddCommGroup E] [Module ℂ E]
    (U : Submodule ℂ E) (x : E) (hx : x ∉ U) :
    ∃ φ : E →ₗ[ℂ] ℂ, (∀ u ∈ U, φ u = 0) ∧ φ x ≠ 0 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  let projW : E →ₗ[ℂ] W := LinearMap.snd ℂ U W ∘ₗ (Submodule.prodEquivOfIsCompl U W hW).symm.toLinearMap
  have hprojU : ∀ u ∈ U, projW u = 0 := fun u hu => by
    have hp : (Submodule.prodEquivOfIsCompl U W hW).symm u = (⟨u, hu⟩, 0) := by
      apply (Submodule.prodEquivOfIsCompl U W hW).injective
      rw [LinearEquiv.apply_symm_apply]
      change u = u + 0; rw [add_zero]
    change (LinearMap.snd ℂ U W) ((Submodule.prodEquivOfIsCompl U W hW).symm u) = 0
    rw [hp]; rfl
  have hwx : projW x ≠ 0 := by
    intro h0
    have hdecomp := (Submodule.prodEquivOfIsCompl U W hW).apply_symm_apply x
    have hxU : x = ((Submodule.prodEquivOfIsCompl U W hW).symm x).1.1 + (projW x).1 := hdecomp.symm
    rw [h0, Submodule.coe_zero, add_zero] at hxU
    exact hx (hxU ▸ ((Submodule.prodEquivOfIsCompl U W hW).symm x).1.2)
  let L : Submodule ℂ W := Submodule.span ℂ {projW x}
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl L
  let mapL : ℂ →ₗ[ℂ] L :=
    { toFun := fun c => ⟨c • projW x, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
      map_add' := fun c d => Subtype.ext (add_smul c d (projW x))
      map_smul' := fun c d => Subtype.ext (mul_smul c d (projW x)) }
  let eL : ℂ ≃ₗ[ℂ] L :=
    LinearEquiv.ofBijective mapL
      ⟨fun c d h => by
         have h1 : (c - d) • projW x = 0 := by
           rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
         rcases smul_eq_zero.mp h1 with hcd | h0
         · exact sub_eq_zero.mp hcd
         · exact (hwx h0).elim,
       fun ⟨y, hy⟩ => by
         rcases Submodule.mem_span_singleton.mp hy with ⟨c, hc⟩
         exact ⟨c, Subtype.ext hc⟩⟩
  let ψ : W →ₗ[ℂ] ℂ :=
    (eL.symm.toLinearMap.coprod (0 : W' →ₗ[ℂ] ℂ)).comp
      (Submodule.prodEquivOfIsCompl L W' hW').symm.toLinearMap
  refine ⟨ψ.comp projW, fun u hu => by simp [hprojU u hu], ?_⟩
  have hmem : projW x ∈ L := Submodule.subset_span rfl
  have hp : (Submodule.prodEquivOfIsCompl L W' hW').symm (projW x) = (⟨projW x, hmem⟩, 0) := by
    apply (Submodule.prodEquivOfIsCompl L W' hW').injective
    rw [LinearEquiv.apply_symm_apply]
    change projW x = projW x + 0; rw [add_zero]
  change (eL.symm.toLinearMap.coprod (0 : W' →ₗ[ℂ] ℂ))
    ((Submodule.prodEquivOfIsCompl L W' hW').symm (projW x)) ≠ 0
  rw [hp]
  simp only [LinearMap.coprod_apply, LinearMap.zero_apply, add_zero]
  have h1 : eL.symm ⟨projW x, hmem⟩ = 1 := by
    apply eL.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change projW x = (1 : ℂ) • projW x
    rw [one_smul]
  change eL.symm ⟨projW x, hmem⟩ ≠ 0
  rw [h1]
  exact one_ne_zero

lemma eqToHom_comp_d {R : Type} [Ring R] (C : CochainComplex (ModuleCat.{0} R) ℤ)
    {a b c : ℤ} (h : a = b) : eqToHom (congrArg C.X h) ≫ C.d b c = C.d a c := by
  subst h; simp

/-- Serre vanishing on BoundedProj A12: if Hom(X, twistK Y) = 0 then Hom(Y, X) = 0. -/
lemma serre_subsingleton_imp (X Y : BoundedProj A12)
    (hXY : Subsingleton (X ⟶ twistK.obj Y)) : Subsingleton (Y ⟶ X) := by
  rcases X with ⟨Xobj, ⟨aX, bX, habX⟩, hpfX⟩
  rcases Y with ⟨Yobj, ⟨aY, bY, habY⟩, hpfY⟩
  obtain ⟨X0 : CochainComplex (ModuleCat.{0} A12) ℤ, rfl⟩ := Xobj.quotient_obj_surjective
  obtain ⟨Y0 : CochainComplex (ModuleCat.{0} A12) ℤ, rfl⟩ := Yobj.quotient_obj_surjective
  let a : ℤ := min (min aX aY) 0
  let b : ℤ := max (max bX bY) 0
  let I : Finset ℤ := Finset.Icc a b
  have hXzero : ∀ n : ℤ, n ∉ I → IsZero (X0.X n) := fun n hn => by
    apply habX n
    simp only [I, Finset.mem_Icc, not_and_or, not_le] at hn
    omega
  have hYzero : ∀ n : ℤ, n ∉ I → IsZero (Y0.X n) := fun n hn => by
    apply habY n
    simp only [I, Finset.mem_Icc, not_and_or, not_le] at hn
    omega
  have _ : ∀ p : ℤ, Projective (X0.X p) := fun p => (hpfX p).1
  have _ : ∀ p : ℤ, Module.Finite A12 (X0.X p) := fun p => (hpfX p).2
  have _ : ∀ p : ℤ, Projective (Y0.X p) := fun p => (hpfY p).1
  have _ : ∀ p : ℤ, Module.Finite A12 (Y0.X p) := fun p => (hpfY p).2
  have _ : ∀ p : ℤ, Module.Finite A12 (twistMod.obj (Y0.X p)) :=
    fun p => twistMod_preserves_finite _
  have _ : ∀ p : ℤ, Module.Finite ℂ (Y0.X p ⟶ X0.X p) := fun p => finite_hom_alg _ _
  have _ : ∀ p : ℤ, Module.Finite ℂ (X0.X p ⟶ twistMod.obj (Y0.X p)) :=
    fun p => finite_hom_alg _ _
  let V0 := ∀ p : I, (Y0.X p.1 ⟶ X0.X p.1)
  let W0 := ∀ p : I, (X0.X p.1 ⟶ twistMod.obj (Y0.X p.1))
  let Vm1 := ∀ p : I, (Y0.X p.1 ⟶ X0.X (p.1 - 1))
  let pair0 : W0 →ₗ[ℂ] (V0 →ₗ[ℂ] ℂ) :=
    { toFun := fun g =>
        { toFun := fun f => ∑ p : I, ((-1 : ℂ) ^ p.1) * trP (Y0.X p.1) (f p ≫ g p)
          map_add' := fun f₁ f₂ => by
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ => ?_
            change _ * trP (Y0.X p.1) ((f₁ p + f₂ p) ≫ g p) = _
            rw [Preadditive.add_comp, trP_add, mul_add]
          map_smul' := fun c f => by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            change _ * trP (Y0.X p.1) ((c • f p) ≫ g p) = _
            rw [Linear.smul_comp, trP_smul]; ring }
      map_add' := fun g₁ g₂ => by
        apply LinearMap.ext; intro f
        change ∑ p : I, _ * trP (Y0.X p.1) (f p ≫ (g₁ p + g₂ p)) =
          (∑ p : I, _ * trP (Y0.X p.1) (f p ≫ g₁ p)) + (∑ p : I, _ * trP (Y0.X p.1) (f p ≫ g₂ p))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [Preadditive.comp_add, trP_add, mul_add]
      map_smul' := fun c g => by
        apply LinearMap.ext; intro f
        change ∑ p : I, _ * trP (Y0.X p.1) (f p ≫ (c • g p)) =
          c * ∑ p : I, _ * trP (Y0.X p.1) (f p ≫ g p)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [Linear.comp_smul, trP_smul]; ring }
  have hpair_inj : Function.Injective pair0 := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    funext p
    apply trP_nondeg_right (Y0.X p.1) (X0.X p.1) (g p)
    intro fp
    let f : V0 := fun q => if hq : q = p then hq ▸ fp else 0
    have h0 : pair0 g f = 0 := by rw [hg]; rfl
    have hsum : pair0 g f = ((-1 : ℂ) ^ p.1) * trP (Y0.X p.1) (fp ≫ g p) := by
      change ∑ q : I, ((-1 : ℂ) ^ q.1) * trP (Y0.X q.1) (f q ≫ g q) = _
      rw [Finset.sum_eq_single p]
      · simp [f]
      · intro q _ hqp
        simp [f, hqp, trP_zero]
      · intro h; exact (h (Finset.mem_univ p)).elim
    rw [hsum] at h0
    have hpow : ((-1 : ℂ) ^ p.1) ≠ 0 := zpow_ne_zero p.1 (by norm_num)
    exact (mul_eq_zero.mp h0).resolve_left hpow
  have hfin_eq : ∀ p : I, Module.finrank ℂ (X0.X p.1 ⟶ twistMod.obj (Y0.X p.1)) =
      Module.finrank ℂ (Y0.X p.1 ⟶ X0.X p.1) := fun p => by
    let B1 : (X0.X p.1 ⟶ twistMod.obj (Y0.X p.1)) →ₗ[ℂ]
        ((Y0.X p.1 ⟶ X0.X p.1) →ₗ[ℂ] ℂ) :=
      { toFun := fun gp =>
          { toFun := fun fp => trP (Y0.X p.1) (fp ≫ gp)
            map_add' := fun _ _ => by simp [Preadditive.add_comp, trP_add]
            map_smul' := fun _ _ => by simp [Linear.smul_comp, trP_smul] }
        map_add' := fun _ _ => by ext _; simp [Preadditive.comp_add, trP_add]
        map_smul' := fun _ _ => by ext _; simp [Linear.comp_smul, trP_smul] }
    have hB1 : Function.Injective B1 := by
      rw [injective_iff_map_eq_zero]
      intro gp hgp
      exact trP_nondeg_right _ _ gp fun fp => LinearMap.congr_fun hgp fp
    let B2 : (Y0.X p.1 ⟶ X0.X p.1) →ₗ[ℂ]
        ((X0.X p.1 ⟶ twistMod.obj (Y0.X p.1)) →ₗ[ℂ] ℂ) :=
      { toFun := fun fp =>
          { toFun := fun gp => trP (Y0.X p.1) (fp ≫ gp)
            map_add' := fun _ _ => by simp [Preadditive.comp_add, trP_add]
            map_smul' := fun _ _ => by simp [Linear.comp_smul, trP_smul] }
        map_add' := fun _ _ => by ext _; simp [Preadditive.add_comp, trP_add]
        map_smul' := fun _ _ => by ext _; simp [Linear.smul_comp, trP_smul] }
    have hB2 : Function.Injective B2 := by
      rw [injective_iff_map_eq_zero]
      intro fp hfp
      exact trP_nondeg_left _ _ fp fun gp => LinearMap.congr_fun hfp gp
    have hle1 := LinearMap.finrank_le_finrank_of_injective hB1
    have hle2 := LinearMap.finrank_le_finrank_of_injective hB2
    rw [Subspace.dual_finrank_eq] at hle1 hle2
    exact le_antisymm hle1 hle2
  have hpair_surj : Function.Surjective pair0 := by
    have hrank : Module.finrank ℂ W0 = Module.finrank ℂ (V0 →ₗ[ℂ] ℂ) := by
      rw [Subspace.dual_finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun p _ => hfin_eq p
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hpair_inj
  let extH (h : Vm1) (p : ℤ) : Y0.X p ⟶ X0.X (p - 1) :=
    if hp : p ∈ I then h ⟨p, hp⟩ else 0
  let L : Vm1 →ₗ[ℂ] V0 :=
    { toFun := fun h p =>
        Y0.d p.1 (p.1 + 1) ≫ extH h (p.1 + 1) ≫ eqToHom (congrArg X0.X (by omega)) +
        h p ≫ X0.d (p.1 - 1) p.1
      map_add' := fun h₁ h₂ => by
        funext p
        have hext : extH (h₁ + h₂) (p.1 + 1) = extH h₁ (p.1 + 1) + extH h₂ (p.1 + 1) := by
          dsimp only [extH]; split_ifs with hp
          · rfl
          · simp
        change Y0.d p.1 (p.1 + 1) ≫ extH (h₁ + h₂) (p.1 + 1) ≫ eqToHom _ +
            (h₁ p + h₂ p) ≫ X0.d (p.1 - 1) p.1 =
          (Y0.d p.1 (p.1 + 1) ≫ extH h₁ (p.1 + 1) ≫ eqToHom _ + h₁ p ≫ X0.d (p.1 - 1) p.1) +
          (Y0.d p.1 (p.1 + 1) ≫ extH h₂ (p.1 + 1) ≫ eqToHom _ + h₂ p ≫ X0.d (p.1 - 1) p.1)
        rw [hext, Preadditive.add_comp, Preadditive.comp_add, Preadditive.add_comp]
        abel
      map_smul' := fun c h => by
        funext p
        have hext : extH (c • h) (p.1 + 1) = c • extH h (p.1 + 1) := by
          dsimp only [extH]; split_ifs with hp
          · rfl
          · simp
        change Y0.d p.1 (p.1 + 1) ≫ extH (c • h) (p.1 + 1) ≫ eqToHom _ +
            (c • h p) ≫ X0.d (p.1 - 1) p.1 =
          c • (Y0.d p.1 (p.1 + 1) ≫ extH h (p.1 + 1) ≫ eqToHom _ + h p ≫ X0.d (p.1 - 1) p.1)
        rw [hext, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, smul_add] }
  apply subsingleton_of_forall_eq 0
  intro fcat
  obtain ⟨f : Y0 ⟶ X0, hf⟩ := (HomotopyCategory.quotient _ _).map_surjective fcat.hom
  suffices hnull : Nonempty (Homotopy f 0) by
    obtain ⟨h⟩ := hnull
    apply ObjectProperty.hom_ext
    change fcat.hom = 0
    rw [← hf, HomotopyCategory.eq_of_homotopy f 0 h, Functor.map_zero]
  let f0 : V0 := fun p => f.f p.1
  have hf0_mem : f0 ∈ LinearMap.range L := by
    by_contra hnot
    obtain ⟨φ, hφU, hφf⟩ := exists_functional_separating (LinearMap.range L) f0 hnot
    obtain ⟨g, rfl⟩ := hpair_surj φ
    let gAll (p : ℤ) : X0.X p ⟶ twistMod.obj (Y0.X p) :=
      if hp : p ∈ I then g ⟨p, hp⟩ else 0
    have hg_comm : ∀ p q : ℤ, (ComplexShape.up ℤ).Rel p q →
        gAll p ≫ twistMod.map (Y0.d p q) = X0.d p q ≫ gAll q := by
      intro p q hpq
      change p + 1 = q at hpq
      subst hpq
      by_cases hqI : p + 1 ∈ I
      · apply sub_eq_zero.mp
        apply trP_nondeg_right (Y0.X (p + 1)) (X0.X p)
          (gAll p ≫ twistMod.map (Y0.d p (p + 1)) - X0.d p (p + 1) ≫ gAll (p + 1))
        intro u
        let h : Vm1 := fun r =>
          if hr : r = ⟨p + 1, hqI⟩ then
            hr ▸ (u ≫ eqToHom (congrArg X0.X (by omega : p = p + 1 - 1)))
          else 0
        have hzero : pair0 g (L h) = 0 := hφU (L h) ⟨h, rfl⟩
        have hcalc : pair0 g (L h) =
            ((-1 : ℂ) ^ (p + 1)) * trP (Y0.X (p + 1))
              (u ≫ (X0.d p (p + 1) ≫ gAll (p + 1) -
                gAll p ≫ twistMod.map (Y0.d p (p + 1)))) := by
          change ∑ r : I, ((-1 : ℂ) ^ r.1) * trP (Y0.X r.1) ((L h r) ≫ g r) = _
          have hterm1 : ∑ r : I, ((-1 : ℂ) ^ r.1) *
              trP (Y0.X r.1) ((h r ≫ X0.d (r.1 - 1) r.1) ≫ g r) =
              ((-1 : ℂ) ^ (p + 1)) *
                trP (Y0.X (p + 1)) (u ≫ X0.d p (p + 1) ≫ gAll (p + 1)) := by
            rw [Finset.sum_eq_single ⟨p + 1, hqI⟩]
            · simp only [h, ↓reduceDIte, gAll, hqI, Category.assoc]
              congr 2
              rw [← Category.assoc (eqToHom _), eqToHom_comp_d X0 (by omega : p = p + 1 - 1)]
            · intro r _ hr; simp [h, hr, trP_zero]
            · intro hc; exact (hc (Finset.mem_univ _)).elim
          have hterm2 : ∑ r : I, ((-1 : ℂ) ^ r.1) *
              trP (Y0.X r.1)
                ((Y0.d r.1 (r.1 + 1) ≫ extH h (r.1 + 1) ≫ eqToHom (congrArg X0.X (by omega))) ≫ g r) =
              - (((-1 : ℂ) ^ (p + 1)) *
                trP (Y0.X (p + 1)) (u ≫ gAll p ≫ twistMod.map (Y0.d p (p + 1)))) := by
            by_cases hpI : p ∈ I
            · rw [Finset.sum_eq_single ⟨p, hpI⟩]
              · have hextp : extH h (p + 1) =
                    u ≫ eqToHom (congrArg X0.X (by omega : p = p + 1 - 1)) := by
                  simp [extH, hqI, h]
                simp only [hextp, Category.assoc]
                have hcomp_eq :
                    eqToHom (congrArg X0.X (by omega : p = p + 1 - 1)) ≫
                    eqToHom (congrArg X0.X (by omega : p + 1 - 1 = p)) = 𝟙 (X0.X p) := by
                  simp
                rw [← Category.assoc (eqToHom _) (eqToHom _), hcomp_eq, Category.id_comp]
                rw [trP_cyclic (Y0.X p) (Y0.X (p + 1)) (Y0.d p (p + 1)) (u ≫ g ⟨p, hpI⟩)]
                have hpow : ((-1 : ℂ) ^ p) = -((-1 : ℂ) ^ (p + 1)) := by
                  rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
                simp only [gAll, hpI, ↓reduceDIte, Category.assoc, hpow]
                ring
              · intro r _ hr
                have hne : r.1 + 1 ≠ p + 1 := fun he => hr (Subtype.ext (by dsimp; omega))
                have hext0 : extH h (r.1 + 1) = 0 := by
                  dsimp [extH]
                  split_ifs with hmem
                  · simp [h, show (⟨r.1 + 1, hmem⟩ : I) ≠ ⟨p + 1, hqI⟩ from fun he =>
                      hne (congrArg Subtype.val he)]
                  · rfl
                simp [hext0, trP_zero]
              · intro hc; exact (hc (Finset.mem_univ _)).elim
            · have hall0 : ∀ r : I, extH h (r.1 + 1) = 0 := fun r => by
                dsimp [extH]
                split_ifs with hmem
                · have hne : (⟨r.1 + 1, hmem⟩ : I) ≠ ⟨p + 1, hqI⟩ := fun he => by
                    have hval : r.1 + 1 = p + 1 := congrArg Subtype.val he
                    have hrp : r.1 = p := by omega
                    exact hpI (hrp ▸ r.2)
                  simp [h, hne]
                · rfl
              simp only [hall0, zero_comp, comp_zero, trP_zero, mul_zero, Finset.sum_const_zero]
              simp [gAll, hpI, trP_zero]
          have hsplit : ∑ r : I, ((-1 : ℂ) ^ r.1) * trP (Y0.X r.1) ((L h r) ≫ g r) =
              (∑ r : I, ((-1 : ℂ) ^ r.1) *
                trP (Y0.X r.1)
                  ((Y0.d r.1 (r.1 + 1) ≫ extH h (r.1 + 1) ≫ eqToHom (congrArg X0.X (by omega))) ≫ g r)) +
              (∑ r : I, ((-1 : ℂ) ^ r.1) *
                trP (Y0.X r.1) ((h r ≫ X0.d (r.1 - 1) r.1) ≫ g r)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.add_comp, trP_add, mul_add]
          rw [hsplit, hterm1, hterm2]
          have hsub : trP (Y0.X (p + 1))
              (u ≫ (X0.d p (p + 1) ≫ gAll (p + 1) -
                gAll p ≫ twistMod.map (Y0.d p (p + 1)))) =
              trP (Y0.X (p + 1)) (u ≫ X0.d p (p + 1) ≫ gAll (p + 1)) -
              trP (Y0.X (p + 1)) (u ≫ gAll p ≫ twistMod.map (Y0.d p (p + 1))) := by
            rw [Preadditive.comp_sub, sub_eq_add_neg, trP_add,
              show -(u ≫ gAll p ≫ twistMod.map (Y0.d p (p + 1))) =
                (-1 : ℂ) • (u ≫ gAll p ≫ twistMod.map (Y0.d p (p + 1))) by simp,
              trP_smul]
            ring
          rw [hsub]; ring
        rw [hcalc] at hzero
        have hpow : ((-1 : ℂ) ^ (p + 1)) ≠ 0 := zpow_ne_zero (p + 1) (by norm_num)
        have htr0 := (mul_eq_zero.mp hzero).resolve_left hpow
        have hneg : trP (Y0.X (p + 1))
            (u ≫ (gAll p ≫ twistMod.map (Y0.d p (p + 1)) -
              X0.d p (p + 1) ≫ gAll (p + 1))) =
            - trP (Y0.X (p + 1))
              (u ≫ (X0.d p (p + 1) ≫ gAll (p + 1) -
                gAll p ≫ twistMod.map (Y0.d p (p + 1)))) := by
          have : u ≫ (gAll p ≫ twistMod.map (Y0.d p (p + 1)) -
              X0.d p (p + 1) ≫ gAll (p + 1)) =
              (-1 : ℂ) • (u ≫ (X0.d p (p + 1) ≫ gAll (p + 1) -
              gAll p ≫ twistMod.map (Y0.d p (p + 1)))) := by
            simp [Preadditive.comp_sub]
          rw [this, trP_smul]; ring
        rw [hneg, htr0, neg_zero]
      · exact (twistMod.map_isZero (hYzero (p + 1) hqI)).eq_of_tgt _ _
    let gChain : X0 ⟶ (twistMod.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y0 :=
      { f := gAll
        comm' := fun p q hpq => hg_comm p q hpq }
    have hg_null : Nonempty (Homotopy gChain 0) := by
      let gMor : (⟨(HomotopyCategory.quotient _ _).obj X0, ⟨⟨aX, bX, habX⟩, hpfX⟩⟩ : BoundedProj A12) ⟶
          twistK.obj ⟨(HomotopyCategory.quotient _ _).obj Y0, ⟨⟨aY, bY, habY⟩, hpfY⟩⟩ :=
        ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map gChain)
      have heq : gMor = 0 := hXY.elim gMor 0
      have heq' : (HomotopyCategory.quotient _ _).map gChain = 0 :=
        congrArg (fun m => m.hom) heq
      exact ⟨HomotopyCategory.homotopyOfEq gChain 0 (by simpa using heq')⟩
    obtain ⟨k⟩ := hg_null
    let khom (p q : ℤ) : X0.X p ⟶ twistMod.obj (Y0.X q) := k.hom p q
    have hpair_zero : pair0 g f0 = 0 := by
      change ∑ p : I, ((-1 : ℂ) ^ p.1) * trP (Y0.X p.1) (f.f p.1 ≫ g p) = 0
      have hg_eq : ∀ p : I, g p =
          X0.d p.1 (p.1 + 1) ≫ khom (p.1 + 1) p.1 +
          khom p.1 (p.1 - 1) ≫ twistMod.map (Y0.d (p.1 - 1) p.1) := fun p => by
        have hc : gChain.f p.1 = dNext p.1 k.hom + prevD p.1 k.hom + 0 := k.comm p.1
        have hd1 : dNext p.1 k.hom = X0.d p.1 (p.1 + 1) ≫ k.hom (p.1 + 1) p.1 := by
          rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p.1 (p.1 + 1) from rfl)]
        have hd2 : prevD p.1 k.hom =
            k.hom p.1 (p.1 - 1) ≫ ((twistMod.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y0).d (p.1 - 1) p.1 := by
          rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (p.1 - 1) p.1 by change p.1 - 1 + 1 = p.1; omega)]
        rw [hd1, hd2, add_zero] at hc
        have hgp : gChain.f p.1 = g p := by
          change (if hp : p.1 ∈ I then g ⟨p.1, hp⟩ else 0) = g p
          rw [dif_pos p.2]
        exact hgp.symm.trans hc
      let t (q : ℤ) : ℂ :=
        ((-1 : ℂ) ^ q) * trP (Y0.X q)
          (f.f q ≫ X0.d q (q + 1) ≫ khom (q + 1) q)
      have hterm : ∀ p : I,
          ((-1 : ℂ) ^ p.1) * trP (Y0.X p.1) (f.f p.1 ≫ g p) = t p.1 - t (p.1 - 1) := fun p => by
        rw [hg_eq p, Preadditive.comp_add, trP_add, mul_add]
        have h1 : ((-1 : ℂ) ^ p.1) * trP (Y0.X p.1)
            (f.f p.1 ≫ X0.d p.1 (p.1 + 1) ≫ khom (p.1 + 1) p.1) = t p.1 := rfl
        rw [h1, sub_eq_add_neg (t p.1)]
        congr 1
        have hcyc : trP (Y0.X p.1)
            (f.f p.1 ≫ khom p.1 (p.1 - 1) ≫ twistMod.map (Y0.d (p.1 - 1) p.1)) =
            trP (Y0.X (p.1 - 1))
              (Y0.d (p.1 - 1) p.1 ≫ f.f p.1 ≫ khom p.1 (p.1 - 1)) := by
          rw [← Category.assoc (f.f p.1), trP_cyclic (Y0.X (p.1 - 1)) (Y0.X p.1)]
        have hfcomm : Y0.d (p.1 - 1) p.1 ≫ f.f p.1 =
            f.f (p.1 - 1) ≫ X0.d (p.1 - 1) p.1 :=
          (f.comm (p.1 - 1) p.1).symm
        rw [hcyc, ← Category.assoc (Y0.d _ _), hfcomm, Category.assoc]
        have hsub : (p.1 - 1 : ℤ) + 1 = p.1 := by omega
        have hpow : ((-1 : ℂ) ^ p.1) = -((-1 : ℂ) ^ (p.1 - 1)) := by
          have : p.1 = (p.1 - 1) + 1 := by omega
          conv_lhs => rw [this]
          rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
        dsimp only [t]
        rw [hpow]
        have heq_tr : trP (Y0.X (p.1 - 1))
            (f.f (p.1 - 1) ≫ X0.d (p.1 - 1) p.1 ≫ khom p.1 (p.1 - 1)) =
            trP (Y0.X (p.1 - 1))
            (f.f (p.1 - 1) ≫ X0.d (p.1 - 1) (p.1 - 1 + 1) ≫ khom (p.1 - 1 + 1) (p.1 - 1)) := by
          have hpair : ∀ q : ℤ, q = p.1 →
              X0.d (p.1 - 1) p.1 ≫ khom p.1 (p.1 - 1) =
              X0.d (p.1 - 1) q ≫ khom q (p.1 - 1) := by
            rintro q rfl; rfl
          rw [hpair (p.1 - 1 + 1) hsub]
        rw [heq_tr]; ring
      have hsum_eq : ∑ p : I, ((-1 : ℂ) ^ p.1) * trP (Y0.X p.1) (f.f p.1 ≫ g p) =
          ∑ p ∈ I, (t p - t (p - 1)) := by
        rw [← Finset.sum_attach I]
        exact Finset.sum_congr rfl fun p _ => hterm p
      rw [hsum_eq]
      have hab : a ≤ b := by omega
      have htele : ∀ (m : ℕ), ∑ p ∈ Finset.Icc a (a + m), (t p - t (p - 1)) =
          t (a + m) - t (a - 1) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc a (a + ↑(m + 1)) =
              insert (a + ↑(m + 1)) (Finset.Icc a (a + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
          have hnot : a + (↑(m + 1) : ℤ) ∉ Finset.Icc a (a + m) := by
            simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
          rw [hIcc, Finset.sum_insert hnot, ih]
          have hpred : a + (↑(m + 1) : ℤ) - 1 = a + m := by push_cast; ring
          rw [hpred]; ring
      have hb_eq : b = a + (Int.toNat (b - a) : ℤ) := by omega
      have hIeq : I = Finset.Icc a (a + (Int.toNat (b - a) : ℤ)) :=
        congrArg (Finset.Icc a) hb_eq
      rw [hIeq, htele (Int.toNat (b - a)), ← hb_eq]
      have htb : t b = 0 := by
        dsimp only [t]
        have hz : IsZero (X0.X (b + 1)) := hXzero (b + 1) (by simp [I])
        have hd0 : X0.d b (b + 1) = 0 := hz.eq_of_tgt _ _
        rw [hd0, zero_comp, comp_zero, trP_zero, mul_zero]
      have hta : t (a - 1) = 0 := by
        dsimp only [t]
        have hz : IsZero (Y0.X (a - 1)) := hYzero (a - 1) (by simp [I])
        have hf0' : f.f (a - 1) = 0 := hz.eq_of_src _ _
        simp [hf0', trP_zero]
      rw [htb, hta, sub_zero]
    exact hφf hpair_zero
  obtain ⟨h, hh⟩ := hf0_mem
  refine ⟨{
    hom := fun p q =>
      if hpq : (ComplexShape.up ℤ).Rel q p then
        extH h p ≫ eqToHom (congrArg X0.X (by change q + 1 = p at hpq; omega))
      else 0
    zero := fun p q hpq => dif_neg hpq
    comm := fun p => by
      rw [HomologicalComplex.zero_f_apply, add_zero]
      have hd1 : dNext p (fun i j => if hij : (ComplexShape.up ℤ).Rel j i then
            extH h i ≫ eqToHom (congrArg X0.X (by change j + 1 = i at hij; omega)) else 0) =
          Y0.d p (p + 1) ≫ extH h (p + 1) ≫ eqToHom (congrArg X0.X (by omega)) := by
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)]
        simp [ComplexShape.up_Rel]
      have hd2 : prevD p (fun i j => if hij : (ComplexShape.up ℤ).Rel j i then
            extH h i ≫ eqToHom (congrArg X0.X (by change j + 1 = i at hij; omega)) else 0) =
          extH h p ≫ X0.d (p - 1) p := by
        rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (p - 1) p by change p - 1 + 1 = p; omega)]
        simp only [ComplexShape.up_Rel, sub_add_cancel, ↓reduceDIte, Category.assoc]
        have : eqToHom (congrArg X0.X rfl) = 𝟙 (X0.X (p - 1)) := rfl
        rw [this, Category.id_comp]
      rw [hd1, hd2]
      by_cases hpI : p ∈ I
      · have hhp := congrFun hh ⟨p, hpI⟩
        simpa [f0, L, extH, hpI] using hhp.symm
      · exact (hYzero p hpI).eq_of_src _ _ }⟩

/-- Full Serre vanishing equivalence on BoundedProj A12 (using twistK^3 ≅ Id). -/
lemma serre_subsingleton_iff (X Y : BoundedProj A12) :
    Subsingleton (X ⟶ twistK.obj Y) ↔ Subsingleton (Y ⟶ X) := by
  refine ⟨serre_subsingleton_imp X Y, fun hYX => ?_⟩
  have h1 : Subsingleton (Y ⟶ twistK.obj (twistK.obj (twistK.obj X))) := by
    let eIso : (Y ⟶ X) ≃ (Y ⟶ twistK.obj (twistK.obj (twistK.obj X))) :=
      (twistKCubeIso.app X).symm.homToEquiv
    exact @Equiv.subsingleton _ _ eIso.symm hYX
  have h2 : Subsingleton (twistK.obj (twistK.obj X) ⟶ Y) :=
    serre_subsingleton_imp Y (twistK.obj (twistK.obj X)) h1
  let e2 : (twistK.obj (twistK.obj X) ⟶ Y) ≃
      (twistK.obj (twistK.obj (twistK.obj X)) ⟶ twistK.obj Y) :=
    { toFun := fun f => twistK.map f
      invFun := fun g =>
        (twistKCubeIso.app (twistK.obj (twistK.obj X))).inv ≫
          twistK.map (twistK.map g) ≫ (twistKCubeIso.app Y).hom
      left_inv := fun f => by
        dsimp only
        have hnat : twistK.map (twistK.map (twistK.map f)) ≫ (twistKCubeIso.app Y).hom =
            (twistKCubeIso.app (twistK.obj (twistK.obj X))).hom ≫ f :=
          twistKCubeIso.hom.naturality f
        rw [hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      right_inv := fun g => by
        dsimp only
        have hnat : twistK.map (twistK.map (twistK.map g)) ≫ (twistKCubeIso.app (twistK.obj Y)).hom =
            (twistKCubeIso.app (twistK.obj (twistK.obj (twistK.obj X)))).hom ≫ g :=
          twistKCubeIso.hom.naturality g
        rw [twistK.map_comp, twistK.map_comp]
        have hshift : ∀ Z : BoundedProj A12,
            twistK.map (twistKCubeIso.app Z).hom = (twistKCubeIso.app (twistK.obj Z)).hom := fun Z => by
          apply ObjectProperty.hom_ext
          rcases Z with ⟨Zobj, hZ⟩
          obtain ⟨KZ : CochainComplex (ModuleCat.{0} A12) ℤ, rfl⟩ := Zobj.quotient_obj_surjective
          change (HomotopyCategory.quotient _ _).map _ = (HomotopyCategory.quotient _ _).map _
          congr 1
        have hshift_inv : ∀ Z : BoundedProj A12,
            twistK.map (twistKCubeIso.app Z).inv = (twistKCubeIso.app (twistK.obj Z)).inv := fun Z => by
          apply ObjectProperty.hom_ext
          rcases Z with ⟨Zobj, hZ⟩
          obtain ⟨KZ : CochainComplex (ModuleCat.{0} A12) ℤ, rfl⟩ := Zobj.quotient_obj_surjective
          change (HomotopyCategory.quotient _ _).map _ = (HomotopyCategory.quotient _ _).map _
          congr 1
        rw [hshift Y, hshift_inv (twistK.obj (twistK.obj X)), hnat, ← Category.assoc,
          Iso.inv_hom_id, Category.id_comp] }
  have h3 : Subsingleton (twistK.obj (twistK.obj (twistK.obj X)) ⟶ twistK.obj Y) :=
    @Equiv.subsingleton _ _ e2.symm h2
  let e3 : (twistK.obj (twistK.obj (twistK.obj X)) ⟶ twistK.obj Y) ≃ (X ⟶ twistK.obj Y) :=
    (twistKCubeIso.app X).homFromEquiv
  exact @Equiv.subsingleton _ _ e3.symm h3

/-! ## Section 7: Krull-Schmidt for f.g. projectives, simple tops, and Ext^1 vanishing -/

section FiniteDimAlgebra

variable {B : Type} [Ring B] [Algebra ℂ B] [Module.Finite ℂ B]

/-- Standard ℂ-module structure on any B-module via algebraMap ℂ B. -/
abbrev cModOfB (M : ModuleCat.{0} B) : Module ℂ M :=
  Module.compHom M (algebraMap ℂ B)

omit [Module.Finite ℂ B] in
lemma cTowerOfB (M : ModuleCat.{0} B) :
    let _ := cModOfB M
    IsScalarTower ℂ B M := by
  let _ := cModOfB M
  exact ⟨fun c r x => by
    change (c • r) • x = algebraMap ℂ B c • (r • x)
    rw [Algebra.smul_def, mul_smul]⟩

lemma cFiniteOfB (M : ModuleCat.{0} B) [Module.Finite B M] :
    let _ := cModOfB M
    Module.Finite ℂ M := by
  let _ := cModOfB M
  have _ := cTowerOfB M
  exact Module.Finite.trans B M

/-- Convert a B-linear endomorphism to a ℂ-linear endomorphism. -/
def toCLinear {M N : ModuleCat.{0} B} (f : M ⟶ N) :
    let _ := cModOfB M; let _ := cModOfB N; (M →ₗ[ℂ] N) :=
  let _ := cModOfB M; let _ := cModOfB N
  { toFun := f
    map_add' := fun x y => map_add f.hom x y
    map_smul' := fun c x => by
      change f (algebraMap ℂ B c • x) = algebraMap ℂ B c • f x
      exact map_smul f.hom (algebraMap ℂ B c) x }

omit [Algebra ℂ B] [Module.Finite ℂ B] in
lemma moduleCat_isIso_iff_bijective {M N : ModuleCat.{0} B} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective f := by
  rw [isIso_iff_mono_and_epi, ModuleCat.mono_iff_injective, ModuleCat.epi_iff_surjective]
  rfl

omit [Algebra ℂ B] [Module.Finite ℂ B] in
lemma exists_ne_zero_of_isSimple {M : Type*} [AddCommGroup M] [Module B M]
    (hS : IsSimpleModule B M) : ∃ x : M, x ≠ 0 := by
  by_contra h
  push Not at h
  have hbt : (⊥ : Submodule B M) = ⊤ := eq_top_iff.mpr fun x _ => h x
  exact bot_ne_top hbt

omit [Algebra ℂ B] [Module.Finite ℂ B] in
lemma isSimpleModule_of_equiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module B M₁]
    [AddCommGroup M₂] [Module B M₂] (e : M₁ ≃ₗ[B] M₂) (h₂ : IsSimpleModule B M₂) :
    IsSimpleModule B M₁ := by
  have hbot_ne : (⊥ : Submodule B M₁) ≠ ⊤ := by
    intro h
    obtain ⟨y, hy⟩ := exists_ne_zero_of_isSimple h₂
    have hx : e.symm y ∈ (⊥ : Submodule B M₁) := by rw [h]; trivial
    exact hy (by rw [← e.apply_symm_apply y, hx, map_zero])
  have hnt : Nontrivial (Submodule B M₁) := ⟨⟨⊥, ⊤, hbot_ne⟩⟩
  have : IsSimpleOrder (Submodule B M₁) := ⟨fun U => by
    rcases IsSimpleOrder.eq_bot_or_eq_top (U.map e.toLinearMap) with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have : e x ∈ U.map e.toLinearMap := ⟨x, hx, rfl⟩
      rw [hbot] at this
      exact e.injective (this.trans (map_zero e).symm)
    · right
      rw [eq_top_iff]
      intro x _
      have : e x ∈ U.map e.toLinearMap := by rw [htop]; trivial
      rcases this with ⟨u, hu, hux⟩
      exact (e.injective hux) ▸ hu⟩
  exact ⟨⟩

omit [Algebra ℂ B] [Module.Finite ℂ B] in
lemma isSimpleModule_quot_iff_isCoatom {M : Type*} [AddCommGroup M] [Module B M]
    (J : Submodule B M) : IsSimpleModule B (M ⧸ J) ↔ IsCoatom J := by
  constructor
  · intro hS
    refine ⟨?_, fun U hU => ?_⟩
    · intro htop
      obtain ⟨q, hq⟩ := exists_ne_zero_of_isSimple hS
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J q
      apply hq
      rw [Submodule.Quotient.mk_eq_zero, htop]; trivial
    · have hne : U.map J.mkQ ≠ ⊥ := by
        intro hbot
        have hle : U ≤ J := fun x hx => by
          have : J.mkQ x ∈ U.map J.mkQ := ⟨x, hx, rfl⟩
          rw [hbot] at this
          exact (Submodule.Quotient.mk_eq_zero J).mp this
        exact (not_le_of_gt hU) hle
      have htop : U.map J.mkQ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne
      rw [eq_top_iff]
      intro x _
      have : J.mkQ x ∈ U.map J.mkQ := by rw [htop]; trivial
      rcases this with ⟨u, hu, hux⟩
      have hdiff : x - u ∈ J := (Submodule.Quotient.mk_eq_zero J).mp (by
        change J.mkQ (x - u) = 0; rw [map_sub, hux, sub_self])
      have h1 : x = u + (x - u) := by abel
      rw [h1]
      exact U.add_mem hu (hU.le hdiff)
  · rintro ⟨hJne, hJmax⟩
    have hbot_ne : (⊥ : Submodule B (M ⧸ J)) ≠ ⊤ := by
      intro hbt
      apply hJne
      rw [eq_top_iff]
      intro x _
      have : J.mkQ x ∈ (⊥ : Submodule B (M ⧸ J)) := by rw [hbt]; trivial
      exact (Submodule.Quotient.mk_eq_zero J).mp this
    have hnt : Nontrivial (Submodule B (M ⧸ J)) := ⟨⟨⊥, ⊤, hbot_ne⟩⟩
    have : IsSimpleOrder (Submodule B (M ⧸ J)) := ⟨fun U => by
      let V : Submodule B M := U.comap J.mkQ
      have hJV : J ≤ V := fun x hx => by
        change Submodule.Quotient.mk x ∈ U
        rw [(Submodule.Quotient.mk_eq_zero J).mpr hx]
        exact U.zero_mem
      by_cases hVeq : V = J
      · left
        rw [eq_bot_iff]
        intro q hq
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J q
        have hxV : x ∈ V := hq
        rw [hVeq] at hxV
        exact (Submodule.Quotient.mk_eq_zero J).mpr hxV
      · right
        have hVtop : V = ⊤ := hJmax V (lt_of_le_of_ne hJV (Ne.symm hVeq))
        rw [eq_top_iff]
        intro q _
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J q
        have hxV : x ∈ V := by rw [hVtop]; trivial
        exact hxV⟩
    exact ⟨⟩

/-- Fitting's Lemma for a B-linear endomorphism of a finite-dimensional B-module:
for some k >= 1, M = range(f^k) ⊕ ker(f^k) as B-submodules. -/
lemma fitting_decomp (M : ModuleCat.{0} B) [Module.Finite B M] (f : M ⟶ M) :
    ∃ k : ℕ, 1 ≤ k ∧ IsCompl (LinearMap.range (f.hom ^ k)) (LinearMap.ker (f.hom ^ k)) := by
  classical
  let _ := cModOfB M
  have _ := cTowerOfB M
  have _ : Module.Finite ℂ M := cFiniteOfB M
  let r (k : ℕ) : ℕ := Module.finrank ℂ (Submodule.restrictScalars ℂ (LinearMap.range (f.hom ^ k)))
  have hanti : ∀ k : ℕ, r (k + 1) ≤ r k := fun k => by
    apply Submodule.finrank_mono
    intro x hx
    rcases hx with ⟨y, rfl⟩
    exact ⟨f.hom y, by rw [pow_succ]; rfl⟩
  have hstep : ∀ a d : ℕ, r (a + d) ≤ r a := fun a d => by
    induction d with
    | zero => simp
    | succ d ih => exact (hanti (a + d)).trans ih
  have hstab : ∃ k : ℕ, 1 ≤ k ∧ r (k + k) = r k := by
    have hex : ∃ v, ∃ k, 1 ≤ k ∧ r k = v := ⟨r 1, 1, le_refl 1, rfl⟩
    obtain ⟨k, hk1, hkv⟩ := Nat.find_spec hex
    have hmin : ∀ m : ℕ, 1 ≤ m → r k ≤ r m := fun m hm => by
      rw [hkv]; exact Nat.find_min' hex ⟨m, hm, rfl⟩
    exact ⟨k, hk1, le_antisymm (hstep k k) (hmin (k + k) (by omega))⟩
  obtain ⟨k, hk1, hk⟩ := hstab
  refine ⟨k, hk1, ?_⟩
  let g : M →ₗ[B] M := f.hom ^ k
  have hreq : LinearMap.range (g ∘ₗ g) = LinearMap.range g := by
    have hle : Submodule.restrictScalars ℂ (LinearMap.range (g ∘ₗ g)) ≤
        Submodule.restrictScalars ℂ (LinearMap.range g) := fun x ⟨y, hy⟩ => ⟨g y, hy⟩
    have hfin : Module.finrank ℂ (Submodule.restrictScalars ℂ (LinearMap.range (g ∘ₗ g))) =
        Module.finrank ℂ (Submodule.restrictScalars ℂ (LinearMap.range g)) := by
      have hpow : g ∘ₗ g = f.hom ^ (k + k) := by
        show f.hom ^ k * f.hom ^ k = f.hom ^ (k + k)
        rw [← pow_add]
      rw [hpow]
      exact hk
    have hsub := Submodule.eq_of_le_of_finrank_eq hle hfin
    ext x
    exact SetLike.ext_iff.mp hsub x
  have hdisj : Disjoint (LinearMap.range g) (LinearMap.ker g) := by
    rw [Submodule.disjoint_def]
    intro x hxR hxK
    have hx2 : x ∈ LinearMap.range (g ∘ₗ g) := hreq.symm ▸ hxR
    rcases hx2 with ⟨y, hy⟩
    simp only [LinearMap.comp_apply] at hy
    have hkeq : LinearMap.ker (g ∘ₗ g) = LinearMap.ker g := by
      have hle : Submodule.restrictScalars ℂ (LinearMap.ker g) ≤
          Submodule.restrictScalars ℂ (LinearMap.ker (g ∘ₗ g)) := fun z hz => by
        change g (g z) = 0; rw [LinearMap.mem_ker.mp hz, map_zero]
      let gC : M →ₗ[ℂ] M :=
        { toFun := g
          map_add' := map_add g
          map_smul' := fun c z => by
            change g (algebraMap ℂ B c • z) = algebraMap ℂ B c • g z
            exact map_smul g (algebraMap ℂ B c) z }
      have h1 := LinearMap.finrank_range_add_finrank_ker gC
      have h2 := LinearMap.finrank_range_add_finrank_ker (gC ∘ₗ gC)
      have hr1 : Module.finrank ℂ (LinearMap.range (gC ∘ₗ gC)) =
          Module.finrank ℂ (LinearMap.range gC) := by
        have e1 : LinearMap.range (gC ∘ₗ gC) = Submodule.restrictScalars ℂ (LinearMap.range (g ∘ₗ g)) := rfl
        have e2 : LinearMap.range gC = Submodule.restrictScalars ℂ (LinearMap.range g) := rfl
        rw [e1, e2, hreq]
      have hfin : Module.finrank ℂ (Submodule.restrictScalars ℂ (LinearMap.ker g)) =
          Module.finrank ℂ (Submodule.restrictScalars ℂ (LinearMap.ker (g ∘ₗ g))) := by
        have hk1' : LinearMap.ker gC = Submodule.restrictScalars ℂ (LinearMap.ker g) := rfl
        have hk2' : LinearMap.ker (gC ∘ₗ gC) = Submodule.restrictScalars ℂ (LinearMap.ker (g ∘ₗ g)) := rfl
        rw [← hk1', ← hk2']; omega
      have hsub := Submodule.eq_of_le_of_finrank_eq hle hfin
      ext z
      exact (SetLike.ext_iff.mp hsub z).symm
    have hgyK : g y ∈ LinearMap.ker (g ∘ₗ g) := by
      change g (g (g y)) = 0; rw [hy]; exact LinearMap.mem_ker.mp hxK
    rw [hkeq, LinearMap.mem_ker] at hgyK
    rw [← hy]; exact hgyK
  have hcodisj : Codisjoint (LinearMap.range g) (LinearMap.ker g) := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hgx : g x ∈ LinearMap.range (g ∘ₗ g) := hreq.symm ▸ ⟨x, rfl⟩
    rcases hgx with ⟨y, hy⟩
    simp only [LinearMap.comp_apply] at hy
    have h1 : x = g y + (x - g y) := by abel
    rw [h1]
    refine Submodule.add_mem_sup ⟨y, rfl⟩ ?_
    rw [LinearMap.mem_ker, map_sub, hy, sub_self]
  exact ⟨hdisj, hcodisj⟩

/-- Every endomorphism of a finite-dimensional indecomposable B-module is either an
isomorphism or nilpotent. -/
lemma indecomp_end_iso_or_nilp (M : ModuleCat.{0} B) [Module.Finite B M]
    (hM : IsIndecomposable B M) (f : M ⟶ M) :
    IsIso f ∨ ∃ k : ℕ, f.hom ^ k = 0 := by
  obtain ⟨k, hk1, hk⟩ := fitting_decomp M f
  rcases hM.2 _ _ hk with hR | hK
  · right
    refine ⟨k, ?_⟩
    apply LinearMap.ext; intro x
    have : (f.hom ^ k) x ∈ LinearMap.range (f.hom ^ k) := ⟨x, rfl⟩
    rw [hR] at this
    exact this
  · left
    let _ := cModOfB M
    have _ := cTowerOfB M
    have _ : Module.Finite ℂ M := cFiniteOfB M
    have hinj : Function.Injective f := by
      intro x y hxy
      have hsub : f (x - y) = 0 := by rw [map_sub f.hom, hxy, sub_self]
      have hpow : (f.hom ^ k) (x - y) = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [pow_succ]
        change (f.hom ^ m) (f (x - y)) = 0
        rw [hsub, map_zero]
      have hmem : x - y ∈ LinearMap.ker (f.hom ^ k) := hpow
      rw [hK] at hmem
      exact sub_eq_zero.mp hmem
    have hbij : Function.Bijective (toCLinear f) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact (moduleCat_isIso_iff_bijective f).mpr hbij

/-- Locality of End_B(M): if f + g = 𝟙 M then f or g is an isomorphism. -/
lemma indecomp_end_local (M : ModuleCat.{0} B) [Module.Finite B M]
    (hM : IsIndecomposable B M) (f g : M ⟶ M) (hfg : f + g = 𝟙 M) :
    IsIso f ∨ IsIso g := by
  rcases indecomp_end_iso_or_nilp M hM f with hf | ⟨k, hfk⟩
  · exact Or.inl hf
  · right
    let invg : M →ₗ[B] M := ∑ j ∈ Finset.range k, f.hom ^ j
    have hg_eq : g.hom = 1 - f.hom := by
      have : f.hom + g.hom = 1 := congrArg ModuleCat.Hom.hom hfg
      exact eq_sub_of_add_eq' this
    have htele : ∀ m : ℕ, (∑ j ∈ Finset.range m, f.hom ^ j) -
        (∑ j ∈ Finset.range m, f.hom ^ (j + 1)) = 1 - f.hom ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have : (∑ j ∈ Finset.range m, f.hom ^ j) + f.hom ^ m -
            ((∑ j ∈ Finset.range m, f.hom ^ (j + 1)) + f.hom ^ (m + 1)) =
            ((∑ j ∈ Finset.range m, f.hom ^ j) - (∑ j ∈ Finset.range m, f.hom ^ (j + 1))) +
            (f.hom ^ m - f.hom ^ (m + 1)) := by abel
        rw [this, ih]; abel
    have hmul : g.hom * invg = 1 := by
      rw [hg_eq, sub_mul, one_mul, Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.range k, f.hom * f.hom ^ j =
          ∑ j ∈ Finset.range k, f.hom ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ => (pow_succ' f.hom j).symm
      rw [h1, htele k, hfk, sub_zero]
    have hmul' : invg * g.hom = 1 := by
      rw [hg_eq, mul_sub, mul_one, Finset.sum_mul]
      have h1 : ∑ j ∈ Finset.range k, f.hom ^ j * f.hom =
          ∑ j ∈ Finset.range k, f.hom ^ (j + 1) :=
        Finset.sum_congr rfl fun j _ => (pow_succ f.hom j).symm
      rw [h1, htele k, hfk, sub_zero]
    exact ⟨⟨ModuleCat.ofHom invg, by apply ModuleCat.hom_ext; exact hmul',
      by apply ModuleCat.hom_ext; exact hmul⟩⟩

/-- Locality for finite sums: if ∑ i, f i = 𝟙 M then some f i is an isomorphism. -/
lemma indecomp_end_local_sum {ι : Type*} (S : Finset ι) (M : ModuleCat.{0} B)
    [Module.Finite B M] (hM : IsIndecomposable B M) (f : ι → (M ⟶ M))
    (hsum : ∑ i ∈ S, f i = 𝟙 M) : ∃ i ∈ S, IsIso (f i) := by
  classical
  revert f hsum
  induction S using Finset.induction with
  | empty =>
    intro f hsum
    simp only [Finset.sum_empty] at hsum
    obtain ⟨⟨x, y, hxy⟩⟩ := hM.1
    have h0 : (0 : M ⟶ M) x = (𝟙 M : M ⟶ M) x := congrArg (fun u => u x) hsum
    have h0' : (0 : M ⟶ M) y = (𝟙 M : M ⟶ M) y := congrArg (fun u => u y) hsum
    exact (hxy (h0.symm.trans h0')).elim
  | insert a S ha ih =>
    intro f hsum
    rw [Finset.sum_insert ha] at hsum
    rcases indecomp_end_local M hM (f a) (∑ i ∈ S, f i) hsum with hfa | hS
    · exact ⟨a, Finset.mem_insert_self a S, hfa⟩
    · have : IsIso (∑ j ∈ S, f j) := hS
      let g (i : ι) : M ⟶ M := f i ≫ inv (∑ j ∈ S, f j)
      have hgsum : ∑ i ∈ S, g i = 𝟙 M := by
        simp only [g, ← Preadditive.sum_comp, IsIso.hom_inv_id]
      obtain ⟨i, hiS, hgi⟩ := ih g hgsum
      refine ⟨i, Finset.mem_insert_of_mem hiS, ?_⟩
      have hfi : f i = g i ≫ (∑ j ∈ S, f j) := by simp [g]
      rw [hfi]
      exact inferInstance

/-- If M is indecomposable and a retract of a finite direct sum ⨁_j R j of indecomposables,
then M ≅ R j for some j. -/
lemma indecomp_iso_of_retract_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ModuleCat.{0} B) [Module.Finite B M]
    (hM : IsIndecomposable B M) (R : ι → ModuleCat.{0} B)
    (hR : ∀ j, IsIndecomposable B (R j))
    (ιMap : M ⟶ ModuleCat.of B (∀ j : ι, R j))
    (πMap : ModuleCat.of B (∀ j : ι, R j) ⟶ M) (hιπ : ιMap ≫ πMap = 𝟙 M) :
    ∃ j : ι, Nonempty (M ≅ R j) := by
  let proj (j : ι) : ModuleCat.of B (∀ k : ι, R k) ⟶ R j :=
    ModuleCat.ofHom (LinearMap.proj j)
  let incl (j : ι) : R j ⟶ ModuleCat.of B (∀ k : ι, R k) :=
    ModuleCat.ofHom (LinearMap.single B (fun k => (R k : Type)) j)
  have hsum : ∑ j : ι, (ιMap ≫ proj j) ≫ (incl j ≫ πMap) = 𝟙 M := by
    rw [← hιπ]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have hdecomp : ιMap x = ∑ j : ι, incl j (proj j (ιMap x)) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl, proj]
      · intro j _ hjk; simp [incl, LinearMap.single_apply, Ne.symm hjk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    conv_rhs => rw [hdecomp, map_sum πMap.hom]
  obtain ⟨j, _, hiso⟩ := indecomp_end_local_sum Finset.univ M hM
    (fun j => (ιMap ≫ proj j) ≫ (incl j ≫ πMap)) hsum
  refine ⟨j, ⟨?_⟩⟩
  let a : M ⟶ R j := ιMap ≫ proj j
  let c : M ⟶ M := a ≫ (incl j ≫ πMap)
  have : IsIso c := hiso
  let b : R j ⟶ M := (incl j ≫ πMap) ≫ inv c
  have hab : a ≫ b = 𝟙 M := by
    show a ≫ ((incl j ≫ πMap) ≫ inv c) = 𝟙 M
    rw [← Category.assoc]
    exact IsIso.hom_inv_id c
  let e : R j ⟶ R j := b ≫ a
  have he2 : e ≫ e = e := by
    simp only [e, Category.assoc]
    rw [← Category.assoc a b, hab, Category.id_comp]
  have hcompl : IsCompl (LinearMap.range e.hom) (LinearMap.ker e.hom) := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x ⟨y, hy⟩ hxK
      have heeq : e (e y) = e y := congrArg (fun u => u y) he2
      rw [← hy, ← heeq, hy]
      exact LinearMap.mem_ker.mp hxK
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have h1 : x = e x + (x - e x) := by abel
      rw [h1]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub e.hom]
      have heeq : e (e x) = e x := congrArg (fun u => u x) he2
      exact sub_eq_zero.mpr heeq.symm
  have hba : b ≫ a = 𝟙 (R j) := by
    rcases (hR j).2 _ _ hcompl with hrange | hker
    · exfalso
      obtain ⟨⟨x, y, hxy⟩⟩ := hM.1
      have ha_zero : ∀ z : M, a z = 0 := fun z => by
        have h1 : a z = e (a z) := by
          have hba_eq : a ≫ (b ≫ a) = a := by rw [← Category.assoc, hab, Category.id_comp]
          exact (congrArg (fun u => u z) hba_eq).symm
        have hmem : e (a z) ∈ LinearMap.range e.hom := ⟨a z, rfl⟩
        rw [hrange] at hmem
        exact h1.trans hmem
      have hx : b (a x) = b (a y) := by rw [ha_zero x, ha_zero y]
      have hbx : b (a x) = x := congrArg (fun u => u x) hab
      have hby : b (a y) = y := congrArg (fun u => u y) hab
      exact hxy (hbx.symm.trans (hx.trans hby))
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have hmem : x - e x ∈ LinearMap.ker e.hom := by
        rw [LinearMap.mem_ker, map_sub e.hom]
        exact sub_eq_zero.mpr (congrArg (fun u => u x) he2).symm
      rw [hker] at hmem
      exact (sub_eq_zero.mp hmem).symm
  exact ⟨a, b, hab, hba⟩

/-- Every finite-dimensional projective B-module decomposes as a finite product of
indecomposable f.g. projective B-modules (by strong induction on C-dimension). -/
lemma exists_decomp_indecomp_proj (P : ModuleCat.{0} B) [Projective P] [Module.Finite B P] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (R : ι → ModuleCat.{0} B),
      (∀ j, Projective (R j) ∧ Module.Finite B (R j) ∧ IsIndecomposable B (R j)) ∧
      Nonempty (P ≅ ModuleCat.of B (∀ j : ι, R j)) := by
  let _ := cModOfB P
  have _ := cTowerOfB P
  have _ : Module.Finite ℂ P := cFiniteOfB P
  suffices h : ∀ d : ℕ, ∀ (P : ModuleCat.{0} B) [Projective P] [Module.Finite B P],
      (let _ := cModOfB P; Module.finrank ℂ P) = d →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (R : ι → ModuleCat.{0} B),
        (∀ j, Projective (R j) ∧ Module.Finite B (R j) ∧ IsIndecomposable B (R j)) ∧
        Nonempty (P ≅ ModuleCat.of B (∀ j : ι, R j)) from
    h _ P rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P _ _ hd
    let _ := cModOfB P
    have _ := cTowerOfB P
    have _ : Module.Finite ℂ P := cFiniteOfB P
    by_cases htriv : Subsingleton P
    · refine ⟨Empty, inferInstance, inferInstance, Empty.elim, fun j => j.elim, ⟨?_⟩⟩
      exact
        { hom := ModuleCat.ofHom 0
          inv := ModuleCat.ofHom 0
          hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
          inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext j; exact j.elim }
    · have hnt : Nontrivial P := not_subsingleton_iff_nontrivial.mp htriv
      by_cases hind : IsIndecomposable B P
      · refine ⟨Unit, inferInstance, inferInstance, fun _ => P, fun _ => ⟨inferInstance, inferInstance, hind⟩, ⟨?_⟩⟩
        exact
          { hom := ModuleCat.ofHom
              { toFun := fun x _ => x
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            inv := ModuleCat.ofHom
              { toFun := fun v => v ()
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
            inv_hom_id := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
              funext j; cases j; rfl }
      · unfold IsIndecomposable at hind
        push Not at hind
        obtain ⟨U, V, hUV, hU0, hV0⟩ := hind hnt
        let eProd : (U × V) ≃ₗ[B] P := Submodule.prodEquivOfIsCompl U V hUV
        let PU : ModuleCat.{0} B := ModuleCat.of B U
        let PV : ModuleCat.{0} B := ModuleCat.of B V
        have hprojU : Projective PU := by
          let inclU : PU ⟶ P := ModuleCat.ofHom U.subtype
          let retrU : P ⟶ PU := ModuleCat.ofHom (LinearMap.fst B U V ∘ₗ eProd.symm.toLinearMap)
          have hsec : inclU ≫ retrU = 𝟙 PU := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
            have hp : eProd.symm u.1 = (u, 0) := by
              apply eProd.injective
              rw [LinearEquiv.apply_symm_apply]
              change u.1 = u.1 + 0; rw [add_zero]
            change (LinearMap.fst B U V) (eProd.symm u.1) = u
            rw [hp]; rfl
          constructor
          intro E X f e he
          refine ⟨inclU ≫ Projective.factorThru (retrU ≫ f) e, ?_⟩
          rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hsec, Category.id_comp]
        have hprojV : Projective PV := by
          let inclV : PV ⟶ P := ModuleCat.ofHom V.subtype
          let retrV : P ⟶ PV := ModuleCat.ofHom (LinearMap.snd B U V ∘ₗ eProd.symm.toLinearMap)
          have hsec : inclV ≫ retrV = 𝟙 PV := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
            have hp : eProd.symm v.1 = (0, v) := by
              apply eProd.injective
              rw [LinearEquiv.apply_symm_apply]
              change v.1 = 0 + v.1; rw [zero_add]
            change (LinearMap.snd B U V) (eProd.symm v.1) = v
            rw [hp]; rfl
          constructor
          intro E X f e he
          refine ⟨inclV ≫ Projective.factorThru (retrV ≫ f) e, ?_⟩
          rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hsec, Category.id_comp]
        have hfinU : Module.Finite B PU :=
          Module.Finite.of_surjective (LinearMap.fst B U V ∘ₗ eProd.symm.toLinearMap) (fun u =>
            ⟨eProd (u, 0), by simp⟩)
        have hfinV : Module.Finite B PV :=
          Module.Finite.of_surjective (LinearMap.snd B U V ∘ₗ eProd.symm.toLinearMap) (fun v =>
            ⟨eProd (0, v), by simp⟩)
        have hsum_dim : (let _ := cModOfB PU; Module.finrank ℂ PU) +
            (let _ := cModOfB PV; Module.finrank ℂ PV) = d := by
          let _ := cModOfB PU
          let _ := cModOfB PV
          have _ := cTowerOfB PU
          have _ := cTowerOfB PV
          have _ : Module.Finite ℂ PU := cFiniteOfB PU
          have _ : Module.Finite ℂ PV := cFiniteOfB PV
          let eC : (PU × PV) ≃ₗ[ℂ] P :=
            { toFun := eProd
              invFun := eProd.symm
              left_inv := eProd.left_inv
              right_inv := eProd.right_inv
              map_add' := map_add eProd
              map_smul' := fun c p => by
                change eProd (algebraMap ℂ B c • p) = algebraMap ℂ B c • eProd p
                exact map_smul eProd (algebraMap ℂ B c) p }
          rw [← Module.finrank_prod, eC.finrank_eq, hd]
        have hUpos : 0 < (let _ := cModOfB PU; Module.finrank ℂ PU) := by
          let _ := cModOfB PU
          have _ : Module.Finite ℂ PU := cFiniteOfB PU
          have hntU : Nontrivial PU := by
            have : ∃ u : P, u ∈ U ∧ u ≠ 0 := by
              by_contra h
              push Not at h
              exact hU0 (eq_bot_iff.mpr fun u hu => h u hu)
            obtain ⟨u, hu, hu0⟩ := this
            exact ⟨⟨0, ⟨u, hu⟩, fun h => hu0 (congrArg Subtype.val h).symm⟩⟩
          exact Module.finrank_pos
        have hVpos : 0 < (let _ := cModOfB PV; Module.finrank ℂ PV) := by
          let _ := cModOfB PV
          have _ : Module.Finite ℂ PV := cFiniteOfB PV
          have hntV : Nontrivial PV := by
            have : ∃ v : P, v ∈ V ∧ v ≠ 0 := by
              by_contra h
              push Not at h
              exact hV0 (eq_bot_iff.mpr fun v hv => h v hv)
            obtain ⟨v, hv, hv0⟩ := this
            exact ⟨⟨0, ⟨v, hv⟩, fun h => hv0 (congrArg Subtype.val h).symm⟩⟩
          exact Module.finrank_pos
        obtain ⟨ι₁, _, _, R₁, hR₁, ⟨e₁⟩⟩ := ih _ (by omega) PU rfl
        obtain ⟨ι₂, _, _, R₂, hR₂, ⟨e₂⟩⟩ := ih _ (by omega) PV rfl
        let R : ι₁ ⊕ ι₂ → ModuleCat.{0} B := Sum.elim R₁ R₂
        refine ⟨ι₁ ⊕ ι₂, inferInstance, inferInstance, R, fun j => ?_, ⟨?_⟩⟩
        · rcases j with j₁ | j₂
          · exact hR₁ j₁
          · exact hR₂ j₂
        · let eProdMod : P ≅ ModuleCat.of B (PU × PV) :=
            { hom := ModuleCat.ofHom eProd.symm.toLinearMap
              inv := ModuleCat.ofHom eProd.toLinearMap
              hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact eProd.apply_symm_apply x
              inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact eProd.symm_apply_apply x }
          let ePi : ModuleCat.of B (PU × PV) ≅ ModuleCat.of B (∀ j : ι₁ ⊕ ι₂, R j) :=
            { hom := ModuleCat.ofHom
                { toFun := fun p j =>
                    match j with
                    | Sum.inl j₁ => e₁.hom p.1 j₁
                    | Sum.inr j₂ => e₂.hom p.2 j₂
                  map_add' := fun p q => by
                    funext j
                    rcases j with j₁ | j₂
                    · exact congrFun (map_add e₁.hom.hom p.1 q.1) j₁
                    · exact congrFun (map_add e₂.hom.hom p.2 q.2) j₂
                  map_smul' := fun a p => by
                    funext j
                    rcases j with j₁ | j₂
                    · exact congrFun (map_smul e₁.hom.hom a p.1) j₁
                    · exact congrFun (map_smul e₂.hom.hom a p.2) j₂ }
              inv := ModuleCat.ofHom
                { toFun := fun v => (e₁.inv (fun j₁ => v (Sum.inl j₁)), e₂.inv (fun j₂ => v (Sum.inr j₂)))
                  map_add' := fun v w => by
                    apply Prod.ext
                    · exact map_add e₁.inv.hom (fun j₁ => v (Sum.inl j₁)) (fun j₁ => w (Sum.inl j₁))
                    · exact map_add e₂.inv.hom (fun j₂ => v (Sum.inr j₂)) (fun j₂ => w (Sum.inr j₂))
                  map_smul' := fun a v => by
                    apply Prod.ext
                    · exact map_smul e₁.inv.hom a (fun j₁ => v (Sum.inl j₁))
                    · exact map_smul e₂.inv.hom a (fun j₂ => v (Sum.inr j₂)) }
              hom_inv_id := by
                apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
                apply Prod.ext
                · exact congrArg (fun u => u p.1) e₁.hom_inv_id
                · exact congrArg (fun u => u p.2) e₂.hom_inv_id
              inv_hom_id := by
                apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
                funext j
                rcases j with j₁ | j₂
                · exact congrFun (congrArg (fun u => u (fun k => v (Sum.inl k))) e₁.inv_hom_id) j₁
                · exact congrFun (congrArg (fun u => u (fun k => v (Sum.inr k))) e₂.inv_hom_id) j₂ }
          exact eProdMod ≪≫ ePi

/-- Complete finite list of pairwise non-isomorphic indecomposable f.g. projective B-modules,
together with their simple tops S_r satisfying finrank_C Hom_B(Q_r, S_s) = delta_{r,s}. -/
structure IndecompProjData (B : Type) [Ring B] [Algebra ℂ B] [Module.Finite ℂ B] where
  n : ℕ
  Q : Fin n → ModuleCat.{0} B
  S : Fin n → ModuleCat.{0} B
  Q_proj : ∀ r, Projective (Q r)
  Q_fin : ∀ r, Module.Finite B (Q r)
  Q_ind : ∀ r, IsIndecomposable B (Q r)
  Q_retract_B : ∀ r, ∃ (ι : Q r ⟶ ModuleCat.of B B) (π : ModuleCat.of B B ⟶ Q r), ι ≫ π = 𝟙 (Q r)
  Q_pairwise : ∀ r s, Nonempty (Q r ≅ Q s) → r = s
  Q_complete : ∀ (P : ModuleCat.{0} B) [Projective P] [Module.Finite B P],
    IsIndecomposable B P → ∃ r : Fin n, Nonempty (P ≅ Q r)
  S_simple : ∀ r, IsSimpleModule B (S r)
  finrank_Q_S : ∀ r s, Module.finrank ℂ (Q r ⟶ S s) = if r = s then 1 else 0

/-- Schur's lemma over C: any simple finite-dimensional B-module has 1-dimensional End_B(S). -/
lemma schur_finrank_end_simple (S : ModuleCat.{0} B) [hS : IsSimpleModule B S] :
    Module.finrank ℂ (S ⟶ S) = 1 := by
  let _ := cModOfB S
  have _ := cTowerOfB S
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_isSimple hS
  let surjB : B →ₗ[B] S :=
    { toFun := fun b => b • x₀
      map_add' := fun a b => add_smul a b x₀
      map_smul' := fun a b => mul_smul a b x₀ }
  have hsurj : Function.Surjective surjB := by
    rw [← LinearMap.range_eq_top]
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range surjB) with hbot | htop
    · exfalso
      have hmem : x₀ ∈ LinearMap.range surjB := ⟨1, by simp [surjB]⟩
      rw [hbot] at hmem
      exact hx₀ hmem
    · exact htop
  have _ : Module.Finite B S := Module.Finite.of_surjective surjB hsurj
  have _ : Module.Finite ℂ S := cFiniteOfB S
  have _ : Nontrivial S := ⟨⟨x₀, 0, hx₀⟩⟩
  let e : ℂ ≃ₗ[ℂ] (S ⟶ S) :=
    LinearEquiv.ofBijective
      { toFun := fun c => c • 𝟙 S
        map_add' := fun c d => add_smul c d (𝟙 S)
        map_smul' := fun c d => mul_smul c d (𝟙 S) }
      ⟨fun c d h => by
         have hx := congrArg (fun f : S ⟶ S => f x₀) h
         have hsub : (c - d) • x₀ = 0 := by
           rw [sub_smul, sub_eq_zero]
           exact hx
         rcases smul_eq_zero.mp hsub with hcd | hx0
         · exact sub_eq_zero.mp hcd
         · exact (hx₀ hx0).elim,
       fun f => by
         obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toCLinear f)
         have hne : LinearMap.ker (f.hom - (c • 𝟙 S).hom) ≠ ⊥ := by
           intro hbot
           have heig : Module.End.eigenspace (toCLinear f) c ≠ ⊥ := hc
           apply heig
           rw [eq_bot_iff]
           intro v hv
           rw [Module.End.mem_eigenspace_iff] at hv
           have hvmem : v ∈ LinearMap.ker (f.hom - (c • 𝟙 S).hom) := by
             rw [LinearMap.mem_ker, LinearMap.sub_apply]
             exact sub_eq_zero.mpr hv
           rw [hbot] at hvmem
           exact hvmem
         have htop : LinearMap.ker (f.hom - (c • 𝟙 S).hom) = ⊤ :=
           (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left hne
         refine ⟨c, ?_⟩
         apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
         have hv : v ∈ LinearMap.ker (f.hom - (c • 𝟙 S).hom) := by rw [htop]; trivial
         rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
         exact hv.symm⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Every indecomposable f.g. projective B-module Q has a unique maximal proper submodule
(containing all proper submodules), hence a unique simple quotient S_Q. -/
lemma exists_unique_max_submodule (Q : ModuleCat.{0} B) [Projective Q] [Module.Finite B Q]
    (hQ : IsIndecomposable B Q) :
    ∃ J : Submodule B Q, J ≠ ⊤ ∧ (∀ U : Submodule B Q, U ≠ ⊤ → U ≤ J) := by
  classical
  let _ := cModOfB Q
  have _ := cTowerOfB Q
  have _ : Module.Finite ℂ Q := cFiniteOfB Q
  have hprop_sup : ∀ U V : Submodule B Q, U ≠ ⊤ → V ≠ ⊤ → U ⊔ V ≠ ⊤ := by
    intro U V hU hV hUV
    let sumMap : ModuleCat.of B (U × V) ⟶ Q := ModuleCat.ofHom
      { toFun := fun p => p.1.1 + p.2.1
        map_add' := fun p q => by simp; abel
        map_smul' := fun a p => by simp [smul_add] }
    have hepi : Epi sumMap := by
      rw [ModuleCat.epi_iff_surjective]
      intro x
      have hx : x ∈ U ⊔ V := by rw [hUV]; trivial
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩
    let s : Q ⟶ ModuleCat.of B (U × V) := Projective.factorThru (𝟙 Q) sumMap
    have hs : s ≫ sumMap = 𝟙 Q := Projective.factorThru_comp _ _
    let f : Q ⟶ Q := s ≫ ModuleCat.ofHom (U.subtype ∘ₗ LinearMap.fst B U V)
    let g : Q ⟶ Q := s ≫ ModuleCat.ofHom (V.subtype ∘ₗ LinearMap.snd B U V)
    have hfg : f + g = 𝟙 Q := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact congrArg (fun u => u x) hs
    rcases indecomp_end_local Q hQ f g hfg with hf | hg
    · apply hU
      rw [eq_top_iff]
      intro x _
      have hsurj := ((moduleCat_isIso_iff_bijective f).mp hf).2
      obtain ⟨y, hy⟩ := hsurj x
      rw [← hy]
      exact (s y).1.2
    · apply hV
      rw [eq_top_iff]
      intro x _
      have hsurj := ((moduleCat_isIso_iff_bijective g).mp hg).2
      obtain ⟨y, hy⟩ := hsurj x
      rw [← hy]
      exact (s y).2.2
  have hex : ∃ d : ℕ, ∃ J : Submodule B Q, J ≠ ⊤ ∧
      Module.finrank ℂ (Submodule.restrictScalars ℂ J) = Module.finrank ℂ Q - d := by
    refine ⟨Module.finrank ℂ Q, ⊥, ?_, ?_⟩
    · intro hbot
      obtain ⟨⟨x, y, hxy⟩⟩ := hQ.1
      have hx : x ∈ (⊥ : Submodule B Q) := by rw [hbot]; trivial
      have hy : y ∈ (⊥ : Submodule B Q) := by rw [hbot]; trivial
      exact hxy (hx.trans hy.symm)
    · have : Subsingleton (Submodule.restrictScalars ℂ (⊥ : Submodule B Q)) :=
        ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
      rw [Module.finrank_zero_of_subsingleton, Nat.sub_self]
  let d0 := Nat.find hex
  obtain ⟨J, hJne, hJdim⟩ := Nat.find_spec hex
  refine ⟨J, hJne, fun U hUne => ?_⟩
  have hJU : J ⊔ U ≠ ⊤ := hprop_sup J U hJne hUne
  have hle : Submodule.restrictScalars ℂ J ≤ Submodule.restrictScalars ℂ (J ⊔ U) :=
    fun x hx => Submodule.mem_sup_left hx
  have hdim_le : Module.finrank ℂ (Submodule.restrictScalars ℂ (J ⊔ U)) ≤
      Module.finrank ℂ (Submodule.restrictScalars ℂ J) := by
    have hleQ : Module.finrank ℂ (Submodule.restrictScalars ℂ (J ⊔ U)) ≤ Module.finrank ℂ Q :=
      Submodule.finrank_le _
    have hd_min : d0 ≤ Module.finrank ℂ Q - Module.finrank ℂ (Submodule.restrictScalars ℂ (J ⊔ U)) :=
      Nat.find_min' hex ⟨J ⊔ U, hJU, by omega⟩
    omega
  have hdim_eq : Module.finrank ℂ (Submodule.restrictScalars ℂ J) =
      Module.finrank ℂ (Submodule.restrictScalars ℂ (J ⊔ U)) :=
    le_antisymm (Submodule.finrank_mono hle) hdim_le
  have heqC := Submodule.eq_of_le_of_finrank_eq hle hdim_eq
  intro x hx
  have hx' : x ∈ Submodule.restrictScalars ℂ (J ⊔ U) := Submodule.mem_sup_right hx
  rw [← heqC] at hx'
  exact hx'

/-- Existence of IndecompProjData B for any finite-dimensional ℂ-algebra B. -/
lemma exists_indecompProjData : Nonempty (IndecompProjData B) := by
  classical
  obtain ⟨ι, _, _, R, hR, ⟨eB⟩⟩ := exists_decomp_indecomp_proj (ModuleCat.of B B)
  let eIdx : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let rep (j : ι) : ℕ := Nat.find (⟨(eIdx j).1, ⟨j, rfl, ⟨Iso.refl _⟩⟩⟩ :
    ∃ k : ℕ, ∃ j' : ι, (eIdx j').1 = k ∧ Nonempty (R j ≅ R j'))
  let S_idx : Finset ι := Finset.univ.filter (fun j => rep j = (eIdx j).1)
  let eFin : Fin S_idx.card ≃ S_idx := (Fintype.equivFinOfCardEq (Fintype.card_coe S_idx)).symm
  let Q (r : Fin S_idx.card) : ModuleCat.{0} B := R (eFin r).1
  have hQproj : ∀ r, Projective (Q r) := fun r => (hR (eFin r).1).1
  have hQfin : ∀ r, Module.Finite B (Q r) := fun r => (hR (eFin r).1).2.1
  have hQind : ∀ r, IsIndecomposable B (Q r) := fun r => (hR (eFin r).1).2.2
  have hQret : ∀ r, ∃ (ιM : Q r ⟶ ModuleCat.of B B) (πM : ModuleCat.of B B ⟶ Q r), ιM ≫ πM = 𝟙 (Q r) := fun r => by
    let j := (eFin r).1
    let incl : R j ⟶ ModuleCat.of B (∀ k : ι, R k) :=
      ModuleCat.ofHom (LinearMap.single B (fun k => (R k : Type)) j)
    let proj : ModuleCat.of B (∀ k : ι, R k) ⟶ R j := ModuleCat.ofHom (LinearMap.proj j)
    refine ⟨incl ≫ eB.inv, eB.hom ≫ proj, ?_⟩
    rw [Category.assoc, ← Category.assoc eB.inv, eB.inv_hom_id, Category.id_comp]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    simp [incl, proj]
  have hQpair : ∀ r s, Nonempty (Q r ≅ Q s) → r = s := fun r s ⟨eIso⟩ => by
    have hr : rep (eFin r).1 = (eIdx (eFin r).1).1 := (Finset.mem_filter.mp (eFin r).2).2
    have hs : rep (eFin s).1 = (eIdx (eFin s).1).1 := (Finset.mem_filter.mp (eFin s).2).2
    have hle1 : rep (eFin r).1 ≤ (eIdx (eFin s).1).1 := Nat.find_min' _ ⟨(eFin s).1, rfl, ⟨eIso⟩⟩
    have hle2 : rep (eFin s).1 ≤ (eIdx (eFin r).1).1 := Nat.find_min' _ ⟨(eFin r).1, rfl, ⟨eIso.symm⟩⟩
    have hval : (eFin r).1 = (eFin s).1 := eIdx.injective (Fin.ext (by omega))
    exact eFin.injective (Subtype.ext hval)
  have hQcomp : ∀ (P : ModuleCat.{0} B) [Projective P] [Module.Finite B P],
      IsIndecomposable B P → ∃ r : Fin S_idx.card, Nonempty (P ≅ Q r) := by
    intro P _ _ hPind
    obtain ⟨T, hT⟩ := Module.finite_def.mp ‹Module.Finite B P›
    let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
    let πT : ModuleCat.of B (Fin T.card → B) ⟶ P := ModuleCat.ofHom
      { toFun := fun v => ∑ t : Fin T.card, v t • (eT t : P)
        map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
    have hπT : Epi πT := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      have hy : y ∈ Submodule.span B (T : Set P) := by rw [hT]; trivial
      refine Submodule.span_induction (p := fun z _ => ∃ v : Fin T.card → B, πT v = z)
        (fun z hz => by
          refine ⟨fun t => if t = eT.symm ⟨z, hz⟩ then 1 else 0, ?_⟩
          change ∑ t : Fin T.card, (if t = eT.symm ⟨z, hz⟩ then (1 : B) else 0) • (eT t : P) = z
          rw [Finset.sum_eq_single (eT.symm ⟨z, hz⟩)]
          · simp
          · intro t _ ht; simp [ht]
          · intro h; exact (h (Finset.mem_univ _)).elim)
        ⟨0, map_zero πT.hom⟩
        (fun _ _ _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ => ⟨v₁ + v₂, by rw [map_add πT.hom, h₁, h₂]⟩)
        (fun a _ _ ⟨v, hv⟩ => ⟨a • v, by rw [map_smul πT.hom, hv]⟩)
        hy
    let ιT : P ⟶ ModuleCat.of B (Fin T.card → B) := Projective.factorThru (𝟙 P) πT
    have hιTπT : ιT ≫ πT = 𝟙 P := Projective.factorThru_comp _ _
    let Rbig (p : Fin T.card × ι) : ModuleCat.{0} B := R p.2
    let eBig : ModuleCat.of B (Fin T.card → B) ≅ ModuleCat.of B (∀ p : Fin T.card × ι, Rbig p) :=
      { hom := ModuleCat.ofHom
          { toFun := fun v p => eB.hom (v p.1) p.2
            map_add' := fun _ _ => by funext p; exact congrFun (map_add eB.hom.hom _ _) p.2
            map_smul' := fun _ _ => by funext p; exact congrFun (map_smul eB.hom.hom _ _) p.2 }
        inv := ModuleCat.ofHom
          { toFun := fun w t => eB.inv (fun j => w (t, j))
            map_add' := fun w₁ w₂ => by
              funext t
              exact map_add eB.inv.hom (fun j => w₁ (t, j)) (fun j => w₂ (t, j))
            map_smul' := fun a w => by
              funext t
              exact map_smul eB.inv.hom a (fun j => w (t, j)) }
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext t
          exact congrArg (fun u => u (v t)) eB.hom_inv_id
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro w; funext p
          exact congrFun (congrArg (fun u => u (fun j => w (p.1, j))) eB.inv_hom_id) p.2 }
    obtain ⟨p, ⟨ePp⟩⟩ := indecomp_iso_of_retract_pi P hPind Rbig (fun p => (hR p.2).2.2)
      (ιT ≫ eBig.hom) (eBig.inv ≫ πT)
      (by rw [Category.assoc, ← Category.assoc eBig.hom, eBig.hom_inv_id, Category.id_comp, hιTπT])
    let j := p.2
    have hspec := Nat.find_spec (⟨(eIdx j).1, ⟨j, rfl, ⟨Iso.refl _⟩⟩⟩ :
      ∃ k' : ℕ, ∃ j' : ι, (eIdx j').1 = k' ∧ Nonempty (R j ≅ R j'))
    obtain ⟨j', hj'val, ⟨eIso⟩⟩ := hspec
    have hj'eq : (eIdx j').1 = rep j := hj'val
    have hj'mem : j' ∈ S_idx := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j', ?_⟩
      have hle1 : rep j' ≤ (eIdx j').1 := Nat.find_min' _ ⟨j', rfl, ⟨Iso.refl _⟩⟩
      have hspec' := Nat.find_spec (⟨(eIdx j').1, ⟨j', rfl, ⟨Iso.refl _⟩⟩⟩ :
        ∃ k' : ℕ, ∃ j'' : ι, (eIdx j'').1 = k' ∧ Nonempty (R j' ≅ R j''))
      obtain ⟨j'', hj''val, ⟨eIso'⟩⟩ := hspec'
      have hj''eq : (eIdx j'').1 = rep j' := hj''val
      have hle2 : rep j ≤ rep j' := by
        rw [← hj''eq]
        exact Nat.find_min' _ ⟨j'', rfl, ⟨eIso ≪≫ eIso'⟩⟩
      omega
    exact ⟨eFin.symm ⟨j', hj'mem⟩, ⟨ePp ≪≫ eIso ≪≫ eqToIso (by simp [Q])⟩⟩
  let J (r : Fin S_idx.card) : Submodule B (Q r) :=
    (exists_unique_max_submodule (Q r) (hQind r)).choose
  have hJne : ∀ r, J r ≠ ⊤ := fun r => (exists_unique_max_submodule (Q r) (hQind r)).choose_spec.1
  have hJmax : ∀ r (U : Submodule B (Q r)), U ≠ ⊤ → U ≤ J r :=
    fun r => (exists_unique_max_submodule (Q r) (hQind r)).choose_spec.2
  let S (r : Fin S_idx.card) : ModuleCat.{0} B := ModuleCat.of B ((Q r) ⧸ J r)
  have hSsimp : ∀ r, IsSimpleModule B (S r) := fun r => by
    have hcoat : IsCoatom (J r) := ⟨hJne r, fun U hU => by
      by_contra hne
      exact (not_le_of_gt hU) (hJmax r U hne)⟩
    exact (isSimpleModule_quot_iff_isCoatom (J r)).mpr hcoat
  have hfinQS : ∀ r s, Module.finrank ℂ (Q r ⟶ S s) = if r = s then 1 else 0 := fun r s => by
    have : Projective (Q r) := hQproj r
    have : Projective (Q s) := hQproj s
    have : Module.Finite B (Q r) := hQfin r
    have : Module.Finite B (Q s) := hQfin s
    have : IsSimpleModule B (S s) := hSsimp s
    let _ := cModOfB (Q r)
    have _ := cTowerOfB (Q r)
    have _ : Module.Finite ℂ (Q r) := cFiniteOfB (Q r)
    let _ := cModOfB (Q s)
    have _ := cTowerOfB (Q s)
    have _ : Module.Finite ℂ (Q s) := cFiniteOfB (Q s)
    let πs : Q s ⟶ S s := ModuleCat.ofHom (J s).mkQ
    have hπs : Epi πs := (ModuleCat.epi_iff_surjective πs).mpr (Submodule.mkQ_surjective (J s))
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      let eHom : (S r ⟶ S r) ≃ₗ[ℂ] (Q r ⟶ S r) :=
        LinearEquiv.ofBijective
          { toFun := fun u => πs ≫ u
            map_add' := fun u₁ u₂ => by simp
            map_smul' := fun c u => by simp }
          ⟨fun u₁ u₂ h => (cancel_epi πs).mp h,
           fun f => by
             by_cases hf0 : f = 0
             · exact ⟨0, by simp [hf0]⟩
             · have hker_ne : LinearMap.ker f.hom ≠ ⊤ := by
                 intro htop
                 apply hf0
                 apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                 have : x ∈ LinearMap.ker f.hom := by rw [htop]; trivial
                 exact this
               have hJle : J r ≤ LinearMap.ker f.hom := by
                 have hkle : LinearMap.ker f.hom ≤ J r := hJmax r _ hker_ne
                 have hsurj : Function.Surjective f.hom := by
                   rw [← LinearMap.range_eq_top]
                   refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f.hom)).resolve_left ?_
                   intro hbot
                   apply hf0
                   apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                   have : f.hom x ∈ LinearMap.range f.hom := ⟨x, rfl⟩
                   rw [hbot] at this; exact this
                 have hquot_simp : IsSimpleModule B (Q r ⧸ LinearMap.ker f.hom) :=
                   isSimpleModule_of_equiv (LinearMap.quotKerEquivOfSurjective f.hom hsurj) (hSsimp r)
                 have hcoat := (isSimpleModule_quot_iff_isCoatom (LinearMap.ker f.hom)).mp hquot_simp
                 by_contra hnot
                 have hlt : LinearMap.ker f.hom < J r := lt_of_le_of_ne hkle (fun heq => hnot heq.ge)
                 exact hJne r (hcoat.2 (J r) hlt)
               refine ⟨ModuleCat.ofHom (Submodule.liftQ (J r) f.hom hJle), ?_⟩
               apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
               rfl⟩
      rw [← eHom.finrank_eq]
      exact schur_finrank_end_simple (S r)
    · rw [if_neg hrs]
      have hsub : Subsingleton (Q r ⟶ S s) := by
        apply subsingleton_of_forall_eq 0
        intro f
        by_contra hf0
        have hsurj : Epi f := by
          rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top]
          refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f.hom)).resolve_left ?_
          intro hbot
          apply hf0
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          have : f.hom x ∈ LinearMap.range f.hom := ⟨x, rfl⟩
          rw [hbot] at this; exact this
        let g : Q r ⟶ Q s := Projective.factorThru f πs
        have hg : g ≫ πs = f := Projective.factorThru_comp f πs
        let h : Q s ⟶ Q r := Projective.factorThru πs f
        have hh : h ≫ f = πs := Projective.factorThru_comp πs f
        have hgh_surj : Function.Surjective (g ≫ h).hom := by
          rw [← LinearMap.range_eq_top]
          by_contra hne
          have hle : LinearMap.range (g ≫ h).hom ≤ J r := hJmax r _ hne
          have hker_ne : LinearMap.ker f.hom ≠ ⊤ := by
            intro htop
            apply hf0; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            have : x ∈ LinearMap.ker f.hom := by rw [htop]; trivial
            exact this
          have hsurjf : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hsurj
          have hcoat := (isSimpleModule_quot_iff_isCoatom (LinearMap.ker f.hom)).mp
            (isSimpleModule_of_equiv (LinearMap.quotKerEquivOfSurjective f.hom hsurjf) (hSsimp s))
          have hker_eq : LinearMap.ker f.hom = J r := by
            have hle' := hJmax r _ hker_ne
            by_contra hne'
            exact hJne r (hcoat.2 (J r) (lt_of_le_of_ne hle' hne'))
          have hcomp : (g ≫ h) ≫ f = f := by rw [Category.assoc, hh, hg]
          apply hf0
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          have hmem : (g ≫ h) x ∈ LinearMap.ker f.hom := hker_eq.symm ▸ hle ⟨x, rfl⟩
          have heq := congrArg (fun u => u x) hcomp
          exact heq.symm.trans hmem
        have hhg_surj : Function.Surjective (h ≫ g).hom := by
          rw [← LinearMap.range_eq_top]
          by_contra hne
          have hle : LinearMap.range (h ≫ g).hom ≤ J s := hJmax s _ hne
          have hcomp : (h ≫ g) ≫ πs = πs := by rw [Category.assoc, hg, hh]
          have hπ0 : πs = 0 := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            have hmem : (h ≫ g) x ∈ J s := hle ⟨x, rfl⟩
            have heq := congrArg (fun u => u x) hcomp
            exact heq.symm.trans ((Submodule.Quotient.mk_eq_zero (J s)).mpr hmem)
          have htop : J s = ⊤ := by
            rw [eq_top_iff]; intro x _
            exact (Submodule.Quotient.mk_eq_zero (J s)).mp (congrArg (fun u => u x) hπ0)
          exact hJne s htop
        have hgh_inj : Function.Injective (toCLinear (g ≫ h)) :=
          LinearMap.injective_iff_surjective.mpr hgh_surj
        have hg_inj : Function.Injective g := fun x y hxy =>
          hgh_inj (by change h (g x) = h (g y); rw [hxy])
        have hg_surj : Function.Surjective g := fun y => by
          obtain ⟨x, hx⟩ := hhg_surj y
          exact ⟨h x, hx⟩
        have hg_iso : IsIso g := (moduleCat_isIso_iff_bijective g).mpr ⟨hg_inj, hg_surj⟩
        exact hrs (hQpair r s ⟨asIso g⟩)
      exact Module.finrank_zero_of_subsingleton
  exact ⟨⟨S_idx.card, Q, S, hQproj, hQfin, hQind, hQret, hQpair, hQcomp, hSsimp, hfinQS⟩⟩

/-- Key consequence: if finrank_C End_B(Q r) = 1 for every indecomposable projective Q r,
then B has NO quiver loop (every simple B-module S has Ext_B^1(S, S) = 0). -/
lemma no_quiver_loop_of_finrank_end_one (D : IndecompProjData B)
    (hend : ∀ r : Fin D.n, Module.finrank ℂ (D.Q r ⟶ D.Q r) = 1) :
    ¬ HasQuiverLoop B := by
  rintro ⟨S, _, _, hSsimp, hExt⟩
  unfold HasNontrivialSelfExt at hExt
  have _ : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives (ModuleCat.{0} B)
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_isSimple hSsimp
  let pB : ModuleCat.of B B ⟶ ModuleCat.of B S := ModuleCat.ofHom
    { toFun := fun b => b • x₀
      map_add' := fun a b => add_smul a b x₀
      map_smul' := fun a b => mul_smul a b x₀ }
  have hpB_ne : pB ≠ 0 := fun h => hx₀ (by
    have := congrArg (fun f => f (1 : B)) h
    simpa [pB] using this)
  obtain ⟨ι, _, _, R, hR, ⟨eB⟩⟩ := exists_decomp_indecomp_proj (ModuleCat.of B B)
  have hex_j : ∃ j : ι, ∃ f : R j ⟶ ModuleCat.of B S, f ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hpB_ne
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro b
    have h1 : b = eB.inv (eB.hom b) := (congrArg (fun u => u b) eB.hom_inv_id).symm
    have hdecomp : eB.hom b = ∑ j : ι, LinearMap.single B (fun k => (R k : Type)) j (eB.hom b j) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [LinearMap.single_apply, Ne.symm hjk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    change pB b = 0
    rw [h1, hdecomp, map_sum eB.inv.hom, map_sum pB.hom]
    refine Finset.sum_eq_zero fun j _ => ?_
    let fj : R j ⟶ ModuleCat.of B S :=
      ModuleCat.ofHom (LinearMap.single B (fun k => (R k : Type)) j) ≫ eB.inv ≫ pB
    have hfj0 : fj = 0 := hall j fj
    exact congrArg (fun u => u (eB.hom b j)) hfj0
  obtain ⟨j, f0, hf0⟩ := hex_j
  have : Projective (R j) := (hR j).1
  have : Module.Finite B (R j) := (hR j).2.1
  obtain ⟨r, ⟨eQr⟩⟩ := D.Q_complete (R j) (hR j).2.2
  have : Projective (D.Q r) := D.Q_proj r
  have : Module.Finite B (D.Q r) := D.Q_fin r
  let p : D.Q r ⟶ ModuleCat.of B S := eQr.inv ≫ f0
  have hp_ne : p ≠ 0 := fun h => hf0 (by
    have := congrArg (fun u => eQr.hom ≫ u) h
    simpa [p] using this)
  have hp_epi : Epi p := by
    rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top]
    refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range p.hom)).resolve_left ?_
    intro hbot
    apply hp_ne
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    have : p.hom x ∈ LinearMap.range p.hom := ⟨x, rfl⟩
    rw [hbot] at this; exact this
  -- Short exact sequence 0 -> ker p -> Q r -> S -> 0
  let K : ModuleCat.{0} B := ModuleCat.of B (LinearMap.ker p.hom)
  let ιK : K ⟶ D.Q r := ModuleCat.ofHom (LinearMap.ker p.hom).subtype
  let T : ShortComplex (ModuleCat.{0} B) :=
    ShortComplex.mk ιK p (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact x.2)
  have hT : T.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective ιK).mpr Subtype.val_injective
      epi_g := hp_epi }
  -- Show Hom(K, S) = 0 using finrank_C End(Q r) = 1
  have hKS_zero : ∀ g : K ⟶ ModuleCat.of B S, g = 0 := by
    intro g
    by_contra hg0
    have hg_epi : Epi g := by
      rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top]
      refine (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range g.hom)).resolve_left ?_
      intro hbot
      apply hg0; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have : g.hom x ∈ LinearMap.range g.hom := ⟨x, rfl⟩
      rw [hbot] at this; exact this
    let h : D.Q r ⟶ K := Projective.factorThru p g
    have hh : h ≫ g = p := Projective.factorThru_comp p g
    let u : D.Q r ⟶ D.Q r := h ≫ ιK
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hp_ne
      rw [← hh]
      have hh0 : h = 0 := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        apply Subtype.ext
        exact congrArg (fun w => w x) hu0
      rw [hh0, zero_comp]
    -- Since finrank_C End(Q r) = 1 and 𝟙 (Q r) ≠ 0, u = c • 𝟙 (Q r) for some c ≠ 0
    have hid_ne : (𝟙 (D.Q r) : D.Q r ⟶ D.Q r) ≠ 0 := by
      intro hid0
      apply hp_ne
      rw [← Category.id_comp p, hid0, zero_comp]
    have _ : Module.Finite ℂ (D.Q r ⟶ D.Q r) := finite_hom_alg (D.Q r) (D.Q r)
    have hspan : Submodule.span ℂ ({𝟙 (D.Q r)} : Set (D.Q r ⟶ D.Q r)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hid_ne, hend r]
    have hu_mem : u ∈ Submodule.span ℂ ({𝟙 (D.Q r)} : Set (D.Q r ⟶ D.Q r)) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hu_mem
    have hc_ne : c ≠ 0 := fun hc0 => hu_ne (by rw [← hc, hc0, zero_smul])
    -- u ≫ p = h ≫ (ιK ≫ p) = 0, so c • p = 0, so p = 0, contradiction!
    have hup : u ≫ p = 0 := by
      simp only [u, Category.assoc]
      have : ιK ≫ p = 0 := T.zero
      rw [this, comp_zero]
    rw [← hc, Linear.smul_comp, Category.id_comp] at hup
    have hp0 : p = 0 := by
      have := congrArg (fun w => c⁻¹ • w) hup
      simpa [smul_smul, inv_mul_cancel₀ hc_ne] using this
    exact hp_ne hp0
  -- Contravariant Ext sequence: Hom(K, S) -> Ext^1(S, S) -> Ext^1(Q r, S) = 0
  obtain ⟨⟨e₁, e₂, he12⟩⟩ := hExt
  have hzero_ext : ∀ γ : Abelian.Ext.{0} (ModuleCat.of B S) (ModuleCat.of B S) 1, γ = 0 := fun γ => by
    have hproj0 : (Abelian.Ext.mk₀ T.g).comp γ (zero_add 1) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨α, hα⟩ := Abelian.Ext.contravariant_sequence_exact₃ hT (ModuleCat.of B S) γ hproj0
      (add_zero 1)
    let αhom : K ⟶ ModuleCat.of B S := Abelian.Ext.homEquiv₀ α
    have hα0 : α = 0 := by
      have : αhom = 0 := hKS_zero αhom
      rw [← (Abelian.Ext.homEquiv₀ (X := T.X₁) (Y := ModuleCat.of B S)).symm_apply_apply α]
      change Abelian.Ext.mk₀ αhom = 0
      rw [this, Abelian.Ext.mk₀_zero]
    rw [← hα, hα0, Abelian.Ext.comp_zero]
  exact he12 ((hzero_ext e₁).trans (hzero_ext e₂).symm)

end FiniteDimAlgebra

/-! ## Section 8: Single-degree complexes, stripping SB(B[0]), and the Serre permutation -/

section SingleAndSerre

/-- Degreewise object of the single-degree complex concentrated in degree 0. -/
def singleObj {R : Type} [Ring R] (P : ModuleCat.{0} R) : ℤ → ModuleCat.{0} R
  | Int.ofNat 0 => P
  | Int.ofNat (_ + 1) => ModuleCat.of R PUnit
  | Int.negSucc _ => ModuleCat.of R PUnit

lemma singleObj_ne_zero {R : Type} [Ring R] (P : ModuleCat.{0} R) {n : ℤ} (hn : n ≠ 0) :
    singleObj P n = ModuleCat.of R PUnit := by
  cases n with
  | ofNat k =>
    cases k with
    | zero => exact (hn rfl).elim
    | succ k => rfl
  | negSucc k => rfl

lemma singleObj_isZero_ne {R : Type} [Ring R] (P : ModuleCat.{0} R) {n : ℤ} (hn : n ≠ 0) :
    IsZero (singleObj P n) := by
  rw [singleObj_ne_zero P hn]
  exact ModuleCat.isZero_of_subsingleton _

lemma moduleCat_punit_projective (R : Type) [Ring R] : Projective (ModuleCat.of R PUnit) := by
  constructor
  intro E X f e _
  exact ⟨0, by
    rw [zero_comp]
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit)).eq_of_src _ _⟩

lemma moduleCat_punit_finite (R : Type) [Ring R] : Module.Finite R (ModuleCat.of R PUnit) :=
  Module.finite_def.mpr ⟨∅, by
    rw [eq_top_iff]; intro x _
    rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩

/-- Cochain complex concentrated in degree 0 with object P. -/
def singleC {R : Type} [Ring R] (P : ModuleCat.{0} R) : CochainComplex (ModuleCat.{0} R) ℤ where
  X := singleObj P
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

lemma singleC_mem_boundedProj {R : Type} [Ring R] (P : ModuleCat.{0} R)
    [Projective P] [Module.Finite R P] :
    boundedProjProp R ((HomotopyCategory.quotient _ _).obj (singleC P)) := by
  refine ⟨⟨0, 0, fun n hn => singleObj_isZero_ne P (by omega)⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    change Projective P ∧ Module.Finite R P
    exact ⟨inferInstance, inferInstance⟩
  · change Projective (singleObj P n) ∧ Module.Finite R (singleObj P n)
    rw [singleObj_ne_zero P hn]
    exact ⟨moduleCat_punit_projective R, moduleCat_punit_finite R⟩

/-- Object in BoundedProj R corresponding to a f.g. projective module P in degree 0. -/
abbrev singleK {R : Type} [Ring R] (P : ModuleCat.{0} R) [Projective P] [Module.Finite R P] :
    BoundedProj R :=
  ⟨(HomotopyCategory.quotient _ _).obj (singleC P), singleC_mem_boundedProj P⟩

/-- Chain map between single-degree complexes induced by f : P ⟶ Q. -/
def singleCMap {R : Type} [Ring R] {P Q : ModuleCat.{0} R} (f : P ⟶ Q) :
    singleC P ⟶ singleC Q where
  f n :=
    match n with
    | Int.ofNat 0 => f
    | Int.ofNat (_ + 1) => 0
    | Int.negSucc _ => 0
  comm' _ _ _ := by simp [singleC]

lemma singleCMap_f_zero {R : Type} [Ring R] {P Q : ModuleCat.{0} R} (f : P ⟶ Q) :
    (singleCMap f).f 0 = f := rfl

lemma singleCMap_id {R : Type} [Ring R] (P : ModuleCat.{0} R) :
    singleCMap (𝟙 P) = 𝟙 (singleC P) := by
  apply HomologicalComplex.hom_ext; intro n
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k => exact (singleObj_isZero_ne P (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))).eq_of_src _ _
  | negSucc k => exact (singleObj_isZero_ne P (Int.negSucc_ne_zero k)).eq_of_src _ _

lemma singleCMap_comp {R : Type} [Ring R] {P Q T : ModuleCat.{0} R} (f : P ⟶ Q) (g : Q ⟶ T) :
    singleCMap (f ≫ g) = singleCMap f ≫ singleCMap g := by
  apply HomologicalComplex.hom_ext; intro n
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k => exact (singleObj_isZero_ne P (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))).eq_of_src _ _
  | negSucc k => exact (singleObj_isZero_ne P (Int.negSucc_ne_zero k)).eq_of_src _ _

lemma singleCMap_add {R : Type} [Ring R] {P Q : ModuleCat.{0} R} (f g : P ⟶ Q) :
    singleCMap (f + g) = singleCMap f + singleCMap g := by
  apply HomologicalComplex.hom_ext; intro n
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k => exact (singleObj_isZero_ne P (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))).eq_of_src _ _
  | negSucc k => exact (singleObj_isZero_ne P (Int.negSucc_ne_zero k)).eq_of_src _ _

lemma singleCMap_smul {R : Type} [Ring R] [Algebra ℂ R] {P Q : ModuleCat.{0} R}
    (c : ℂ) (f : P ⟶ Q) :
    singleCMap (c • f) = c • singleCMap f := by
  apply HomologicalComplex.hom_ext; intro n
  cases n with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ k => exact (singleObj_isZero_ne P (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))).eq_of_src _ _
  | negSucc k => exact (singleObj_isZero_ne P (Int.negSucc_ne_zero k)).eq_of_src _ _

/-- Morphism in BoundedProj R induced by f : P ⟶ Q. -/
def singleKMap {R : Type} [Ring R] {P Q : ModuleCat.{0} R}
    [Projective P] [Module.Finite R P] [Projective Q] [Module.Finite R Q]
    (f : P ⟶ Q) : singleK P ⟶ singleK Q :=
  ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map (singleCMap f))

lemma singleKMap_id {R : Type} [Ring R] (P : ModuleCat.{0} R)
    [Projective P] [Module.Finite R P] :
    singleKMap (𝟙 P) = 𝟙 (singleK P) := by
  apply ObjectProperty.hom_ext
  change (HomotopyCategory.quotient _ _).map (singleCMap (𝟙 P)) = 𝟙 _
  rw [singleCMap_id]
  exact CategoryTheory.Functor.map_id _ _

lemma singleKMap_comp {R : Type} [Ring R] {P Q T : ModuleCat.{0} R}
    [Projective P] [Module.Finite R P] [Projective Q] [Module.Finite R Q]
    [Projective T] [Module.Finite R T] (f : P ⟶ Q) (g : Q ⟶ T) :
    singleKMap (f ≫ g) = singleKMap f ≫ singleKMap g := by
  apply ObjectProperty.hom_ext
  change (HomotopyCategory.quotient _ _).map (singleCMap (f ≫ g)) = _
  rw [singleCMap_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- Isomorphism singleK P ≅ singleK Q induced by P ≅ Q. -/
def singleKIso {R : Type} [Ring R] {P Q : ModuleCat.{0} R}
    [Projective P] [Module.Finite R P] [Projective Q] [Module.Finite R Q]
    (e : P ≅ Q) : singleK P ≅ singleK Q where
  hom := singleKMap e.hom
  inv := singleKMap e.inv
  hom_inv_id := by rw [← singleKMap_comp, e.hom_inv_id, singleKMap_id]
  inv_hom_id := by rw [← singleKMap_comp, e.inv_hom_id, singleKMap_id]

/-- singleK is fully faithful and ℂ-linear on morphisms. -/
noncomputable def singleKHomEquiv {B : Type} [Ring B] [Algebra ℂ B]
    (P Q : ModuleCat.{0} B) [Projective P] [Module.Finite B P]
    [Projective Q] [Module.Finite B Q] :
    (P ⟶ Q) ≃ₗ[ℂ] (singleK P ⟶ singleK Q) :=
  LinearEquiv.ofBijective
    { toFun := singleKMap
      map_add' := fun f g => by
        apply ObjectProperty.hom_ext
        change (HomotopyCategory.quotient _ _).map (singleCMap (f + g)) = _
        rw [singleCMap_add, Functor.map_add]; rfl
      map_smul' := fun c f => by
        apply ObjectProperty.hom_ext
        change (HomotopyCategory.quotient _ _).map (singleCMap (c • f)) = _
        rw [singleCMap_smul, Functor.map_smul]; rfl }
    ⟨fun f g h => by
       have hq : (HomotopyCategory.quotient _ _).map (singleCMap f) =
           (HomotopyCategory.quotient _ _).map (singleCMap g) := congrArg (fun u => u.hom) h
       let H := HomotopyCategory.homotopyOfEq _ _ hq
       have hc := H.comm 0
       have hd1 : dNext (0 : ℤ) H.hom = 0 := by
         rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
         exact zero_comp
       have hd2 : prevD (0 : ℤ) H.hom = 0 := by
         rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)]
         exact comp_zero
       rw [hd1, hd2, zero_add, zero_add] at hc
       exact hc,
     fun φ => by
       obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective φ.hom
       refine ⟨g.f 0, ?_⟩
       apply ObjectProperty.hom_ext
       change (HomotopyCategory.quotient _ _).map (singleCMap (g.f 0)) = φ.hom
       rw [← hg]
       congr 1
       apply HomologicalComplex.hom_ext; intro n
       cases n with
       | ofNat k =>
         cases k with
         | zero => rfl
         | succ k => exact (singleObj_isZero_ne P (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))).eq_of_src _ _
       | negSucc k => exact (singleObj_isZero_ne P (Int.negSucc_ne_zero k)).eq_of_src _ _⟩

lemma singleK_finrank {B : Type} [Ring B] [Algebra ℂ B]
    (P Q : ModuleCat.{0} B) [Projective P] [Module.Finite B P]
    [Projective Q] [Module.Finite B Q] :
    Module.finrank ℂ (singleK P ⟶ singleK Q) = Module.finrank ℂ (P ⟶ Q) :=
  (singleKHomEquiv P Q).finrank_eq.symm

lemma singleK_iso_iff {B : Type} [Ring B] [Algebra ℂ B]
    (P Q : ModuleCat.{0} B) [Projective P] [Module.Finite B P]
    [Projective Q] [Module.Finite B Q] :
    Nonempty (singleK P ≅ singleK Q) ↔ Nonempty (P ≅ Q) := by
  constructor
  · rintro ⟨e⟩
    let f : P ⟶ Q := (singleKHomEquiv P Q).symm e.hom
    let g : Q ⟶ P := (singleKHomEquiv Q P).symm e.inv
    have hf : singleKMap f = e.hom := (singleKHomEquiv P Q).apply_symm_apply e.hom
    have hg : singleKMap g = e.inv := (singleKHomEquiv Q P).apply_symm_apply e.inv
    refine ⟨⟨f, g, ?_, ?_⟩⟩
    · apply (singleKHomEquiv P P).injective
      change singleKMap (f ≫ g) = singleKMap (𝟙 P)
      rw [singleKMap_comp, hf, hg, e.hom_inv_id, singleKMap_id]
    · apply (singleKHomEquiv Q Q).injective
      change singleKMap (g ≫ f) = singleKMap (𝟙 Q)
      rw [singleKMap_comp, hg, hf, e.inv_hom_id, singleKMap_id]
  · rintro ⟨e⟩
    exact ⟨singleKIso e⟩

/-- Shift-equivalence helpers on BoundedProj R. -/
lemma shift_hom_subsingleton_iff {R : Type} [Ring R] (U V : BoundedProj R) (m : ℤ) :
    Subsingleton ((shiftFunctor (BoundedProj R) m).obj U ⟶ (shiftFunctor (BoundedProj R) m).obj V) ↔
    Subsingleton (U ⟶ V) :=
  (shiftEquiv (BoundedProj R) m).fullyFaithfulFunctor.homEquiv.subsingleton_congr.symm

lemma shift_right_subsingleton_iff {R : Type} [Ring R] (U V : BoundedProj R) (m : ℤ) :
    Subsingleton ((shiftFunctor (BoundedProj R) m).obj U ⟶ V) ↔
    Subsingleton (U ⟶ (shiftFunctor (BoundedProj R) (-m)).obj V) := by
  let eV : V ≅ (shiftFunctor (BoundedProj R) m).obj ((shiftFunctor (BoundedProj R) (-m)).obj V) :=
    ((shiftFunctorCompIsoId (BoundedProj R) (-m) m (neg_add_cancel m)).app V).symm
  have h1 : Subsingleton ((shiftFunctor (BoundedProj R) m).obj U ⟶ V) ↔
      Subsingleton ((shiftFunctor (BoundedProj R) m).obj U ⟶
        (shiftFunctor (BoundedProj R) m).obj ((shiftFunctor (BoundedProj R) (-m)).obj V)) :=
    (Iso.homCongr (Iso.refl _) eV).subsingleton_congr
  rw [h1, shift_hom_subsingleton_iff]

noncomputable def boundedProjShiftObjIso {R : Type} [Ring R]
    (K0 : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : boundedProjProp R ((HomotopyCategory.quotient _ _).obj K0)) (m : ℤ) :
    ((shiftFunctor (BoundedProj R) m).obj ⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩).obj ≅
    (HomotopyCategory.quotient _ _).obj ((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj K0) :=
  (((boundedProjProp R).ι.commShiftIso m).app ⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩) ≪≫
  eqToIso (HomotopyCategory.shift_quotient_obj K0 m)

/-- Hom(singleK P, (singleK Q)[m]) = 0 for all m ≠ 0. -/
lemma singleK_shift_subsingleton_of_ne_zero {R : Type} [Ring R]
    (P Q : ModuleCat.{0} R) [Projective P] [Module.Finite R P]
    [Projective Q] [Module.Finite R Q] {m : ℤ} (hm : m ≠ 0) :
    Subsingleton (singleK P ⟶ (shiftFunctor (BoundedProj R) m).obj (singleK Q)) := by
  apply subsingleton_of_forall_eq 0
  intro φ
  let eSh := boundedProjShiftObjIso (singleC Q) (singleC_mem_boundedProj Q) m
  let φ' : (singleK P).obj ⟶
      (HomotopyCategory.quotient _ _).obj ((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj (singleC Q)) :=
    φ.hom ≫ eSh.hom
  obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective φ'
  have hg0 : g = 0 := by
    apply HomologicalComplex.hom_ext; intro n
    by_cases hn : n = 0
    · subst hn
      have hz : IsZero (((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj (singleC Q)).X 0) :=
        IsZero.of_iso (singleObj_isZero_ne Q hm) ((singleC Q).shiftFunctorObjXIso m 0 m (zero_add m).symm)
      exact hz.eq_of_tgt _ _
    · exact (singleObj_isZero_ne P hn).eq_of_src _ _
  apply ObjectProperty.hom_ext
  have hφ'0 : φ' = 0 := by rw [← hg, hg0]; exact Functor.map_zero _ _ _
  have h1 : (φ.hom ≫ eSh.hom) ≫ eSh.inv = 0 ≫ eSh.inv := congrArg (fun u => u ≫ eSh.inv) hφ'0
  rw [Category.assoc, eSh.hom_inv_id, Category.comp_id, zero_comp] at h1
  exact h1

/-- If Hom(singleK B, K[m]) = 0, then K0 is exact at degree m. -/
lemma exact_at_of_hom_from_B_subsingleton {B : Type} [Ring B]
    (K0 : CochainComplex (ModuleCat.{0} B) ℤ)
    (hK : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K0))
    (m : ℤ)
    (hsub : Subsingleton (singleK (ModuleCat.of B B) ⟶
      (shiftFunctor (BoundedProj B) m).obj ⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩)) :
    ∀ x : K0.X m, K0.d m (m + 1) x = 0 → ∃ y : K0.X (m - 1), K0.d (m - 1) m y = x := by
  intro x hx
  let K0m := (CochainComplex.shiftFunctor (ModuleCat.{0} B) m).obj K0
  let e0 : K0m.X 0 ≅ K0.X m := K0.XIsoOfEq (zero_add m)
  let e1 : K0m.X 1 ≅ K0.X (m + 1) := K0.XIsoOfEq (add_comm 1 m)
  let em1 : K0m.X (-1) ≅ K0.X (m - 1) := K0.XIsoOfEq (by omega)
  let x0 : K0m.X 0 := e0.inv x
  have hx0_d : K0m.d 0 1 x0 = 0 := by
    have hcomm : K0m.d 0 1 ≫ e1.hom = m.negOnePow • (e0.hom ≫ K0.d m (m + 1)) := by
      change (m.negOnePow • K0.d (0 + m) (1 + m)) ≫ (K0.XIsoOfEq (add_comm 1 m)).hom =
        m.negOnePow • ((K0.XIsoOfEq (zero_add m)).hom ≫ K0.d m (m + 1))
      rw [Linear.units_smul_comp]
      congr 1
      rw [HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_d]
    apply (ModuleCat.mono_iff_injective e1.hom).mp inferInstance
    have h1 : e1.hom (K0m.d 0 1 x0) = (m.negOnePow • (e0.hom ≫ K0.d m (m + 1))) x0 :=
      congrArg (fun u => u x0) hcomm
    rw [map_zero e1.hom.hom]
    have h2 : (m.negOnePow • (e0.hom ≫ K0.d m (m + 1))) x0 = 0 := by
      have h3 : e0.hom x0 = x := congrArg (fun u => u x) e0.inv_hom_id
      change m.negOnePow • K0.d m (m + 1) (e0.hom x0) = 0
      rw [h3, hx, smul_zero]
    exact h1.trans h2
  let f0 : ModuleCat.of B B ⟶ K0m.X 0 := ModuleCat.ofHom
    { toFun := fun b => b • x0
      map_add' := fun a b => add_smul a b x0
      map_smul' := fun a b => mul_smul a b x0 }
  let φ : singleC (ModuleCat.of B B) ⟶ K0m :=
    { f := fun n =>
        match n with
        | Int.ofNat 0 => f0
        | Int.ofNat (_ + 1) => 0
        | Int.negSucc _ => 0
      comm' := fun i j hij => by
        change _ ≫ K0m.d i j = 0 ≫ _
        rw [zero_comp]
        cases i with
        | ofNat k =>
          cases k with
          | zero =>
            have hj : j = 1 := by
              have : (0 : ℤ) + 1 = j := hij
              omega
            subst hj
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro (b : B)
            change K0m.d 0 1 (b • x0) = 0
            rw [map_smul (K0m.d 0 1).hom, hx0_d, smul_zero]
          | succ k => rw [zero_comp]
        | negSucc k => rw [zero_comp] }
  let eSh := boundedProjShiftObjIso K0 hK m
  let φK : singleK (ModuleCat.of B B) ⟶
      (shiftFunctor (BoundedProj B) m).obj ⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩ :=
    ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map φ ≫ eSh.inv)
  have hφK0 : φK = 0 := Subsingleton.elim φK 0
  have hq0 : (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map 0 := by
    rw [Functor.map_zero]
    have h1 : ((HomotopyCategory.quotient _ _).map φ ≫ eSh.inv) = 0 := congrArg (fun u => u.hom) hφK0
    have h2 : ((HomotopyCategory.quotient _ _).map φ ≫ eSh.inv) ≫ eSh.hom = 0 ≫ eSh.hom :=
      congrArg (fun u => u ≫ eSh.hom) h1
    rw [Category.assoc, eSh.inv_hom_id, Category.comp_id, zero_comp] at h2
    exact h2
  let H := HomotopyCategory.homotopyOfEq _ _ hq0
  have hc := H.comm 0
  have hdNext : dNext (0 : ℤ) H.hom = 0 := by
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp)]
    exact zero_comp
  have hdPrev : prevD (0 : ℤ) H.hom = H.hom 0 (-1) ≫ K0m.d (-1) 0 :=
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
  rw [hdNext, hdPrev, zero_add] at hc
  simp only [HomologicalComplex.zero_f_apply, add_zero] at hc
  let z0 : (singleC (ModuleCat.of B B)).X 0 := (1 : B)
  have hx1 : x0 = K0m.d (-1) 0 (H.hom 0 (-1) z0) := by
    have h1 : f0 z0 = (H.hom 0 (-1) ≫ K0m.d (-1) 0) z0 := congrArg (fun u => u z0) hc
    change (1 : B) • x0 = K0m.d (-1) 0 (H.hom 0 (-1) z0) at h1
    rw [one_smul] at h1
    exact h1
  have hcomm_prev : K0m.d (-1) 0 ≫ e0.hom = m.negOnePow • (em1.hom ≫ K0.d (m - 1) m) := by
    change (m.negOnePow • K0.d (-1 + m) (0 + m)) ≫ (K0.XIsoOfEq (zero_add m)).hom =
      m.negOnePow • ((K0.XIsoOfEq (by omega : -1 + m = m - 1)).hom ≫ K0.d (m - 1) m)
    rw [Linear.units_smul_comp]
    congr 1
    rw [HomologicalComplex.d_comp_XIsoOfEq_hom, HomologicalComplex.XIsoOfEq_hom_comp_d]
  let y0 : K0.X (m - 1) := em1.hom (H.hom 0 (-1) z0)
  refine ⟨m.negOnePow • y0, ?_⟩
  have h3 : e0.hom (K0m.d (-1) 0 (H.hom 0 (-1) z0)) =
      m.negOnePow • K0.d (m - 1) m y0 :=
    congrArg (fun u => u (H.hom 0 (-1) z0)) hcomm_prev
  have h4 : e0.hom (K0m.d (-1) 0 (H.hom 0 (-1) z0)) = x := by
    rw [← hx1]
    exact congrArg (fun u => u x) e0.inv_hom_id
  rw [h4] at h3
  rw [Units.smul_def, map_zsmul (K0.d (m - 1) m).hom, ← Units.smul_def]
  exact h3.symm

/-- Strip a single top degree b > 0 when K0 is exact at b and zero above b. -/
lemma strip_top_degree {B : Type} [Ring B]
    (K0 : CochainComplex (ModuleCat.{0} B) ℤ)
    (hK : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K0))
    (b : ℤ) (hzero_above : ∀ n : ℤ, b < n → IsZero (K0.X n))
    (hexact : ∀ x : K0.X b, K0.d b (b + 1) x = 0 → ∃ y : K0.X (b - 1), K0.d (b - 1) b y = x) :
    ∃ (K'0 : CochainComplex (ModuleCat.{0} B) ℤ)
      (hK' : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K'0)),
      (∀ n : ℤ, b - 1 < n → IsZero (K'0.X n)) ∧
      (∀ n : ℤ, n < b - 1 → IsZero (K0.X n) → IsZero (K'0.X n)) ∧
      Nonempty ((⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩ : BoundedProj B) ≅
        ⟨(HomotopyCategory.quotient _ _).obj K'0, hK'⟩) := by
  have hd_epi : Epi (K0.d (b - 1) b) := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    have hd0 : K0.d b (b + 1) = 0 := (hzero_above (b + 1) (by omega)).eq_of_tgt _ _
    have hx0 : K0.d b (b + 1) x = 0 := by rw [hd0]; rfl
    exact hexact x hx0
  have hproj_b : Projective (K0.X b) := (hK.2 b).1
  have hproj_bm1 : Projective (K0.X (b - 1)) := (hK.2 (b - 1)).1
  have hfin_bm1 : Module.Finite B (K0.X (b - 1)) := (hK.2 (b - 1)).2
  let s : K0.X b ⟶ K0.X (b - 1) := Projective.factorThru (𝟙 (K0.X b)) (K0.d (b - 1) b)
  have hs : s ≫ K0.d (b - 1) b = 𝟙 (K0.X b) := Projective.factorThru_comp _ _
  let KerObj : ModuleCat.{0} B := ModuleCat.of B (LinearMap.ker (K0.d (b - 1) b).hom)
  let ιKer : KerObj ⟶ K0.X (b - 1) := ModuleCat.ofHom (LinearMap.ker (K0.d (b - 1) b).hom).subtype
  let πKer : K0.X (b - 1) ⟶ KerObj := ModuleCat.ofHom
    { toFun := fun x => ⟨x - s (K0.d (b - 1) b x), by
        rw [LinearMap.mem_ker, map_sub (K0.d (b - 1) b).hom]
        have hsd : K0.d (b - 1) b (s (K0.d (b - 1) b x)) = K0.d (b - 1) b x :=
          congrArg (fun u => u (K0.d (b - 1) b x)) hs
        exact sub_eq_zero.mpr hsd.symm⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun a x => Subtype.ext (by simp [map_smul, smul_sub]) }
  have hιπKer : ιKer ≫ πKer = 𝟙 KerObj := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply Subtype.ext
    change x.1 - s (K0.d (b - 1) b x.1) = x.1
    rw [LinearMap.mem_ker.mp x.2, map_zero s.hom, sub_zero]
  have hπιKer : πKer ≫ ιKer = 𝟙 (K0.X (b - 1)) - K0.d (b - 1) b ≫ s := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    rfl
  have hKer_proj : Projective KerObj := by
    constructor
    intro E X f e he
    refine ⟨ιKer ≫ Projective.factorThru (πKer ≫ f) e, ?_⟩
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hιπKer, Category.id_comp]
  have hKer_fin : Module.Finite B KerObj :=
    Module.Finite.of_surjective πKer.hom (fun y => ⟨ιKer y, congrArg (fun u => u y) hιπKer⟩)
  -- Build K'0 explicitly: replace degree b with PUnit, degree b-1 with KerObj
  let X' (n : ℤ) : ModuleCat.{0} B :=
    if n = b then ModuleCat.of B PUnit
    else if n = b - 1 then KerObj
    else K0.X n
  let ιMap (n : ℤ) : X' n ⟶ K0.X n :=
    if h1 : n = b then 0
    else if h2 : n = b - 1 then
      (eqToIso (by simp [X', h2])).hom ≫ ιKer ≫ (eqToIso (by rw [h2])).inv
    else
      (eqToIso (by simp [X', h1, h2])).hom
  let πMap (n : ℤ) : K0.X n ⟶ X' n :=
    if h1 : n = b then 0
    else if h2 : n = b - 1 then
      (eqToIso (by rw [h2])).hom ≫ πKer ≫ (eqToIso (by simp [X', h2])).inv
    else
      (eqToIso (by simp [X', h1, h2])).inv
  have hιπ_n : ∀ n : ℤ, ιMap n ≫ πMap n = 𝟙 (X' n) := fun n => by
    dsimp only [ιMap, πMap]
    by_cases h1 : n = b
    · rw [dif_pos h1, dif_pos h1, zero_comp]
      have hz : IsZero (X' n) := by dsimp only [X']; rw [if_pos h1]; exact ModuleCat.isZero_of_subsingleton _
      exact hz.eq_of_src _ _
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : n = b - 1
      · rw [dif_pos h2, dif_pos h2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc ιKer πKer, hιπKer,
          Category.id_comp, Iso.hom_inv_id]
      · rw [dif_neg h2, dif_neg h2]
        simp
  have hπι_n : ∀ n : ℤ, πMap n ≫ ιMap n =
      if h1 : n = b then 0
      else if h2 : n = b - 1 then
        𝟙 (K0.X n) - (eqToIso (by rw [h2])).hom ≫ K0.d (b - 1) b ≫ s ≫ (eqToIso (by rw [h2])).inv
      else 𝟙 (K0.X n) := fun n => by
    dsimp only [ιMap, πMap]
    by_cases h1 : n = b
    · rw [dif_pos h1, dif_pos h1, dif_pos h1]; simp
    · rw [dif_neg h1, dif_neg h1, dif_neg h1]
      by_cases h2 : n = b - 1
      · rw [dif_pos h2, dif_pos h2, dif_pos h2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc πKer ιKer, hπιKer]
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Iso.hom_inv_id]
        simp [Category.assoc]
      · rw [dif_neg h2, dif_neg h2, dif_neg h2]
        simp
  have hd_comm_ι : ∀ i j : ℤ, ιMap i ≫ K0.d i j ≫ (πMap j ≫ ιMap j) = ιMap i ≫ K0.d i j := by
    intro i j
    rw [hπι_n j]
    by_cases h1 : j = b
    · rw [dif_pos h1, comp_zero]
      subst j
      by_cases hi : i = b - 1
      · subst i
        dsimp only [ιMap]
        rw [dif_neg (by omega), dif_pos rfl]
        simp only [eqToIso_refl, Iso.refl_inv, Category.comp_id, Category.assoc]
        have hkd : ιKer ≫ K0.d (b - 1) b = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact x.2
        rw [hkd, comp_zero]
      · have hsh : K0.d i b = 0 := K0.shape i b (fun h => hi (by change i + 1 = b at h; omega))
        rw [hsh, comp_zero]
    · rw [dif_neg h1]
      by_cases h2 : j = b - 1
      · rw [dif_pos h2]
        subst j
        rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id]
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
        have hdd : K0.d i (b - 1) ≫ K0.d (b - 1) b = 0 := K0.d_comp_d i (b - 1) b
        rw [← Category.assoc (K0.d i (b - 1)), hdd, zero_comp, comp_zero, sub_zero]
      · rw [dif_neg h2, Category.comp_id]
  have hd_comm_π : ∀ i j : ℤ, (πMap i ≫ ιMap i) ≫ K0.d i j ≫ πMap j = K0.d i j ≫ πMap j := by
    intro i j
    rw [hπι_n i]
    by_cases h1 : i = b
    · rw [dif_pos h1, zero_comp]
      subst i
      by_cases hj : j = b + 1
      · subst j
        have hz : IsZero (K0.X (b + 1)) := hzero_above (b + 1) (by omega)
        have hd0 : K0.d b (b + 1) = 0 := hz.eq_of_tgt _ _
        rw [hd0, zero_comp]
      · have hsh : K0.d b j = 0 := K0.shape b j (fun h => hj (by change b + 1 = j at h; omega))
        rw [hsh, zero_comp]
    · rw [dif_neg h1]
      by_cases h2 : i = b - 1
      · rw [dif_pos h2]
        subst i
        rw [Preadditive.sub_comp, Category.id_comp]
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
        by_cases hj : j = b
        · subst j
          dsimp only [πMap]
          rw [dif_pos rfl]
          simp
        · have hsh : K0.d (b - 1) j = 0 := K0.shape (b - 1) j (fun h => hj (by change b - 1 + 1 = j at h; omega))
          rw [hsh]
          simp
      · rw [dif_neg h2, Category.id_comp]
  let K'0 : CochainComplex (ModuleCat.{0} B) ℤ :=
    { X := X'
      d := fun i j => ιMap i ≫ K0.d i j ≫ πMap j
      shape := fun i j h => by rw [K0.shape i j h, zero_comp, comp_zero]
      d_comp_d' := fun i j k _ _ => by
        calc (ιMap i ≫ K0.d i j ≫ πMap j) ≫ (ιMap j ≫ K0.d j k ≫ πMap k)
            = (ιMap i ≫ K0.d i j ≫ (πMap j ≫ ιMap j)) ≫ K0.d j k ≫ πMap k := by simp only [Category.assoc]
          _ = (ιMap i ≫ K0.d i j) ≫ K0.d j k ≫ πMap k := by rw [hd_comm_ι i j]
          _ = ιMap i ≫ (K0.d i j ≫ K0.d j k) ≫ πMap k := by simp only [Category.assoc]
          _ = 0 := by rw [K0.d_comp_d, zero_comp, comp_zero] }
  have hK' : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K'0) := by
    obtain ⟨⟨a0, b0, hab0⟩, hpf0⟩ := hK
    refine ⟨⟨a0, b - 1, fun n hn => ?_⟩, fun n => ?_⟩
    · change IsZero (X' n)
      dsimp only [X']
      by_cases h1 : n = b
      · rw [if_pos h1]; exact ModuleCat.isZero_of_subsingleton _
      · rw [if_neg h1]
        by_cases h2 : n = b - 1
        · rw [if_pos h2]
          have hna : n < a0 := by omega
          have hz : IsZero (K0.X (b - 1)) := h2 ▸ hab0 n (Or.inl hna)
          exact IsZero.of_mono ιKer hz
        · rw [if_neg h2]
          by_cases hgt : b < n
          · exact hzero_above n hgt
          · exact hab0 n (by omega)
    · change Projective (X' n) ∧ Module.Finite B (X' n)
      by_cases h1 : n = b
      · let e : X' n ≅ ModuleCat.of B PUnit := eqToIso (by dsimp only [X']; rw [if_pos h1])
        have : Module.Finite B (ModuleCat.of B PUnit) := moduleCat_punit_finite B
        exact ⟨Projective.of_iso e.symm (moduleCat_punit_projective B),
          Module.Finite.equiv e.symm.toLinearEquiv⟩
      · by_cases h2 : n = b - 1
        · let e : X' n ≅ KerObj := eqToIso (by dsimp only [X']; rw [if_neg h1, if_pos h2])
          have : Module.Finite B KerObj := hKer_fin
          exact ⟨Projective.of_iso e.symm hKer_proj, Module.Finite.equiv e.symm.toLinearEquiv⟩
        · let e : X' n ≅ K0.X n := eqToIso (by dsimp only [X']; rw [if_neg h1, if_neg h2])
          have : Projective (K0.X n) := (hpf0 n).1
          have : Module.Finite B (K0.X n) := (hpf0 n).2
          exact ⟨Projective.of_iso e.symm inferInstance, Module.Finite.equiv e.symm.toLinearEquiv⟩
  let ιC : K'0 ⟶ K0 :=
    { f := ιMap
      comm' := fun i j _ => by
        change ιMap i ≫ K0.d i j = (ιMap i ≫ K0.d i j ≫ πMap j) ≫ ιMap j
        rw [Category.assoc, Category.assoc]
        exact (hd_comm_ι i j).symm }
  let πC : K0 ⟶ K'0 :=
    { f := πMap
      comm' := fun i j _ => by
        change πMap i ≫ (ιMap i ≫ K0.d i j ≫ πMap j) = K0.d i j ≫ πMap j
        rw [← Category.assoc]
        exact hd_comm_π i j }
  have hιπC : ιC ≫ πC = 𝟙 K'0 := by apply HomologicalComplex.hom_ext; intro n; exact hιπ_n n
  let hHom (i j : ℤ) : K0.X i ⟶ K0.X j :=
    if h1 : i = b then
      if h2 : j = b - 1 then
        (eqToIso (by rw [h1])).hom ≫ s ≫ (eqToIso (by rw [h2])).inv
      else 0
    else 0
  have hπιC_hom : Homotopy (𝟙 K0) (πC ≫ ιC) :=
    { hom := hHom
      zero := fun i j h => by
        dsimp only [hHom]
        split_ifs with h1 h2
        · exfalso; apply h; change j + 1 = i; omega
        · rfl
        · rfl
      comm := fun n => by
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
        change 𝟙 (K0.X n) = K0.d n (n + 1) ≫ hHom (n + 1) n + hHom n (n - 1) ≫ K0.d (n - 1) n + πMap n ≫ ιMap n
        rw [hπι_n n]
        by_cases h1 : n = b
        · subst n
          rw [dif_pos rfl, add_zero]
          have hd1 : hHom (b + 1) b = 0 := by dsimp only [hHom]; rw [dif_neg (by omega)]
          have hd2 : hHom b (b - 1) = s := by dsimp only [hHom]; rw [dif_pos rfl, dif_pos rfl]; simp
          rw [hd1, hd2, comp_zero, zero_add, hs]
        · rw [dif_neg h1]
          by_cases h2 : n = b - 1
          · subst n
            rw [dif_pos rfl]
            have hnb : (b - 1) + 1 = b := by omega
            have hd2 : hHom (b - 1) (b - 1 - 1) = 0 := by dsimp only [hHom]; rw [dif_neg (by omega)]
            have hd1 : hHom (b - 1 + 1) (b - 1) = (eqToIso (by rw [hnb])).hom ≫ s := by
              dsimp only [hHom]; rw [dif_pos hnb, dif_pos rfl]; simp
            rw [hd1, hd2, zero_comp, add_zero]
            simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
            have hstep : K0.d (b - 1) (b - 1 + 1) ≫ (eqToIso (by rw [hnb])).hom = K0.d (b - 1) b :=
              HomologicalComplex.d_comp_XIsoOfEq_hom K0 hnb (b - 1)
            rw [← Category.assoc (K0.d (b - 1) _), hstep]
            abel
          · rw [dif_neg h2]
            have hd1 : hHom (n + 1) n = 0 := by
              dsimp only [hHom]
              by_cases hnb : n + 1 = b
              · exfalso; exact h2 (by omega)
              · rw [dif_neg hnb]
            have hd2 : hHom n (n - 1) = 0 := by dsimp only [hHom]; rw [dif_neg h1]
            rw [hd1, hd2, comp_zero, zero_comp, zero_add, zero_add] }
  let q := HomotopyCategory.quotient (ModuleCat.{0} B) (ComplexShape.up ℤ)
  refine ⟨K'0, hK', fun n hn => ?_, fun n hn hz => ?_, ⟨?_⟩⟩
  · change IsZero (X' n)
    dsimp only [X']
    by_cases h1 : n = b
    · rw [if_pos h1]; exact ModuleCat.isZero_of_subsingleton _
    · rw [if_neg h1, if_neg (by omega)]
      exact hzero_above n (by omega)
  · change IsZero (X' n)
    dsimp only [X']
    rw [if_neg (by omega), if_neg (by omega)]
    exact hz
  · exact
      { hom := ObjectProperty.homMk (q.map πC)
        inv := ObjectProperty.homMk (q.map ιC)
        hom_inv_id := by
          apply ObjectProperty.hom_ext
          change q.map πC ≫ q.map ιC = 𝟙 _
          rw [← q.map_comp, ← q.map_id]
          exact (HomotopyCategory.eq_of_homotopy _ _ hπιC_hom).symm
        inv_hom_id := by
          apply ObjectProperty.hom_ext
          change q.map ιC ≫ q.map πC = 𝟙 _
          rw [← q.map_comp, hιπC, q.map_id] }

/-- Strip all degrees > 0 when Hom(singleK B, K[m]) = 0 for all m > 0. -/
lemma strip_above_zero {B : Type} [Ring B] (K : BoundedProj B)
    (hvan : ∀ m : ℤ, 0 < m →
      Subsingleton (singleK (ModuleCat.of B B) ⟶ (shiftFunctor (BoundedProj B) m).obj K)) :
    ∃ (K0 : CochainComplex (ModuleCat.{0} B) ℤ)
      (hK0 : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K0)),
      (∀ n : ℤ, 0 < n → IsZero (K0.X n)) ∧
      Nonempty (K ≅ ⟨(HomotopyCategory.quotient _ _).obj K0, hK0⟩) := by
  rcases K with ⟨Kobj, hK⟩
  obtain ⟨K0 : CochainComplex (ModuleCat.{0} B) ℤ, rfl⟩ := Kobj.quotient_obj_surjective
  have ⟨⟨_, b0, hb0⟩, _⟩ := hK
  let d : ℕ := Int.toNat (max b0 0)
  have hzero_d : ∀ n : ℤ, (d : ℤ) < n → IsZero (K0.X n) := fun n hn =>
    hb0 n (Or.inr (by omega))
  suffices h : ∀ k : ℕ, ∀ (L0 : CochainComplex (ModuleCat.{0} B) ℤ)
      (hL : boundedProjProp B ((HomotopyCategory.quotient _ _).obj L0)),
      (∀ n : ℤ, (k : ℤ) < n → IsZero (L0.X n)) →
      (∀ m : ℤ, 0 < m →
        Subsingleton (singleK (ModuleCat.of B B) ⟶
          (shiftFunctor (BoundedProj B) m).obj ⟨(HomotopyCategory.quotient _ _).obj L0, hL⟩)) →
      ∃ (M0 : CochainComplex (ModuleCat.{0} B) ℤ)
        (hM : boundedProjProp B ((HomotopyCategory.quotient _ _).obj M0)),
        (∀ n : ℤ, 0 < n → IsZero (M0.X n)) ∧
        Nonempty ((⟨(HomotopyCategory.quotient _ _).obj L0, hL⟩ : BoundedProj B) ≅
          ⟨(HomotopyCategory.quotient _ _).obj M0, hM⟩) from
    h d K0 hK hzero_d hvan
  intro k
  induction k with
  | zero =>
    intro L0 hL hz _
    exact ⟨L0, hL, hz, ⟨Iso.refl _⟩⟩
  | succ k ih =>
    intro L0 hL hz hv
    have hexact := exact_at_of_hom_from_B_subsingleton L0 hL (k + 1 : ℤ) (hv (k + 1) (by omega))
    obtain ⟨L'0, hL', hz', _, ⟨e1⟩⟩ := strip_top_degree L0 hL (k + 1 : ℤ) (by simpa using hz) hexact
    have hz'' : ∀ n : ℤ, (k : ℤ) < n → IsZero (L'0.X n) := fun n hn => hz' n (by omega)
    have hv' : ∀ m : ℤ, 0 < m →
        Subsingleton (singleK (ModuleCat.of B B) ⟶
          (shiftFunctor (BoundedProj B) m).obj ⟨(HomotopyCategory.quotient _ _).obj L'0, hL'⟩) :=
      fun m hm =>
        (Iso.homCongr (Iso.refl _) ((shiftFunctor (BoundedProj B) m).mapIso e1)).subsingleton_congr.mp (hv m hm)
    obtain ⟨M0, hM, hzM, ⟨e2⟩⟩ := ih L'0 hL' hz'' hv'
    exact ⟨M0, hM, hzM, ⟨e1 ≪≫ e2⟩⟩

/-- Strip a single bottom degree a < 0 when Hom(K, (singleK B)[-a]) = 0 and K is zero below a. -/
lemma strip_bottom_degree {B : Type} [Ring B]
    (K0 : CochainComplex (ModuleCat.{0} B) ℤ)
    (hK : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K0))
    (a : ℤ) (hzero_below : ∀ n : ℤ, n < a → IsZero (K0.X n))
    (hsub : Subsingleton ((⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩ : BoundedProj B) ⟶
      (shiftFunctor (BoundedProj B) (-a)).obj (singleK (ModuleCat.of B B)))) :
    ∃ (K'0 : CochainComplex (ModuleCat.{0} B) ℤ)
      (hK' : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K'0)),
      (∀ n : ℤ, n < a + 1 → IsZero (K'0.X n)) ∧
      (∀ n : ℤ, a + 1 < n → IsZero (K0.X n) → IsZero (K'0.X n)) ∧
      Nonempty ((⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩ : BoundedProj B) ≅
        ⟨(HomotopyCategory.quotient _ _).obj K'0, hK'⟩) := by
  classical
  have hproj_a : Projective (K0.X a) := (hK.2 a).1
  have hfin_a : Module.Finite B (K0.X a) := (hK.2 a).2
  have hproj_ap1 : Projective (K0.X (a + 1)) := (hK.2 (a + 1)).1
  have hfin_ap1 : Module.Finite B (K0.X (a + 1)) := (hK.2 (a + 1)).2
  -- Retract K0.X a into a f.g. free module Fin t → B
  obtain ⟨T, hT⟩ := Module.finite_def.mp hfin_a
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let πT : ModuleCat.of B (Fin T.card → B) ⟶ K0.X a := ModuleCat.ofHom
    { toFun := fun v => ∑ t : Fin T.card, v t • (eT t : K0.X a)
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
  have hπT : Epi πT := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    have hy : y ∈ Submodule.span B (T : Set (K0.X a)) := by rw [hT]; trivial
    refine Submodule.span_induction (p := fun z _ => ∃ v : Fin T.card → B, πT v = z)
      (fun z hz => by
        refine ⟨fun t => if t = eT.symm ⟨z, hz⟩ then 1 else 0, ?_⟩
        change ∑ t : Fin T.card, (if t = eT.symm ⟨z, hz⟩ then (1 : B) else 0) • (eT t : K0.X a) = z
        rw [Finset.sum_eq_single (eT.symm ⟨z, hz⟩)]
        · simp
        · intro t _ ht; simp [ht]
        · intro h; exact (h (Finset.mem_univ _)).elim)
      ⟨0, map_zero πT.hom⟩
      (fun _ _ _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ => ⟨v₁ + v₂, by rw [map_add πT.hom, h₁, h₂]⟩)
      (fun c _ _ ⟨v, hv⟩ => ⟨c • v, by rw [map_smul πT.hom, hv]⟩)
      hy
  let ιT : K0.X a ⟶ ModuleCat.of B (Fin T.card → B) := Projective.factorThru (𝟙 (K0.X a)) πT
  have hιTπT : ιT ≫ πT = 𝟙 (K0.X a) := Projective.factorThru_comp _ _
  -- For each coordinate t, lift (ιT ≫ proj t) to a chain map K0 ⟶ (singleC B)[-a], get null-homotopy
  let SBm := (CochainComplex.shiftFunctor (ModuleCat.{0} B) (-a)).obj (singleC (ModuleCat.of B B))
  let ea : SBm.X a ≅ ModuleCat.of B B := (singleC (ModuleCat.of B B)).XIsoOfEq (show a + -a = 0 by omega)
  have hSBm_d_zero : ∀ i j : ℤ, SBm.d i j = 0 := fun i j => by
    change (-a).negOnePow • (0 : (singleC (ModuleCat.of B B)).X (i + -a) ⟶ (singleC (ModuleCat.of B B)).X (j + -a)) = 0
    exact smul_zero _
  have hnull_coord : ∀ t : Fin T.card, ∃ h : K0.X (a + 1) ⟶ ModuleCat.of B B,
      K0.d a (a + 1) ≫ h = ιT ≫ ModuleCat.ofHom (LinearMap.proj t) := fun t => by
    let g0 : K0.X a ⟶ ModuleCat.of B B := ιT ≫ ModuleCat.ofHom (LinearMap.proj t)
    let ψ : K0 ⟶ SBm :=
      { f := fun n =>
          if h : n = a then
            (eqToIso (by rw [h])).hom ≫ g0 ≫ ea.inv ≫ (eqToIso (by rw [h])).inv
          else 0
        comm' := fun i j hij => by
          rw [hSBm_d_zero i j, comp_zero]
          by_cases hj : j = a
          · have hia : i < a := by
              have : i + 1 = j := hij
              omega
            rw [(hzero_below i hia).eq_of_src (K0.d i j) 0, zero_comp]
          · rw [dif_neg hj, comp_zero] }
    let eSh := boundedProjShiftObjIso (singleC (ModuleCat.of B B))
      (singleC_mem_boundedProj (ModuleCat.of B B)) (-a)
    let ψK : (⟨(HomotopyCategory.quotient _ _).obj K0, hK⟩ : BoundedProj B) ⟶
        (shiftFunctor (BoundedProj B) (-a)).obj (singleK (ModuleCat.of B B)) :=
      ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map ψ ≫ eSh.inv)
    have hψK0 : ψK = 0 := Subsingleton.elim ψK 0
    have hq0 : (HomotopyCategory.quotient _ _).map ψ = (HomotopyCategory.quotient _ _).map 0 := by
      rw [Functor.map_zero]
      have h1 : ((HomotopyCategory.quotient _ _).map ψ ≫ eSh.inv) = 0 := congrArg (fun u => u.hom) hψK0
      have h2 : ((HomotopyCategory.quotient _ _).map ψ ≫ eSh.inv) ≫ eSh.hom = 0 ≫ eSh.hom :=
        congrArg (fun u => u ≫ eSh.hom) h1
      rw [Category.assoc, eSh.inv_hom_id, Category.comp_id, zero_comp] at h2
      exact h2
    let H := HomotopyCategory.homotopyOfEq _ _ hq0
    have hc := H.comm a
    have hdPrev : prevD a H.hom = 0 := by
      rw [prevD_eq _ (show (ComplexShape.up ℤ).Rel (a - 1) a by simp), hSBm_d_zero, comp_zero]
    have hdNext : dNext a H.hom = K0.d a (a + 1) ≫ H.hom (a + 1) a :=
      dNext_eq _ (show (ComplexShape.up ℤ).Rel a (a + 1) by simp)
    rw [hdPrev, hdNext, add_zero] at hc
    simp only [HomologicalComplex.zero_f_apply, add_zero] at hc
    refine ⟨H.hom (a + 1) a ≫ ea.hom, ?_⟩
    rw [← Category.assoc, ← hc]
    simp [ψ, g0]
  let hcoord (t : Fin T.card) : K0.X (a + 1) ⟶ ModuleCat.of B B := (hnull_coord t).choose
  have hhcoord : ∀ t : Fin T.card, K0.d a (a + 1) ≫ hcoord t =
      ιT ≫ ModuleCat.ofHom (LinearMap.proj t) := fun t => (hnull_coord t).choose_spec
  let rFree : K0.X (a + 1) ⟶ ModuleCat.of B (Fin T.card → B) := ModuleCat.ofHom
    { toFun := fun x t => hcoord t x
      map_add' := fun x y => by funext t; exact map_add (hcoord t).hom x y
      map_smul' := fun c x => by funext t; exact map_smul (hcoord t).hom c x }
  let r : K0.X (a + 1) ⟶ K0.X a := rFree ≫ πT
  have hr : K0.d a (a + 1) ≫ r = 𝟙 (K0.X a) := by
    have h1 : K0.d a (a + 1) ≫ rFree = ιT := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; funext t
      exact congrArg (fun u => u x) (hhcoord t)
    rw [← Category.assoc, h1, hιTπT]
  -- Now K0.X (a + 1) = im(d a (a+1)) ⊕ ker(r)
  let KerObj : ModuleCat.{0} B := ModuleCat.of B (LinearMap.ker r.hom)
  let ιKer : KerObj ⟶ K0.X (a + 1) := ModuleCat.ofHom (LinearMap.ker r.hom).subtype
  let πKer : K0.X (a + 1) ⟶ KerObj := ModuleCat.ofHom
    { toFun := fun x => ⟨x - K0.d a (a + 1) (r x), by
        rw [LinearMap.mem_ker, map_sub r.hom]
        have hdr : r (K0.d a (a + 1) (r x)) = r x := congrArg (fun u => u (r x)) hr
        exact sub_eq_zero.mpr hdr.symm⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c x => Subtype.ext (by simp [map_smul, smul_sub]) }
  have hιπKer : ιKer ≫ πKer = 𝟙 KerObj := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply Subtype.ext
    change x.1 - K0.d a (a + 1) (r x.1) = x.1
    rw [LinearMap.mem_ker.mp x.2, map_zero (K0.d a (a + 1)).hom, sub_zero]
  have hπιKer : πKer ≫ ιKer = 𝟙 (K0.X (a + 1)) - r ≫ K0.d a (a + 1) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  have hKer_proj : Projective KerObj := by
    constructor
    intro E X f e he
    refine ⟨ιKer ≫ Projective.factorThru (πKer ≫ f) e, ?_⟩
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hιπKer, Category.id_comp]
  have hKer_fin : Module.Finite B KerObj :=
    Module.Finite.of_surjective πKer.hom (fun y => ⟨ιKer y, congrArg (fun u => u y) hιπKer⟩)
  -- Build K'0: replace degree a with PUnit, degree a + 1 with KerObj
  let X' (n : ℤ) : ModuleCat.{0} B :=
    if n = a then ModuleCat.of B PUnit
    else if n = a + 1 then KerObj
    else K0.X n
  let ιMap (n : ℤ) : X' n ⟶ K0.X n :=
    if h1 : n = a then 0
    else if h2 : n = a + 1 then
      (eqToIso (by simp [X', h2])).hom ≫ ιKer ≫ (eqToIso (by rw [h2])).inv
    else
      (eqToIso (by simp [X', h1, h2])).hom
  let πMap (n : ℤ) : K0.X n ⟶ X' n :=
    if h1 : n = a then 0
    else if h2 : n = a + 1 then
      (eqToIso (by rw [h2])).hom ≫ πKer ≫ (eqToIso (by simp [X', h2])).inv
    else
      (eqToIso (by simp [X', h1, h2])).inv
  have hιπ_n : ∀ n : ℤ, ιMap n ≫ πMap n = 𝟙 (X' n) := fun n => by
    dsimp only [ιMap, πMap]
    by_cases h1 : n = a
    · rw [dif_pos h1, dif_pos h1, zero_comp]
      have hz : IsZero (X' n) := by dsimp only [X']; rw [if_pos h1]; exact ModuleCat.isZero_of_subsingleton _
      exact hz.eq_of_src _ _
    · rw [dif_neg h1, dif_neg h1]
      by_cases h2 : n = a + 1
      · rw [dif_pos h2, dif_pos h2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc ιKer πKer, hιπKer,
          Category.id_comp, Iso.hom_inv_id]
      · rw [dif_neg h2, dif_neg h2]; simp
  have hπι_n : ∀ n : ℤ, πMap n ≫ ιMap n =
      if h1 : n = a then 0
      else if h2 : n = a + 1 then
        𝟙 (K0.X n) - (eqToIso (by rw [h2])).hom ≫ r ≫ K0.d a (a + 1) ≫ (eqToIso (by rw [h2])).inv
      else 𝟙 (K0.X n) := fun n => by
    dsimp only [ιMap, πMap]
    by_cases h1 : n = a
    · rw [dif_pos h1, dif_pos h1, dif_pos h1]; simp
    · rw [dif_neg h1, dif_neg h1, dif_neg h1]
      by_cases h2 : n = a + 1
      · rw [dif_pos h2, dif_pos h2, dif_pos h2]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc πKer ιKer, hπιKer]
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Iso.hom_inv_id]
        simp [Category.assoc]
      · rw [dif_neg h2, dif_neg h2, dif_neg h2]; simp
  have hd_comm_ι : ∀ i j : ℤ, ιMap i ≫ K0.d i j ≫ (πMap j ≫ ιMap j) = ιMap i ≫ K0.d i j := by
    intro i j
    rw [hπι_n j]
    by_cases h1 : j = a
    · rw [dif_pos h1, comp_zero]
      subst j
      by_cases hrel : i + 1 = a
      · have hz : IsZero (K0.X i) := hzero_below i (by omega)
        rw [hz.eq_of_src (K0.d i a) 0, comp_zero]
      · rw [K0.shape i a hrel, comp_zero]
    · rw [dif_neg h1]
      by_cases h2 : j = a + 1
      · rw [dif_pos h2]
        subst j
        by_cases hi : i = a
        · subst i
          dsimp only [ιMap]
          rw [dif_pos rfl, zero_comp, zero_comp]
        · rw [K0.shape i (a + 1) (fun h => hi (by change i + 1 = a + 1 at h; omega)),
            zero_comp, comp_zero]
      · rw [dif_neg h2, Category.comp_id]
  have hd_comm_π : ∀ i j : ℤ, (πMap i ≫ ιMap i) ≫ K0.d i j ≫ πMap j = K0.d i j ≫ πMap j := by
    intro i j
    rw [hπι_n i]
    by_cases h1 : i = a
    · rw [dif_pos h1, zero_comp]
      subst i
      by_cases hj : j = a + 1
      · subst j
        dsimp only [πMap]
        rw [dif_neg (by omega), dif_pos rfl]
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
        have hdp : K0.d a (a + 1) ≫ πKer = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          apply Subtype.ext
          change K0.d a (a + 1) x - K0.d a (a + 1) (r (K0.d a (a + 1) x)) = 0
          have hrx : r (K0.d a (a + 1) x) = x := congrArg (fun u => u x) hr
          rw [hrx, sub_self]
        rw [← Category.assoc (K0.d a (a + 1)), hdp, zero_comp]
      · rw [K0.shape a j (fun h => hj (by change a + 1 = j at h; omega)), zero_comp]
    · rw [dif_neg h1]
      by_cases h2 : i = a + 1
      · rw [dif_pos h2]
        subst i
        rw [Preadditive.sub_comp, Category.id_comp]
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
        have hdd : K0.d a (a + 1) ≫ K0.d (a + 1) j = 0 := K0.d_comp_d a (a + 1) j
        rw [Category.assoc r, ← Category.assoc (K0.d a (a + 1)), hdd, zero_comp, comp_zero, sub_zero]
      · rw [dif_neg h2, Category.id_comp]
  let K'0 : CochainComplex (ModuleCat.{0} B) ℤ :=
    { X := X'
      d := fun i j => ιMap i ≫ K0.d i j ≫ πMap j
      shape := fun i j h => by rw [K0.shape i j h, zero_comp, comp_zero]
      d_comp_d' := fun i j k _ _ => by
        calc (ιMap i ≫ K0.d i j ≫ πMap j) ≫ (ιMap j ≫ K0.d j k ≫ πMap k)
            = (ιMap i ≫ K0.d i j ≫ (πMap j ≫ ιMap j)) ≫ K0.d j k ≫ πMap k := by simp only [Category.assoc]
          _ = (ιMap i ≫ K0.d i j) ≫ K0.d j k ≫ πMap k := by rw [hd_comm_ι i j]
          _ = ιMap i ≫ (K0.d i j ≫ K0.d j k) ≫ πMap k := by simp only [Category.assoc]
          _ = 0 := by rw [K0.d_comp_d, zero_comp, comp_zero] }
  have hK' : boundedProjProp B ((HomotopyCategory.quotient _ _).obj K'0) := by
    obtain ⟨⟨a0, b0, hab0⟩, hpf0⟩ := hK
    refine ⟨⟨a + 1, b0, fun n hn => ?_⟩, fun n => ?_⟩
    · change IsZero (X' n)
      dsimp only [X']
      by_cases h1 : n = a
      · rw [if_pos h1]; exact ModuleCat.isZero_of_subsingleton _
      · rw [if_neg h1]
        by_cases h2 : n = a + 1
        · rw [if_pos h2]
          have hnb : b0 < n := by omega
          have hz : IsZero (K0.X (a + 1)) := h2 ▸ hab0 n (Or.inr hnb)
          exact IsZero.of_mono ιKer hz
        · rw [if_neg h2]
          by_cases hlt : n < a
          · exact hzero_below n hlt
          · exact hab0 n (by omega)
    · change Projective (X' n) ∧ Module.Finite B (X' n)
      by_cases h1 : n = a
      · let e : X' n ≅ ModuleCat.of B PUnit := eqToIso (by dsimp only [X']; rw [if_pos h1])
        have : Module.Finite B (ModuleCat.of B PUnit) := moduleCat_punit_finite B
        exact ⟨Projective.of_iso e.symm (moduleCat_punit_projective B),
          Module.Finite.equiv e.symm.toLinearEquiv⟩
      · by_cases h2 : n = a + 1
        · let e : X' n ≅ KerObj := eqToIso (by dsimp only [X']; rw [if_neg h1, if_pos h2])
          have : Module.Finite B KerObj := hKer_fin
          exact ⟨Projective.of_iso e.symm hKer_proj, Module.Finite.equiv e.symm.toLinearEquiv⟩
        · let e : X' n ≅ K0.X n := eqToIso (by dsimp only [X']; rw [if_neg h1, if_neg h2])
          have : Projective (K0.X n) := (hpf0 n).1
          have : Module.Finite B (K0.X n) := (hpf0 n).2
          exact ⟨Projective.of_iso e.symm inferInstance, Module.Finite.equiv e.symm.toLinearEquiv⟩
  let ιC : K'0 ⟶ K0 :=
    { f := ιMap
      comm' := fun i j _ => by
        change ιMap i ≫ K0.d i j = (ιMap i ≫ K0.d i j ≫ πMap j) ≫ ιMap j
        rw [Category.assoc, Category.assoc]
        exact (hd_comm_ι i j).symm }
  let πC : K0 ⟶ K'0 :=
    { f := πMap
      comm' := fun i j _ => by
        change πMap i ≫ (ιMap i ≫ K0.d i j ≫ πMap j) = K0.d i j ≫ πMap j
        rw [← Category.assoc]
        exact hd_comm_π i j }
  have hιπC : ιC ≫ πC = 𝟙 K'0 := by apply HomologicalComplex.hom_ext; intro n; exact hιπ_n n
  let hHom (i j : ℤ) : K0.X i ⟶ K0.X j :=
    if h1 : i = a + 1 then
      if h2 : j = a then
        (eqToIso (by rw [h1])).hom ≫ r ≫ (eqToIso (by rw [h2])).inv
      else 0
    else 0
  have hπιC_hom : Homotopy (𝟙 K0) (πC ≫ ιC) :=
    { hom := hHom
      zero := fun i j h => by
        dsimp only [hHom]
        split_ifs with h1 h2
        · exfalso; apply h; change j + 1 = i; omega
        · rfl
        · rfl
      comm := fun n => by
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
        change 𝟙 (K0.X n) = K0.d n (n + 1) ≫ hHom (n + 1) n + hHom n (n - 1) ≫ K0.d (n - 1) n + πMap n ≫ ιMap n
        rw [hπι_n n]
        by_cases h1 : n = a
        · subst n
          rw [dif_pos rfl, add_zero]
          have hd2 : hHom a (a - 1) = 0 := by dsimp only [hHom]; rw [dif_neg (by omega)]
          have hd1 : hHom (a + 1) a = r := by dsimp only [hHom]; rw [dif_pos rfl, dif_pos rfl]; simp
          rw [hd1, hd2, zero_comp, add_zero, hr]
        · rw [dif_neg h1]
          by_cases h2 : n = a + 1
          · subst n
            rw [dif_pos rfl]
            have hna : (a + 1) - 1 = a := by omega
            have hd1 : hHom (a + 1 + 1) (a + 1) = 0 := by dsimp only [hHom]; rw [dif_neg (by omega)]
            have hd2 : hHom (a + 1) (a + 1 - 1) = r ≫ (eqToIso (by rw [hna])).inv := by
              dsimp only [hHom]; rw [dif_pos rfl, dif_pos hna]; simp
            rw [hd1, hd2, comp_zero, zero_add]
            simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
            have hstep : (eqToIso (by rw [hna])).inv ≫ K0.d (a + 1 - 1) (a + 1) = K0.d a (a + 1) :=
              HomologicalComplex.XIsoOfEq_hom_comp_d K0 hna.symm (a + 1)
            rw [Category.assoc r, hstep]
            abel
          · rw [dif_neg h2]
            have hd1 : hHom (n + 1) n = 0 := by
              dsimp only [hHom]
              by_cases hna : n + 1 = a + 1
              · exfalso; exact h1 (by omega)
              · rw [dif_neg hna]
            have hd2 : hHom n (n - 1) = 0 := by dsimp only [hHom]; rw [dif_neg h2]
            rw [hd1, hd2, comp_zero, zero_comp, zero_add, zero_add] }
  let q := HomotopyCategory.quotient (ModuleCat.{0} B) (ComplexShape.up ℤ)
  refine ⟨K'0, hK', fun n hn => ?_, fun n hn hz => ?_, ⟨?_⟩⟩
  · change IsZero (X' n)
    dsimp only [X']
    by_cases h1 : n = a
    · rw [if_pos h1]; exact ModuleCat.isZero_of_subsingleton _
    · rw [if_neg h1, if_neg (by omega)]
      exact hzero_below n (by omega)
  · change IsZero (X' n)
    dsimp only [X']
    rw [if_neg (by omega), if_neg (by omega)]
    exact hz
  · exact
      { hom := ObjectProperty.homMk (q.map πC)
        inv := ObjectProperty.homMk (q.map ιC)
        hom_inv_id := by
          apply ObjectProperty.hom_ext
          change q.map πC ≫ q.map ιC = 𝟙 _
          rw [← q.map_comp, ← q.map_id]
          exact (HomotopyCategory.eq_of_homotopy _ _ hπιC_hom).symm
        inv_hom_id := by
          apply ObjectProperty.hom_ext
          change q.map ιC ≫ q.map πC = 𝟙 _
          rw [← q.map_comp, hιπC, q.map_id] }

/-- Strip a complex concentrated in degrees <= 0 down to singleK P when Hom(K, B[m]) = 0 for m > 0. -/
lemma strip_to_single {B : Type} [Ring B] (K : BoundedProj B)
    (hvan_pos : ∀ m : ℤ, 0 < m →
      Subsingleton (singleK (ModuleCat.of B B) ⟶ (shiftFunctor (BoundedProj B) m).obj K))
    (hvan_neg : ∀ m : ℤ, 0 < m →
      Subsingleton (K ⟶ (shiftFunctor (BoundedProj B) m).obj (singleK (ModuleCat.of B B)))) :
    ∃ (P : ModuleCat.{0} B) (_ : Projective P) (_ : Module.Finite B P),
      Nonempty (K ≅ singleK P) := by
  obtain ⟨K0, hK0, hzero_pos, ⟨ePos⟩⟩ := strip_above_zero K hvan_pos
  have hvan_neg0 : ∀ m : ℤ, 0 < m →
      Subsingleton ((⟨(HomotopyCategory.quotient _ _).obj K0, hK0⟩ : BoundedProj B) ⟶
        (shiftFunctor (BoundedProj B) m).obj (singleK (ModuleCat.of B B))) :=
    fun m hm => (Iso.homCongr ePos (Iso.refl _)).subsingleton_congr.mp (hvan_neg m hm)
  have ⟨⟨a0, _, hab0⟩, _⟩ := hK0
  let d : ℕ := Int.toNat (max (-a0) 0)
  have hzero_neg : ∀ n : ℤ, n < -(d : ℤ) → IsZero (K0.X n) := fun n hn =>
    hab0 n (Or.inl (by omega))
  have hstrip_neg : ∀ k : ℕ, ∀ (L0 : CochainComplex (ModuleCat.{0} B) ℤ)
      (hL : boundedProjProp B ((HomotopyCategory.quotient _ _).obj L0)),
      (∀ n : ℤ, 0 < n → IsZero (L0.X n)) →
      (∀ n : ℤ, n < -(k : ℤ) → IsZero (L0.X n)) →
      (∀ m : ℤ, 0 < m →
        Subsingleton ((⟨(HomotopyCategory.quotient _ _).obj L0, hL⟩ : BoundedProj B) ⟶
          (shiftFunctor (BoundedProj B) m).obj (singleK (ModuleCat.of B B)))) →
      ∃ (M0 : CochainComplex (ModuleCat.{0} B) ℤ)
        (hM : boundedProjProp B ((HomotopyCategory.quotient _ _).obj M0)),
        (∀ n : ℤ, n ≠ 0 → IsZero (M0.X n)) ∧
        Nonempty ((⟨(HomotopyCategory.quotient _ _).obj L0, hL⟩ : BoundedProj B) ≅
          ⟨(HomotopyCategory.quotient _ _).obj M0, hM⟩) := by
    intro k
    induction k with
    | zero =>
      intro L0 hL hpos hneg _
      refine ⟨L0, hL, fun n hn => ?_, ⟨Iso.refl _⟩⟩
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact hneg n (by simpa using hlt)
      · exact hpos n hgt
    | succ k ih =>
      intro L0 hL hpos hneg hv
      have hsub_k : Subsingleton ((⟨(HomotopyCategory.quotient _ _).obj L0, hL⟩ : BoundedProj B) ⟶
          (shiftFunctor (BoundedProj B) (-(-(k + 1 : ℤ)))).obj (singleK (ModuleCat.of B B))) := by
        simpa using hv (k + 1 : ℤ) (by omega)
      obtain ⟨L'0, hL', hneg', hpos', ⟨e1⟩⟩ :=
        strip_bottom_degree L0 hL (-(k + 1 : ℤ)) (by simpa using hneg) hsub_k
      have hpos'' : ∀ n : ℤ, 0 < n → IsZero (L'0.X n) := fun n hn =>
        hpos' n (by omega) (hpos n hn)
      have hneg'' : ∀ n : ℤ, n < -(k : ℤ) → IsZero (L'0.X n) := fun n hn =>
        hneg' n (by omega)
      have hv' : ∀ m : ℤ, 0 < m →
          Subsingleton ((⟨(HomotopyCategory.quotient _ _).obj L'0, hL'⟩ : BoundedProj B) ⟶
            (shiftFunctor (BoundedProj B) m).obj (singleK (ModuleCat.of B B))) :=
        fun m hm => (Iso.homCongr e1 (Iso.refl _)).subsingleton_congr.mp (hv m hm)
      obtain ⟨M0, hM, hne0, ⟨e2⟩⟩ := ih L'0 hL' hpos'' hneg'' hv'
      exact ⟨M0, hM, hne0, ⟨e1 ≪≫ e2⟩⟩
  obtain ⟨M0, hM, hne0, ⟨eNeg⟩⟩ := hstrip_neg d K0 hK0 hzero_pos hzero_neg hvan_neg0
  have hproj0 : Projective (M0.X 0) := (hM.2 0).1
  have hfin0 : Module.Finite B (M0.X 0) := (hM.2 0).2
  let eSingleC : M0 ≅ singleC (M0.X 0) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n =>
        match n with
        | Int.ofNat 0 => Iso.refl (M0.X 0)
        | Int.ofNat (k + 1) =>
            (hne0 (Int.ofNat (k + 1)) (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))).iso
              (ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit))
        | Int.negSucc k =>
            (hne0 (Int.negSucc k) (Int.negSucc_ne_zero k)).iso
              (ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit)))
      (fun i j _ => by
        by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := by intro h; subst h; simp at *
          have hz : IsZero ((singleC (M0.X 0)).X j) := singleObj_isZero_ne (M0.X 0) hj
          exact hz.eq_of_tgt _ _
        · exact (hne0 i hi).eq_of_src _ _)
  let eSingle : (⟨(HomotopyCategory.quotient _ _).obj M0, hM⟩ : BoundedProj B) ≅ singleK (M0.X 0) :=
    ObjectProperty.isoMk _ ((HomotopyCategory.quotient _ _).mapIso eSingleC)
  exact ⟨M0.X 0, hproj0, hfin0, ⟨ePos ≪≫ eNeg ≪≫ eSingle⟩⟩

/-- Transported Serre functor SB = e.inverse ⋙ twistK ⋙ e.functor on BoundedProj B. -/
noncomputable def serreB {B : Type} [Ring B] (e : BoundedProj A12 ≌ BoundedProj B) :
    BoundedProj B ⥤ BoundedProj B :=
  e.inverse ⋙ twistK ⋙ e.functor

/-- SB^3 ≅ 𝟭 (BoundedProj B). -/
noncomputable def serreBCubeIso {B : Type} [Ring B] (e : BoundedProj A12 ≌ BoundedProj B) :
    serreB e ⋙ serreB e ⋙ serreB e ≅ 𝟭 (BoundedProj B) :=
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerLeft e.inverse (
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft twistK (
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
      Functor.leftUnitor _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft twistK (
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight e.unitIso.symm _ ≪≫
        Functor.leftUnitor _) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight twistKCubeIso e.functor ≪≫
    Functor.leftUnitor e.functor) ≪≫
  e.counitIso

/-- Shift commutation isomorphism for twistK. -/
noncomputable def twistKShiftIso (X : BoundedProj A12) (m : ℤ) :
    twistK.obj ((shiftFunctor (BoundedProj A12) m).obj X) ≅
    (shiftFunctor (BoundedProj A12) m).obj (twistK.obj X) :=
  ObjectProperty.isoMk _
    ((twistMod.mapHomotopyCategory (ComplexShape.up ℤ)).mapIso
        (((boundedProjProp A12).ι.commShiftIso m).app X) ≪≫
      (((twistMod.mapHomotopyCategory (ComplexShape.up ℤ)).commShiftIso m).app X.obj) ≪≫
      (((boundedProjProp A12).ι.commShiftIso m).app (twistK.obj X)).symm)

/-- Shift commutation isomorphism for e.inverse when e.functor commutes with shifts. -/
noncomputable def inverseShiftIso {B : Type} [Ring B] (e : BoundedProj A12 ≌ BoundedProj B)
    [e.functor.CommShift ℤ] (X : BoundedProj B) (m : ℤ) :
    e.inverse.obj ((shiftFunctor (BoundedProj B) m).obj X) ≅
    (shiftFunctor (BoundedProj A12) m).obj (e.inverse.obj X) :=
  e.inverse.mapIso ((shiftFunctor (BoundedProj B) m).mapIso (e.counitIso.app X).symm) ≪≫
  e.inverse.mapIso (((e.functor.commShiftIso m).app (e.inverse.obj X)).symm) ≪≫
  (e.unitIso.app ((shiftFunctor (BoundedProj A12) m).obj (e.inverse.obj X))).symm

/-- Shift commutation isomorphism for serreB e. -/
noncomputable def serreBShiftIso {B : Type} [Ring B] (e : BoundedProj A12 ≌ BoundedProj B)
    [e.functor.CommShift ℤ] (X : BoundedProj B) (m : ℤ) :
    (serreB e).obj ((shiftFunctor (BoundedProj B) m).obj X) ≅
    (shiftFunctor (BoundedProj B) m).obj ((serreB e).obj X) :=
  e.functor.mapIso (twistK.mapIso (inverseShiftIso e X m)) ≪≫
  e.functor.mapIso (twistKShiftIso (e.inverse.obj X) m) ≪≫
  (e.functor.commShiftIso m).app (twistK.obj (e.inverse.obj X))

/-- Transported Serre vanishing on BoundedProj B. -/
lemma serreB_subsingleton_iff {B : Type} [Ring B] (e : BoundedProj A12 ≌ BoundedProj B)
    (U V : BoundedProj B) :
    Subsingleton (U ⟶ (serreB e).obj V) ↔ Subsingleton (V ⟶ U) := by
  have h1 : Subsingleton (U ⟶ (serreB e).obj V) ↔
      Subsingleton (e.inverse.obj U ⟶ e.inverse.obj ((serreB e).obj V)) :=
    e.fullyFaithfulInverse.homEquiv.subsingleton_congr
  have h2 : Subsingleton (e.inverse.obj U ⟶ e.inverse.obj ((serreB e).obj V)) ↔
      Subsingleton (e.inverse.obj U ⟶ twistK.obj (e.inverse.obj V)) :=
    (Iso.homCongr (Iso.refl _) (e.unitIso.app (twistK.obj (e.inverse.obj V))).symm).subsingleton_congr
  have h3 : Subsingleton (V ⟶ U) ↔ Subsingleton (e.inverse.obj V ⟶ e.inverse.obj U) :=
    e.fullyFaithfulInverse.homEquiv.subsingleton_congr
  rw [h1, h2, serre_subsingleton_iff, ← h3]

/-- Main theorem of Section 8: SB = serreB e permutes the indecomposable projectives
singleK (D.Q r) via a permutation π : Equiv.Perm (Fin D.n). -/
lemma exists_serre_perm {B : Type} [Ring B] [Algebra ℂ B] [Module.Finite ℂ B]
    (D : IndecompProjData B)
    (e : BoundedProj A12 ≌ BoundedProj B) [e.functor.CommShift ℤ] [e.functor.Linear ℂ] :
    ∃ π : Equiv.Perm (Fin D.n),
      ∀ r : Fin D.n,
        have _ : Projective (D.Q r) := D.Q_proj r
        have _ : Module.Finite B (D.Q r) := D.Q_fin r
        have _ : Projective (D.Q (π r)) := D.Q_proj (π r)
        have _ : Module.Finite B (D.Q (π r)) := D.Q_fin (π r)
        Nonempty ((serreB e).obj (singleK (D.Q r)) ≅ singleK (D.Q (π r))) := by
  let SB := serreB e
  have htwist_zero : ∀ {X Y : BoundedProj A12}, twistK.map (0 : X ⟶ Y) = 0 := fun {X Y} => by
    apply ObjectProperty.hom_ext
    change (twistMod.mapHomotopyCategory (ComplexShape.up ℤ)).map 0 = 0
    exact Functor.map_zero (twistMod.mapHomotopyCategory (ComplexShape.up ℤ)) X.obj Y.obj
  have hfun_zero : ∀ {X Y : BoundedProj A12}, e.functor.map (0 : X ⟶ Y) = 0 := fun {X Y} => by
    simp
  have hinv_zero : ∀ {X Y : BoundedProj B}, e.inverse.map (0 : X ⟶ Y) = 0 := fun {X Y} => by
    apply e.functor.map_injective
    have h1 := (e.counitIso.hom.naturality (0 : X ⟶ Y))
    dsimp at h1
    rw [comp_zero] at h1
    have h2 : e.functor.map (e.inverse.map (0 : X ⟶ Y)) = 0 := by
      have := congrArg (fun u => u ≫ e.counitIso.inv.app Y) h1
      simp only [Category.assoc, Iso.hom_inv_id_app, zero_comp] at this
      dsimp only [Functor.comp_obj] at this
      rw [Category.comp_id] at this
      exact this
    rw [h2, hfun_zero]
  have hSB_zero : ∀ {X Y : BoundedProj B}, SB.map (0 : X ⟶ Y) = 0 := fun {X Y} => by
    change e.functor.map (twistK.map (e.inverse.map (0 : X ⟶ Y))) = 0
    rw [hinv_zero, htwist_zero, hfun_zero]
  let B0 : BoundedProj B := singleK (ModuleCat.of B B)
  let K : BoundedProj B := SB.obj B0
  let L : BoundedProj B := SB.obj K
  -- Step 1: Hom(B0, K[m]) = 0 for all m ≠ 0
  have hK_pos : ∀ m : ℤ, m ≠ 0 → Subsingleton (B0 ⟶ (shiftFunctor (BoundedProj B) m).obj K) := by
    intro m hm
    have h1 : Subsingleton (B0 ⟶ (shiftFunctor (BoundedProj B) m).obj K) ↔
        Subsingleton (B0 ⟶ SB.obj ((shiftFunctor (BoundedProj B) m).obj B0)) :=
      (Iso.homCongr (Iso.refl _) (serreBShiftIso e B0 m).symm).subsingleton_congr
    rw [h1, serreB_subsingleton_iff, shift_right_subsingleton_iff]
    exact singleK_shift_subsingleton_of_ne_zero (ModuleCat.of B B) (ModuleCat.of B B) (neg_ne_zero.mpr hm)
  -- Strip K above 0 to get K ≅ K0 with K0 in degrees ≤ 0
  obtain ⟨K0, hK0, hK0_pos, ⟨eK0⟩⟩ := strip_above_zero K (fun m hm => hK_pos m (ne_of_gt hm))
  -- Step 2: For m > 0, Hom(K, B0[-m]) = 0 because B0[-m] sits in degree +m > 0!
  have hK_neg_shift : ∀ m : ℤ, 0 < m →
      Subsingleton (K ⟶ (shiftFunctor (BoundedProj B) (-m)).obj B0) := by
    intro m hm
    rw [(Iso.homCongr eK0 (Iso.refl _)).subsingleton_congr]
    apply subsingleton_of_forall_eq 0
    intro φ
    let Bm := (CochainComplex.shiftFunctor (ModuleCat.{0} B) (-m)).obj (singleC (ModuleCat.of B B))
    let eSh := boundedProjShiftObjIso (singleC (ModuleCat.of B B))
      (singleC_mem_boundedProj (ModuleCat.of B B)) (-m)
    let φ' : (HomotopyCategory.quotient _ _).obj K0 ⟶ (HomotopyCategory.quotient _ _).obj Bm :=
      φ.hom ≫ eSh.hom
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective φ'
    have hg0 : g = 0 := by
      apply HomologicalComplex.hom_ext; intro n
      by_cases hn : n = m
      · subst n
        exact (hK0_pos m hm).eq_of_src _ _
      · have hz : IsZero (Bm.X n) :=
          IsZero.of_iso (singleObj_isZero_ne (ModuleCat.of B B) (by omega))
            ((singleC (ModuleCat.of B B)).shiftFunctorObjXIso (-m) n (n + -m) rfl)
        exact hz.eq_of_tgt _ _
    apply ObjectProperty.hom_ext
    have hφ'0 : φ' = 0 := by rw [← hg, hg0]; exact Functor.map_zero _ _ _
    have h1 : (φ.hom ≫ eSh.hom) ≫ eSh.inv = 0 ≫ eSh.inv := congrArg (fun u => u ≫ eSh.inv) hφ'0
    rw [Category.assoc, eSh.hom_inv_id, Category.comp_id, zero_comp] at h1
    exact h1
  -- Deduce Hom(B0, L[m]) = 0 for all m > 0 via Serre on (B0[-m], K)
  have hL_pos : ∀ m : ℤ, 0 < m → Subsingleton (B0 ⟶ (shiftFunctor (BoundedProj B) m).obj L) := by
    intro m hm
    have h1 : Subsingleton (B0 ⟶ (shiftFunctor (BoundedProj B) m).obj L) ↔
        Subsingleton ((shiftFunctor (BoundedProj B) (-m)).obj B0 ⟶ L) := by
      rw [shift_right_subsingleton_iff, neg_neg]
    rw [h1, serreB_subsingleton_iff]
    exact hK_neg_shift m hm
  -- Step 3: For all m > 0, Hom(L, B0[m]) = 0 via Serre on (B0[m], L) and SB(L) ≅ B0
  have hL_neg : ∀ m : ℤ, 0 < m → Subsingleton (L ⟶ (shiftFunctor (BoundedProj B) m).obj B0) := by
    intro m hm
    rw [← serreB_subsingleton_iff e ((shiftFunctor (BoundedProj B) m).obj B0) L]
    have h1 : Subsingleton ((shiftFunctor (BoundedProj B) m).obj B0 ⟶ SB.obj L) ↔
        Subsingleton ((shiftFunctor (BoundedProj B) m).obj B0 ⟶ B0) :=
      (Iso.homCongr (Iso.refl _) ((serreBCubeIso e).app B0)).subsingleton_congr
    rw [h1, shift_right_subsingleton_iff]
    exact singleK_shift_subsingleton_of_ne_zero (ModuleCat.of B B) (ModuleCat.of B B) (by omega)
  -- Strip L to singleK P'
  obtain ⟨P', _, _, ⟨eL⟩⟩ := strip_to_single L hL_pos hL_neg
  -- Step 4: Now Hom(K, B0[m]) = 0 for all m > 0 via Serre on (B0[m], K) and SB(K) = L ≅ singleK P'
  have hK_neg : ∀ m : ℤ, 0 < m → Subsingleton (K ⟶ (shiftFunctor (BoundedProj B) m).obj B0) := by
    intro m hm
    rw [← serreB_subsingleton_iff e ((shiftFunctor (BoundedProj B) m).obj B0) K]
    have h1 : Subsingleton ((shiftFunctor (BoundedProj B) m).obj B0 ⟶ L) ↔
        Subsingleton ((shiftFunctor (BoundedProj B) m).obj B0 ⟶ singleK P') :=
      (Iso.homCongr (Iso.refl _) eL).subsingleton_congr
    rw [h1, shift_right_subsingleton_iff]
    exact singleK_shift_subsingleton_of_ne_zero (ModuleCat.of B B) P' (by omega)
  -- Strip K = SB(B0) to singleK P!
  obtain ⟨P, _, _, ⟨eK⟩⟩ := strip_to_single K (fun m hm => hK_pos m (ne_of_gt hm)) hK_neg
  -- Step 5: For each r, SB(singleK (D.Q r)) is a retract of singleK P, hence ≅ singleK (D.Q (π r))
  have hSB_Q : ∀ r : Fin D.n,
      ∃ s : Fin D.n,
        have _ : Projective (D.Q r) := D.Q_proj r
        have _ : Module.Finite B (D.Q r) := D.Q_fin r
        have _ : Projective (D.Q s) := D.Q_proj s
        have _ : Module.Finite B (D.Q s) := D.Q_fin s
        Nonempty (SB.obj (singleK (D.Q r)) ≅ singleK (D.Q s)) := by
    intro r
    have : Projective (D.Q r) := D.Q_proj r
    have : Module.Finite B (D.Q r) := D.Q_fin r
    obtain ⟨ιB, πB, hιπB⟩ := D.Q_retract_B r
    let ι' : SB.obj (singleK (D.Q r)) ⟶ singleK P := SB.map (singleKMap ιB) ≫ eK.hom
    let π' : singleK P ⟶ SB.obj (singleK (D.Q r)) := eK.inv ≫ SB.map (singleKMap πB)
    have hι'π' : ι' ≫ π' = 𝟙 (SB.obj (singleK (D.Q r))) := by
      simp only [ι', π', Category.assoc, Iso.hom_inv_id_assoc]
      rw [← SB.map_comp, ← singleKMap_comp, hιπB, singleKMap_id, SB.map_id]
    let idem : P ⟶ P := (singleKHomEquiv P P).symm (π' ≫ ι')
    have hidem_eq : singleKMap idem = π' ≫ ι' := (singleKHomEquiv P P).apply_symm_apply (π' ≫ ι')
    have hidem2 : idem ≫ idem = idem := by
      apply (singleKHomEquiv P P).injective
      change singleKMap (idem ≫ idem) = singleKMap idem
      rw [singleKMap_comp, hidem_eq, Category.assoc, ← Category.assoc ι' π', hι'π', Category.id_comp]
    let Q' : ModuleCat.{0} B := ModuleCat.of B (LinearMap.range idem.hom)
    let inclQ' : Q' ⟶ P := ModuleCat.ofHom (LinearMap.range idem.hom).subtype
    let retrQ' : P ⟶ Q' := ModuleCat.ofHom
      { toFun := fun x => ⟨idem x, ⟨x, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add idem.hom x y)
        map_smul' := fun a x => Subtype.ext (map_smul idem.hom a x) }
    have hincl_retr : inclQ' ≫ retrQ' = 𝟙 Q' := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      rcases y with ⟨_, ⟨x, rfl⟩⟩
      apply Subtype.ext
      exact congrArg (fun u => u x) hidem2
    have hretr_incl : retrQ' ≫ inclQ' = idem := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
    have hQ'proj : Projective Q' := by
      constructor
      intro E X f g hg
      refine ⟨inclQ' ≫ Projective.factorThru (retrQ' ≫ f) g, ?_⟩
      rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hincl_retr, Category.id_comp]
    have hQ'fin : Module.Finite B Q' :=
      Module.Finite.of_surjective retrQ'.hom (fun y => ⟨inclQ' y, congrArg (fun u => u y) hincl_retr⟩)
    let eQ' : SB.obj (singleK (D.Q r)) ≅ singleK Q' :=
      { hom := ι' ≫ singleKMap retrQ'
        inv := singleKMap inclQ' ≫ π'
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc (singleKMap retrQ'), ← singleKMap_comp,
            hretr_incl, hidem_eq, ← Category.assoc ι', ← Category.assoc ι', hι'π',
            Category.id_comp, hι'π']
        inv_hom_id := by
          rw [Category.assoc, ← Category.assoc π', ← hidem_eq, ← singleKMap_comp,
            ← singleKMap_comp, ← hretr_incl, Category.assoc, hincl_retr, Category.comp_id,
            hincl_retr, singleKMap_id] }
    have hQ'ind : IsIndecomposable B Q' := by
      have hEnd_equiv : ∀ f : Q' ⟶ Q', ∃ g : D.Q r ⟶ D.Q r,
          (f ≫ f = f → g ≫ g = g) ∧ (g = 0 → f = 0) ∧ (g = 𝟙 (D.Q r) → f = 𝟙 Q') := fun f => by
        let fK : SB.obj (singleK (D.Q r)) ⟶ SB.obj (singleK (D.Q r)) :=
          eQ'.hom ≫ singleKMap f ≫ eQ'.inv
        let gK : singleK (D.Q r) ⟶ singleK (D.Q r) :=
          ((serreBCubeIso e).app (singleK (D.Q r))).inv ≫
          SB.map (SB.map fK) ≫
          ((serreBCubeIso e).app (singleK (D.Q r))).hom
        let g : D.Q r ⟶ D.Q r := (singleKHomEquiv (D.Q r) (D.Q r)).symm gK
        have hgK : singleKMap g = gK := (singleKHomEquiv _ _).apply_symm_apply gK
        refine ⟨g, ?_, ?_, ?_⟩
        · intro hf2
          apply (singleKHomEquiv _ _).injective
          change singleKMap (g ≫ g) = singleKMap g
          rw [singleKMap_comp, hgK]
          have hfK2 : fK ≫ fK = fK := by
            simp only [fK, Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc (singleKMap f), ← singleKMap_comp, hf2]
          simp only [gK, Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (SB.map (SB.map fK)), ← SB.map_comp, ← SB.map_comp, hfK2]
        · intro hg0
          have hgK0 : gK = 0 := by rw [← hgK, hg0]; exact map_zero (singleKHomEquiv _ _)
          have hSB2 : SB.map (SB.map fK) = 0 := by
            have h1 := congrArg (fun u => ((serreBCubeIso e).app (singleK (D.Q r))).hom ≫ u ≫
              ((serreBCubeIso e).app (singleK (D.Q r))).inv) hgK0
            dsimp only [gK] at h1
            rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
              ← Category.assoc, Iso.hom_inv_id, Category.id_comp, zero_comp, comp_zero] at h1
            exact h1
          have hSB3 : SB.map (SB.map (SB.map fK)) = 0 := by rw [hSB2, hSB_zero]
          have hfK0 : fK = 0 := by
            have hnat := (serreBCubeIso e).hom.naturality fK
            dsimp [SB] at hnat
            rw [hSB3, zero_comp] at hnat
            have h1 := congrArg (fun u => ((serreBCubeIso e).app _).inv ≫ u) hnat
            simpa using h1.symm
          apply (singleKHomEquiv Q' Q').injective
          rw [map_zero]
          change singleKMap f = 0
          have h1 := congrArg (fun u => eQ'.inv ≫ u ≫ eQ'.hom) hfK0
          simpa [fK] using h1
        · intro hg1
          have hgK1 : gK = 𝟙 _ := by rw [← hgK, hg1, singleKMap_id]
          have hSB2 : SB.map (SB.map fK) = 𝟙 _ := by
            have h1 := congrArg (fun u => ((serreBCubeIso e).app (singleK (D.Q r))).hom ≫ u ≫
              ((serreBCubeIso e).app (singleK (D.Q r))).inv) hgK1
            dsimp only [gK] at h1
            rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
              ← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h1
            exact h1.trans (by
              change ((serreBCubeIso e).app _).hom ≫ 𝟙 ((𝟭 (BoundedProj B)).obj _) ≫
                ((serreBCubeIso e).app _).inv = _
              rw [Category.id_comp, Iso.hom_inv_id]; rfl)
          have hSB3 : SB.map (SB.map (SB.map fK)) = 𝟙 _ := by rw [hSB2, SB.map_id]
          have hfK1 : fK = 𝟙 _ := by
            have hnat := (serreBCubeIso e).hom.naturality fK
            dsimp [SB] at hnat
            rw [hSB3, Category.id_comp] at hnat
            have h1 := congrArg (fun u => ((serreBCubeIso e).app _).inv ≫ u) hnat
            simpa using h1.symm
          apply (singleKHomEquiv Q' Q').injective
          change singleKMap f = singleKMap (𝟙 Q')
          rw [singleKMap_id]
          have h1 := congrArg (fun u => eQ'.inv ≫ u ≫ eQ'.hom) hfK1
          simpa [fK] using h1
      refine ⟨?_, fun U V hUV => ?_⟩
      · by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        have hid0 : (𝟙 Q' : Q' ⟶ Q') = 0 := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subsingleton.elim _ _
        have h10 : (𝟙 (D.Q r) : D.Q r ⟶ D.Q r) = 0 := by
          apply (singleKHomEquiv _ _).injective
          rw [map_zero]
          change singleKMap (𝟙 (D.Q r)) = 0
          rw [singleKMap_id]
          have hSB0 : (𝟙 (SB.obj (singleK (D.Q r)))) = 0 := by
            have h1 : eQ'.hom ≫ (𝟙 (singleK Q')) ≫ eQ'.inv = 𝟙 (SB.obj (singleK (D.Q r))) := by simp
            have hzero : singleKMap (0 : Q' ⟶ Q') = 0 := map_zero (singleKHomEquiv Q' Q')
            rw [← h1, ← singleKMap_id, hid0, hzero, zero_comp, comp_zero]
          have hSB3 : SB.map (SB.map (SB.map (𝟙 (singleK (D.Q r))))) = 0 := by
            rw [SB.map_id, hSB0, hSB_zero, hSB_zero]
          have hnat := (serreBCubeIso e).hom.naturality (𝟙 (singleK (D.Q r)))
          dsimp [SB] at hnat
          rw [hSB3, zero_comp] at hnat
          have h1 := congrArg (fun u => ((serreBCubeIso e).app _).inv ≫ u) hnat
          simpa using h1.symm
        obtain ⟨⟨x, y, hxy⟩⟩ := (D.Q_ind r).1
        have hx : x = 0 := congrArg (fun u => u x) h10
        have hy : y = 0 := congrArg (fun u => u y) h10
        exact hxy (hx.trans hy.symm)
      · let eUV : (U × V) ≃ₗ[B] Q' := Submodule.prodEquivOfIsCompl U V hUV
        let pU : Q' ⟶ Q' := ModuleCat.ofHom (U.subtype ∘ₗ LinearMap.fst B U V ∘ₗ eUV.symm.toLinearMap)
        have hpU2 : pU ≫ pU = pU := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          have hp : eUV.symm (pU x) = ((eUV.symm x).1, 0) := by
            apply eUV.injective
            rw [LinearEquiv.apply_symm_apply]
            change (eUV.symm x).1.1 = (eUV.symm x).1.1 + 0
            rw [add_zero]
          change (eUV.symm (pU x)).1.1 = (eUV.symm x).1.1
          rw [hp]
        obtain ⟨g, hg2, hg0, hg1⟩ := hEnd_equiv pU
        have hg2' : g ≫ g = g := hg2 hpU2
        have hcompl : IsCompl (LinearMap.range g.hom) (LinearMap.ker g.hom) := by
          refine ⟨?_, ?_⟩
          · rw [Submodule.disjoint_def]
            intro x ⟨y, hy⟩ hxK
            have heeq : g (g y) = g y := congrArg (fun u => u y) hg2'
            rw [← hy, ← heeq, hy]
            exact LinearMap.mem_ker.mp hxK
          · rw [codisjoint_iff, eq_top_iff]
            intro x _
            have h1 : x = g x + (x - g x) := by abel
            rw [h1]
            refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
            rw [LinearMap.mem_ker, map_sub g.hom]
            exact sub_eq_zero.mpr (congrArg (fun u => u x) hg2').symm
        rcases (D.Q_ind r).2 _ _ hcompl with hR | hK
        · left
          have hg_zero : g = 0 := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            have : g x ∈ LinearMap.range g.hom := ⟨x, rfl⟩
            rw [hR] at this; exact this
          have hpU0 : pU = 0 := hg0 hg_zero
          rw [eq_bot_iff]; intro u hu
          have hp : eUV.symm u = (⟨u, hu⟩, 0) := by
            apply eUV.injective
            rw [LinearEquiv.apply_symm_apply]
            change u = u + 0; rw [add_zero]
          have hpu : pU u = u := by
            change (eUV.symm u).1.1 = u
            rw [hp]
          rw [← hpu]
          exact congrArg (fun w => w u) hpU0
        · right
          have hg_id : g = 𝟙 (D.Q r) := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            have hmem : x - g x ∈ LinearMap.ker g.hom := by
              rw [LinearMap.mem_ker, map_sub g.hom]
              exact sub_eq_zero.mpr (congrArg (fun u => u x) hg2').symm
            rw [hK] at hmem
            exact (sub_eq_zero.mp hmem).symm
          have hpU1 : pU = 𝟙 Q' := hg1 hg_id
          rw [eq_bot_iff]; intro v hv
          have hp : eUV.symm v = (0, ⟨v, hv⟩) := by
            apply eUV.injective
            rw [LinearEquiv.apply_symm_apply]
            change v = 0 + v; rw [zero_add]
          have hpu : pU v = 0 := by
            change (eUV.symm v).1.1 = 0
            rw [hp]; rfl
          have hv1 : pU v = v := congrArg (fun w => w v) hpU1
          exact hv1.symm.trans hpu
    obtain ⟨s, ⟨eQs⟩⟩ := D.Q_complete Q' hQ'ind
    have : Projective (D.Q s) := D.Q_proj s
    have : Module.Finite B (D.Q s) := D.Q_fin s
    exact ⟨s, ⟨eQ' ≪≫ singleKIso eQs⟩⟩
  let f : Fin D.n → Fin D.n := fun r => (hSB_Q r).choose
  have hf : ∀ r : Fin D.n,
      have _ : Projective (D.Q r) := D.Q_proj r
      have _ : Module.Finite B (D.Q r) := D.Q_fin r
      have _ : Projective (D.Q (f r)) := D.Q_proj (f r)
      have _ : Module.Finite B (D.Q (f r)) := D.Q_fin (f r)
      Nonempty (SB.obj (singleK (D.Q r)) ≅ singleK (D.Q (f r))) :=
    fun r => (hSB_Q r).choose_spec
  have hf_inj : Function.Injective f := by
    intro r s hrs
    have : Projective (D.Q r) := D.Q_proj r
    have : Module.Finite B (D.Q r) := D.Q_fin r
    have : Projective (D.Q s) := D.Q_proj s
    have : Module.Finite B (D.Q s) := D.Q_fin s
    have : Projective (D.Q (f r)) := D.Q_proj (f r)
    have : Module.Finite B (D.Q (f r)) := D.Q_fin (f r)
    obtain ⟨er⟩ := hf r
    obtain ⟨es⟩ := hf s
    have eSB : SB.obj (singleK (D.Q r)) ≅ SB.obj (singleK (D.Q s)) :=
      er ≪≫ eqToIso (by rw [hrs]) ≪≫ es.symm
    have eKrs : singleK (D.Q r) ≅ singleK (D.Q s) :=
      ((serreBCubeIso e).app _).symm ≪≫ SB.mapIso (SB.mapIso eSB) ≪≫ (serreBCubeIso e).app _
    obtain ⟨eQrs⟩ := (singleK_iso_iff (D.Q r) (D.Q s)).mp ⟨eKrs⟩
    exact D.Q_pairwise r s ⟨eQrs⟩
  let π : Equiv.Perm (Fin D.n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨π, fun r => hf r⟩

end SingleAndSerre

/-! ## Section 9: Grothendieck class vectors, Euler-Poincare form, and Cartan/Serre equations -/

section GrothendieckAndEuler

/-- Indecomposable projective data for our 12-dimensional algebra A12. -/
lemma PAlg_isIndecomposable (i : Fin 3) : IsIndecomposable A12 (PAlg i) := by
  refine ⟨⟨⟨⟨basisA i 0, basisA_idemp i⟩, 0, fun h => ?_⟩⟩, fun U V hUV => ?_⟩
  · have h0 := congrArg (fun x : PAlgSub i => x.1.val (i, 0)) h
    simp at h0
  · let eUV : (U × V) ≃ₗ[A12] PAlgSub i := Submodule.prodEquivOfIsCompl U V hUV
    let pU : PAlg i ⟶ PAlg i :=
      ModuleCat.ofHom (U.subtype ∘ₗ LinearMap.fst A12 U V ∘ₗ eUV.symm.toLinearMap)
    have hpU2 : pU ≫ pU = pU := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have hp : eUV.symm (pU x) = ((eUV.symm x).1, 0) := by
        apply eUV.injective
        rw [LinearEquiv.apply_symm_apply]
        change (eUV.symm x).1.1 = (eUV.symm x).1.1 + 0
        rw [add_zero]
      change (eUV.symm (pU x)).1.1 = (eUV.symm x).1.1
      rw [hp]
    have hpU_scalar : ∃ c : ℂ, pU = c • 𝟙 (PAlg i) := by
      let c : ℂ := (pU ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 0)
      refine ⟨c, ?_⟩
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      apply Subtype.ext
      rw [hom_PAlg_eval pU x]
      change x.1 * (pU ⟨basisA i 0, basisA_idemp i⟩).1 = (c • x.1)
      have hc_eq : (pU ⟨basisA i 0, basisA_idemp i⟩).1 = c • basisA i 0 := by
        set z := (pU ⟨basisA i 0, basisA_idemp i⟩).1
        have hL : basisA i 0 * z = z := (hom_PAlg_eval pU ⟨basisA i 0, basisA_idemp i⟩).symm
        have hR : z * basisA i 0 = z := (pU ⟨basisA i 0, basisA_idemp i⟩).2
        apply A12.ext; intro r t
        have h1 := (mul_basisA_left i r t z).symm.trans (congrArg (fun u => u.val (r, t)) hL)
        have h2 := (mul_basisA_right i r t z).symm.trans (congrArg (fun u => u.val (r, t)) hR)
        have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
        have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
        by_cases hri : r = i
        · subst hri
          fin_cases t
          · simp [c, z]
          · simp [hne1] at h2 ⊢; exact h2.symm
          · simp [hne1] at h2 ⊢; exact h2.symm
          · simp [hne2] at h2 ⊢; exact h2.symm
        · simp [hri] at h1 ⊢; exact h1.symm
      rw [hc_eq, mul_smul_comm, x.2]
    obtain ⟨c, hc⟩ := hpU_scalar
    have hc2 : c * c = c := by
      have h1 := congrArg (fun u : PAlg i ⟶ PAlg i => (u ⟨basisA i 0, basisA_idemp i⟩).1.val (i, 0)) hpU2
      rw [hc] at h1
      change c * (c * (basisA i 0).val (i, 0)) = c * (basisA i 0).val (i, 0) at h1
      simp at h1
      exact h1
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with hc0 | hc1
    · left
      have hpU0 : pU = 0 := by rw [hc, hc0, zero_smul]
      rw [eq_bot_iff]; intro u hu
      have hp : eUV.symm u = (⟨u, hu⟩, 0) := by
        apply eUV.injective
        rw [LinearEquiv.apply_symm_apply]
        change u = u + 0; rw [add_zero]
      have hpu : pU u = u := by
        change (eUV.symm u).1.1 = u
        rw [hp]
      rw [← hpu]
      exact congrArg (fun w => w u) hpU0
    · right
      have hc1' : c = 1 := sub_eq_zero.mp hc1
      have hpU1 : pU = 𝟙 (PAlg i) := by rw [hc, hc1', one_smul]
      rw [eq_bot_iff]; intro v hv
      have hp : eUV.symm v = (0, ⟨v, hv⟩) := by
        apply eUV.injective
        rw [LinearEquiv.apply_symm_apply]
        change v = 0 + v; rw [zero_add]
      have hpu : pU v = 0 := by
        change (eUV.symm v).1.1 = 0
        rw [hp]; rfl
      have hv1 : pU v = v := congrArg (fun w => w v) hpU1
      exact hv1.symm.trans hpu

lemma SAlg_isSimple (i : Fin 3) : IsSimpleModule A12 (SAlg i) := by
  have _ : Nontrivial (Submodule A12 (SAlgObj i)) :=
    ⟨⟨⊥, ⊤, fun h => by
      have hmem : (⟨1⟩ : SAlgObj i) ∈ (⊤ : Submodule A12 (SAlgObj i)) := trivial
      rw [← h] at hmem
      exact one_ne_zero (congrArg SAlgObj.val hmem)⟩⟩
  have _ : IsSimpleOrder (Submodule A12 (SAlgObj i)) :=
    ⟨fun U => by
      by_cases hbot : U = ⊥
      · exact Or.inl hbot
      · right
        rw [eq_top_iff]
        have hex : ∃ u ∈ U, u ≠ 0 := by
          by_contra h
          push Not at h
          apply hbot
          rw [eq_bot_iff]; exact h
        obtain ⟨u, hu, hu0⟩ := hex
        have huval : u.val ≠ 0 := fun h0 => hu0 (SAlgObj.ext h0)
        intro z _
        have hsmul : ((z.val * u.val⁻¹) • basisA i 0) • u = z := by
          apply SAlgObj.ext
          change ((z.val * u.val⁻¹) • basisA i 0).val (i, 0) * u.val = z.val
          simp [mul_assoc, inv_mul_cancel₀ huval]
        rw [← hsmul]
        exact U.smul_mem _ hu⟩
  exact ⟨⟩

/-- Decomposition A12 ≅ ∀ i : Fin 3, PAlg i as left A12-modules. -/
def A12IsoPiPAlg : ModuleCat.of A12 A12 ≅ ModuleCat.of A12 (∀ i : Fin 3, PAlg i) where
  hom := ModuleCat.ofHom
    { toFun := fun x i => projRetrP i x
      map_add' := fun x y => by funext i; exact map_add (projRetrP i).hom x y
      map_smul' := fun a x => by funext i; exact map_smul (projRetrP i).hom a x }
  inv := ModuleCat.ofHom
    { toFun := fun v => (v 0).1 + (v 1).1 + (v 2).1
      map_add' := fun v w => by
        show (v 0).1 + (w 0).1 + ((v 1).1 + (w 1).1) + ((v 2).1 + (w 2).1) =
          ((v 0).1 + (v 1).1 + (v 2).1) + ((w 0).1 + (w 1).1 + (w 2).1)
        abel
      map_smul' := fun a v => by
        show a * (v 0).1 + a * (v 1).1 + a * (v 2).1 = a * ((v 0).1 + (v 1).1 + (v 2).1)
        simp [mul_add] }
  hom_inv_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change x * basisA 0 0 + x * basisA 1 0 + x * basisA 2 0 = x
    rw [← mul_add, ← mul_add, basisA_sum_one, mul_one]
  inv_hom_id := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    funext i
    apply Subtype.ext
    change ((v 0).1 + (v 1).1 + (v 2).1) * basisA i 0 = (v i).1
    have hmul : ∀ j : Fin 3, (v j).1 * basisA i 0 = if j = i then (v j).1 else 0 := fun j => by
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl]; exact (v j).2
      · rw [if_neg hji, ← (v j).2, mul_assoc, basisA_ortho j i hji, mul_zero]
    rw [add_mul, add_mul, hmul 0, hmul 1, hmul 2]
    fin_cases i <;> simp

noncomputable def dataA12 : IndecompProjData A12 where
  n := 3
  Q := PAlg
  S := SAlg
  Q_proj _ := inferInstance
  Q_fin _ := inferInstance
  Q_ind := PAlg_isIndecomposable
  Q_retract_B i := ⟨projInclP i, projRetrP i, projInclP_comp_retrP i⟩
  Q_pairwise r s := fun ⟨e⟩ => by
    let eHom : (PAlg r ⟶ SAlg r) ≃ₗ[ℂ] (PAlg s ⟶ SAlg r) :=
      { toFun := fun φ => e.inv ≫ φ
        invFun := fun ψ => e.hom ≫ ψ
        left_inv := fun φ => by dsimp only; rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
        right_inv := fun ψ => by dsimp only; rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun c φ => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          rfl }
    have h1 := eHom.finrank_eq
    rw [finrank_PAlg_SAlg r r, finrank_PAlg_SAlg s r, if_pos rfl] at h1
    by_contra hrs
    rw [if_neg (Ne.symm hrs)] at h1
    omega
  Q_complete P _ _ hP := by
    classical
    obtain ⟨Sfin, hSfin⟩ := (Module.finite_def (R := A12) (M := P)).mp inferInstance
    let ι₀ := ↥Sfin
    let surj : ModuleCat.of A12 (ι₀ → A12) ⟶ P := ModuleCat.ofHom
      { toFun := fun f => ∑ x : ι₀, f x • x.1
        map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a f => by simp [Finset.smul_sum, smul_smul] }
    have hsurj : Epi surj := by
      rw [ModuleCat.epi_iff_surjective]
      intro y
      have hy : y ∈ Submodule.span A12 (Sfin : Set P) := by rw [hSfin]; trivial
      obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
      refine ⟨fun x => f x.1, ?_⟩
      change ∑ x : ι₀, f x.1 • x.1 = y
      rw [← hf]
      exact Finset.sum_coe_sort Sfin (fun x => f x • x)
    let split : P ⟶ ModuleCat.of A12 (ι₀ → A12) := Projective.factorThru (𝟙 P) surj
    have hsplit : split ≫ surj = 𝟙 P := Projective.factorThru_comp (𝟙 P) surj
    let ePi : ModuleCat.of A12 (ι₀ → A12) ≅ ModuleCat.of A12 (∀ p : ι₀ × Fin 3, PAlg p.2) :=
      { hom := ModuleCat.ofHom
          { toFun := fun f p => (A12IsoPiPAlg.hom (f p.1)) p.2
            map_add' := fun f g => by funext p; exact congrFun (map_add A12IsoPiPAlg.hom.hom (f p.1) (g p.1)) p.2
            map_smul' := fun a f => by funext p; exact congrFun (map_smul A12IsoPiPAlg.hom.hom a (f p.1)) p.2 }
        inv := ModuleCat.ofHom
          { toFun := fun v x => A12IsoPiPAlg.inv (fun i => v (x, i))
            map_add' := fun v w => by funext x; exact map_add A12IsoPiPAlg.inv.hom _ _
            map_smul' := fun a v => by funext x; exact map_smul A12IsoPiPAlg.inv.hom a _ }
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
          funext x
          exact congrArg (fun u => u (f x)) A12IsoPiPAlg.hom_inv_id
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
          funext ⟨x, i⟩
          exact congrFun (congrArg (fun u => u (fun j => v (x, j))) A12IsoPiPAlg.inv_hom_id) i }
    have hret : (split ≫ ePi.hom) ≫ (ePi.inv ≫ surj) = 𝟙 P := by
      rw [Category.assoc, ← Category.assoc ePi.hom, ePi.hom_inv_id, Category.id_comp, hsplit]
    obtain ⟨p, ⟨ep⟩⟩ := indecomp_iso_of_retract_pi P hP (fun p : ι₀ × Fin 3 => PAlg p.2)
      (fun p => PAlg_isIndecomposable p.2) (split ≫ ePi.hom) (ePi.inv ≫ surj) hret
    exact ⟨p.2, ⟨ep⟩⟩
  S_simple := SAlg_isSimple
  finrank_Q_S := finrank_PAlg_SAlg

/-- Alternating sum of finranks of a bounded cochain complex of finite-dimensional C-vector spaces
equals the alternating sum of finranks of its cohomologies. -/
lemma euler_poincare_vec
    (V : ℤ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)] [∀ n, Module.Finite ℂ (V n)]
    (d : ∀ n : ℤ, V n →ₗ[ℂ] V (n + 1)) (hd : ∀ n x, d (n + 1) (d n x) = 0)
    (H : ℤ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, Module ℂ (H n)]
    (Φ : ∀ n : ℤ, LinearMap.ker (d n) →ₗ[ℂ] H n)
    (hsurj : ∀ n, Function.Surjective (Φ n))
    (hker : ∀ n, LinearMap.ker (Φ (n + 1)) =
      (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype)
    (a b : ℤ) (hsupp : ∀ n, (n < a ∨ b < n) → Subsingleton (V n)) :
    ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (V n) : ℤ) =
    ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (H n) : ℤ) := by
  have hH_fin : ∀ n, (Module.finrank ℂ (H (n + 1)) : ℤ) =
      (Module.finrank ℂ (LinearMap.ker (d (n + 1))) : ℤ) -
      (Module.finrank ℂ (LinearMap.range (d n)) : ℤ) := fun n => by
    have hle : LinearMap.range (d n) ≤ LinearMap.ker (d (n + 1)) := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (hd n x)
    have hker_eq : Module.finrank ℂ (LinearMap.ker (Φ (n + 1))) =
        Module.finrank ℂ (LinearMap.range (d n)) := by
      rw [hker n]
      exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker (Φ (n + 1))
    rw [LinearMap.range_eq_top.mpr (hsurj (n + 1)), finrank_top, hker_eq] at hrk
    omega
  have hH_fin' : ∀ m, (Module.finrank ℂ (H m) : ℤ) =
      (Module.finrank ℂ (LinearMap.ker (d m)) : ℤ) -
      (Module.finrank ℂ (LinearMap.range (d (m - 1))) : ℤ) := fun m => by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    exact hH_fin n
  have hV_rk : ∀ n, (Module.finrank ℂ (V n) : ℤ) =
      (Module.finrank ℂ (LinearMap.ker (d n)) : ℤ) +
      (Module.finrank ℂ (LinearMap.range (d n)) : ℤ) := fun n => by
    have hrk := LinearMap.finrank_range_add_finrank_ker (d n)
    omega
  have htel : ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d n)) : ℤ) +
      ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d (n - 1))) : ℤ) = 0 := by
    by_cases hab : a ≤ b
    · have hb_zero : Module.finrank ℂ (LinearMap.range (d b)) = 0 := by
        have _ : Subsingleton (V (b + 1)) := hsupp (b + 1) (Or.inr (by omega))
        exact Module.finrank_zero_of_subsingleton
      have ha_zero : Module.finrank ℂ (LinearMap.range (d (a - 1))) = 0 := by
        have _ : Subsingleton (V (a - 1)) := hsupp (a - 1) (Or.inl (by omega))
        have hsub : Subsingleton (LinearMap.range (d (a - 1))) := by
          refine ⟨fun ⟨v, x, hx⟩ ⟨w, y, hy⟩ => Subtype.ext ?_⟩
          change v = w
          rw [← hx, ← hy, Subsingleton.elim x y]
        exact Module.finrank_zero_of_subsingleton
      have h1 : Finset.Icc a b = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : Finset.Icc a b = insert a (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      have hS1 : ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d n)) : ℤ) =
          ∑ n ∈ Finset.Ico a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d n)) : ℤ) := by
        rw [h1, Finset.sum_insert (by simp), hb_zero, Nat.cast_zero, mul_zero, zero_add]
      have hS2 : ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d (n - 1))) : ℤ) =
          ∑ n ∈ Finset.Ioc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d (n - 1))) : ℤ) := by
        rw [h2, Finset.sum_insert (by simp), ha_zero, Nat.cast_zero, mul_zero, zero_add]
      rw [hS1, hS2]
      have hshift : ∑ n ∈ Finset.Ioc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d (n - 1))) : ℤ) =
          ∑ n ∈ Finset.Ico a b, -((n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d n)) : ℤ)) := by
        refine (Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_).symm
        · intro n hn; simp only [Finset.mem_Ico] at hn; simp only [Finset.mem_Ioc]; omega
        · intro m _ n _ h; omega
        · intro m hm; simp only [Finset.mem_Ioc] at hm
          exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n _
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub, Int.negOnePow_succ]
          simp
      rw [hshift, Finset.sum_neg_distrib, add_neg_cancel]
    · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      simp [hempty]
  have hLHS : ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (V n) : ℤ) =
      ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.ker (d n)) : ℤ) +
      ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d n)) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hV_rk n, mul_add]
  have hRHS : ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (H n) : ℤ) =
      ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.ker (d n)) : ℤ) -
      ∑ n ∈ Finset.Icc a b, (n.negOnePow : ℤ) * (Module.finrank ℂ (LinearMap.range (d (n - 1))) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hH_fin' n, mul_sub]
  linarith

/-- Unified Euler-Poincare identity for the total Hom complex between two bounded cochain
complexes of modules over a finite-dimensional C-algebra R. -/
lemma euler_poincare_hom {R : Type} [Ring R] [Algebra ℂ R]
    (X0 Y0 : CochainComplex (ModuleCat.{0} R) ℤ)
    (aX bX aY bY : ℤ)
    (hX : ∀ p, (p < aX ∨ bX < p) → IsZero (X0.X p))
    (hY : ∀ q, (q < aY ∨ bY < q) → IsZero (Y0.X q))
    (hfin : ∀ p q, Module.Finite ℂ (X0.X p ⟶ Y0.X q)) :
    ∑ m ∈ Finset.Icc (aY - bX) (bY - aX), (m.negOnePow : ℤ) *
      (Module.finrank ℂ ((HomotopyCategory.quotient _ _).obj X0 ⟶
        (HomotopyCategory.quotient _ _).obj ((CochainComplex.shiftFunctor _ m).obj Y0)) : ℤ) =
    ∑ p ∈ Finset.Icc aX bX, ∑ q ∈ Finset.Icc aY bY,
      (p.negOnePow : ℤ) * (q.negOnePow : ℤ) * (Module.finrank ℂ (X0.X p ⟶ Y0.X q) : ℤ) := by
  let q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  have hnegSq : ∀ k : ℤ, (k.negOnePow : ℤ) * (k.negOnePow : ℤ) = 1 := fun k => by
    rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]
  let V : ℤ → Type := fun m => ∀ p : Finset.Icc aX bX, (X0.X p.1 ⟶ Y0.X (p.1 + m))
  let _ : ∀ m, Module.Finite ℂ (V m) := fun m => Module.Finite.pi
  let d : ∀ m : ℤ, V m →ₗ[ℂ] V (m + 1) := fun m =>
    { toFun := fun φ p =>
        φ p ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) -
        (m.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
          X0.d p.1 (p.1 + 1) ≫ φ ⟨p.1 + 1, hp⟩ ≫
            (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom
        else 0)
      map_add' := fun φ ψ => by
        funext p
        change (φ p + ψ p) ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) -
          (m.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
            X0.d p.1 (p.1 + 1) ≫ (φ ⟨p.1 + 1, hp⟩ + ψ ⟨p.1 + 1, hp⟩) ≫
              (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom
          else 0) =
          (φ p ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) -
            (m.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
              X0.d p.1 (p.1 + 1) ≫ φ ⟨p.1 + 1, hp⟩ ≫
                (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom
            else 0)) +
          (ψ p ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) -
            (m.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
              X0.d p.1 (p.1 + 1) ≫ ψ ⟨p.1 + 1, hp⟩ ≫
                (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom
            else 0))
        rw [Preadditive.add_comp]
        split_ifs with hp
        · rw [Preadditive.add_comp, Preadditive.comp_add, smul_add]; abel
        · simp only [smul_zero, sub_zero]
      map_smul' := fun c φ => by
        funext p
        change (c • φ p) ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) -
          (m.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
            X0.d p.1 (p.1 + 1) ≫ (c • φ ⟨p.1 + 1, hp⟩) ≫
              (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom
          else 0) =
          c • (φ p ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) -
            (m.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
              X0.d p.1 (p.1 + 1) ≫ φ ⟨p.1 + 1, hp⟩ ≫
                (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom
            else 0))
        rw [Linear.smul_comp, smul_sub]
        congr 1
        split_ifs with hp
        · rw [Linear.smul_comp, Linear.comp_smul, smul_comm]
        · simp }
  have hd : ∀ m φ, d (m + 1) (d m φ) = 0 := fun m φ => by
    funext p
    change ((d m φ) p ≫ Y0.d (p.1 + (m + 1)) (p.1 + (m + 1 + 1)) -
      ((m + 1).negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
        X0.d p.1 (p.1 + 1) ≫ (d m φ) ⟨p.1 + 1, hp⟩ ≫
          (Y0.XIsoOfEq (by omega : p.1 + 1 + (m + 1) = p.1 + (m + 1 + 1))).hom
      else 0)) = 0
    have hY2 : φ p ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) ≫ Y0.d (p.1 + (m + 1)) (p.1 + (m + 1 + 1)) = 0 := by
      rw [Y0.d_comp_d, comp_zero]
    have hneg1 : ((m + 1).negOnePow : ℤ) = -(m.negOnePow : ℤ) := by
      rw [Int.negOnePow_succ]; simp
    by_cases hp : p.1 + 1 ∈ Finset.Icc aX bX
    · simp only [d, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, Preadditive.sub_comp,
        Preadditive.comp_sub, Category.assoc, hY2, zero_sub, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, hneg1, neg_smul, sub_neg_eq_add]
      have hYcomm : (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom ≫
          Y0.d (p.1 + (m + 1)) (p.1 + (m + 1 + 1)) =
          Y0.d (p.1 + 1 + m) (p.1 + 1 + (m + 1)) ≫
          (Y0.XIsoOfEq (by omega : p.1 + 1 + (m + 1) = p.1 + (m + 1 + 1))).hom := by
        rw [HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]
      have hX2 : X0.d p.1 (p.1 + 1) ≫
          (if hp2 : p.1 + 1 + 1 ∈ Finset.Icc aX bX then
            X0.d (p.1 + 1) (p.1 + 1 + 1) ≫ φ ⟨p.1 + 1 + 1, hp2⟩ ≫
              (Y0.XIsoOfEq (by omega : p.1 + 1 + 1 + m = p.1 + 1 + (m + 1))).hom
          else 0) = 0 := by
        split_ifs with hp2
        · rw [← Category.assoc, X0.d_comp_d, zero_comp]
        · rw [comp_zero]
      rw [hYcomm]
      have hterm2 : (X0.d p.1 (p.1 + 1) ≫
          (if hp2 : p.1 + 1 + 1 ∈ Finset.Icc aX bX then
            X0.d (p.1 + 1) (p.1 + 1 + 1) ≫ φ ⟨p.1 + 1 + 1, hp2⟩ ≫
              (Y0.XIsoOfEq (by omega : p.1 + 1 + 1 + m = p.1 + 1 + (m + 1))).hom
          else 0) ≫
          (Y0.XIsoOfEq (by omega : p.1 + 1 + (m + 1) = p.1 + (m + 1 + 1))).hom) = 0 := by
        rw [← Category.assoc (X0.d p.1 (p.1 + 1)), hX2, zero_comp]
      rw [hterm2, smul_zero, sub_zero, neg_add_cancel]
    · simp only [d, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hp, smul_zero, sub_zero,
        Category.assoc, hY2]
  let H : ℤ → Type := fun m =>
    q.obj X0 ⟶ q.obj ((CochainComplex.shiftFunctor _ m).obj Y0)
  let mkChain : ∀ m : ℤ, LinearMap.ker (d m) → (X0 ⟶ (CochainComplex.shiftFunctor _ m).obj Y0) :=
    fun m φ =>
      { f := fun p => if hp : p ∈ Finset.Icc aX bX then φ.1 ⟨p, hp⟩ else 0
        comm' := fun i j (hij : i + 1 = j) => by
          by_cases hi : i ∈ Finset.Icc aX bX
          · have hdm : (d m φ.1) ⟨i, hi⟩ = 0 := congrFun φ.2 ⟨i, hi⟩
            simp only [d, LinearMap.coe_mk, AddHom.coe_mk] at hdm
            have hsub0 : φ.1 ⟨i, hi⟩ ≫ Y0.d (i + m) (i + (m + 1)) =
                (m.negOnePow : ℤ) • (if hp : i + 1 ∈ Finset.Icc aX bX then
                  X0.d i (i + 1) ≫ φ.1 ⟨i + 1, hp⟩ ≫
                    (Y0.XIsoOfEq (by omega : i + 1 + m = i + (m + 1))).hom
                else 0) := sub_eq_zero.mp hdm
            subst j
            change (if hp : i ∈ Finset.Icc aX bX then φ.1 ⟨i, hp⟩ else 0) ≫
                (m.negOnePow • Y0.d (i + m) (i + 1 + m)) =
              X0.d i (i + 1) ≫ (if hp : i + 1 ∈ Finset.Icc aX bX then φ.1 ⟨i + 1, hp⟩ else 0)
            rw [dif_pos hi, Linear.comp_units_smul, Units.smul_def]
            have hYd : Y0.d (i + m) (i + 1 + m) =
                Y0.d (i + m) (i + (m + 1)) ≫ (Y0.XIsoOfEq (by omega : i + (m + 1) = i + 1 + m)).hom := by
              rw [HomologicalComplex.d_comp_XIsoOfEq_hom]
            rw [hYd, ← Category.assoc, hsub0, Preadditive.zsmul_comp, smul_smul, hnegSq m, one_smul]
            split_ifs with hj
            · rw [Category.assoc, Category.assoc]
              have hcomp_iso : (Y0.XIsoOfEq (by omega : i + 1 + m = i + (m + 1))).hom ≫
                  (Y0.XIsoOfEq (by omega : i + (m + 1) = i + 1 + m)).hom = 𝟙 _ := by
                simp
              rw [hcomp_iso, Category.comp_id]
            · simp
          · have hi0 : IsZero (X0.X i) := hX i (by simp only [Finset.mem_Icc] at hi; omega)
            exact hi0.eq_of_src _ _ }
  let Φ : ∀ m : ℤ, LinearMap.ker (d m) →ₗ[ℂ] H m := fun m =>
    { toFun := fun φ => q.map (mkChain m φ)
      map_add' := fun φ ψ => by
        change q.map (mkChain m (φ + ψ)) = q.map (mkChain m φ) + q.map (mkChain m ψ)
        rw [← q.map_add]
        congr 1
        apply HomologicalComplex.hom_ext; intro p
        change (if hp : p ∈ Finset.Icc aX bX then (φ.1 + ψ.1) ⟨p, hp⟩ else (0 : X0.X p ⟶ Y0.X (p + m))) =
          (if hp : p ∈ Finset.Icc aX bX then φ.1 ⟨p, hp⟩ else (0 : X0.X p ⟶ Y0.X (p + m))) +
          (if hp : p ∈ Finset.Icc aX bX then ψ.1 ⟨p, hp⟩ else (0 : X0.X p ⟶ Y0.X (p + m)))
        split_ifs with hp
        · rfl
        · simp
      map_smul' := fun c φ => by
        change q.map (mkChain m (c • φ)) = c • q.map (mkChain m φ)
        rw [← q.map_smul]
        congr 1
        apply HomologicalComplex.hom_ext; intro p
        change (if hp : p ∈ Finset.Icc aX bX then (c • φ.1) ⟨p, hp⟩ else (0 : X0.X p ⟶ Y0.X (p + m))) =
          c • (if hp : p ∈ Finset.Icc aX bX then φ.1 ⟨p, hp⟩ else (0 : X0.X p ⟶ Y0.X (p + m)))
        split_ifs with hp
        · rfl
        · simp }
  have hsurj : ∀ m, Function.Surjective (Φ m) := fun m u => by
    obtain ⟨g, hg⟩ := q.map_surjective u
    let gf : ∀ k : ℤ, X0.X k ⟶ Y0.X (k + m) := fun k => g.f k
    let φ0 : V m := fun p => gf p.1
    have hφ0 : φ0 ∈ LinearMap.ker (d m) := by
      rw [LinearMap.mem_ker]
      funext p
      change gf p.1 ≫ Y0.d (p.1 + m) (p.1 + (m + 1)) -
        (m.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
          X0.d p.1 (p.1 + 1) ≫ gf (p.1 + 1) ≫
            (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom
        else 0) = 0
      have hgc : X0.d p.1 (p.1 + 1) ≫ gf (p.1 + 1) =
          gf p.1 ≫ (m.negOnePow • Y0.d (p.1 + m) (p.1 + 1 + m)) := (g.comm p.1 (p.1 + 1)).symm
      have hgc' : X0.d p.1 (p.1 + 1) ≫ gf (p.1 + 1) ≫
          (Y0.XIsoOfEq (by omega : p.1 + 1 + m = p.1 + (m + 1))).hom =
          (m.negOnePow : ℤ) • (gf p.1 ≫ Y0.d (p.1 + m) (p.1 + (m + 1))) := by
        rw [← Category.assoc, hgc, Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul,
          Units.smul_def, HomologicalComplex.d_comp_XIsoOfEq_hom]
      by_cases hp : p.1 + 1 ∈ Finset.Icc aX bX
      · rw [dif_pos hp, hgc', smul_smul, hnegSq m, one_smul, sub_self]
      · rw [dif_neg hp, smul_zero, sub_zero]
        have hzero : IsZero (X0.X (p.1 + 1)) := hX (p.1 + 1) (by simp only [Finset.mem_Icc] at hp; omega)
        have h1 : X0.d p.1 (p.1 + 1) ≫ gf (p.1 + 1) = 0 := by
          rw [hzero.eq_of_src (gf (p.1 + 1)) 0, comp_zero]
        have h2 : (m.negOnePow : ℤ) • (gf p.1 ≫ Y0.d (p.1 + m) (p.1 + (m + 1))) = 0 := by
          rw [← hgc', ← Category.assoc, h1, zero_comp]
        have h3 := congrArg (fun w => (m.negOnePow : ℤ) • w) h2
        rw [smul_smul, hnegSq m, one_smul, smul_zero] at h3
        exact h3
    refine ⟨⟨φ0, hφ0⟩, ?_⟩
    rw [← hg]
    change q.map (mkChain m ⟨φ0, hφ0⟩) = q.map g
    congr 1
    apply HomologicalComplex.hom_ext; intro p
    change (if hp : p ∈ Finset.Icc aX bX then gf p else (0 : X0.X p ⟶ Y0.X (p + m))) = gf p
    split_ifs with hp
    · rfl
    · exact (hX p (by simp only [Finset.mem_Icc] at hp; omega)).eq_of_src _ _
  have hker : ∀ n, LinearMap.ker (Φ (n + 1)) =
      (LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype := fun n => by
    ext φ
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    have hsucc : ((n + 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
      rw [Int.negOnePow_succ]; simp
    constructor
    · intro h0
      have hq : q.map (mkChain (n + 1) φ) = q.map 0 := by
        change Φ (n + 1) φ = q.map 0; rw [h0, q.map_zero]
      let Hh := HomotopyCategory.homotopyOfEq (mkChain (n + 1) φ) 0 hq
      let hfH : ∀ i j : ℤ, X0.X i ⟶ Y0.X (j + (n + 1)) := fun i j => Hh.hom i j
      let ψ : V n := fun p =>
        -(n.negOnePow : ℤ) • (hfH p.1 (p.1 - 1) ≫
          (Y0.XIsoOfEq (by omega : p.1 - 1 + (n + 1) = p.1 + n)).hom)
      refine ⟨ψ, ?_⟩
      funext p
      have hcomm := Hh.comm p.1
      have hd1 : dNext p.1 Hh.hom = X0.d p.1 (p.1 + 1) ≫ Hh.hom (p.1 + 1) p.1 :=
        dNext_eq _ (show (ComplexShape.up ℤ).Rel p.1 (p.1 + 1) by simp)
      have hd2 : prevD p.1 Hh.hom = Hh.hom p.1 (p.1 - 1) ≫
          ((CochainComplex.shiftFunctor _ (n + 1)).obj Y0).d (p.1 - 1) p.1 :=
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (p.1 - 1) p.1 by simp)
      rw [hd1, hd2] at hcomm
      have hzero_f : (0 : X0 ⟶ (CochainComplex.shiftFunctor _ (n + 1)).obj Y0).f p.1 = 0 := rfl
      rw [hzero_f, add_zero] at hcomm
      have hf_eq : (mkChain (n + 1) φ).f p.1 = φ.1 p := by
        change (if hp : p.1 ∈ Finset.Icc aX bX then φ.1 ⟨p.1, hp⟩ else (0 : X0.X p.1 ⟶ Y0.X (p.1 + (n + 1)))) = φ.1 p
        rw [dif_pos p.2]
      rw [hf_eq] at hcomm
      have hcomm' : φ.1 p =
          X0.d p.1 (p.1 + 1) ≫ hfH (p.1 + 1) p.1 -
          (n.negOnePow : ℤ) • (hfH p.1 (p.1 - 1) ≫ Y0.d (p.1 - 1 + (n + 1)) (p.1 + (n + 1))) := by
        have hYshift : ((CochainComplex.shiftFunctor _ (n + 1)).obj Y0).d (p.1 - 1) p.1 =
            -((n.negOnePow : ℤ) • Y0.d (p.1 - 1 + (n + 1)) (p.1 + (n + 1))) := by
          change (n + 1).negOnePow • Y0.d (p.1 - 1 + (n + 1)) (p.1 + (n + 1)) = _
          rw [Units.smul_def, hsucc, neg_smul]
        rw [hYshift] at hcomm
        change φ.1 p =
          X0.d p.1 (p.1 + 1) ≫ hfH (p.1 + 1) p.1 +
          hfH p.1 (p.1 - 1) ≫ (-((n.negOnePow : ℤ) • Y0.d (p.1 - 1 + (n + 1)) (p.1 + (n + 1)))) at hcomm
        rw [Preadditive.comp_neg, Preadditive.comp_zsmul, ← sub_eq_add_neg] at hcomm
        exact hcomm
      have hstep1 : ψ p ≫ Y0.d (p.1 + n) (p.1 + (n + 1)) =
          -((n.negOnePow : ℤ) • (hfH p.1 (p.1 - 1) ≫ Y0.d (p.1 - 1 + (n + 1)) (p.1 + (n + 1)))) := by
        simp only [ψ, neg_smul, Preadditive.neg_comp, Preadditive.zsmul_comp]
        congr 2
        rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
      have hstep2 : -((n.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
          X0.d p.1 (p.1 + 1) ≫ ψ ⟨p.1 + 1, hp⟩ ≫
            (Y0.XIsoOfEq (by omega : p.1 + 1 + n = p.1 + (n + 1))).hom
          else 0)) =
          X0.d p.1 (p.1 + 1) ≫ hfH (p.1 + 1) p.1 := by
        by_cases hp : p.1 + 1 ∈ Finset.Icc aX bX
        · simp only [dif_pos hp, ψ, neg_smul, Preadditive.neg_comp, Preadditive.comp_neg, smul_neg,
            neg_neg, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hnegSq n, one_smul]
          have hsub_eq : p.1 + 1 - 1 = p.1 := by omega
          have hhom_eq : (hfH (p.1 + 1) (p.1 + 1 - 1) ≫
              (Y0.XIsoOfEq (by omega : p.1 + 1 - 1 + (n + 1) = p.1 + 1 + n)).hom) ≫
              (Y0.XIsoOfEq (by omega : p.1 + 1 + n = p.1 + (n + 1))).hom =
              hfH (p.1 + 1) p.1 := by
            rw [Category.assoc]
            have hcomp : (Y0.XIsoOfEq (by omega : p.1 + 1 - 1 + (n + 1) = p.1 + 1 + n)).hom ≫
                (Y0.XIsoOfEq (by omega : p.1 + 1 + n = p.1 + (n + 1))).hom =
                (Y0.XIsoOfEq (by omega : p.1 + 1 - 1 + (n + 1) = p.1 + (n + 1))).hom := by simp
            rw [hcomp]
            have haux : ∀ k : ℤ, k = p.1 → ∀ h : k + (n + 1) = p.1 + (n + 1),
                hfH (p.1 + 1) k ≫ (Y0.XIsoOfEq h).hom = hfH (p.1 + 1) p.1 := by
              rintro _ rfl h; simp
            exact haux (p.1 + 1 - 1) (by omega) _
          rw [hhom_eq]
        · rw [dif_neg hp, smul_zero, neg_zero]
          have hzero : IsZero (X0.X (p.1 + 1)) := hX (p.1 + 1) (by simp only [Finset.mem_Icc] at hp; omega)
          rw [hzero.eq_of_src (hfH (p.1 + 1) p.1) 0, comp_zero]
      change ψ p ≫ Y0.d (p.1 + n) (p.1 + (n + 1)) -
        (n.negOnePow : ℤ) • (if hp : p.1 + 1 ∈ Finset.Icc aX bX then
          X0.d p.1 (p.1 + 1) ≫ ψ ⟨p.1 + 1, hp⟩ ≫
            (Y0.XIsoOfEq (by omega : p.1 + 1 + n = p.1 + (n + 1))).hom
        else 0) = φ.1 p
      rw [sub_eq_add_neg, hstep1, hstep2, hcomm']
      abel
    · rintro ⟨ψ, hψ⟩
      change q.map (mkChain (n + 1) φ) = 0
      rw [← q.map_zero]
      apply HomotopyCategory.eq_of_homotopy
      let hHom : ∀ i j : ℤ, X0.X i ⟶ Y0.X (j + (n + 1)) :=
        fun i j =>
          if hij : j + 1 = i then
            if hi : i ∈ Finset.Icc aX bX then
              -((n.negOnePow : ℤ) • (ψ ⟨i, hi⟩ ≫
                (Y0.XIsoOfEq (by omega : i + n = j + (n + 1))).hom))
            else 0
          else 0
      let hHom' : ∀ i j : ℤ, X0.X i ⟶ ((CochainComplex.shiftFunctor _ (n + 1)).obj Y0).X j :=
        fun i j => hHom i j
      refine
        { hom := hHom'
          zero := fun i j hij => by
            change hHom i j = 0
            dsimp only [hHom]
            rw [dif_neg (fun h => hij (by simpa [ComplexShape.up_Rel] using h))]
          comm := fun i => by
            have hd1 : dNext i hHom' = X0.d i (i + 1) ≫ hHom' (i + 1) i :=
              dNext_eq hHom' (show (ComplexShape.up ℤ).Rel i (i + 1) by simp)
            have hd2 : prevD i hHom' = hHom' i (i - 1) ≫
                ((CochainComplex.shiftFunctor _ (n + 1)).obj Y0).d (i - 1) i :=
              prevD_eq hHom' (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)
            rw [hd1, hd2]
            have hzero_f : (0 : X0 ⟶ (CochainComplex.shiftFunctor _ (n + 1)).obj Y0).f i = 0 := rfl
            rw [hzero_f, add_zero]
            by_cases hi : i ∈ Finset.Icc aX bX
            · have hf_eq : (mkChain (n + 1) φ).f i = (d n ψ) ⟨i, hi⟩ := by
                change (if hp : i ∈ Finset.Icc aX bX then φ.1 ⟨i, hp⟩ else (0 : X0.X i ⟶ Y0.X (i + (n + 1)))) = (d n ψ) ⟨i, hi⟩
                rw [dif_pos hi, ← hψ]
              have hYshift : ((CochainComplex.shiftFunctor _ (n + 1)).obj Y0).d (i - 1) i =
                  -((n.negOnePow : ℤ) • Y0.d (i - 1 + (n + 1)) (i + (n + 1))) := by
                change (n + 1).negOnePow • Y0.d (i - 1 + (n + 1)) (i + (n + 1)) = _
                rw [Units.smul_def, hsucc, neg_smul]
              rw [hf_eq, hYshift]
              change (d n ψ) ⟨i, hi⟩ =
                X0.d i (i + 1) ≫ hHom (i + 1) i +
                hHom i (i - 1) ≫ (-((n.negOnePow : ℤ) • Y0.d (i - 1 + (n + 1)) (i + (n + 1))))
              have hh1 : hHom (i + 1) i =
                  if hp : i + 1 ∈ Finset.Icc aX bX then
                    -((n.negOnePow : ℤ) • (ψ ⟨i + 1, hp⟩ ≫
                      (Y0.XIsoOfEq (by omega : i + 1 + n = i + (n + 1))).hom))
                  else 0 := dif_pos rfl
              have hh2 : hHom i (i - 1) =
                  -((n.negOnePow : ℤ) • (ψ ⟨i, hi⟩ ≫
                    (Y0.XIsoOfEq (by omega : i + n = i - 1 + (n + 1))).hom)) := by
                dsimp only [hHom]
                rw [dif_pos (by omega), dif_pos hi]
              rw [hh1, hh2]
              have ht2 : (-((n.negOnePow : ℤ) • (ψ ⟨i, hi⟩ ≫
                  (Y0.XIsoOfEq (by omega : i + n = i - 1 + (n + 1))).hom))) ≫
                  (-((n.negOnePow : ℤ) • Y0.d (i - 1 + (n + 1)) (i + (n + 1)))) =
                  ψ ⟨i, hi⟩ ≫ Y0.d (i + n) (i + (n + 1)) := by
                rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
                  Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, hnegSq n, one_smul,
                  Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
              rw [ht2]
              have ht1 : X0.d i (i + 1) ≫
                  (if hp : i + 1 ∈ Finset.Icc aX bX then
                    -((n.negOnePow : ℤ) • (ψ ⟨i + 1, hp⟩ ≫
                      (Y0.XIsoOfEq (by omega : i + 1 + n = i + (n + 1))).hom))
                  else 0) =
                  -((n.negOnePow : ℤ) • (if hp : i + 1 ∈ Finset.Icc aX bX then
                    X0.d i (i + 1) ≫ ψ ⟨i + 1, hp⟩ ≫
                      (Y0.XIsoOfEq (by omega : i + 1 + n = i + (n + 1))).hom
                  else 0)) := by
                split_ifs with hp
                · rw [Preadditive.comp_neg, Preadditive.comp_zsmul]
                · rw [comp_zero, smul_zero, neg_zero]
              rw [ht1]
              show (ψ ⟨i, hi⟩ ≫ Y0.d (i + n) (i + (n + 1))) - _ = - _ + _
              abel
            · have hi0 : IsZero (X0.X i) := hX i (by simp only [Finset.mem_Icc] at hi; omega)
              exact hi0.eq_of_src _ _ }
  have hsupp : ∀ m, (m < aY - bX ∨ bY - aX < m) → Subsingleton (V m) := fun m hm => by
    refine ⟨fun φ ψ => ?_⟩
    funext p
    have hp := Finset.mem_Icc.mp p.2
    have hY0 : IsZero (Y0.X (p.1 + m)) := hY (p.1 + m) (by omega)
    exact hY0.eq_of_tgt _ _
  have hep := euler_poincare_vec V d hd H Φ hsurj hker (aY - bX) (bY - aX) hsupp
  rw [← hep]
  have hV_fin : ∀ m : ℤ, (Module.finrank ℂ (V m) : ℤ) =
      ∑ p ∈ Finset.Icc aX bX, (Module.finrank ℂ (X0.X p ⟶ Y0.X (p + m)) : ℤ) := fun m => by
    have hpi := Module.finrank_pi_fintype (R := ℂ) (M := fun p : Finset.Icc aX bX => (X0.X p.1 ⟶ Y0.X (p.1 + m)))
    rw [hpi, Nat.cast_sum]
    exact Finset.sum_coe_sort (Finset.Icc aX bX) (fun p => (Module.finrank ℂ (X0.X p ⟶ Y0.X (p + m)) : ℤ))
  calc ∑ m ∈ Finset.Icc (aY - bX) (bY - aX), (m.negOnePow : ℤ) * (Module.finrank ℂ (V m) : ℤ)
      = ∑ m ∈ Finset.Icc (aY - bX) (bY - aX), ∑ p ∈ Finset.Icc aX bX,
          (m.negOnePow : ℤ) * (Module.finrank ℂ (X0.X p ⟶ Y0.X (p + m)) : ℤ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hV_fin m, Finset.mul_sum]
    _ = ∑ p ∈ Finset.Icc aX bX, ∑ m ∈ Finset.Icc (aY - bX) (bY - aX),
          (m.negOnePow : ℤ) * (Module.finrank ℂ (X0.X p ⟶ Y0.X (p + m)) : ℤ) := Finset.sum_comm
    _ = ∑ p ∈ Finset.Icc aX bX, ∑ q ∈ Finset.Icc aY bY,
          (p.negOnePow : ℤ) * (q.negOnePow : ℤ) * (Module.finrank ℂ (X0.X p ⟶ Y0.X q) : ℤ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_Icc.mp hp
        refine (Finset.sum_bij_ne_zero (fun q _ _ => q - p) ?_ ?_ ?_ ?_).symm
        · intro q hq _
          have hq' := Finset.mem_Icc.mp hq
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro q₁ _ _ q₂ _ _ h; omega
        · intro m hm hm0
          have hm' := Finset.mem_Icc.mp hm
          refine ⟨p + m, ?_, ?_, by omega⟩
          · by_contra hnot
            apply hm0
            have hY0 : IsZero (Y0.X (p + m)) := hY (p + m) (by simp only [Finset.mem_Icc] at hnot; omega)
            have hsub : Subsingleton (X0.X p ⟶ Y0.X (p + m)) := ⟨fun f g => hY0.eq_of_tgt f g⟩
            rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
          · intro h0
            apply hm0
            have hpow : ((p + m).negOnePow : ℤ) * (p.negOnePow : ℤ) = (m.negOnePow : ℤ) := by
              rw [Int.negOnePow_add, Units.val_mul]
              linear_combination (m.negOnePow : ℤ) * hnegSq p
            rw [← hpow]
            linear_combination h0
        · intro q _ _
          have hadd : p + (q - p) = q := by omega
          rw [hadd]
          have hpow : ((q - p).negOnePow : ℤ) = (p.negOnePow : ℤ) * (q.negOnePow : ℤ) := by
            rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Units.val_mul, mul_comm]
          rw [hpow]

/-- Every simple module over a ring R is finitely generated over R. -/
lemma finite_of_isSimple {R : Type} [Ring R] (S : ModuleCat.{0} R) [hS : IsSimpleModule R S] :
    Module.Finite R S := by
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_of_isSimple hS
  let surjR : R →ₗ[R] S :=
    { toFun := fun b => b • x₀
      map_add' := fun a b => add_smul a b x₀
      map_smul' := fun a b => mul_smul a b x₀ }
  have hsurj : Function.Surjective surjR := by
    rw [← LinearMap.range_eq_top]
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range surjR) with hbot | htop
    · exfalso
      have hmem : x₀ ∈ LinearMap.range surjR := ⟨1, by simp [surjR]⟩
      rw [hbot] at hmem
      exact hx₀ hmem
    · exact htop
  exact Module.Finite.of_surjective surjR hsurj

/-- Alternating dimension vector of a cochain complex K0 against the simple modules D.S r. -/
noncomputable def classVecC {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (K0 : CochainComplex (ModuleCat.{0} R) ℤ)
    (a b : ℤ) (r : Fin D.n) : ℤ :=
  ∑ p ∈ Finset.Icc a b, (p.negOnePow : ℤ) * (Module.finrank ℂ (K0.X p ⟶ D.S r) : ℤ)

lemma classVecC_eq_of_supp {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (K0 : CochainComplex (ModuleCat.{0} R) ℤ)
    (a b a' b' : ℤ)
    (h1 : ∀ p, (p < a ∨ b < p) → IsZero (K0.X p))
    (h2 : ∀ p, (p < a' ∨ b' < p) → IsZero (K0.X p)) (r : Fin D.n) :
    classVecC D K0 a b r = classVecC D K0 a' b' r := by
  have hsub : ∀ (a₁ b₁ a₂ b₂ : ℤ), a₂ ≤ a₁ → b₁ ≤ b₂ →
      (∀ p, (p < a₁ ∨ b₁ < p) → IsZero (K0.X p)) →
      classVecC D K0 a₁ b₁ r = classVecC D K0 a₂ b₂ r := fun a₁ b₁ a₂ b₂ ha hb hs => by
    unfold classVecC
    refine Finset.sum_subset (fun p hp => by
      simp only [Finset.mem_Icc] at hp ⊢; omega) ?_
    intro p _ hp1
    have hzero : IsZero (K0.X p) := hs p (by simp only [Finset.mem_Icc] at hp1; omega)
    have _ : Subsingleton (K0.X p ⟶ D.S r) := ⟨fun f g => hzero.eq_of_src f g⟩
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  exact (hsub a b (min a a') (max b b') (min_le_left _ _) (le_max_left _ _) h1).trans
    (hsub a' b' (min a a') (max b b') (min_le_right _ _) (le_max_right _ _) h2).symm

lemma classVecC_eq_of_homotopyIso {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (K0 L0 : CochainComplex (ModuleCat.{0} R) ℤ)
    (a b a' b' : ℤ)
    (hK : ∀ p, (p < a ∨ b < p) → IsZero (K0.X p))
    (hL : ∀ p, (p < a' ∨ b' < p) → IsZero (L0.X p))
    (hKfin : ∀ p, Module.Finite R (K0.X p))
    (hLfin : ∀ p, Module.Finite R (L0.X p))
    (eK : (HomotopyCategory.quotient _ _).obj K0 ≅ (HomotopyCategory.quotient _ _).obj L0)
    (r : Fin D.n) :
    classVecC D K0 a b r = classVecC D L0 a' b' r := by
  let A := min a a'
  let B := max b b'
  have hKA : ∀ p, (p < A ∨ B < p) → IsZero (K0.X p) := fun p hp =>
    hK p (by rcases hp with h | h <;> [left; right] <;> omega)
  have hLA : ∀ p, (p < A ∨ B < p) → IsZero (L0.X p) := fun p hp =>
    hL p (by rcases hp with h | h <;> [left; right] <;> omega)
  have _ : IsSimpleModule R (D.S r) := D.S_simple r
  have _ : Module.Finite R (D.S r) := finite_of_isSimple (D.S r)
  have hSfin : ∀ q : ℤ, Module.Finite R ((singleC (D.S r)).X q) := fun q => by
    by_cases hq : q = 0
    · subst hq; change Module.Finite R (D.S r); exact inferInstance
    · change Module.Finite R (singleObj (D.S r) q)
      rw [singleObj_ne_zero (D.S r) hq]
      exact moduleCat_punit_finite R
  have hSsupp : ∀ q : ℤ, (q < 0 ∨ 0 < q) → IsZero ((singleC (D.S r)).X q) := fun q hq =>
    singleObj_isZero_ne (D.S r) (by omega)
  have epK := euler_poincare_hom K0 (singleC (D.S r)) A B 0 0 hKA hSsupp
    (fun p q => by have := hKfin p; have := hSfin q; exact finite_hom_alg (K0.X p) ((singleC (D.S r)).X q))
  have epL := euler_poincare_hom L0 (singleC (D.S r)) A B 0 0 hLA hSsupp
    (fun p q => by have := hLfin p; have := hSfin q; exact finite_hom_alg (L0.X p) ((singleC (D.S r)).X q))
  have hLHS_eq :
      ∑ m ∈ Finset.Icc (0 - B) (0 - A), (m.negOnePow : ℤ) *
        (Module.finrank ℂ ((HomotopyCategory.quotient _ _).obj K0 ⟶
          (HomotopyCategory.quotient _ _).obj ((CochainComplex.shiftFunctor _ m).obj (singleC (D.S r)))) : ℤ) =
      ∑ m ∈ Finset.Icc (0 - B) (0 - A), (m.negOnePow : ℤ) *
        (Module.finrank ℂ ((HomotopyCategory.quotient _ _).obj L0 ⟶
          (HomotopyCategory.quotient _ _).obj ((CochainComplex.shiftFunctor _ m).obj (singleC (D.S r)))) : ℤ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    let Z := (HomotopyCategory.quotient _ _).obj ((CochainComplex.shiftFunctor _ m).obj (singleC (D.S r)))
    let eHom : ((HomotopyCategory.quotient _ _).obj K0 ⟶ Z) ≃ₗ[ℂ]
        ((HomotopyCategory.quotient _ _).obj L0 ⟶ Z) :=
      { toFun := fun φ => eK.inv ≫ φ
        invFun := fun ψ => eK.hom ≫ ψ
        left_inv := fun φ => by dsimp only; rw [← Category.assoc, eK.hom_inv_id, Category.id_comp]
        right_inv := fun ψ => by dsimp only; rw [← Category.assoc, eK.inv_hom_id, Category.id_comp]
        map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
        map_smul' := fun _ _ => by simp }
    rw [eHom.finrank_eq]
  have hRK : (∑ p ∈ Finset.Icc A B, ∑ q ∈ Finset.Icc (0 : ℤ) 0,
      (p.negOnePow : ℤ) * (q.negOnePow : ℤ) * (Module.finrank ℂ (K0.X p ⟶ (singleC (D.S r)).X q) : ℤ)) =
      classVecC D K0 A B r := by
    unfold classVecC
    refine Finset.sum_congr rfl fun p _ => ?_
    simp; rfl
  have hRL : (∑ p ∈ Finset.Icc A B, ∑ q ∈ Finset.Icc (0 : ℤ) 0,
      (p.negOnePow : ℤ) * (q.negOnePow : ℤ) * (Module.finrank ℂ (L0.X p ⟶ (singleC (D.S r)).X q) : ℤ)) =
      classVecC D L0 A B r := by
    unfold classVecC
    refine Finset.sum_congr rfl fun p _ => ?_
    simp; rfl
  rw [classVecC_eq_of_supp D K0 a b A B hK hKA r,
    classVecC_eq_of_supp D L0 a' b' A B hL hLA r, ← hRK, ← hRL, ← epK, ← epL, hLHS_eq]

/-- Projective class vector [X] in K_0(K^b(proj R)) ≅ Z^{D.n}. -/
noncomputable def classVec {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (X : BoundedProj R) (r : Fin D.n) : ℤ :=
  classVecC D X.obj.as X.property.1.choose X.property.1.choose_spec.choose r

lemma classVec_eq_classVecC {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (X : BoundedProj R)
    (a b : ℤ) (hab : ∀ p, (p < a ∨ b < p) → IsZero (X.obj.as.X p)) (r : Fin D.n) :
    classVec D X r = classVecC D X.obj.as a b r :=
  classVecC_eq_of_supp D X.obj.as _ _ a b X.property.1.choose_spec.choose_spec hab r

lemma classVec_of_iso {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) {X Y : BoundedProj R} (e : X ≅ Y) (r : Fin D.n) :
    classVec D X r = classVec D Y r := by
  have eH : (HomotopyCategory.quotient _ _).obj X.obj.as ≅ (HomotopyCategory.quotient _ _).obj Y.obj.as :=
    (boundedProjProp R).ι.mapIso e
  exact classVecC_eq_of_homotopyIso D X.obj.as Y.obj.as _ _ _ _
    X.property.1.choose_spec.choose_spec Y.property.1.choose_spec.choose_spec
    (fun p => (X.property.2 p).2) (fun p => (Y.property.2 p).2) eH r

lemma classVec_singleK_Q {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (r s : Fin D.n) :
    have _ : Projective (D.Q r) := D.Q_proj r
    have _ : Module.Finite R (D.Q r) := D.Q_fin r
    classVec D (singleK (D.Q r)) s = if r = s then 1 else 0 := by
  dsimp only
  have _ : Projective (D.Q r) := D.Q_proj r
  have _ : Module.Finite R (D.Q r) := D.Q_fin r
  rw [classVec_eq_classVecC D (singleK (D.Q r)) 0 0 (fun p hp => singleObj_isZero_ne (D.Q r) (by omega)) s]
  unfold classVecC
  simp only [Finset.Icc_self, Finset.sum_singleton, Int.negOnePow_zero, Units.val_one, one_mul]
  change (Module.finrank ℂ (D.Q r ⟶ D.S s) : ℤ) = _
  rw [D.finrank_Q_S r s]
  split_ifs <;> rfl

lemma classVec_shift {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (X : BoundedProj R) (m : ℤ) (r : Fin D.n) :
    classVec D ((shiftFunctor (BoundedProj R) m).obj X) r =
      (m.negOnePow : ℤ) * classVec D X r := by
  let X0 := X.obj.as
  obtain ⟨a, b, hab⟩ := X.property.1
  let Y0 := (CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj X0
  have hYsupp : ∀ p, (p < a - m ∨ b - m < p) → IsZero (Y0.X p) := fun p hp =>
    hab (p + m) (by omega)
  have hYfin : ∀ p, Module.Finite R (Y0.X p) := fun p => (X.property.2 (p + m)).2
  have eH : (HomotopyCategory.quotient _ _).obj ((shiftFunctor (BoundedProj R) m).obj X).obj.as ≅
      (HomotopyCategory.quotient _ _).obj Y0 :=
    boundedProjShiftObjIso X0 X.property m
  have h1 : classVec D ((shiftFunctor (BoundedProj R) m).obj X) r =
      classVecC D Y0 (a - m) (b - m) r :=
    classVecC_eq_of_homotopyIso D _ Y0 _ _ (a - m) (b - m)
      ((shiftFunctor (BoundedProj R) m).obj X).property.1.choose_spec.choose_spec hYsupp
      (fun p => (((shiftFunctor (BoundedProj R) m).obj X).property.2 p).2) hYfin eH r
  rw [h1, classVec_eq_classVecC D X a b hab r]
  unfold classVecC
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p + m) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_Icc] at hp ⊢; omega
  · intro p₁ _ p₂ _ h; omega
  · intro q hq; simp only [Finset.mem_Icc] at hq
    exact ⟨q - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro p _
    change (p.negOnePow : ℤ) * (Module.finrank ℂ (X0.X (p + m) ⟶ D.S r) : ℤ) =
      (m.negOnePow : ℤ) * (((p + m).negOnePow : ℤ) * (Module.finrank ℂ (X0.X (p + m) ⟶ D.S r) : ℤ))
    have hpow : (m.negOnePow : ℤ) * ((p + m).negOnePow : ℤ) = (p.negOnePow : ℤ) := by
      rw [Int.negOnePow_add, Units.val_mul]
      have hsq : (m.negOnePow : ℤ) * (m.negOnePow : ℤ) = 1 := by
        rcases Int.units_eq_one_or m.negOnePow with h | h <;> simp [h]
      linear_combination (p.negOnePow : ℤ) * hsq
    rw [← mul_assoc, hpow]

lemma classVec_distTriang {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (T : Triangle (BoundedProj R))
    (hT : T ∈ distTriang (BoundedProj R)) (r : Fin D.n) :
    classVec D T.obj₂ r = classVec D T.obj₁ r + classVec D T.obj₃ r := by
  let q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  let K₁ := T.obj₁.obj.as
  let K₂ := T.obj₂.obj.as
  obtain ⟨a₁, b₁, hab₁⟩ := T.obj₁.property.1
  obtain ⟨a₂, b₂, hab₂⟩ := T.obj₂.property.1
  obtain ⟨f : K₁ ⟶ K₂, hf⟩ := q.map_surjective T.mor₁.hom
  have hT_H : (boundedProjProp R).ι.mapTriangle.obj T ∈
      distTriang (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) := hT
  have e3 : T.obj₃.obj ≅ q.obj (CochainComplex.mappingCone f) :=
    Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hT_H
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (Iso.refl _) (Iso.refl _) (by
        change T.mor₁.hom ≫ 𝟙 _ = 𝟙 _ ≫ q.map f
        rw [Category.comp_id, Category.id_comp, hf]))
  let A := min (a₁ - 1) a₂
  let B := max (b₁ - 1) b₂
  have hMsupp : ∀ n, (n < A ∨ B < n) → IsZero ((CochainComplex.mappingCone f).X n) := fun n hn => by
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨hab₁ (n + 1) (by omega), hab₂ n (by omega)⟩
  have hMfin : ∀ n, Module.Finite R ((CochainComplex.mappingCone f).X n) := fun n => by
    have _ := (T.obj₁.property.2 (n + 1)).2
    have _ := (T.obj₂.property.2 n).2
    have eBip := HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl
    have eProd : (K₁.X (n + 1) ⊞ K₂.X n : ModuleCat.{0} R) ≃ₗ[R] (K₁.X (n + 1) × K₂.X n) :=
      (ModuleCat.biprodIsoProd _ _).toLinearEquiv
    exact Module.Finite.equiv (eProd.symm.trans eBip.symm.toLinearEquiv)
  have h3_eq : classVec D T.obj₃ r = classVecC D (CochainComplex.mappingCone f) A B r :=
    classVecC_eq_of_homotopyIso D T.obj₃.obj.as (CochainComplex.mappingCone f) _ _ A B
      T.obj₃.property.1.choose_spec.choose_spec hMsupp
      (fun p => (T.obj₃.property.2 p).2) hMfin e3 r
  have _ : IsSimpleModule R (D.S r) := D.S_simple r
  have _ : Module.Finite R (D.S r) := finite_of_isSimple (D.S r)
  have hfin_split : ∀ n : ℤ,
      (Module.finrank ℂ ((CochainComplex.mappingCone f).X n ⟶ D.S r) : ℤ) =
      (Module.finrank ℂ (K₁.X (n + 1) ⟶ D.S r) : ℤ) +
      (Module.finrank ℂ (K₂.X n ⟶ D.S r) : ℤ) := fun n => by
    have _ := (T.obj₁.property.2 (n + 1)).2
    have _ := (T.obj₂.property.2 n).2
    have _ : Module.Finite ℂ (K₁.X (n + 1) ⟶ D.S r) := finite_hom_alg (K₁.X (n + 1)) (D.S r)
    have _ : Module.Finite ℂ (K₂.X n ⟶ D.S r) := finite_hom_alg (K₂.X n) (D.S r)
    let eBip : (CochainComplex.mappingCone f).X n ≅ K₁.X (n + 1) ⊞ K₂.X n :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl
    let eHom : ((CochainComplex.mappingCone f).X n ⟶ D.S r) ≃ₗ[ℂ]
        ((K₁.X (n + 1) ⟶ D.S r) × (K₂.X n ⟶ D.S r)) :=
      { toFun := fun φ => (biprod.inl ≫ eBip.inv ≫ φ, biprod.inr ≫ eBip.inv ≫ φ)
        invFun := fun p => eBip.hom ≫ biprod.desc p.1 p.2
        left_inv := fun φ => by
          dsimp only
          rw [← Category.assoc, ← Iso.eq_inv_comp]
          apply biprod.hom_ext' <;> simp
        right_inv := fun p => by
          dsimp only
          apply Prod.ext <;> simp [Iso.inv_hom_id_assoc]
        map_add' := fun φ ψ => by apply Prod.ext <;> simp
        map_smul' := fun c φ => by apply Prod.ext <;> simp }
    rw [eHom.finrank_eq, Module.finrank_prod, Nat.cast_add]
  have hsum_cone : classVecC D (CochainComplex.mappingCone f) A B r =
      (∑ n ∈ Finset.Icc A B, (n.negOnePow : ℤ) * (Module.finrank ℂ (K₁.X (n + 1) ⟶ D.S r) : ℤ)) +
      classVecC D K₂ A B r := by
    unfold classVecC
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hfin_split n, mul_add]
  have hK1_sum : (∑ n ∈ Finset.Icc A B, (n.negOnePow : ℤ) * (Module.finrank ℂ (K₁.X (n + 1) ⟶ D.S r) : ℤ)) =
      -classVecC D K₁ (A + 1) (B + 1) r := by
    unfold classVecC
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro m _ n _ h; omega
    · intro p hp; simp only [Finset.mem_Icc] at hp
      exact ⟨p - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n _
      rw [Int.negOnePow_succ]; simp
  have hK1_supp : ∀ p, (p < A + 1 ∨ B + 1 < p) → IsZero (K₁.X p) := fun p hp =>
    hab₁ p (by omega)
  have hK2_supp : ∀ p, (p < A ∨ B < p) → IsZero (K₂.X p) := fun p hp =>
    hab₂ p (by omega)
  rw [h3_eq, hsum_cone, hK1_sum,
    ← classVec_eq_classVecC D T.obj₁ (A + 1) (B + 1) hK1_supp r,
    ← classVec_eq_classVecC D T.obj₂ A B hK2_supp r]
  omega

/-- Action of the Nakayama twist twistK on classVec dataA12: shifts index by +1 mod 3. -/
lemma classVec_twistK (X : BoundedProj A12) (i : Fin 3) :
    classVec dataA12 (twistK.obj X) i = classVec dataA12 X (show Fin 3 from i + 1) := by
  obtain ⟨a, b, hab⟩ := X.property.1
  have hTsupp : ∀ p, (p < a ∨ b < p) → IsZero ((twistK.obj X).obj.as.X p) := fun p hp =>
    twistMod.map_isZero (hab p hp)
  rw [classVec_eq_classVecC dataA12 (twistK.obj X) a b hTsupp i,
    classVec_eq_classVecC dataA12 X a b hab (show Fin 3 from i + 1)]
  unfold classVecC
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 2
  let M := X.obj.as.X p
  let eHom : (twistMod.obj M ⟶ SAlg i) ≃ₗ[ℂ] (M ⟶ SAlg (i + 1)) :=
    { toFun := fun φ => ModuleCat.ofHom
        { toFun := fun x => ⟨(φ ⟨x⟩).val⟩
          map_add' := fun x y => by
            apply SAlgObj.ext
            exact congrArg (SAlgObj.val (i := i))
              (map_add φ.hom (⟨x⟩ : TwistObj M) (⟨y⟩ : TwistObj M))
          map_smul' := fun r x => by
            apply SAlgObj.ext
            have h1 : (⟨r • x⟩ : TwistObj M) = sigmaA r • (⟨x⟩ : TwistObj M) := by
              apply TwistObj.ext
              change r • x = sigmaA.symm (sigmaA r) • x
              rw [sigmaA.symm_apply_apply]
            have h2 := congrArg SAlgObj.val (map_smul φ.hom (sigmaA r) ⟨x⟩)
            exact (congrArg (fun u => (φ u).val) h1).trans h2 }
      invFun := fun ψ => ModuleCat.ofHom
        { toFun := fun x => ⟨(ψ x.ofTwist).val⟩
          map_add' := fun x y => by
            apply SAlgObj.ext
            change (ψ (x.ofTwist + y.ofTwist)).val = (ψ x.ofTwist + ψ y.ofTwist).val
            rw [map_add ψ.hom]
          map_smul' := fun r x => by
            apply SAlgObj.ext
            have h2 := congrArg SAlgObj.val (map_smul ψ.hom (sigmaA.symm r) x.ofTwist)
            have hval : (sigmaA.symm r).val (i + 1, 0) = r.val (i, 0) := by
              change r.val (i + 1 + 2, 0) = r.val (i, 0)
              have hi : i + 1 + 2 = i := by fin_cases i <;> decide
              rw [hi]
            change (ψ (sigmaA.symm r • x.ofTwist)).val = r.val (i, 0) * (ψ x.ofTwist).val
            rw [h2]
            change (sigmaA.symm r).val (i + 1, 0) * (ψ x.ofTwist).val = r.val (i, 0) * (ψ x.ofTwist).val
            rw [hval] }
      left_inv := fun φ => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        cases x; rfl
      right_inv := fun ψ => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
      map_add' := fun _ _ => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
      map_smul' := fun _ _ => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl }
  exact eHom.finrank_eq

/-- Single-degree cochain complex with module P concentrated at arbitrary degree k. -/
def singleAt {R : Type} [Ring R] (k : ℤ) (P : ModuleCat.{0} R) :
    CochainComplex (ModuleCat.{0} R) ℤ where
  X n := if n = k then P else ModuleCat.of R PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

lemma singleAt_mem_boundedProj {R : Type} [Ring R] (k : ℤ) (P : ModuleCat.{0} R)
    [Projective P] [Module.Finite R P] :
    boundedProjProp R ((HomotopyCategory.quotient _ _).obj (singleAt k P)) := by
  refine ⟨⟨k, k, fun n hn => ?_⟩, fun n => ?_⟩
  · change IsZero (if n = k then P else ModuleCat.of R PUnit)
    rw [if_neg (by omega)]
    exact ModuleCat.isZero_of_subsingleton _
  · by_cases hnk : n = k
    · have heq : ((HomotopyCategory.quotient _ _).obj (singleAt k P)).as.X n = P := by
        change (if n = k then P else ModuleCat.of R PUnit) = P
        rw [if_pos hnk]
      exact ⟨Projective.of_iso (eqToIso heq.symm) inferInstance,
        Module.Finite.equiv (eqToIso heq.symm).toLinearEquiv⟩
    · have heq : ((HomotopyCategory.quotient _ _).obj (singleAt k P)).as.X n = ModuleCat.of R PUnit := by
        change (if n = k then P else ModuleCat.of R PUnit) = ModuleCat.of R PUnit
        rw [if_neg hnk]
      have _ : Projective (ModuleCat.of R PUnit) := moduleCat_punit_projective R
      have _ : Module.Finite R (ModuleCat.of R PUnit) := moduleCat_punit_finite R
      exact ⟨Projective.of_iso (eqToIso heq.symm) inferInstance,
        Module.Finite.equiv (eqToIso heq.symm).toLinearEquiv⟩

/-- Isomorphism singleAt k P ≅ (shiftFunctor (-k)).obj (singleC P) as cochain complexes. -/
def singleAtIsoShiftC {R : Type} [Ring R] (k : ℤ) (P : ModuleCat.{0} R) :
    singleAt k P ≅ (CochainComplex.shiftFunctor (ModuleCat.{0} R) (-k)).obj (singleC P) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => by
      change (if n = k then P else ModuleCat.of R PUnit) ≅ singleObj P (n + (-k))
      by_cases hnk : n = k
      · subst hnk
        rw [if_pos rfl]
        have h0 : n + -n = 0 := by omega
        exact eqToIso (show P = singleObj P (n + -n) by rw [h0]; rfl)
      · rw [if_neg hnk]
        rw [singleObj_ne_zero P (by omega)])
    (fun i j _ => by
      have hd1 : (singleAt k P).d i j = 0 := rfl
      have hd2 : ((CochainComplex.shiftFunctor (ModuleCat.{0} R) (-k)).obj (singleC P)).d i j = 0 := by
        change (-k).negOnePow • (0 : (singleC P).X (i + -k) ⟶ (singleC P).X (j + -k)) = 0
        simp
      rw [hd1, hd2, zero_comp, comp_zero])

/-- Any invariant g : BoundedProj R -> Z that respects isomorphisms, changes sign under shift,
and is additive on distinguished triangles is uniquely determined by its values on singleK (D.Q r). -/
lemma add_invariant_eq_sum_classVec {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (g : BoundedProj R → ℤ)
    (hiso : ∀ {X Y : BoundedProj R}, (X ≅ Y) → g X = g Y)
    (hshift : ∀ (X : BoundedProj R) (m : ℤ), g ((shiftFunctor (BoundedProj R) m).obj X) = (m.negOnePow : ℤ) * g X)
    (htri : ∀ (T : Triangle (BoundedProj R)), T ∈ distTriang (BoundedProj R) → g T.obj₂ = g T.obj₁ + g T.obj₃) :
    ∀ X : BoundedProj R,
      g X = ∑ r : Fin D.n,
        (have _ : Projective (D.Q r) := D.Q_proj r
         have _ : Module.Finite R (D.Q r) := D.Q_fin r
         g (singleK (D.Q r))) * classVec D X r := by
  let q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  -- Step 1: g(0) = 0
  have hzero_val : ∀ (Z : BoundedProj R), (∀ p, IsZero (Z.obj.as.X p)) → g Z = 0 := fun Z hZ => by
    have hZ0 : IsZero Z := by
      rw [IsZero.iff_id_eq_zero]
      apply ObjectProperty.hom_ext
      change 𝟙 Z.obj = 0
      have hC0 : (𝟙 Z.obj.as : Z.obj.as ⟶ Z.obj.as) = 0 := by
        apply HomologicalComplex.hom_ext; intro p
        exact (hZ p).eq_of_src _ _
      have h1 : 𝟙 Z.obj = q.map (𝟙 Z.obj.as) := (CategoryTheory.Functor.map_id q Z.obj.as).symm
      rw [h1, hC0, Functor.map_zero]
      rfl
    have hT0 : contractibleTriangle Z ∈ distTriang (BoundedProj R) := contractible_distinguished Z
    have hadd := htri _ hT0
    have h3 : (contractibleTriangle Z).obj₃ ≅ Z := (isZero_zero (BoundedProj R)).iso hZ0
    have h1 : g Z = g Z + g Z := by
      change g Z = g Z + g (contractibleTriangle Z).obj₃ at hadd
      rw [hiso h3] at hadd
      exact hadd
    omega
  -- Step 2: g(singleK (U × V)) = g(singleK U) + g(singleK V)
  have hprod : ∀ (U V : ModuleCat.{0} R) [Projective U] [Module.Finite R U]
      [Projective V] [Module.Finite R V],
      g (singleK (ModuleCat.of R (U × V))) = g (singleK U) + g (singleK V) := by
    intro U V _ _ _ _
    let F : CochainComplex (ModuleCat.{0} R) ℤ := singleAt 1 U
    let G : CochainComplex (ModuleCat.{0} R) ℤ := singleC V
    let φ : F ⟶ G := 0
    have hFmem : boundedProjProp R (q.obj F) := singleAt_mem_boundedProj 1 U
    have hGmem : boundedProjProp R (q.obj G) := singleC_mem_boundedProj V
    let Ccone := CochainComplex.mappingCone φ
    let eCone : Ccone ≅ singleC (ModuleCat.of R (U × V)) :=
      HomologicalComplex.Hom.isoOfComponents
        (fun n => by
          have eBip : Ccone.X n ≅ F.X (n + 1) ⊞ G.X n :=
            HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl
          by_cases hn : n = 0
          · subst hn
            have eF1 : F.X (0 + 1) ≅ U := eqToIso (by dsimp only [F, singleAt]; simp)
            have eG0 : G.X 0 ≅ V := Iso.refl V
            exact eBip ≪≫ biprod.mapIso eF1 eG0 ≪≫ ModuleCat.biprodIsoProd U V
          · have hF0 : IsZero (F.X (n + 1)) := by
              change IsZero (if n + 1 = 1 then U else ModuleCat.of R PUnit)
              rw [if_neg (by omega)]; exact ModuleCat.isZero_of_subsingleton _
            have hG0 : IsZero (G.X n) := singleObj_isZero_ne V hn
            have hC0 : IsZero (Ccone.X n) := (CochainComplex.mappingCone.isZero_X_iff φ n).mpr ⟨hF0, hG0⟩
            exact hC0.iso (singleObj_isZero_ne (ModuleCat.of R (U × V)) hn))
        (fun i j _ => by
          have hd0 : Ccone.d i j = 0 := by
            change HomologicalComplex.homotopyCofiber.d φ i j = 0
            by_cases hij : i + 1 = j
            · apply HomologicalComplex.homotopyCofiber.ext_to_X φ j (j + 1) rfl
              · rw [HomologicalComplex.homotopyCofiber.d_fstX φ i j (j + 1) hij rfl, zero_comp]
                change - _ ≫ (0 : F.X j ⟶ F.X (j + 1)) = 0
                simp
              · rw [HomologicalComplex.homotopyCofiber.d_sndX φ i j hij, zero_comp]
                change _ ≫ (0 : F.X j ⟶ G.X j) + _ ≫ (0 : G.X i ⟶ G.X j) = 0
                simp
            · exact HomologicalComplex.homotopyCofiber.shape φ i j hij
          rw [hd0, zero_comp]
          change _ ≫ (0 : (singleC _).X i ⟶ (singleC _).X j) = 0
          rw [comp_zero])
    let XF : BoundedProj R := ⟨q.obj F, hFmem⟩
    let XG : BoundedProj R := ⟨q.obj G, hGmem⟩
    let KUV : BoundedProj R := singleK (ModuleCat.of R (U × V))
    let α : q.obj Ccone ⟶ (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).obj (q.obj F) :=
      (CochainComplex.mappingCone.triangleh φ).mor₃
    let inv1 : (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).obj (q.obj F) ⟶
        ((shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF).obj :=
      ((boundedProjProp R).ι.commShiftIso (1 : ℤ)).inv.app XF
    let hom1 : ((shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF).obj ⟶
        (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).obj (q.obj F) :=
      ((boundedProjProp R).ι.commShiftIso (1 : ℤ)).hom.app XF
    have hih : inv1 ≫ hom1 = 𝟙 _ := Iso.inv_hom_id_app ((boundedProjProp R).ι.commShiftIso (1 : ℤ)) XF
    let m3 : KUV.obj ⟶ ((shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF).obj :=
      q.map eCone.inv ≫ α ≫ inv1
    let Tcone : Triangle (BoundedProj R) :=
      Triangle.mk
        (ObjectProperty.homMk (q.map φ) : XF ⟶ XG)
        (ObjectProperty.homMk (q.map (CochainComplex.mappingCone.inr φ ≫ eCone.hom)) : XG ⟶ KUV)
        (ObjectProperty.homMk m3 : KUV ⟶ (shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF)
    have hTcone : Tcone ∈ distTriang (BoundedProj R) := by
      change (boundedProjProp R).ι.mapTriangle.obj Tcone ∈ distTriang _
      refine isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished φ) _ ?_
      exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (q.mapIso eCone.symm)
        (by
          change q.map φ ≫ 𝟙 _ = 𝟙 _ ≫ q.map φ
          rw [Category.comp_id, Category.id_comp])
        (by
          change q.map (CochainComplex.mappingCone.inr φ ≫ eCone.hom) ≫ q.map eCone.inv =
            𝟙 _ ≫ (CochainComplex.mappingCone.triangleh φ).mor₂
          rw [Category.id_comp, ← q.map_comp, Category.assoc, eCone.hom_inv_id, Category.comp_id]
          rfl)
        (by
          change ((q.map eCone.inv ≫ α ≫ inv1) ≫ hom1) ≫
            (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).map (𝟙 (q.obj F)) =
            q.map eCone.inv ≫ α
          rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, Category.assoc,
            hih, Category.comp_id])
    have hadd := htri Tcone hTcone
    have eF_shift : XF ≅ (shiftFunctor (BoundedProj R) (-1)).obj (singleK U) := by
      have e1 : q.obj F ≅ q.obj ((CochainComplex.shiftFunctor _ (-1)).obj (singleC U)) :=
        q.mapIso (singleAtIsoShiftC 1 U)
      have e2 : ((shiftFunctor (BoundedProj R) (-1)).obj (singleK U)).obj ≅
          q.obj ((CochainComplex.shiftFunctor _ (-1)).obj (singleC U)) :=
        boundedProjShiftObjIso (singleC U) (singleC_mem_boundedProj U) (-1)
      exact (boundedProjProp R).ι.preimageIso (e1 ≪≫ e2.symm)
    have hF_val : g XF = -g (singleK U) := by
      rw [hiso eF_shift, hshift (singleK U) (-1)]
      simp
    change g (singleK V) = g XF + g (singleK (ModuleCat.of R (U × V))) at hadd
    rw [hF_val] at hadd
    omega
  -- Step 3: g(singleK P) = ∑ r, g(singleK (D.Q r)) * finrank_C (P ⟶ D.S r)
  have hsingle : ∀ (P : ModuleCat.{0} R) [Projective P] [Module.Finite R P],
      g (singleK P) = ∑ r : Fin D.n,
        (have _ : Projective (D.Q r) := D.Q_proj r
         have _ : Module.Finite R (D.Q r) := D.Q_fin r
         g (singleK (D.Q r))) * (Module.finrank ℂ (P ⟶ D.S r) : ℤ) := by
    suffices hall : ∀ d : ℕ, ∀ (P : ModuleCat.{0} R) [Projective P] [Module.Finite R P],
        (let _ := cModOfB P; Module.finrank ℂ P) = d →
        g (singleK P) = ∑ r : Fin D.n,
          (have _ : Projective (D.Q r) := D.Q_proj r
           have _ : Module.Finite R (D.Q r) := D.Q_fin r
           g (singleK (D.Q r))) * (Module.finrank ℂ (P ⟶ D.S r) : ℤ) from
      fun P _ _ => hall _ P rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro P _ _ hd
      let _ := cModOfB P
      have _ := cTowerOfB P
      have _ : Module.Finite ℂ P := cFiniteOfB P
      by_cases hsub : Subsingleton P
      · have hg0 : g (singleK P) = 0 := hzero_val (singleK P) (fun p => by
          by_cases hp : p = 0
          · subst hp; exact ModuleCat.isZero_of_subsingleton P
          · exact singleObj_isZero_ne P hp)
        rw [hg0]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        have _ : Subsingleton (P ⟶ D.S r) := ⟨fun f g => (ModuleCat.isZero_of_subsingleton P).eq_of_src f g⟩
        rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
      · have hnt : Nontrivial P := not_subsingleton_iff_nontrivial.mp hsub
        by_cases hind : IsIndecomposable R P
        · obtain ⟨r₀, ⟨eQ⟩⟩ := D.Q_complete P hind
          have _ : Projective (D.Q r₀) := D.Q_proj r₀
          have _ : Module.Finite R (D.Q r₀) := D.Q_fin r₀
          rw [hiso (singleKIso eQ)]
          rw [Finset.sum_eq_single r₀]
          · have hfin : Module.finrank ℂ (P ⟶ D.S r₀) = 1 := by
              let eHom : (P ⟶ D.S r₀) ≃ₗ[ℂ] (D.Q r₀ ⟶ D.S r₀) :=
                { toFun := fun φ => eQ.inv ≫ φ
                  invFun := fun ψ => eQ.hom ≫ ψ
                  left_inv := fun φ => by dsimp only; rw [← Category.assoc, eQ.hom_inv_id, Category.id_comp]
                  right_inv := fun ψ => by dsimp only; rw [← Category.assoc, eQ.inv_hom_id, Category.id_comp]
                  map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
                  map_smul' := fun _ _ => by simp }
              rw [eHom.finrank_eq, D.finrank_Q_S r₀ r₀, if_pos rfl]
            rw [hfin]; simp
          · intro r _ hrr0
            have hfin : Module.finrank ℂ (P ⟶ D.S r) = 0 := by
              let eHom : (P ⟶ D.S r) ≃ₗ[ℂ] (D.Q r₀ ⟶ D.S r) :=
                { toFun := fun φ => eQ.inv ≫ φ
                  invFun := fun ψ => eQ.hom ≫ ψ
                  left_inv := fun φ => by dsimp only; rw [← Category.assoc, eQ.hom_inv_id, Category.id_comp]
                  right_inv := fun ψ => by dsimp only; rw [← Category.assoc, eQ.inv_hom_id, Category.id_comp]
                  map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _
                  map_smul' := fun _ _ => by simp }
              rw [eHom.finrank_eq, D.finrank_Q_S r₀ r, if_neg (Ne.symm hrr0)]
            rw [hfin, Nat.cast_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ r₀)).elim
        · unfold IsIndecomposable at hind
          push Not at hind
          obtain ⟨U, V, hUV, hU0, hV0⟩ := hind hnt
          let eProd : (U × V) ≃ₗ[R] P := Submodule.prodEquivOfIsCompl U V hUV
          let PU : ModuleCat.{0} R := ModuleCat.of R U
          let PV : ModuleCat.{0} R := ModuleCat.of R V
          have hprojU : Projective PU := by
            let inclU : PU ⟶ P := ModuleCat.ofHom U.subtype
            let retrU : P ⟶ PU := ModuleCat.ofHom (LinearMap.fst R U V ∘ₗ eProd.symm.toLinearMap)
            have hsec : inclU ≫ retrU = 𝟙 PU := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
              have hp : eProd.symm u.1 = (u, 0) := by
                apply eProd.injective
                rw [LinearEquiv.apply_symm_apply]
                change u.1 = u.1 + 0; rw [add_zero]
              change (LinearMap.fst R U V) (eProd.symm u.1) = u
              rw [hp]; rfl
            constructor; intro E X f e he
            refine ⟨inclU ≫ Projective.factorThru (retrU ≫ f) e, ?_⟩
            rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hsec, Category.id_comp]
          have hprojV : Projective PV := by
            let inclV : PV ⟶ P := ModuleCat.ofHom V.subtype
            let retrV : P ⟶ PV := ModuleCat.ofHom (LinearMap.snd R U V ∘ₗ eProd.symm.toLinearMap)
            have hsec : inclV ≫ retrV = 𝟙 PV := by
              apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
              have hp : eProd.symm v.1 = (0, v) := by
                apply eProd.injective
                rw [LinearEquiv.apply_symm_apply]
                change v.1 = 0 + v.1; rw [zero_add]
              change (LinearMap.snd R U V) (eProd.symm v.1) = v
              rw [hp]; rfl
            constructor; intro E X f e he
            refine ⟨inclV ≫ Projective.factorThru (retrV ≫ f) e, ?_⟩
            rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hsec, Category.id_comp]
          have hfinU : Module.Finite R PU :=
            Module.Finite.of_surjective (LinearMap.fst R U V ∘ₗ eProd.symm.toLinearMap)
              (fun u => ⟨eProd (u, 0), by simp⟩)
          have hfinV : Module.Finite R PV :=
            Module.Finite.of_surjective (LinearMap.snd R U V ∘ₗ eProd.symm.toLinearMap)
              (fun v => ⟨eProd (0, v), by simp⟩)
          have hsum_dim : (let _ := cModOfB PU; Module.finrank ℂ PU) +
              (let _ := cModOfB PV; Module.finrank ℂ PV) = d := by
            let _ := cModOfB PU
            let _ := cModOfB PV
            have _ := cTowerOfB PU
            have _ := cTowerOfB PV
            have _ : Module.Finite ℂ PU := cFiniteOfB PU
            have _ : Module.Finite ℂ PV := cFiniteOfB PV
            let eC : (PU × PV) ≃ₗ[ℂ] P :=
              { toFun := eProd
                invFun := eProd.symm
                left_inv := eProd.left_inv
                right_inv := eProd.right_inv
                map_add' := eProd.map_add
                map_smul' := fun c p => by
                  change eProd (algebraMap ℂ R c • p) = algebraMap ℂ R c • eProd p
                  exact eProd.map_smul (algebraMap ℂ R c) p }
            rw [← hd, ← eC.finrank_eq, Module.finrank_prod]
          have hposU : 0 < (let _ := cModOfB PU; Module.finrank ℂ PU) := by
            let _ := cModOfB PU; have _ := cTowerOfB PU; have _ : Module.Finite ℂ PU := cFiniteOfB PU
            have : Nontrivial PU := by
              have hex : ∃ u ∈ U, u ≠ 0 := by
                by_contra h; push Not at h; apply hU0; rw [eq_bot_iff]; exact h
              obtain ⟨u, hu, hu0⟩ := hex
              exact ⟨⟨⟨u, hu⟩, 0, fun h => hu0 (congrArg Subtype.val h)⟩⟩
            exact Module.finrank_pos
          have hposV : 0 < (let _ := cModOfB PV; Module.finrank ℂ PV) := by
            let _ := cModOfB PV; have _ := cTowerOfB PV; have _ : Module.Finite ℂ PV := cFiniteOfB PV
            have : Nontrivial PV := by
              have hex : ∃ v ∈ V, v ≠ 0 := by
                by_contra h; push Not at h; apply hV0; rw [eq_bot_iff]; exact h
              obtain ⟨v, hv, hv0⟩ := hex
              exact ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
            exact Module.finrank_pos
          have ihU := ih _ (by omega) PU rfl
          have ihV := ih _ (by omega) PV rfl
          let eP : P ≅ ModuleCat.of R (PU × PV) := eProd.symm.toModuleIso
          have _ : Projective (ModuleCat.of R (PU × PV)) := Projective.of_iso eP inferInstance
          have _ : Module.Finite R (ModuleCat.of R (PU × PV)) := Module.Finite.equiv eP.toLinearEquiv
          rw [hiso (singleKIso eP), hprod PU PV, ihU, ihV, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← mul_add]
          congr 1
          have _ : IsSimpleModule R (D.S r) := D.S_simple r
          have _ : Module.Finite R (D.S r) := finite_of_isSimple (D.S r)
          have _ : Module.Finite ℂ (PU ⟶ D.S r) := finite_hom_alg PU (D.S r)
          have _ : Module.Finite ℂ (PV ⟶ D.S r) := finite_hom_alg PV (D.S r)
          let eHom : (P ⟶ D.S r) ≃ₗ[ℂ] ((PU ⟶ D.S r) × (PV ⟶ D.S r)) :=
            { toFun := fun φ =>
                (ModuleCat.ofHom U.subtype ≫ φ, ModuleCat.ofHom V.subtype ≫ φ)
              invFun := fun p =>
                ModuleCat.ofHom ((p.1.hom.comp (LinearMap.fst R U V) +
                  p.2.hom.comp (LinearMap.snd R U V)).comp eProd.symm.toLinearMap)
              left_inv := fun φ => by
                apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
                have h1 : x = (eProd.symm x).1.1 + (eProd.symm x).2.1 :=
                  (eProd.apply_symm_apply x).symm
                conv_rhs => rw [h1, map_add φ.hom]
                rfl
              right_inv := fun p => by
                apply Prod.ext
                · apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
                  have hp : eProd.symm u.1 = (u, 0) := by
                    apply eProd.injective; rw [LinearEquiv.apply_symm_apply]
                    change u.1 = u.1 + 0; rw [add_zero]
                  change p.1 (eProd.symm u.1).1 + p.2 (eProd.symm u.1).2 = p.1 u
                  rw [hp]; simp
                · apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
                  have hp : eProd.symm v.1 = (0, v) := by
                    apply eProd.injective; rw [LinearEquiv.apply_symm_apply]
                    change v.1 = 0 + v.1; rw [zero_add]
                  change p.1 (eProd.symm v.1).1 + p.2 (eProd.symm v.1).2 = p.2 v
                  rw [hp]; simp
              map_add' := fun _ _ => by apply Prod.ext <;> simp
              map_smul' := fun _ _ => by apply Prod.ext <;> simp }
          rw [eHom.finrank_eq, Module.finrank_prod, Nat.cast_add]
  -- Step 4: Brutal truncation induction on width w = (b - a + 1).toNat
  suffices hbrutal : ∀ w : ℕ, ∀ (X : BoundedProj R) (a b : ℤ),
      (∀ p, (p < a ∨ b < p) → IsZero (X.obj.as.X p)) →
      b - a + 1 ≤ w →
      g X = ∑ p ∈ Finset.Icc a b, (p.negOnePow : ℤ) *
        (have _ : Projective (X.obj.as.X p) := (X.property.2 p).1
         have _ : Module.Finite R (X.obj.as.X p) := (X.property.2 p).2
         g (singleK (X.obj.as.X p))) by
    intro X
    obtain ⟨a, b, hab⟩ := X.property.1
    rw [hbrutal (b - a + 1).toNat X a b hab (by omega)]
    calc ∑ p ∈ Finset.Icc a b, (p.negOnePow : ℤ) *
          (have _ : Projective (X.obj.as.X p) := (X.property.2 p).1
           have _ : Module.Finite R (X.obj.as.X p) := (X.property.2 p).2
           g (singleK (X.obj.as.X p)))
        = ∑ p ∈ Finset.Icc a b, (p.negOnePow : ℤ) *
          ∑ r : Fin D.n,
            (have _ : Projective (D.Q r) := D.Q_proj r
             have _ : Module.Finite R (D.Q r) := D.Q_fin r
             g (singleK (D.Q r))) * (Module.finrank ℂ (X.obj.as.X p ⟶ D.S r) : ℤ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have _ : Projective (X.obj.as.X p) := (X.property.2 p).1
          have _ : Module.Finite R (X.obj.as.X p) := (X.property.2 p).2
          rw [hsingle (X.obj.as.X p)]
      _ = ∑ p ∈ Finset.Icc a b, ∑ r : Fin D.n,
            (have _ : Projective (D.Q r) := D.Q_proj r
             have _ : Module.Finite R (D.Q r) := D.Q_fin r
             g (singleK (D.Q r))) * ((p.negOnePow : ℤ) * (Module.finrank ℂ (X.obj.as.X p ⟶ D.S r) : ℤ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin D.n, ∑ p ∈ Finset.Icc a b,
            (have _ : Projective (D.Q r) := D.Q_proj r
             have _ : Module.Finite R (D.Q r) := D.Q_fin r
             g (singleK (D.Q r))) * ((p.negOnePow : ℤ) * (Module.finrank ℂ (X.obj.as.X p ⟶ D.S r) : ℤ)) :=
          Finset.sum_comm
      _ = ∑ r : Fin D.n,
            (have _ : Projective (D.Q r) := D.Q_proj r
             have _ : Module.Finite R (D.Q r) := D.Q_fin r
             g (singleK (D.Q r))) * classVec D X r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, classVec_eq_classVecC D X a b hab r]
          rfl
  intro w
  induction w with
  | zero =>
    intro X a b hab hw
    have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    exact hzero_val X (fun p => hab p (by omega))
  | succ w ih =>
    intro X a b hab hw
    by_cases hlt : b < a
    · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      exact hzero_val X (fun p => hab p (by omega))
    · let K0 := X.obj.as
      have _ : Projective (K0.X a) := (X.property.2 a).1
      have _ : Module.Finite R (K0.X a) := (X.property.2 a).2
      let F : CochainComplex (ModuleCat.{0} R) ℤ := singleAt (a + 1) (K0.X a)
      let G : CochainComplex (ModuleCat.{0} R) ℤ :=
        { X := fun n => if a + 1 ≤ n then K0.X n else ModuleCat.of R PUnit
          d := fun i j =>
            if hi : a + 1 ≤ i then
              if hj : a + 1 ≤ j then
                (eqToIso (if_pos hi)).hom ≫ K0.d i j ≫ (eqToIso (if_pos hj)).inv
              else 0
            else 0
          shape := fun i j hij => by
            by_cases hi : a + 1 ≤ i
            · by_cases hj : a + 1 ≤ j
              · rw [dif_pos hi, dif_pos hj, K0.shape i j hij, zero_comp, comp_zero]
              · rw [dif_pos hi, dif_neg hj]
            · rw [dif_neg hi]
          d_comp_d' := fun i j k hij hjk => by
            by_cases hi : a + 1 ≤ i
            · by_cases hj : a + 1 ≤ j
              · by_cases hk : a + 1 ≤ k
                · rw [dif_pos hi, dif_pos hj, dif_pos hj, dif_pos hk]
                  simp only [Category.assoc, Iso.inv_hom_id_assoc]
                  rw [← Category.assoc (K0.d i j), K0.d_comp_d, zero_comp, comp_zero]
                · rw [dif_pos hi, dif_pos hj, dif_pos hj, dif_neg hk, comp_zero]
              · rw [dif_pos hi, dif_neg hj, zero_comp]
            · rw [dif_neg hi, zero_comp] }
      have hGmem : boundedProjProp R (q.obj G) := by
        refine ⟨⟨a + 1, b, fun n hn => ?_⟩, fun n => ?_⟩
        · change IsZero (if a + 1 ≤ n then K0.X n else ModuleCat.of R PUnit)
          by_cases hle : a + 1 ≤ n
          · rw [if_pos hle]; exact hab n (by omega)
          · rw [if_neg hle]; exact ModuleCat.isZero_of_subsingleton _
        · by_cases hle : a + 1 ≤ n
          · have heq : (q.obj G).as.X n = K0.X n := by
              change (if a + 1 ≤ n then K0.X n else ModuleCat.of R PUnit) = K0.X n
              rw [if_pos hle]
            have _ : Projective (K0.X n) := (X.property.2 n).1
            have _ : Module.Finite R (K0.X n) := (X.property.2 n).2
            exact ⟨Projective.of_iso (eqToIso heq.symm) inferInstance,
              Module.Finite.equiv (eqToIso heq.symm).toLinearEquiv⟩
          · have heq : (q.obj G).as.X n = ModuleCat.of R PUnit := by
              change (if a + 1 ≤ n then K0.X n else ModuleCat.of R PUnit) = ModuleCat.of R PUnit
              rw [if_neg hle]
            have _ : Projective (ModuleCat.of R PUnit) := moduleCat_punit_projective R
            have _ : Module.Finite R (ModuleCat.of R PUnit) := moduleCat_punit_finite R
            exact ⟨Projective.of_iso (eqToIso heq.symm) inferInstance,
              Module.Finite.equiv (eqToIso heq.symm).toLinearEquiv⟩
      let φ : F ⟶ G :=
        { f := fun n =>
            if hn : n = a + 1 then
              (eqToIso (show F.X n = K0.X a by change (if n = a + 1 then K0.X a else _) = _; rw [if_pos hn])).hom ≫
              K0.d a (a + 1) ≫
              (eqToIso (show G.X n = K0.X (a + 1) by subst hn; change (if a + 1 ≤ a + 1 then K0.X (a + 1) else _) = _; rw [if_pos le_rfl])).inv
            else 0
          comm' := fun i j (hij : i + 1 = j) => by
            change _ ≫ G.d i j = (0 : F.X i ⟶ F.X j) ≫ _
            rw [zero_comp]
            by_cases hi : i = a + 1
            · subst i
              have hj : a + 1 ≤ j := by omega
              have hGd : G.d (a + 1) j =
                  (eqToIso (show G.X (a + 1) = K0.X (a + 1) by
                    change (if a + 1 ≤ a + 1 then K0.X (a + 1) else _) = _; rw [if_pos le_rfl])).hom ≫
                  K0.d (a + 1) j ≫
                  (eqToIso (show G.X j = K0.X j by
                    change (if a + 1 ≤ j then K0.X j else _) = _; rw [if_pos hj])).inv := by
                change (if hi : a + 1 ≤ a + 1 then if hj : a + 1 ≤ j then _ else 0 else 0) = _
                rw [dif_pos le_rfl, dif_pos hj]
              rw [dif_pos rfl, hGd]
              simp only [Category.assoc, Iso.inv_hom_id_assoc]
              rw [← Category.assoc (K0.d a (a + 1)), K0.d_comp_d, zero_comp, comp_zero]
            · simp [dif_neg hi] }
      let Ccone := CochainComplex.mappingCone φ
      have hF0_ne : ∀ m : ℤ, m ≠ a + 1 → IsZero (F.X m) := fun m hm => by
        change IsZero (if m = a + 1 then K0.X a else ModuleCat.of R PUnit)
        rw [if_neg hm]; exact ModuleCat.isZero_of_subsingleton _
      have hG0_lt : ∀ m : ℤ, ¬(a + 1 ≤ m) → IsZero (G.X m) := fun m hm => by
        change IsZero (if a + 1 ≤ m then K0.X m else ModuleCat.of R PUnit)
        rw [if_neg hm]; exact ModuleCat.isZero_of_subsingleton _
      let eF_a : F.X (a + 1) ≅ K0.X a :=
        eqToIso (by change (if a + 1 = a + 1 then K0.X a else _) = _; rw [if_pos rfl])
      let eG_ge : ∀ n : ℤ, a + 1 ≤ n → (G.X n ≅ K0.X n) := fun n hn =>
        eqToIso (by change (if a + 1 ≤ n then K0.X n else _) = _; rw [if_pos hn])
      have hrel : ∀ m : ℤ, (ComplexShape.up ℤ).Rel m (m + 1) := fun m => by simp
      let compIso : ∀ n : ℤ, HomologicalComplex.homotopyCofiber.X φ n ≅ K0.X n := fun n =>
        if hna : n = a then
          { hom := HomologicalComplex.homotopyCofiber.fstX φ n (n + 1) (hrel n) ≫
              (eqToIso (show F.X (n + 1) = K0.X n by
                subst n; change (if a + 1 = a + 1 then K0.X a else _) = _; rw [if_pos rfl])).hom
            inv := (eqToIso (show F.X (n + 1) = K0.X n by
                subst n; change (if a + 1 = a + 1 then K0.X a else _) = _; rw [if_pos rfl])).inv ≫
              HomologicalComplex.homotopyCofiber.inlX φ (n + 1) n (hrel n)
            hom_inv_id := by
              subst n
              apply HomologicalComplex.homotopyCofiber.ext_from_X φ (a + 1) a (hrel a)
              · simp only [Category.assoc, Iso.hom_inv_id_assoc]
                rw [← Category.assoc, HomologicalComplex.homotopyCofiber.inlX_fstX,
                  Category.id_comp, Category.comp_id]
              · exact (hG0_lt a (by omega)).eq_of_src _ _
            inv_hom_id := by
              subst n
              rw [Category.assoc, ← Category.assoc (HomologicalComplex.homotopyCofiber.inlX φ (a + 1) a (hrel a)),
                HomologicalComplex.homotopyCofiber.inlX_fstX, Category.id_comp, Iso.inv_hom_id] }
        else if hge : a + 1 ≤ n then
          { hom := HomologicalComplex.homotopyCofiber.sndX φ n ≫ (eG_ge n hge).hom
            inv := (eG_ge n hge).inv ≫ HomologicalComplex.homotopyCofiber.inrX φ n
            hom_inv_id := by
              apply HomologicalComplex.homotopyCofiber.ext_from_X φ (n + 1) n (hrel n)
              · exact (hF0_ne (n + 1) (by omega)).eq_of_src _ _
              · simp only [Category.assoc, Iso.hom_inv_id_assoc]
                rw [← Category.assoc, HomologicalComplex.homotopyCofiber.inrX_sndX,
                  Category.id_comp, Category.comp_id]
            inv_hom_id := by
              rw [Category.assoc, ← Category.assoc (HomologicalComplex.homotopyCofiber.inrX φ n),
                HomologicalComplex.homotopyCofiber.inrX_sndX, Category.id_comp, Iso.inv_hom_id] }
        else
          have hC0 : IsZero (HomologicalComplex.homotopyCofiber.X φ n) :=
            (CochainComplex.mappingCone.isZero_X_iff φ n).mpr
              ⟨hF0_ne (n + 1) (by omega), hG0_lt n hge⟩
          hC0.iso (hab n (by omega))
      have hcomp_ge : ∀ (m : ℤ) (hm : a + 1 ≤ m),
          (compIso m).hom = HomologicalComplex.homotopyCofiber.sndX φ m ≫ (eG_ge m hm).hom := fun m hm => by
        dsimp only [compIso]
        rw [dif_neg (by omega), dif_pos hm]
      let eCone : Ccone ≅ K0 :=
        HomologicalComplex.Hom.isoOfComponents compIso (fun i j (hij : i + 1 = j) => by
          subst j
          change (compIso i).hom ≫ K0.d i (i + 1) =
            HomologicalComplex.homotopyCofiber.d φ i (i + 1) ≫ (compIso (i + 1)).hom
          by_cases hia : i = a
          · subst i
            have hge1 : a + 1 ≤ a + 1 := le_rfl
            have hcomp_i : (compIso a).hom =
                HomologicalComplex.homotopyCofiber.fstX φ a (a + 1) (hrel a) ≫ eF_a.hom := by
              dsimp only [compIso]
              rw [dif_pos rfl]
            have hcomp_j : (compIso (a + 1)).hom =
                HomologicalComplex.homotopyCofiber.sndX φ (a + 1) ≫ (eG_ge (a + 1) hge1).hom :=
              hcomp_ge (a + 1) hge1
            rw [hcomp_i, hcomp_j, ← Category.assoc,
              HomologicalComplex.homotopyCofiber.d_sndX φ a (a + 1) (hrel a)]
            have hGd0 : HomologicalComplex.homotopyCofiber.sndX φ a ≫ G.d a (a + 1) = 0 := by
              rw [(hG0_lt a (by omega)).eq_of_src (G.d a (a + 1)) 0, comp_zero]
            rw [hGd0, add_zero, Category.assoc, Category.assoc]
            have hφ : φ.f (a + 1) = eF_a.hom ≫ K0.d a (a + 1) ≫ (eG_ge (a + 1) hge1).inv := by
              change (if hn : a + 1 = a + 1 then _ else 0) = _
              rw [dif_pos rfl]
            rw [hφ]
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          · by_cases hge : a + 1 ≤ i
            · have hge1 : a + 1 ≤ i + 1 := by omega
              have hcomp_i := hcomp_ge i hge
              have hcomp_j := hcomp_ge (i + 1) hge1
              rw [hcomp_i, hcomp_j, ← Category.assoc,
                HomologicalComplex.homotopyCofiber.d_sndX φ i (i + 1) (hrel i)]
              have hφ0 : φ.f (i + 1) = 0 := by
                change (if hn : i + 1 = a + 1 then _ else 0) = 0
                rw [dif_neg (by omega)]
              have hGd : G.d i (i + 1) = (eG_ge i hge).hom ≫ K0.d i (i + 1) ≫ (eG_ge (i + 1) hge1).inv := by
                change (if hi : a + 1 ≤ i then if hj : a + 1 ≤ i + 1 then _ else 0 else 0) = _
                rw [dif_pos hge, dif_pos hge1]
              rw [hφ0, comp_zero, zero_add, hGd]
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            · have hC0 : IsZero (HomologicalComplex.homotopyCofiber.X φ i) :=
                (CochainComplex.mappingCone.isZero_X_iff φ i).mpr
                  ⟨hF0_ne (i + 1) (by omega), hG0_lt i hge⟩
              exact hC0.eq_of_src _ _)
      have hFmem : boundedProjProp R (q.obj F) := singleAt_mem_boundedProj (a + 1) (K0.X a)
      let XF : BoundedProj R := ⟨q.obj F, hFmem⟩
      let XG : BoundedProj R := ⟨q.obj G, hGmem⟩
      let α : q.obj Ccone ⟶ (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).obj (q.obj F) :=
        (CochainComplex.mappingCone.triangleh φ).mor₃
      let inv1 : (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).obj (q.obj F) ⟶
          ((shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF).obj :=
        ((boundedProjProp R).ι.commShiftIso (1 : ℤ)).inv.app XF
      let hom1 : ((shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF).obj ⟶
          (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).obj (q.obj F) :=
        ((boundedProjProp R).ι.commShiftIso (1 : ℤ)).hom.app XF
      have hih : inv1 ≫ hom1 = 𝟙 _ := Iso.inv_hom_id_app ((boundedProjProp R).ι.commShiftIso (1 : ℤ)) XF
      let m3 : X.obj ⟶ ((shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF).obj :=
        q.map eCone.inv ≫ α ≫ inv1
      let Tcone : Triangle (BoundedProj R) :=
        Triangle.mk
          (ObjectProperty.homMk (q.map φ) : XF ⟶ XG)
          (ObjectProperty.homMk (q.map (CochainComplex.mappingCone.inr φ ≫ eCone.hom)) : XG ⟶ X)
          (ObjectProperty.homMk m3 : X ⟶ (shiftFunctor (BoundedProj R) (1 : ℤ)).obj XF)
      have hTcone : Tcone ∈ distTriang (BoundedProj R) := by
        change (boundedProjProp R).ι.mapTriangle.obj Tcone ∈ distTriang _
        refine isomorphic_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished φ) _ ?_
        exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (q.mapIso eCone.symm)
          (by
            change q.map φ ≫ 𝟙 _ = 𝟙 _ ≫ q.map φ
            rw [Category.comp_id, Category.id_comp])
          (by
            change q.map (CochainComplex.mappingCone.inr φ ≫ eCone.hom) ≫ q.map eCone.inv =
              𝟙 _ ≫ (CochainComplex.mappingCone.triangleh φ).mor₂
            rw [Category.id_comp, ← q.map_comp, Category.assoc, eCone.hom_inv_id, Category.comp_id]
            rfl)
          (by
            change ((q.map eCone.inv ≫ α ≫ inv1) ≫ hom1) ≫
              (shiftFunctor (HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)) (1 : ℤ)).map (𝟙 (q.obj F)) =
              q.map eCone.inv ≫ α
            rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc, Category.assoc,
              hih, Category.comp_id])
      have hadd := htri Tcone hTcone
      have eF_shift : XF ≅ (shiftFunctor (BoundedProj R) (-(a + 1))).obj (singleK (K0.X a)) := by
        have e1 : q.obj F ≅ q.obj ((CochainComplex.shiftFunctor _ (-(a + 1))).obj (singleC (K0.X a))) :=
          q.mapIso (singleAtIsoShiftC (a + 1) (K0.X a))
        have e2 : ((shiftFunctor (BoundedProj R) (-(a + 1))).obj (singleK (K0.X a))).obj ≅
            q.obj ((CochainComplex.shiftFunctor _ (-(a + 1))).obj (singleC (K0.X a))) :=
          boundedProjShiftObjIso (singleC (K0.X a)) (singleC_mem_boundedProj (K0.X a)) (-(a + 1))
        exact (boundedProjProp R).ι.preimageIso (e1 ≪≫ e2.symm)
      have hF_val : g XF = -(a.negOnePow : ℤ) * g (singleK (K0.X a)) := by
        rw [hiso eF_shift, hshift (singleK (K0.X a)) (-(a + 1))]
        rw [Int.negOnePow_neg, Int.negOnePow_succ]
        simp
      have hG_supp : ∀ p, (p < a + 1 ∨ b < p) → IsZero (XG.obj.as.X p) := fun p hp => by
        change IsZero (if a + 1 ≤ p then K0.X p else ModuleCat.of R PUnit)
        by_cases hle : a + 1 ≤ p
        · rw [if_pos hle]; exact hab p (by omega)
        · rw [if_neg hle]; exact ModuleCat.isZero_of_subsingleton _
      have hG_val := ih XG (a + 1) b hG_supp (by omega)
      have hG_congr :
          ∑ p ∈ Finset.Icc (a + 1) b, (p.negOnePow : ℤ) *
            (have _ : Projective (XG.obj.as.X p) := (XG.property.2 p).1
             have _ : Module.Finite R (XG.obj.as.X p) := (XG.property.2 p).2
             g (singleK (XG.obj.as.X p))) =
          ∑ p ∈ Finset.Icc (a + 1) b, (p.negOnePow : ℤ) *
            (have _ : Projective (K0.X p) := (X.property.2 p).1
             have _ : Module.Finite R (K0.X p) := (X.property.2 p).2
             g (singleK (K0.X p))) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hle : a + 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have _ : Projective (XG.obj.as.X p) := (XG.property.2 p).1
        have _ : Module.Finite R (XG.obj.as.X p) := (XG.property.2 p).2
        have _ : Projective (K0.X p) := (X.property.2 p).1
        have _ : Module.Finite R (K0.X p) := (X.property.2 p).2
        congr 1
        exact hiso (singleKIso (eG_ge p hle))
      have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
        ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : a ∉ Finset.Icc (a + 1) b := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      change g XG = g XF + g X at hadd
      rw [hF_val] at hadd
      rw [hG_congr] at hG_val
      linarith

/-- Functoriality of classVec under any triangulated functor F : BoundedProj R₁ ⥤ BoundedProj R₂. -/
lemma classVec_comp_functor
    {R₁ R₂ : Type} [Ring R₁] [Algebra ℂ R₁] [Module.Finite ℂ R₁]
    [Ring R₂] [Algebra ℂ R₂] [Module.Finite ℂ R₂]
    (D₁ : IndecompProjData R₁) (D₂ : IndecompProjData R₂)
    (F : BoundedProj R₁ ⥤ BoundedProj R₂) [F.CommShift ℤ] [F.IsTriangulated]
    (X : BoundedProj R₁) (s : Fin D₂.n) :
    classVec D₂ (F.obj X) s =
      ∑ r : Fin D₁.n,
        (have _ : Projective (D₁.Q r) := D₁.Q_proj r
         have _ : Module.Finite R₁ (D₁.Q r) := D₁.Q_fin r
         classVec D₂ (F.obj (singleK (D₁.Q r))) s) * classVec D₁ X r := by
  exact add_invariant_eq_sum_classVec D₁ (fun Y => classVec D₂ (F.obj Y) s)
    (fun e => classVec_of_iso D₂ (F.mapIso e) s)
    (fun Y m =>
      (classVec_of_iso D₂ ((F.commShiftIso m).app Y) s).trans (classVec_shift D₂ (F.obj Y) m s))
    (fun T hT => classVec_distTriang D₂ (F.mapTriangle.obj T) (F.map_distinguished T hT) s)
    X

/-- Decomposition of finrank_C Hom_R(P, Q) into the Cartan matrix of R via projective multiplicities. -/
lemma finrank_hom_proj_decomp {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (P Q : ModuleCat.{0} R)
    [Projective P] [Module.Finite R P] [Projective Q] [Module.Finite R Q] :
    (Module.finrank ℂ (P ⟶ Q) : ℤ) =
    ∑ r : Fin D.n, ∑ s : Fin D.n,
      (Module.finrank ℂ (P ⟶ D.S r) : ℤ) *
      (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
      (Module.finrank ℂ (Q ⟶ D.S s) : ℤ) := by
  classical
  obtain ⟨ι₁, _, _, R₁, hR₁, ⟨e₁⟩⟩ := exists_decomp_indecomp_proj P
  obtain ⟨ι₂, _, _, R₂, hR₂, ⟨e₂⟩⟩ := exists_decomp_indecomp_proj Q
  have hex₁ : ∀ j₁ : ι₁, ∃ r : Fin D.n, Nonempty (R₁ j₁ ≅ D.Q r) := fun j₁ => by
    have _ : Projective (R₁ j₁) := (hR₁ j₁).1
    have _ : Module.Finite R (R₁ j₁) := (hR₁ j₁).2.1
    exact D.Q_complete (R₁ j₁) (hR₁ j₁).2.2
  have hex₂ : ∀ j₂ : ι₂, ∃ s : Fin D.n, Nonempty (R₂ j₂ ≅ D.Q s) := fun j₂ => by
    have _ : Projective (R₂ j₂) := (hR₂ j₂).1
    have _ : Module.Finite R (R₂ j₂) := (hR₂ j₂).2.1
    exact D.Q_complete (R₂ j₂) (hR₂ j₂).2.2
  let f₁ : ι₁ → Fin D.n := fun j₁ => (hex₁ j₁).choose
  let f₂ : ι₂ → Fin D.n := fun j₂ => (hex₂ j₂).choose
  let iso₁ : ∀ j₁ : ι₁, R₁ j₁ ≅ D.Q (f₁ j₁) := fun j₁ => Classical.choice (hex₁ j₁).choose_spec
  let iso₂ : ∀ j₂ : ι₂, R₂ j₂ ≅ D.Q (f₂ j₂) := fun j₂ => Classical.choice (hex₂ j₂).choose_spec
  let eP : P ≅ ModuleCat.of R (∀ j₁ : ι₁, D.Q (f₁ j₁)) :=
    e₁ ≪≫
      { hom := ModuleCat.ofHom
          { toFun := fun v j₁ => (iso₁ j₁).hom (v j₁)
            map_add' := fun v w => by funext j₁; exact map_add (iso₁ j₁).hom.hom (v j₁) (w j₁)
            map_smul' := fun a v => by funext j₁; exact map_smul (iso₁ j₁).hom.hom a (v j₁) }
        inv := ModuleCat.ofHom
          { toFun := fun v j₁ => (iso₁ j₁).inv (v j₁)
            map_add' := fun v w => by funext j₁; exact map_add (iso₁ j₁).inv.hom (v j₁) (w j₁)
            map_smul' := fun a v => by funext j₁; exact map_smul (iso₁ j₁).inv.hom a (v j₁) }
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j₁
          exact congrArg (fun u => u (v j₁)) (iso₁ j₁).hom_inv_id
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j₁
          exact congrArg (fun u => u (v j₁)) (iso₁ j₁).inv_hom_id }
  let eQ : Q ≅ ModuleCat.of R (∀ j₂ : ι₂, D.Q (f₂ j₂)) :=
    e₂ ≪≫
      { hom := ModuleCat.ofHom
          { toFun := fun v j₂ => (iso₂ j₂).hom (v j₂)
            map_add' := fun v w => by funext j₂; exact map_add (iso₂ j₂).hom.hom (v j₂) (w j₂)
            map_smul' := fun a v => by funext j₂; exact map_smul (iso₂ j₂).hom.hom a (v j₂) }
        inv := ModuleCat.ofHom
          { toFun := fun v j₂ => (iso₂ j₂).inv (v j₂)
            map_add' := fun v w => by funext j₂; exact map_add (iso₂ j₂).inv.hom (v j₂) (w j₂)
            map_smul' := fun a v => by funext j₂; exact map_smul (iso₂ j₂).inv.hom a (v j₂) }
        hom_inv_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j₂
          exact congrArg (fun u => u (v j₂)) (iso₂ j₂).hom_inv_id
        inv_hom_id := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro v; funext j₂
          exact congrArg (fun u => u (v j₂)) (iso₂ j₂).inv_hom_id }
  let incl₁ : ∀ j₁ : ι₁, D.Q (f₁ j₁) ⟶ ModuleCat.of R (∀ k : ι₁, D.Q (f₁ k)) := fun j₁ =>
    ModuleCat.ofHom (LinearMap.single R (fun k : ι₁ => (D.Q (f₁ k) : Type)) j₁)
  let proj₂ : ∀ j₂ : ι₂, ModuleCat.of R (∀ k : ι₂, D.Q (f₂ k)) ⟶ D.Q (f₂ j₂) := fun j₂ =>
    ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun k : ι₂ => (D.Q (f₂ k) : Type)) j₂)
  let incl₂ : ∀ j₂ : ι₂, D.Q (f₂ j₂) ⟶ ModuleCat.of R (∀ k : ι₂, D.Q (f₂ k)) := fun j₂ =>
    ModuleCat.ofHom (LinearMap.single R (fun k : ι₂ => (D.Q (f₂ k) : Type)) j₂)
  -- Helper: finrank_C (P ⟶ M) = ∑ j₁, finrank_C (D.Q (f₁ j₁) ⟶ M)
  have hpi_left : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (idx : ι → Fin D.n)
      (X M : ModuleCat.{0} R) [Module.Finite R M]
      (eX : X ≅ ModuleCat.of R (∀ j : ι, D.Q (idx j))),
      (Module.finrank ℂ (X ⟶ M) : ℤ) =
      ∑ j : ι, (Module.finrank ℂ (D.Q (idx j) ⟶ M) : ℤ) := by
    intro ι _ _ idx X M _ eX
    let inclX : ∀ j : ι, D.Q (idx j) ⟶ ModuleCat.of R (∀ k : ι, D.Q (idx k)) := fun j =>
      ModuleCat.ofHom (LinearMap.single R (fun k : ι => (D.Q (idx k) : Type)) j)
    let eHom : (X ⟶ M) ≃ₗ[ℂ] (∀ j : ι, D.Q (idx j) ⟶ M) :=
      { toFun := fun φ j => inclX j ≫ eX.inv ≫ φ
        invFun := fun ψ => eX.hom ≫ ModuleCat.ofHom
          { toFun := fun v => ∑ j : ι, ψ j (v j)
            map_add' := fun v w => by simp [map_add, Finset.sum_add_distrib]
            map_smul' := fun a v => by simp [map_smul, Finset.smul_sum] }
        left_inv := fun φ => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          have h1 : x = eX.inv (eX.hom x) := (congrArg (fun u => u x) eX.hom_inv_id).symm
          have hdecomp : eX.hom x = ∑ j : ι, inclX j (eX.hom x j) := by
            funext k
            rw [Finset.sum_apply, Finset.sum_eq_single k]
            · simp [inclX]
            · intro j _ hjk; simp [inclX, LinearMap.single_apply, Ne.symm hjk]
            · intro h; exact (h (Finset.mem_univ k)).elim
          change ∑ j : ι, φ (eX.inv (inclX j (eX.hom x j))) = φ x
          conv_rhs => rw [h1, hdecomp, map_sum eX.inv.hom, map_sum φ.hom]
        right_inv := fun ψ => by
          funext j
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
          have h1 : eX.hom (eX.inv (inclX j y)) = inclX j y :=
            congrArg (fun u => u (inclX j y)) eX.inv_hom_id
          change ∑ k : ι, ψ k (eX.hom (eX.inv (inclX j y)) k) = ψ j y
          rw [h1, Finset.sum_eq_single j]
          · simp [inclX]
          · intro k _ hkj
            have : (inclX j y) k = 0 := by simp [inclX, LinearMap.single_apply, hkj]
            rw [this, map_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
        map_add' := fun _ _ => by funext j; simp
        map_smul' := fun _ _ => by funext j; simp }
    have _ : ∀ j : ι, Module.Finite ℂ (D.Q (idx j) ⟶ M) := fun j => by
      have _ := D.Q_fin (idx j)
      exact finite_hom_alg (D.Q (idx j)) M
    rw [eHom.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  -- Helper: finrank_C (M ⟶ Q) = ∑ j₂, finrank_C (M ⟶ D.Q (f₂ j₂))
  have hpi_right : ∀ (M : ModuleCat.{0} R) [Module.Finite R M],
      (Module.finrank ℂ (M ⟶ Q) : ℤ) =
      ∑ j₂ : ι₂, (Module.finrank ℂ (M ⟶ D.Q (f₂ j₂)) : ℤ) := by
    intro M _
    let eHom : (M ⟶ Q) ≃ₗ[ℂ] (∀ j₂ : ι₂, M ⟶ D.Q (f₂ j₂)) :=
      { toFun := fun φ j₂ => φ ≫ eQ.hom ≫ proj₂ j₂
        invFun := fun ψ => ModuleCat.ofHom
          { toFun := fun x j₂ => ψ j₂ x
            map_add' := fun x y => by funext j₂; exact map_add (ψ j₂).hom x y
            map_smul' := fun a x => by funext j₂; exact map_smul (ψ j₂).hom a x } ≫ eQ.inv
        left_inv := fun φ => by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          have h1 : (fun j₂ => (eQ.hom (φ x)) j₂) = eQ.hom (φ x) := rfl
          change eQ.inv (eQ.hom (φ x)) = φ x
          exact congrArg (fun u => u (φ x)) eQ.hom_inv_id
        right_inv := fun ψ => by
          funext j₂
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
          change (eQ.hom (eQ.inv (fun k => ψ k x))) j₂ = ψ j₂ x
          exact congrFun (congrArg (fun u => u (fun k => ψ k x)) eQ.inv_hom_id) j₂
        map_add' := fun _ _ => by funext j₂; simp
        map_smul' := fun _ _ => by funext j₂; simp }
    have _ : ∀ j₂ : ι₂, Module.Finite ℂ (M ⟶ D.Q (f₂ j₂)) := fun j₂ => by
      have _ := D.Q_fin (f₂ j₂)
      exact finite_hom_alg M (D.Q (f₂ j₂))
    rw [eHom.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  have hP_S : ∀ r : Fin D.n, (Module.finrank ℂ (P ⟶ D.S r) : ℤ) =
      ∑ j₁ : ι₁, (if f₁ j₁ = r then (1 : ℤ) else 0) := fun r => by
    have _ : IsSimpleModule R (D.S r) := D.S_simple r
    have _ : Module.Finite R (D.S r) := finite_of_isSimple (D.S r)
    rw [hpi_left f₁ P (D.S r) eP]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [D.finrank_Q_S (f₁ j₁) r]
    split_ifs <;> rfl
  have hQ_S : ∀ s : Fin D.n, (Module.finrank ℂ (Q ⟶ D.S s) : ℤ) =
      ∑ j₂ : ι₂, (if f₂ j₂ = s then (1 : ℤ) else 0) := fun s => by
    have _ : IsSimpleModule R (D.S s) := D.S_simple s
    have _ : Module.Finite R (D.S s) := finite_of_isSimple (D.S s)
    rw [hpi_left f₂ Q (D.S s) eQ]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [D.finrank_Q_S (f₂ j₂) s]
    split_ifs <;> rfl
  have hPQ : (Module.finrank ℂ (P ⟶ Q) : ℤ) =
      ∑ j₁ : ι₁, ∑ j₂ : ι₂, (Module.finrank ℂ (D.Q (f₁ j₁) ⟶ D.Q (f₂ j₂)) : ℤ) := by
    rw [hpi_left f₁ P Q eP]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have _ : Module.Finite R (D.Q (f₁ j₁)) := D.Q_fin (f₁ j₁)
    exact hpi_right (D.Q (f₁ j₁))
  rw [hPQ]
  symm
  calc ∑ r : Fin D.n, ∑ s : Fin D.n,
        (Module.finrank ℂ (P ⟶ D.S r) : ℤ) *
        (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
        (Module.finrank ℂ (Q ⟶ D.S s) : ℤ)
      = ∑ r : Fin D.n, ∑ s : Fin D.n,
          ∑ j₁ : ι₁, ∑ j₂ : ι₂,
            (if f₁ j₁ = r then (1 : ℤ) else 0) *
            (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
            (if f₂ j₂ = s then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [hP_S r, hQ_S s, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ r : Fin D.n, ∑ j₁ : ι₁, ∑ s : Fin D.n, ∑ j₂ : ι₂,
          (if f₁ j₁ = r then (1 : ℤ) else 0) *
          (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
          (if f₂ j₂ = s then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ j₁ : ι₁, ∑ r : Fin D.n, ∑ s : Fin D.n, ∑ j₂ : ι₂,
          (if f₁ j₁ = r then (1 : ℤ) else 0) *
          (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
          (if f₂ j₂ = s then (1 : ℤ) else 0) := Finset.sum_comm
    _ = ∑ j₁ : ι₁, ∑ r : Fin D.n, ∑ j₂ : ι₂, ∑ s : Fin D.n,
          (if f₁ j₁ = r then (1 : ℤ) else 0) *
          (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
          (if f₂ j₂ = s then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ j₁ : ι₁, ∑ j₂ : ι₂, ∑ r : Fin D.n, ∑ s : Fin D.n,
          (if f₁ j₁ = r then (1 : ℤ) else 0) *
          (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
          (if f₂ j₂ = s then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    _ = ∑ j₁ : ι₁, ∑ j₂ : ι₂, (Module.finrank ℂ (D.Q (f₁ j₁) ⟶ D.Q (f₂ j₂)) : ℤ) := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_eq_single (f₁ j₁)]
        · rw [Finset.sum_eq_single (f₂ j₂)]
          · simp
          · intro s _ hs; rw [if_neg (Ne.symm hs), mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro r _ hr
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [if_neg (Ne.symm hr), zero_mul, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim

/-- Euler form on BoundedProj R expressed via classVec and the Cartan matrix of R. -/
lemma eulerForm_eq_cartan {R : Type} [Ring R] [Algebra ℂ R] [Module.Finite ℂ R]
    (D : IndecompProjData R) (X Y : BoundedProj R)
    (aX bX aY bY A B : ℤ)
    (hX : ∀ p, (p < aX ∨ bX < p) → IsZero (X.obj.as.X p))
    (hY : ∀ q, (q < aY ∨ bY < q) → IsZero (Y.obj.as.X q))
    (hA : A ≤ aY - bX) (hB : bY - aX ≤ B) :
    ∑ m ∈ Finset.Icc A B, (m.negOnePow : ℤ) *
      (Module.finrank ℂ (X ⟶ (shiftFunctor (BoundedProj R) m).obj Y) : ℤ) =
    ∑ r : Fin D.n, ∑ s : Fin D.n,
      classVec D X r * (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) * classVec D Y s := by
  let q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  have hhom_eq : ∀ m : ℤ,
      Module.finrank ℂ (X ⟶ (shiftFunctor (BoundedProj R) m).obj Y) =
      Module.finrank ℂ (q.obj X.obj.as ⟶
        q.obj ((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj Y.obj.as)) := fun m => by
    let eSh : ((shiftFunctor (BoundedProj R) m).obj Y).obj ≅
        q.obj ((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj Y.obj.as) :=
      boundedProjShiftObjIso Y.obj.as Y.property m
    let eHom : (X ⟶ (shiftFunctor (BoundedProj R) m).obj Y) ≃ₗ[ℂ]
        (q.obj X.obj.as ⟶ q.obj ((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj Y.obj.as)) :=
      { toFun := fun φ => φ.hom ≫ eSh.hom
        invFun := fun ψ => ObjectProperty.homMk (ψ ≫ eSh.inv)
        left_inv := fun φ => by
          apply ObjectProperty.hom_ext
          change (φ.hom ≫ eSh.hom) ≫ eSh.inv = φ.hom
          rw [Category.assoc, eSh.hom_inv_id, Category.comp_id]
        right_inv := fun ψ => by
          change (ψ ≫ eSh.inv) ≫ eSh.hom = ψ
          rw [Category.assoc, eSh.inv_hom_id, Category.comp_id]
        map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
        map_smul' := fun c φ => by
          change (c • φ.hom) ≫ eSh.hom = c • (φ.hom ≫ eSh.hom)
          rw [Linear.smul_comp] }
    exact eHom.finrank_eq
  have hzero_out : ∀ m : ℤ, (m < aY - bX ∨ bY - aX < m) →
      Module.finrank ℂ (X ⟶ (shiftFunctor (BoundedProj R) m).obj Y) = 0 := fun m hm => by
    rw [hhom_eq m]
    have hsub : Subsingleton (q.obj X.obj.as ⟶
        q.obj ((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj Y.obj.as)) := by
      apply subsingleton_of_forall_eq 0
      intro u
      obtain ⟨g, hg⟩ := q.map_surjective u
      rw [← hg]
      have hg0 : g = 0 := by
        apply HomologicalComplex.hom_ext; intro p
        by_cases hp : aX ≤ p ∧ p ≤ bX
        · exact (hY (p + m) (by omega)).eq_of_tgt _ _
        · exact (hX p (by omega)).eq_of_src _ _
      rw [hg0, Functor.map_zero]
    exact Module.finrank_zero_of_subsingleton
  have hsub_sum :
      ∑ m ∈ Finset.Icc A B, (m.negOnePow : ℤ) *
        (Module.finrank ℂ (X ⟶ (shiftFunctor (BoundedProj R) m).obj Y) : ℤ) =
      ∑ m ∈ Finset.Icc (aY - bX) (bY - aX), (m.negOnePow : ℤ) *
        (Module.finrank ℂ (q.obj X.obj.as ⟶
          q.obj ((CochainComplex.shiftFunctor (ModuleCat.{0} R) m).obj Y.obj.as)) : ℤ) := by
    have h1 :
        ∑ m ∈ Finset.Icc (aY - bX) (bY - aX), (m.negOnePow : ℤ) *
          (Module.finrank ℂ (X ⟶ (shiftFunctor (BoundedProj R) m).obj Y) : ℤ) =
        ∑ m ∈ Finset.Icc A B, (m.negOnePow : ℤ) *
          (Module.finrank ℂ (X ⟶ (shiftFunctor (BoundedProj R) m).obj Y) : ℤ) := by
      refine Finset.sum_subset (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega) ?_
      intro m _ hnot
      rw [hzero_out m (by simp only [Finset.mem_Icc] at hnot; omega), Nat.cast_zero, mul_zero]
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hhom_eq m]
  rw [hsub_sum]
  rw [euler_poincare_hom X.obj.as Y.obj.as aX bX aY bY hX hY
    (fun p q => by
      have _ := (X.property.2 p).2
      have _ := (Y.property.2 q).2
      exact finite_hom_alg (X.obj.as.X p) (Y.obj.as.X q))]
  calc ∑ p ∈ Finset.Icc aX bX, ∑ q ∈ Finset.Icc aY bY,
        (p.negOnePow : ℤ) * (q.negOnePow : ℤ) * (Module.finrank ℂ (X.obj.as.X p ⟶ Y.obj.as.X q) : ℤ)
      = ∑ p ∈ Finset.Icc aX bX, ∑ q ∈ Finset.Icc aY bY,
          ∑ r : Fin D.n, ∑ s : Fin D.n,
            ((p.negOnePow : ℤ) * (Module.finrank ℂ (X.obj.as.X p ⟶ D.S r) : ℤ)) *
            (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
            ((q.negOnePow : ℤ) * (Module.finrank ℂ (Y.obj.as.X q ⟶ D.S s) : ℤ)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have _ : Projective (X.obj.as.X p) := (X.property.2 p).1
        have _ : Module.Finite R (X.obj.as.X p) := (X.property.2 p).2
        have _ : Projective (Y.obj.as.X q) := (Y.property.2 q).1
        have _ : Module.Finite R (Y.obj.as.X q) := (Y.property.2 q).2
        rw [finrank_hom_proj_decomp D (X.obj.as.X p) (Y.obj.as.X q), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ r : Fin D.n, ∑ s : Fin D.n,
          (∑ p ∈ Finset.Icc aX bX, (p.negOnePow : ℤ) * (Module.finrank ℂ (X.obj.as.X p ⟶ D.S r) : ℤ)) *
          (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
          (∑ q ∈ Finset.Icc aY bY, (q.negOnePow : ℤ) * (Module.finrank ℂ (Y.obj.as.X q ⟶ D.S s) : ℤ)) := by
        rw [Finset.sum_comm]
        trans (∑ q ∈ Finset.Icc aY bY, ∑ r : Fin D.n, ∑ s : Fin D.n, ∑ p ∈ Finset.Icc aX bX,
            ((p.negOnePow : ℤ) * (Module.finrank ℂ (X.obj.as.X p ⟶ D.S r) : ℤ)) *
            (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) *
            ((q.negOnePow : ℤ) * (Module.finrank ℂ (Y.obj.as.X q ⟶ D.S s) : ℤ)))
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ r : Fin D.n, ∑ s : Fin D.n,
          classVec D X r * (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) * classVec D Y s := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [classVec_eq_classVecC D X aX bX hX r, classVec_eq_classVecC D Y aY bY hY s]
        rfl

end GrothendieckAndEuler

/-! ## Section 10: Integer 3x3 circulant matrix endgame and main disproof -/

section MatrixEndgame

/-- Any 3x3 integer circulant matrix of determinant +-1 is a signed permutation matrix,
hence preserves the diagonal of the Cartan matrix cartanA (every diagonal entry is 1). -/
lemma circulant_unimodular_diag_one (M' L' : Matrix (Fin 3) (Fin 3) ℤ)
    (hML : M' * L' = 1)
    (hcirc : ∀ i j : Fin 3, M' i (j + 1) = M' (i + 1) j) :
    ∀ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, M' i k * cartanA i j * M' j k = 1 := by
  let c0 : ℤ := M' 0 0
  let c1 : ℤ := M' 0 1
  let c2 : ℤ := M' 0 2
  have h10 : M' 1 0 = c1 := (hcirc 0 0).symm
  have h11 : M' 1 1 = c2 := (hcirc 0 1).symm
  have h12 : M' 1 2 = c0 := (hcirc 0 2).symm
  have h20 : M' 2 0 = c2 := by rw [← h11]; exact (hcirc 1 0).symm
  have h21 : M' 2 1 = c0 := by rw [← h12]; exact (hcirc 1 1).symm
  have h22 : M' 2 2 = c1 := by rw [← h10]; exact (hcirc 1 2).symm
  have hdet_mul : M'.det * L'.det = 1 := by
    rw [← Matrix.det_mul, hML, Matrix.det_one]
  have hdet_pm : M'.det = 1 ∨ M'.det = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hdet_expr : M'.det = -(c0 ^ 3 + c1 ^ 3 + c2 ^ 3 - 3 * c0 * c1 * c2) := by
    rw [Matrix.det_fin_three]
    rw [h10, h11, h12, h20, h21, h22]
    change c0 * c2 * c1 - c0 * c0 * c0 - c1 * c1 * c1 + c1 * c0 * c2 + c2 * c1 * c0 - c2 * c2 * c2 = _
    ring
  have hcube : c0 ^ 3 + c1 ^ 3 + c2 ^ 3 - 3 * c0 * c1 * c2 = 1 ∨
      c0 ^ 3 + c1 ^ 3 + c2 ^ 3 - 3 * c0 * c1 * c2 = -1 := by
    omega
  set s : ℤ := c0 + c1 + c2
  set t : ℤ := c0 ^ 2 + c1 ^ 2 + c2 ^ 2 - c0 * c1 - c1 * c2 - c2 * c0
  have hfac : c0 ^ 3 + c1 ^ 3 + c2 ^ 3 - 3 * c0 * c1 * c2 = s * t := by ring
  have h2t : 2 * t = (c0 - c1) ^ 2 + (c1 - c2) ^ 2 + (c2 - c0) ^ 2 := by ring
  have ht_nonneg : 0 ≤ t := by nlinarith [sq_nonneg (c0 - c1), sq_nonneg (c1 - c2), sq_nonneg (c2 - c0)]
  have hst : s * t = 1 ∨ s * t = -1 := by rw [← hfac]; exact hcube
  have ht_one : t = 1 := by
    rcases hst with h | h
    · rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨_, ht1⟩ | ⟨_, ht1⟩ <;> omega
    · have h' : (-s) * t = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h' with ⟨_, ht1⟩ | ⟨_, ht1⟩ <;> omega
  have hs_pm : s = 1 ∨ s = -1 := by
    rw [ht_one, mul_one] at hst; exact hst
  have hsq_sum : (c0 - c1) ^ 2 + (c1 - c2) ^ 2 + (c2 - c0) ^ 2 = 2 := by linarith
  have hd0_bound : -1 ≤ c0 - c1 ∧ c0 - c1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c1 - c2), sq_nonneg (c2 - c0)]
  have hd1_bound : -1 ≤ c1 - c2 ∧ c1 - c2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c0 - c1), sq_nonneg (c2 - c0)]
  have hcases : (c0 = 1 ∧ c1 = 0 ∧ c2 = 0) ∨ (c0 = -1 ∧ c1 = 0 ∧ c2 = 0) ∨
      (c0 = 0 ∧ c1 = 1 ∧ c2 = 0) ∨ (c0 = 0 ∧ c1 = -1 ∧ c2 = 0) ∨
      (c0 = 0 ∧ c1 = 0 ∧ c2 = 1) ∨ (c0 = 0 ∧ c1 = 0 ∧ c2 = -1) := by
    generalize hd0_eq : c0 - c1 = d0 at hd0_bound
    generalize hd1_eq : c1 - c2 = d1 at hd1_bound
    have hsq' : d0 ^ 2 + d1 ^ 2 + (d0 + d1) ^ 2 = 2 := by
      have h1 : c2 - c0 = -(d0 + d1) := by linarith
      rw [h1, hd0_eq, hd1_eq] at hsq_sum
      linarith
    rcases hd0_bound with ⟨hd0l, hd0u⟩
    rcases hd1_bound with ⟨hd1l, hd1u⟩
    have hs' : c0 + c1 + c2 = 1 ∨ c0 + c1 + c2 = -1 := hs_pm
    interval_cases d0 <;> interval_cases d1 <;> norm_num at hsq' <;> rcases hs' with hs | hs <;> omega
  intro k
  fin_cases k <;>
    simp only [Fin.sum_univ_three, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      cartanA, h10, h11, h12, h20, h21, h22] <;>
    rcases hcases with ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ |
      ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ | ⟨hc0, hc1, hc2⟩ <;>
    simp [c0, c1, c2] at hc0 hc1 hc2 ⊢ <;>
    simp [hc0, hc1, hc2]

/-- Main obstruction: no finite-dimensional C-algebra derived equivalent to A12 has a loop
in its Gabriel quiver. -/
theorem no_quiver_loop_of_derivedEquiv_A12
    (B : Type) [Ring B] [Algebra ℂ B] [Module.Finite ℂ B]
    (hDE : DerivedEquivalent ℂ A12 B) : ¬ HasQuiverLoop B := by
  rcases hDE with ⟨e, hCS, hTri, hLin⟩
  let _ : e.functor.CommShift ℤ := hCS
  have _ : e.functor.IsTriangulated := hTri
  have _ : e.functor.Linear ℂ := hLin
  let _ : e.inverse.CommShift ℤ := e.commShiftInverse ℤ
  have _ : e.CommShift ℤ := e.commShift_of_functor ℤ
  have _ : e.IsTriangulated := Equivalence.IsTriangulated.mk' e inferInstance
  have _ : e.inverse.IsTriangulated := inferInstance
  obtain ⟨D⟩ := exists_indecompProjData (B := B)
  -- Define K_0 transition matrices M (3 x D.n) and L (D.n x 3)
  let M : Matrix (Fin 3) (Fin D.n) ℤ := fun i r =>
    have _ : Projective (D.Q r) := D.Q_proj r
    have _ : Module.Finite B (D.Q r) := D.Q_fin r
    classVec dataA12 (e.inverse.obj (singleK (D.Q r))) i
  let L : Matrix (Fin D.n) (Fin 3) ℤ := fun r i =>
    classVec D (e.functor.obj (singleK (PAlg i))) r
  have hML : M * L = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hcomp := classVec_comp_functor D dataA12 e.inverse (e.functor.obj (singleK (PAlg j))) i
    have hunit : classVec dataA12 (e.inverse.obj (e.functor.obj (singleK (PAlg j)))) i =
        classVec dataA12 (singleK (PAlg j)) i :=
      classVec_of_iso dataA12 (e.unitIso.symm.app (singleK (PAlg j))) i
    rw [hunit] at hcomp
    have hbase : classVec dataA12 (singleK (PAlg j)) i = if j = i then 1 else 0 :=
      classVec_singleK_Q dataA12 j i
    rw [hbase] at hcomp
    change ∑ r : Fin D.n, M i r * L r j = if i = j then 1 else 0
    rw [← hcomp]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hLM : L * M = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have _ : Projective (D.Q s) := D.Q_proj s
    have _ : Module.Finite B (D.Q s) := D.Q_fin s
    have hcomp := classVec_comp_functor dataA12 D e.functor (e.inverse.obj (singleK (D.Q s))) r
    have hcounit : classVec D (e.functor.obj (e.inverse.obj (singleK (D.Q s)))) r =
        classVec D (singleK (D.Q s)) r :=
      classVec_of_iso D (e.counitIso.app (singleK (D.Q s))) r
    rw [hcounit] at hcomp
    have hbase : classVec D (singleK (D.Q s)) r = if s = r then 1 else 0 :=
      classVec_singleK_Q D s r
    rw [hbase] at hcomp
    have hcomp' : ∑ i : Fin 3, L r i * M i s = if s = r then 1 else 0 := hcomp.symm
    rw [hcomp']
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
  -- Deduce D.n = 3 from trace(M * L) = trace(L * M)
  have hn : D.n = 3 := by
    have htr := Matrix.trace_mul_comm M L
    rw [hML, hLM, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at htr
    omega
  -- Serre permutation pi on Fin D.n and intertwining relation M i (pi r) = M (i + 1) r
  obtain ⟨π, hπ⟩ := exists_serre_perm D e
  have hM_serre : ∀ (i : Fin 3) (r : Fin D.n), M i (π r) = M (i + 1) r := fun i r => by
    have _ : Projective (D.Q r) := D.Q_proj r
    have _ : Module.Finite B (D.Q r) := D.Q_fin r
    have _ : Projective (D.Q (π r)) := D.Q_proj (π r)
    have _ : Module.Finite B (D.Q (π r)) := D.Q_fin (π r)
    obtain ⟨eπ⟩ := hπ r
    have eInv : e.inverse.obj (singleK (D.Q (π r))) ≅
        twistK.obj (e.inverse.obj (singleK (D.Q r))) :=
      e.inverse.mapIso eπ.symm ≪≫ e.unitIso.symm.app (twistK.obj (e.inverse.obj (singleK (D.Q r))))
    have h1 := classVec_of_iso dataA12 eInv i
    rw [classVec_twistK] at h1
    exact h1
  -- Cartan matrix transformation: finrank_C (D.Q r ⟶ D.Q s) = ∑ i j, M i r * cartanA i j * M j s
  have hCartan : ∀ r s : Fin D.n,
      (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) =
      ∑ i : Fin 3, ∑ j : Fin 3, M i r * cartanA i j * M j s := fun r s => by
    have _ : Projective (D.Q r) := D.Q_proj r
    have _ : Module.Finite B (D.Q r) := D.Q_fin r
    have _ : Projective (D.Q s) := D.Q_proj s
    have _ : Module.Finite B (D.Q s) := D.Q_fin s
    let U : BoundedProj B := singleK (D.Q r)
    let V : BoundedProj B := singleK (D.Q s)
    let X : BoundedProj A12 := e.inverse.obj U
    let Y : BoundedProj A12 := e.inverse.obj V
    obtain ⟨aX, bX, habX⟩ := X.property.1
    obtain ⟨aY, bY, habY⟩ := Y.property.1
    let A : ℤ := min 0 (aY - bX)
    let B' : ℤ := max 0 (bY - aX)
    have hB_euler := eulerForm_eq_cartan D U V 0 0 0 0 A B'
      (fun p hp => singleObj_isZero_ne (D.Q r) (by omega))
      (fun q hq => singleObj_isZero_ne (D.Q s) (by omega))
      (min_le_left _ _) (le_max_left _ _)
    have hA_euler := eulerForm_eq_cartan dataA12 X Y aX bX aY bY A B' habX habY
      (min_le_right _ _) (le_max_right _ _)
    have hB_RHS :
        (∑ r' : Fin D.n, ∑ s' : Fin D.n,
          classVec D U r' * (Module.finrank ℂ (D.Q r' ⟶ D.Q s') : ℤ) * classVec D V s') =
        (Module.finrank ℂ (D.Q r ⟶ D.Q s) : ℤ) := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · rw [classVec_singleK_Q D r r, classVec_singleK_Q D s s, if_pos rfl, if_pos rfl]
          ring
        · intro s' _ hs'; rw [classVec_singleK_Q D s s', if_neg (Ne.symm hs'), mul_zero]
        · intro h; exact (h (Finset.mem_univ s)).elim
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun s' _ => ?_
        rw [classVec_singleK_Q D r r', if_neg (Ne.symm hr'), zero_mul, zero_mul]
      · intro h; exact (h (Finset.mem_univ r)).elim
    have hA_RHS :
        (∑ i : Fin dataA12.n, ∑ j : Fin dataA12.n,
          classVec dataA12 X i *
            (@Module.finrank ℂ (dataA12.Q i ⟶ dataA12.Q j) _ _
              (Linear.homModule (dataA12.Q i) (dataA12.Q j)) : ℤ) *
            classVec dataA12 Y j) =
        ∑ i : Fin 3, ∑ j : Fin 3, M i r * cartanA i j * M j s := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hfin_eq :
          @Module.finrank ℂ (PAlg i ⟶ PAlg j) _ _ (Linear.homModule (PAlg i) (PAlg j)) =
          @Module.finrank ℂ (PAlg i ⟶ PAlg j) _ _ ModuleCat.Hom.instModule := by
        have hInst : (Linear.homModule (PAlg i) (PAlg j) : Module ℂ (PAlg i ⟶ PAlg j)) =
            ModuleCat.Hom.instModule :=
          Module.ext (by
            funext c f; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
            apply Subtype.ext
            change (algebraMap ℂ A12 c) * (f x).1 = c • (f x).1
            exact (Algebra.smul_def c (f x).1).symm)
        rw [hInst]
      change classVec dataA12 X i *
          (@Module.finrank ℂ (PAlg i ⟶ PAlg j) _ _ (Linear.homModule (PAlg i) (PAlg j)) : ℤ) *
          classVec dataA12 Y j = M i r * cartanA i j * M j s
      rw [hfin_eq, finrank_PAlg_PAlg i j]
    have hLHS_eq :
        (∑ m ∈ Finset.Icc A B', (m.negOnePow : ℤ) *
          (Module.finrank ℂ (U ⟶ (shiftFunctor (BoundedProj B) m).obj V) : ℤ)) =
        (∑ m ∈ Finset.Icc A B', (m.negOnePow : ℤ) *
          (Module.finrank ℂ (X ⟶ (shiftFunctor (BoundedProj A12) m).obj Y) : ℤ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      let eSh : e.inverse.obj ((shiftFunctor (BoundedProj B) m).obj V) ≅
          (shiftFunctor (BoundedProj A12) m).obj Y :=
        (e.inverse.commShiftIso m).app V
      let eHom : (U ⟶ (shiftFunctor (BoundedProj B) m).obj V) ≃ₗ[ℂ]
          (X ⟶ (shiftFunctor (BoundedProj A12) m).obj Y) :=
        { toFun := fun φ => e.inverse.map φ ≫ eSh.hom
          invFun := fun ψ => e.fullyFaithfulInverse.preimage (ψ ≫ eSh.inv)
          left_inv := fun φ => by
            apply e.inverse.map_injective
            rw [e.fullyFaithfulInverse.map_preimage, Category.assoc, eSh.hom_inv_id, Category.comp_id]
          right_inv := fun ψ => by
            dsimp only
            rw [e.fullyFaithfulInverse.map_preimage, Category.assoc, eSh.inv_hom_id, Category.comp_id]
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      rw [eHom.finrank_eq]
    rw [← hB_RHS, ← hB_euler, hLHS_eq, hA_euler]
    exact hA_RHS
  -- Reindex Fin D.n ≃ Fin 3 and apply the 3x3 circulant matrix theorem
  let eFin : Fin D.n ≃ Fin 3 := finCongr hn
  let M₃ : Matrix (Fin 3) (Fin 3) ℤ := fun i j => M i (eFin.symm j)
  let L₃ : Matrix (Fin 3) (Fin 3) ℤ := fun i j => L (eFin.symm i) j
  let π₃ : Equiv.Perm (Fin 3) := eFin.symm.trans (π.trans eFin)
  have hM₃L₃ : M₃ * L₃ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun hML i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    exact Equiv.sum_comp eFin.symm (fun r => M i r * L r j)
  have hL₃M₃ : L₃ * M₃ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun hLM (eFin.symm i)) (eFin.symm j)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hij : eFin.symm i = eFin.symm j ↔ i = j := eFin.symm.injective.eq_iff
    simp [hij] at h1
    exact h1
  have hM₃_serre : ∀ i j : Fin 3, M₃ i (π₃ j) = M₃ (i + 1) j := fun i j => by
    change M i (eFin.symm (eFin (π (eFin.symm j)))) = M (i + 1) (eFin.symm j)
    rw [eFin.symm_apply_apply]
    exact hM_serre i (eFin.symm j)
  -- Trace argument: pi_3 has no fixed points
  let N_A : Matrix (Fin 3) (Fin 3) ℤ := fun i j => if i + 1 = j then 1 else 0
  let N_B : Matrix (Fin 3) (Fin 3) ℤ := fun i j => if i = π₃ j then 1 else 0
  have hMN : M₃ * N_B = N_A * M₃ := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (π₃ j)]
    · rw [Finset.sum_eq_single (i + 1)]
      · simp [N_A, N_B, hM₃_serre i j]
      · intro k _ hk; simp [N_A, Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hk; simp [N_B, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htr_NB : Matrix.trace N_B = 0 := by
    have h1 : Matrix.trace N_B = Matrix.trace ((L₃ * M₃) * N_B) := by rw [hL₃M₃, Matrix.one_mul]
    rw [h1, Matrix.mul_assoc, hMN, Matrix.trace_mul_comm L₃ (N_A * M₃),
      Matrix.mul_assoc, hM₃L₃, Matrix.mul_one]
    simp [Matrix.trace, Matrix.diag, N_A]
  have hno_fix : ∀ j : Fin 3, π₃ j ≠ j := by
    have h : ∀ x : Fin 3, x ≠ π₃ x := by
      simpa [Matrix.trace, Matrix.diag, N_B] using htr_NB
    exact fun j hj => h j hj.symm
  -- Conjugate pi_3 to j -> j + 1 via tau : Equiv.Perm (Fin 3)
  have hex_tau : ∃ τ : Equiv.Perm (Fin 3), ∀ j : Fin 3, π₃ (τ j) = τ (j + 1) := by
    have h0ne := hno_fix 0
    have h1ne := hno_fix 1
    have h2ne := hno_fix 2
    generalize h0 : π₃ 0 = a0
    fin_cases a0
    · exact (h0ne h0).elim
    · refine ⟨Equiv.refl (Fin 3), fun j => ?_⟩
      have h2eq : π₃ 2 = 0 := by
        generalize h2 : π₃ 2 = a2
        fin_cases a2
        · rfl
        · exfalso; have := π₃.injective (h2.trans h0.symm); exact absurd this (by decide)
        · exact (h2ne h2).elim
      have h1eq : π₃ 1 = 2 := by
        generalize h1 : π₃ 1 = a1
        fin_cases a1
        · exfalso; have := π₃.injective (h1.trans h2eq.symm); exact absurd this (by decide)
        · exact (h1ne h1).elim
        · rfl
      fin_cases j <;> simp [h0, h1eq, h2eq]
    · refine ⟨Equiv.swap (1 : Fin 3) 2, fun j => ?_⟩
      have h1eq : π₃ 1 = 0 := by
        generalize h1 : π₃ 1 = a1
        fin_cases a1
        · rfl
        · exact (h1ne h1).elim
        · exfalso; have := π₃.injective (h1.trans h0.symm); exact absurd this (by decide)
      have h2eq : π₃ 2 = 1 := by
        generalize h2 : π₃ 2 = a2
        fin_cases a2
        · exfalso; have := π₃.injective (h2.trans h1eq.symm); exact absurd this (by decide)
        · rfl
        · exact (h2ne h2).elim
      fin_cases j <;> simp [h0, h1eq, h2eq, Equiv.swap_apply_def]
  obtain ⟨τ, hτ⟩ := hex_tau
  let M' : Matrix (Fin 3) (Fin 3) ℤ := fun i j => M₃ i (τ j)
  let L' : Matrix (Fin 3) (Fin 3) ℤ := fun i j => L₃ (τ i) j
  have hM'L' : M' * L' = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun hM₃L₃ i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    exact Equiv.sum_comp τ (fun k => M₃ i k * L₃ k j)
  have hcirc : ∀ i j : Fin 3, M' i (j + 1) = M' (i + 1) j := fun i j => by
    change M₃ i (τ (j + 1)) = M₃ (i + 1) (τ j)
    rw [← hτ j]
    exact hM₃_serre i (τ j)
  have hdiag := circulant_unimodular_diag_one M' L' hM'L' hcirc
  have hend : ∀ r : Fin D.n, Module.finrank ℂ (D.Q r ⟶ D.Q r) = 1 := fun r => by
    have h1 := hCartan r r
    let k : Fin 3 := τ.symm (eFin r)
    have hrk : eFin.symm (τ k) = r := by
      simp [k]
    have h2 : ∑ i : Fin 3, ∑ j : Fin 3, M i r * cartanA i j * M j r =
        ∑ i : Fin 3, ∑ j : Fin 3, M' i k * cartanA i j * M' j k := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change M i r * cartanA i j * M j r = M i (eFin.symm (τ k)) * cartanA i j * M j (eFin.symm (τ k))
      rw [hrk]
    rw [h2, hdiag k] at h1
    exact Int.ofNat.inj h1
  exact no_quiver_loop_of_finrank_end_one D hend

end MatrixEndgame

end MO338135Disproof

/-- Disproof of MathOverflow 338135: the 12-dimensional connected selfinjective C-algebra A12
admits a 2-dimensional indecomposable uniserial module with nontrivial self-extension, yet no
finite-dimensional C-algebra derived equivalent to A12 has a loop in its Gabriel quiver. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338135.main) := by
  intro hmain
  obtain ⟨B, hRingB, hAlgB, hFinB, hDE, hLoop⟩ :=
    hmain ℂ MO338135Disproof.A12
      MO338135Disproof.A12_isConnected
      MO338135Disproof.A12_isSelfinjective
      ⟨MO338135Disproof.UniMod, inferInstance, inferInstance,
       MO338135Disproof.uniMod_finite,
       MO338135Disproof.uniMod_isIndecomposable,
       MO338135Disproof.uniMod_isUniserial,
       MO338135Disproof.uniMod_hasNontrivialSelfExt⟩
  exact MO338135Disproof.no_quiver_loop_of_derivedEquiv_A12 B hDE hLoop
