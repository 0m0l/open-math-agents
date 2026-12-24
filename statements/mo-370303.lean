import Mathlib

/-!
# Variety of negative Kodaira dimension contains a projective line

Source: https://mathoverflow.net/questions/370303
Credit: @qadmium
Conventions: As the author clarifies in comment 936923, the curve is a copy of the projective line, with no prescribed degree. The field may have any characteristic.
A lifted tangent frame consists of a cone point followed by tangent vectors modulo its span. When the point is rescaled, the lifts scale with it. A regular function on these frames transforming by the m-th power of the determinant evaluates an m-pluricanonical section. Negative Kodaira dimension means all positive plurigenera vanish.
Base-point-free forms on the projective line give a closed immersion precisely when they separate its points and tangent directions (Stacks Project, Tags 01NE, 0BXJ and 0E8S).
-/

namespace OMA.S_mo_370303

open MvPolynomial

abbrev Vec (K : Type) (n : ℕ) := Fin n → K
abbrev Forms (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev Lift (K : Type) (n d : ℕ) := Fin (d + 1) → Vec K n

variable {K : Type} [Field K] {n d : ℕ}

noncomputable def derivAt (f : Forms K n) (x v : Vec K n) : K :=
  ∑ i, eval x (pderiv i f) * v i

def Cone (I : Ideal (Forms K n)) (x : Vec K n) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval x f = 0

def SmoothProjective (I : Ideal (Forms K n)) (dim : ℕ) : Prop :=
  I.IsPrime ∧ (∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) ∧
  (∃ x, Cone I x) ∧ ringKrullDim (Forms K n ⧸ I) = ↑(dim + 1) ∧
  ∀ x, Cone I x →
    let normals := (fun f : Forms K n => fun i => eval x (pderiv i f)) '' (I : Set (Forms K n))
    Module.finrank K (Submodule.span K normals) + dim + 1 = n

def Frame (I : Ideal (Forms K n)) (v : Lift K n d) : Prop :=
  Cone I (v 0) ∧ LinearIndependent K v ∧
    ∀ j : Fin d, ∀ f ∈ I, derivAt f (v 0) (v j.succ) = 0

def Pluriform (I : Ideal (Forms K n)) (m : ℕ) (s : Lift K n d → K) : Prop :=
  (∀ v, Frame I v →
    ∃ P Q : MvPolynomial (Fin (d + 1) × Fin n) K,
      eval (Function.uncurry v) Q ≠ 0 ∧
      ∀ w, Frame I w → eval (Function.uncurry w) Q ≠ 0 →
        s w * eval (Function.uncurry w) Q = eval (Function.uncurry w) P) ∧
  ∀ v w, Frame I v → Frame I w →
    ∀ (a : K) (A : Matrix (Fin d) (Fin d) K) (b : Vec K d),
      a ≠ 0 → A.det ≠ 0 → w 0 = a • v 0 →
      (∀ j : Fin d, w j.succ =
        a • (∑ i : Fin d, A i j • v i.succ) + b j • v 0) →
      s w = A.det ^ m * s v

def NegativeKodaira (I : Ideal (Forms K n)) (dim : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ s : Lift K n dim → K, Pluriform I m s →
    ∀ v, Frame I v → s v = 0

def ContainsProjectiveLine (I : Ideal (Forms K n)) : Prop :=
  ∃ e : ℕ, 0 < e ∧ ∃ F : Fin n → Forms K 2,
    (∀ i, (F i).IsHomogeneous e) ∧
    let imagePt := fun x : Vec K 2 => fun i => eval x (F i)
    (∀ x, x ≠ 0 → Cone I (imagePt x)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 → ∀ a : K, imagePt y = a • imagePt x →
      ∃ b : K, y = b • x) ∧
    ∀ x v : Vec K 2, x ≠ 0 → ∀ a : K,
      (fun i => derivAt (F i) x v) = a • imagePt x → ∃ b : K, v = b • x

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n d : ℕ) (I : Ideal (Forms K n)),
      SmoothProjective I d → NegativeKodaira I d → ContainsProjectiveLine I := by
  sorry

end OMA.S_mo_370303
