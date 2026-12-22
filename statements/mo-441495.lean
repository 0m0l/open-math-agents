import Mathlib

/-!
# Picard group of Fano varieties

Source: https://mathoverflow.net/questions/441495
Credit: @qadmium
Conventions: Smooth projective as clarified by the author. It suffices to work over algebraically closed fields by injection after field extension (Stacks 0CC5). Use an embedding with O(1) equal to a positive anticanonical power (01VS): TwistedVolume is a nowhere-zero section of O(1) tensor K_X^m when paired with the last hypothesis. The factor a evaluates O(1) on a rescaled lift and det(A)^m changes the tangent frame. On a smooth variety Pic = Cl (0AG0, 0BE9). Orders along prime divisors are computed by localization on the punctured cone; a ratio of forms of equal degree descends to X.
-/

namespace OMA.S_mo_441495

open MvPolynomial

universe u

abbrev Vec (K : Type u) (n : ℕ) := Fin n → K
abbrev Forms (K : Type u) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev Lift (K : Type u) (n d : ℕ) := Fin (d + 1) → Vec K n

variable {K : Type u} [Field K] {n d : ℕ}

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

def TwistedVolume (I : Ideal (Forms K n)) (m : ℕ) (s : Lift K n d → K) : Prop :=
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
      s w = a * A.det ^ m * s v

def PrimeDivisor (I : Ideal (Forms K n)) (d : ℕ) (P : Ideal (Forms K n)) : Prop :=
  I ≤ P ∧ P.IsPrime ∧ (∀ f ∈ P, ∀ r, homogeneousComponent r f ∈ P) ∧
  (∃ x, Cone P x) ∧ ringKrullDim (Forms K n ⧸ P) = ↑d

abbrev Divisors (I : Ideal (Forms K n)) (d : ℕ) :=
  {P : Ideal (Forms K n) // PrimeDivisor I d P} →₀ ℤ

def OrderAtLeast (I P : Ideal (Forms K n)) (f : Forms K n) (k : ℕ) : Prop :=
  ∃ u : Forms K n, u ∉ P ∧ u * f ∈ I ⊔ P ^ k

def OrderEquals (I P : Ideal (Forms K n)) (f : Forms K n) (k : ℕ) : Prop :=
  OrderAtLeast I P f k ∧ ¬ OrderAtLeast I P f (k + 1)

def Principal {I : Ideal (Forms K n)} (D : Divisors I d) : Prop :=
  ∃ (r : ℕ) (f g : Forms K n),
    f.IsHomogeneous r ∧ g.IsHomogeneous r ∧ f ∉ I ∧ g ∉ I ∧
    ∀ P, ∃ a b : ℕ, OrderEquals I P.val f a ∧ OrderEquals I P.val g b ∧
      D P = (a : ℤ) - (b : ℤ)

def PicardFreeFinite (I : Ideal (Forms K n)) (d : ℕ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Divisors I d), ∀ D : Divisors I d,
    ∃! a : Fin r → ℤ, Principal (D - ∑ i, a i • B i)

theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p],
      p.Prime → ∀ (n d : ℕ) (I : Ideal (Forms K n)),
        SmoothProjective I d →
        (∃ m : ℕ, 0 < m ∧ ∃ s : Lift K n d → K,
          TwistedVolume I m s ∧ ∀ v, Frame I v → s v ≠ 0) →
        PicardFreeFinite I d := by
  sorry

end OMA.S_mo_441495
