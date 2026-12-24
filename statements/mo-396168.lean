import Mathlib

/-!
# Full Exceptional Collection of Vector Bundles for Toric Varieties

Source: https://mathoverflow.net/questions/396168
Credit: @qadmium
Conventions: over ℂ as in Kawamata, arXiv:math/0503102, p. 1. Use projective monomial closures with affine-space charts (Telen, arXiv:2203.01690, §§3.2, 3.5 and 4.1). Quillen–Suslin allows arbitrary bundles to be trivialized on these charts. ZeroHom uses Čech cochains in the first index's frame and the total differential on Hom(E,K). Bounded complexes of vector bundles up to shift test the entire right orthogonal (Stacks 01X8, 0FDC, 0F8I; Kuznetsov, arXiv:1404.3143, (5)). Only the testing complexes may have terms in higher degrees.
-/

namespace OMA.S_mo_396168

open MvPolynomial

abbrev Coord (m : ℕ) := Fin m → ℂ
abbrev Mat (r s : ℕ) := Matrix (Fin r) (Fin s) ℂ

variable {m n l : ℕ}

noncomputable def Orbit (a : Fin m → Fin n → ℤ) (t : Coord n) : Coord m :=
  fun i => ∏ j, t j ^ a i j

def ProjectiveClosure (a : Fin m → Fin n → ℤ) : Set (Coord m) :=
  {x | x ≠ 0 ∧ ∀ d : ℕ, ∀ f : MvPolynomial (Fin m) ℂ, f.IsHomogeneous d →
    (∀ t : Coord n, (∀ j, t j ≠ 0) → eval (Orbit a t) f = 0) → eval x f = 0}

def PolyMap (f : Coord m → Coord n) : Prop :=
  ∀ i, ∃ P : MvPolynomial (Fin m) ℂ, ∀ x, f x i = eval x P

def SmoothToric (X : Set (Coord m)) (u : Fin l → Fin m) : Prop :=
  0 < m ∧ ∃ n : ℕ, ∃ a : Fin m → Fin n → ℤ,
    X = ProjectiveClosure a ∧
    (∀ x ∈ X, ∃ i, x (u i) ≠ 0) ∧
    ∀ i, ∃ f : Coord m → Coord n, ∃ g : Coord n → Coord m,
      PolyMap f ∧ PolyMap g ∧ (∀ t, g t ∈ X ∧ g t (u i) = 1 ∧ f (g t) = t) ∧
      ∀ x ∈ X, x (u i) = 1 → g (f x) = x

def Reg (U : Set (Coord m)) (f : Coord m → ℂ) : Prop :=
  ∀ x ∈ U, ∃ d : ℕ, ∃ P Q : MvPolynomial (Fin m) ℂ,
    P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ eval x Q ≠ 0 ∧
    ∀ y ∈ U, eval y Q ≠ 0 → f y * eval y Q = eval y P

def RegMat {r s : ℕ} (U : Set (Coord m)) (f : Coord m → Mat r s) : Prop :=
  ∀ i j, Reg U (fun x => f x i j)

structure VBundle (m l : ℕ) where
  rk : ℕ
  tr : Fin l → Fin l → Coord m → Mat rk rk

def Glues (U : Fin l → Set (Coord m)) (V : VBundle m l) : Prop :=
  (∀ i j, RegMat (U i ∩ U j) (V.tr i j)) ∧
  (∀ i, ∀ x ∈ U i, V.tr i i x = 1) ∧
  ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, V.tr i j x * V.tr j k x = V.tr i k x

structure SequenceData (m l : ℕ) where
  obj : ℕ → VBundle m l
  d : ∀ k : ℕ, Fin l → Coord m → Mat (obj (k+1)).rk (obj k).rk

def Bounded (U : Fin l → Set (Coord m)) (K : SequenceData m l) : Prop :=
  (∃ b, ∀ k, b < k → (K.obj k).rk = 0) ∧ (∀ k, Glues U (K.obj k)) ∧
  (∀ k i, RegMat (U i) (K.d k i)) ∧
  (∀ k i j, ∀ x ∈ U i ∩ U j,
    K.d k i x * (K.obj k).tr i j x = (K.obj (k+1)).tr i j x * K.d k j x) ∧
  ∀ k i, ∀ x ∈ U i, K.d (k+1) i x * K.d k i x = 0

def ExactOnFibers (U : Fin l → Set (Coord m)) (K : SequenceData m l) : Prop :=
  ∀ i, ∀ x ∈ U i,
    Function.Injective (K.d 0 i x).mulVec ∧
    ∀ k, LinearMap.range (K.d k i x).mulVecLin = LinearMap.ker (K.d (k+1) i x).mulVecLin

abbrev Index (l p : ℕ) := Fin (p+1) → Fin l

def Meet (U : Fin l → Set (Coord m)) {p : ℕ} (a : Index l p) : Set (Coord m) :=
  {x | ∀ i, x ∈ U (a i)}

abbrev Cochains (E : VBundle m l) (K : SequenceData m l) :=
  ∀ p k : ℕ, Index l p → Coord m → Mat (K.obj k).rk E.rk

def RegularCochain (U : Fin l → Set (Coord m)) (E : VBundle m l) (K : SequenceData m l)
    (c : Cochains E K) : Prop :=
  ∀ p k a, RegMat (Meet U a) (c p k a)

noncomputable def Across (E : VBundle m l) (K : SequenceData m l) (c : Cochains E K) :
    Cochains E K
  | 0, _, _, _ => 0
  | p+1, k, a, x =>
    ∑ j : Fin (p+2), ((-1 : ℂ) ^ (j : ℕ)) •
      (let v := c p k (a ∘ j.succAbove) x
       if j = 0 then (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x else v)

noncomputable def Up (E : VBundle m l) (K : SequenceData m l) (c : Cochains E K) :
    Cochains E K
  | _, 0, _, _ => 0
  | p, k+1, a, x => ((-1 : ℂ) ^ p) • (K.d k (a 0) x * c p k a x)

def ZeroHom (U : Fin l → Set (Coord m)) (E : VBundle m l) (K : SequenceData m l)
    (t : ℕ) : Prop :=
  ∀ c : Cochains E K, RegularCochain U E K c →
    (∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, Across E K c p k a x + Up E K c p k a x = 0) →
    ∃ b : Cochains E K, RegularCochain U E K b ∧
      ∀ p k, p + k = t → ∀ a, ∀ x ∈ Meet U a,
        c p k a x = Across E K b p k a x + Up E K b p k a x

def ScalarEnd (U : Fin l → Set (Coord m)) (E : VBundle m l) : Prop :=
  ∀ f : Fin l → Coord m → Mat E.rk E.rk, (∀ i, RegMat (U i) (f i)) →
    (∀ i j, ∀ x ∈ U i ∩ U j, f i x * E.tr i j x = E.tr i j x * f j x) →
    ∃ z : ℂ, ∀ i, ∀ x ∈ U i, f i x = z • (1 : Mat E.rk E.rk)

def FullCollection (U : Fin l → Set (Coord m)) {r : ℕ} (V : Fin r → SequenceData m l) : Prop :=
  (∀ i, Bounded U (V i) ∧ 0 < ((V i).obj 0).rk ∧
    (∀ k, ((V i).obj (k+1)).rk = 0) ∧ ScalarEnd U ((V i).obj 0)) ∧
  (∀ i j t, j < i ∨ (i = j ∧ 0 < t) → ZeroHom U ((V i).obj 0) (V j) t) ∧
  ∀ K, Bounded U K → (∀ i t, ZeroHom U ((V i).obj 0) K t) → ExactOnFibers U K

theorem main :
    ∀ (m l : ℕ) (X : Set (Coord m)) (u : Fin l → Fin m), SmoothToric X u →
      ∃ r : ℕ, ∃ V : Fin r → SequenceData m l,
        FullCollection (fun i => {x ∈ X | x (u i) ≠ 0}) V := by
  sorry

end OMA.S_mo_396168
