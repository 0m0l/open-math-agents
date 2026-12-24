import Mathlib
/-! The complex Kronecker quiver has two vertices and two parallel arrows.
We describe modules over its path algebra by two spaces and two linear maps. -/
namespace OMA.S_mo_292268
open Module
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Ind (A B : V →ₗ[ℂ] W) : Prop :=
  ∀ (p : V →ₗ[ℂ] V) (q : W →ₗ[ℂ] W), (∀ v, p (p v) = p v) →
    (∀ w, q (q w) = q w) → (∀ v, q (A v) = A (p v)) →
    (∀ v, q (B v) = B (p v)) →
    (p = 0 ∧ q = 0) ∨ (p = LinearMap.id ∧ q = LinearMap.id)

def Iso {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (A B : V →ₗ[ℂ] W) (C D : X →ₗ[ℂ] Y) : Prop :=
  ∃ (e : V ≃ₗ[ℂ] X) (f : W ≃ₗ[ℂ] Y), (∀ v, f (A v) = C (e v)) ∧
    (∀ v, f (B v) = D (e v))

/-- For fixed dimensions finitely many polynomial families I - c J(t), J(t). -/
def Regular (A B : V →ₗ[ℂ] W) : Prop :=
  ∃ (c : Fin (finrank ℂ V + 1)) (t : ℂ)
    (b : Basis (Fin (finrank ℂ V)) ℂ V) (d : Basis (Fin (finrank ℂ V)) ℂ W),
    ∀ i, A (b i) + (c.val : ℂ) • B (b i) = d i ∧
      B (b i) = t • d i + (if hi : i.val + 1 < finrank ℂ V then d ⟨i.val+1,hi⟩ else 0)

/-- Explicit tameness certificate: at most one exceptional class per unequal
dimension vector, finitely many polynomial families for equal dimensions. -/
def KroneckerTame : Prop :=
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A B : V →ₗ[ℂ] W), Ind A B →
    (finrank ℂ V = finrank ℂ W → Regular A B) ∧
    (finrank ℂ V ≠ finrank ℂ W →
      ∀ (X Y : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
        [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
        (C D : X →ₗ[ℂ] Y), Ind C D → finrank ℂ V = finrank ℂ X →
        finrank ℂ W = finrank ℂ Y → Iso A B C D)

abbrev M := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
def Arr (T : Matrix (Fin 2) (Fin 2) ℂ) : M := Matrix.fromBlocks 0 0 T 0
def companion (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![x,y;1,0]
/-- Simultaneous action on the family (I, companion x y). The four paths
generate the image of the path algebra in the product of endomorphism rings. -/
abbrev Actions := ℂ → ℂ → M
def paths : Set Actions :=
  {fun _ _ => Matrix.fromBlocks 1 0 0 0, fun _ _ => Matrix.fromBlocks 0 0 0 1,
   fun _ _ => Arr 1, fun x y => Arr (companion x y)}

def strict (t : ℂ) : Set ℂ := {0, 1, t}
def rational (t : ℂ) : Set ℂ := ↑(Subfield.closure ({t} : Set ℂ))
def HasForm (S : Set Actions) (x y : ℂ) (allowed : ℂ → Set ℂ) : Prop :=
  ∃ (t : ℂ) (g : Mˣ), ∀ a ∈ S, ∀ i j, (↑g * a x y * ↑g⁻¹) i j ∈ allowed t

/-- Every uniform generating set (including any algebra basis) fails even
allowing arbitrary changes of basis on the total four-dimensional space. -/
theorem main : KroneckerTame ∧
    ∀ S : Set Actions, Algebra.adjoin ℂ S = Algebra.adjoin ℂ paths →
      ∃ x y : ℂ, ¬ HasForm S x y strict ∧ ¬ HasForm S x y rational := by sorry
end OMA.S_mo_292268
