import Mathlib

namespace OMA.S_mo_89681

namespace Projection
abbrev Space := ℂ × ℂ × ℂ × ℂ
abbrev Plane := ℂ × ℂ × ℂ

-- Center [-a:-b:-c:1]. This chart is dense in the space of centers.
noncomputable def proj (a b c : ℂ) (p : Space) : Plane :=
  (p.1 + a*p.2.2.2, p.2.1 + b*p.2.2.2, p.2.2.1 + c*p.2.2.2)

-- Polynomial expressions in the three center parameters.
inductive Poly : (ℂ → ℂ → ℂ → ℂ) → Prop
  | const (k : ℂ) : Poly (fun _ _ _ => k)
  | x : Poly (fun a _ _ => a)
  | y : Poly (fun _ b _ => b)
  | z : Poly (fun _ _ c => c)
  | add {f g} : Poly f → Poly g → Poly (fun a b c => f a b c + g a b c)
  | sub {f g} : Poly f → Poly g → Poly (fun a b c => f a b c - g a b c)
  | mul {f g} : Poly f → Poly g → Poly (fun a b c => f a b c * g a b c)

inductive Basic : (ℂ → ℂ → ℂ → Prop) → Prop
  | univ : Basic (fun _ _ _ => True)
  | nz {f} : Poly f → Basic (fun a b c => f a b c ≠ 0)
  | inter {P Q} : Basic P → Basic Q → Basic (fun a b c => P a b c ∧ Q a b c)

def General (P : ℂ → ℂ → ℂ → Prop) : Prop :=
  ∃ U, Basic U ∧ (∃ a b c, U a b c) ∧ ∀ a b c, U a b c → P a b c

-- Homogeneous ternary forms, represented by their polynomial functions.
inductive Form : ℕ → (ℂ → ℂ → ℂ → ℂ) → Prop
  | const (k : ℂ) : Form 0 (fun _ _ _ => k)
  | x : Form 1 (fun x _ _ => x)
  | y : Form 1 (fun _ y _ => y)
  | z : Form 1 (fun _ _ z => z)
  | add {d f g} : Form d f → Form d g → Form d (fun x y z => f x y z + g x y z)
  | sub {d f g} : Form d f → Form d g → Form d (fun x y z => f x y z - g x y z)
  | mul {d e f g} : Form d f → Form e g → Form (d+e) (fun x y z => f x y z * g x y z)

def Reduced {V : Type} [Zero V] [SMul ℂ V] (L : List V) : Prop :=
  (∀ p ∈ L, p ≠ 0) ∧ L.Pairwise (fun p q => ∀ t : ℂ, p ≠ t • q)

def Spans (L : List Space) : Prop :=
  ∀ r s t u : ℂ, (∀ p ∈ L, r*p.1+s*p.2.1+t*p.2.2.1+u*p.2.2.2 = 0) →
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0

-- Exact common zero cone of two forms, with mn distinct projective points.
-- By plane Bezout this forces intersection multiplicity one everywhere.
def CI (m n : ℕ) (L : List Plane) : Prop :=
  L.length = m*n ∧ Reduced L ∧
  ∃ f g, Form m f ∧ Form n g ∧ ∀ x y z,
    (f x y z = 0 ∧ g x y z = 0) ↔ ∃ p ∈ L, ∃ t : ℂ, (x,y,z) = t • p

def Quadric (L : List Space) : Prop :=
  ∃ A B C D E F G H I J : ℂ,
    ¬ (A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ E=0 ∧ F=0 ∧ G=0 ∧ H=0 ∧ I=0 ∧ J=0) ∧
    ∀ p ∈ L, let (x,y,z,w) := p
             A*x^2+B*y^2+C*z^2+D*w^2+E*x*y+F*x*z+G*x*w+H*y*z+I*y*w+J*z*w = 0
end Projection

open Projection

-- The concrete syzygy question: must the ideal have a degree-two generator?
theorem main : ∀ (m n : ℕ) (Z : List Space), 0 < m → 0 < n → Z.length = m*n →
    Reduced Z → Spans Z → General (fun a b c => CI m n (Z.map (proj a b c))) →
    Quadric Z := by sorry

end OMA.S_mo_89681
