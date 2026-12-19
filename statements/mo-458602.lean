import Mathlib

/-!
https://mathoverflow.net/questions/458602

Can two real Cayley–Dickson numbers of dimension 2^n be multiplied in
subquadratic arithmetic time? Coordinates are stored in a binary tree of pairs.
The product and conjugation below follow the doubling convention of the question.
The circuit counts every scalar addition, subtraction and multiplication. Pairing,
selecting wires and using real constants require no arithmetic. Composition permits
sharing intermediate results. A bound C times r^n for some positive r below 4
is a strictly subquadratic power bound in the input dimension.
The MathOverflow post has no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_458602
noncomputable section

abbrev Level : ℕ → ModuleCat ℝ
  | 0 => ModuleCat.of ℝ ℝ
  | n+1 => ModuleCat.of ℝ (Level n × Level n)

def conj : (n : ℕ) → Level n → Level n
  | 0, x => x
  | n+1, x => (conj n x.1, -x.2)

def product : (n : ℕ) → Level n → Level n → Level n
  | 0, x, y => ((x : ℝ) * (y : ℝ))
  | n+1, x, y =>
    (product n x.1 y.1 - product n (conj n y.2) x.2,
     product n y.2 x.1 + product n x.2 (conj n y.1))

inductive Circuit : {A B : Type} → ℕ → (A → B) → Prop
  | wire {A : Type} : Circuit 0 (id : A → A)
  | left {A B : Type} : Circuit 0 (Prod.fst : A × B → A)
  | right {A B : Type} : Circuit 0 (Prod.snd : A × B → B)
  | const {A : Type} (r : ℝ) : Circuit 0 (fun _ : A => r)
  | add : Circuit 1 (fun p : ℝ × ℝ => p.1 + p.2)
  | sub : Circuit 1 (fun p : ℝ × ℝ => p.1 - p.2)
  | mul : Circuit 1 (fun p : ℝ × ℝ => p.1 * p.2)
  | pair {A B C : Type} {i j} {f : A → B} {g : A → C} :
    Circuit i f → Circuit j g → Circuit (i+j) (fun x => (f x, g x))
  | seq {A B C : Type} {i j} {f : A → B} {g : B → C} :
    Circuit i f → Circuit j g → Circuit (i+j) (fun x => g (f x))

theorem main : ∃ r : ℝ, 0 < r ∧ r < 4 ∧ ∃ C : ℕ, ∀ n : ℕ, ∃ k : ℕ, (k : ℝ) ≤ C * r^n ∧
    Circuit k (fun p : Level n × Level n => product n p.1 p.2) := by sorry

end
end OMA.S_mo_458602
