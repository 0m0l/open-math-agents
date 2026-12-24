import Mathlib
/-! # Reciprocal parameters for quantum SL(n) and SU(n)
https://mathoverflow.net/questions/236390

Functor-of-points presentation: the RTT matrix preserves the quantum alternating volume tensor (the ordered column component is the quantum determinant). The compact presentation additionally requires the generator matrix to be unitary.
-/
namespace OMA.S_mo_236390
open scoped BigOperators
def flip {n : ℕ} {A : Type*} (x : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A := fun i j => x i.rev j.rev

def invs {n : ℕ} (s : Fin n → Fin n) : ℕ := ((Finset.univ : Finset (Fin n × Fin n)).filter fun z => z.1 < z.2 ∧ s z.2 < s z.1).card
noncomputable def alt {n : ℕ} (p : ℝ) (s : Fin n → Fin n) : ℂ := if Function.Injective s then ((-p : ℝ) : ℂ) ^ invs s else 0

def SL {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (p : ℝ) (x : Matrix (Fin n) (Fin n) A) : Prop :=
 (∀ i j l, j < l → x i j * x i l = (p : ℂ) • (x i l * x i j)) ∧
 (∀ i k j, i < k → x i j * x k j = (p : ℂ) • (x k j * x i j)) ∧
 (∀ i k j l, i < k → j < l → x i l * x k j = x k j * x i l) ∧
 (∀ i k j l, i < k → j < l → x i j * x k l - x k l * x i j = ((p - p⁻¹ : ℝ) : ℂ) • (x i l * x k j)) ∧
 (∀ t : Fin n → Fin n, ∑ s : Fin n → Fin n, alt p s • (List.ofFn fun i => x (s i) (t i)).prod = alt p t • (1 : A))

def SU {n : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] (p : ℝ) (x : Matrix (Fin n) (Fin n) A) : Prop := SL p x ∧ x * x.conjTranspose = 1 ∧ x.conjTranspose * x = 1

theorem main : ∀ (n : ℕ) (_ : 2 ≤ n) (p : ℝ), 1 < p → ∃ q : ℝ, q = p⁻¹ ∧ q ∈ Set.Ioo 0 1 ∧
 (∀ (A : Type*) [Ring A] [Algebra ℂ A] (x : Matrix (Fin n) (Fin n) A), SL p x ↔ SL q (flip x)) ∧
 (∀ (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] (x : Matrix (Fin n) (Fin n) A), SU p x ↔ SU q (flip x)) ∧
 (∀ (A : Type*) (x : Matrix (Fin n) (Fin n) A), flip (flip x) = x) := by sorry
end OMA.S_mo_236390
