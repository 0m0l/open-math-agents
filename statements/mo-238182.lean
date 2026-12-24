import Mathlib
/-! # Symmetric tensor algebra by averaging
https://mathoverflow.net/questions/238182 -/
namespace OMA.S_mo_238182
abbrev T (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) := PiTensorProduct k (fun _ : Fin n => A)
noncomputable abbrev perm {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ} (p : Equiv.Perm (Fin n)) : T k A n ≃ₗ[k] T k A n := PiTensorProduct.reindex k (fun _ => A) p
noncomputable def rel (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) := Submodule.span k {y : T k A n | ∃ p : Equiv.Perm (Fin n), ∃ x, y = perm p x - x}
theorem main : ∀ (k A : Type) [Field k] [CharZero k] [Ring A] [Algebra k A] (n : ℕ), ∃ S : Subalgebra k (T k A n), (∀ x, x ∈ S ↔ ∀ p : Equiv.Perm (Fin n), perm p x = x) ∧ ∃ e : (T k A n ⧸ rel k A n) ≃ₗ[k] S, (∀ x, (e ((rel k A n).mkQ x) : T k A n) = (n.factorial : k)⁻¹ • ∑ p : Equiv.Perm (Fin n), perm p x) ∧ (∀ a b : Fin n → A, let q := (rel k A n).mkQ; e.symm (e (q (PiTensorProduct.tprod k a)) * e (q (PiTensorProduct.tprod k b))) = (n.factorial : k)⁻¹ • ∑ p : Equiv.Perm (Fin n), q (PiTensorProduct.tprod k (fun i => a i * b (p.symm i)))) := by sorry
end OMA.S_mo_238182
