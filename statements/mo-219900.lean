import Mathlib

namespace OMA.S_mo_219900

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev G (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) (ZMod 2)

def permGL (n : ℕ) (σ : Equiv.Perm (Fin n)) : G n :=
  ⟨(Matrix.permMatrixHom : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) (ZMod 2)) σ,
   (Matrix.permMatrixHom : Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) (ZMod 2)) σ⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩

open Classical in
noncomputable def borelSet (n : ℕ) : Finset (G n) :=
  Finset.univ.filter fun b => ∀ i j : Fin n, j < i → b.1 i j = 0

noncomputable def steinbergElt (n : ℕ) : MonoidAlgebra ℤ_[2] (G n) :=
  (∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : ℤ_[2]) • MonoidAlgebra.of ℤ_[2] (G n) (permGL n σ)) *
  (∑ b ∈ borelSet n, MonoidAlgebra.of ℤ_[2] (G n) b)

noncomputable def unsignedElt (n : ℕ) : MonoidAlgebra ℤ_[2] (G n) :=
  (∑ σ : Equiv.Perm (Fin n), MonoidAlgebra.of ℤ_[2] (G n) (permGL n σ)) *
  (∑ b ∈ borelSet n, MonoidAlgebra.of ℤ_[2] (G n) b)

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ (q : ℕ) (e' eTilde : MonoidAlgebra ℤ_[2] (G n)),
        Odd q ∧
        q • e' = steinbergElt n ∧
        e' * e' = e' ∧
        (∀ g : G n, Filter.Tendsto
          (fun k => ((fun a => -2 * a ^ 3 + 3 * a ^ 2)^[k] (unsignedElt n)).coeff g)
          Filter.atTop (nhds (eTilde.coeff g))) ∧
        eTilde * eTilde = eTilde ∧
        e' * eTilde = e' := by
  sorry

end OMA.S_mo_219900
