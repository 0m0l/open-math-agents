import Mathlib

/-!
# Is the pointwise stabilizer Γ_{n,m} of e_1, ..., e_m in GL_n(F_p) isomorphic to F_p^m × GL_{n-m}(p)?

Source: https://mathoverflow.net/questions/152726, comment (score 2) by Jay Taylor on the
question. The question fixes a prime p and 1 ≤ m ≤ n and lets Γ_{n,m} be the subgroup of
GL_n(F_p) that stabilizes the standard basis vectors e_1, ..., e_m pointwise. The comment asks:
"So, if I've understood what you're saying correctly, Γ_{n,m} is isomorphic to
(F_p)^m × GL_{n-m}(p)?". That description is stated here as a claim, for all such p, n, m.

Conventions: GL_n(F_p) is GL (Fin n) (ZMod p), acting on column vectors by Matrix.mulVec;
e_{i+1} is Pi.single i 1 for i : Fin n (0-indexed), so Γ_{n,m} = Gamma n m p consists of the g
with g e_i = e_i for every i with i < m. The additive group (F_p)^m is
Multiplicative (Fin m → ZMod p).

Credit: @yhay81

Not stated: the question itself (the decomposition of the induced representation V_{n,m}) and
the correct structure of Γ_{n,m} (a semidirect product of F_p^{m(n-m)} with GL_{n-m}(p)).
-/

namespace OMA.S_mo_152726

/-- Γ_{n,m}: the elements of GL_n(F_p) fixing e_1, ..., e_m. -/
def Gamma (n m p : ℕ) : Subgroup (GL (Fin n) (ZMod p)) where
  carrier := {g | ∀ i : Fin n, i.val < m →
    (g : Matrix (Fin n) (Fin n) (ZMod p)).mulVec (Pi.single i 1) = Pi.single i 1}
  one_mem' := by
    intro i _
    rw [Units.val_one, Matrix.one_mulVec]
  mul_mem' := by
    intro a b ha hb i hi
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hb i hi, ha i hi]
  inv_mem' := by
    intro a ha i hi
    calc ((a⁻¹ : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)).mulVec (Pi.single i 1)
        = ((a⁻¹ : GL (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p)).mulVec
            ((a : Matrix (Fin n) (Fin n) (ZMod p)).mulVec (Pi.single i 1)) := by rw [ha i hi]
      _ = Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]

theorem main : ∀ p n m : ℕ, p.Prime → 1 ≤ m → m ≤ n →
    Nonempty (Gamma n m p ≃* Multiplicative (Fin m → ZMod p) × GL (Fin (n - m)) (ZMod p)) := by
  sorry

end OMA.S_mo_152726
