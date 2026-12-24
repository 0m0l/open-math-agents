import Mathlib

/-!
# Integral group cohomology of finite cyclic groups Z/n (MO 410687)

Source: https://mathoverflow.net/questions/410687
Specifically, comment [2] on the question: "For abelian groups this is group cohomology. For
integral cohomology of finite cyclic groups everything is polynomial in the obvious class in
H^2(Z/n, Z)".

Formalized here (all self-contained for every n >= 1 via the standard 2-periodic free
Z[Z/n]-resolution of Z, with R = AddMonoidAlgebra Int (ZMod n)):
1. Exactness of the 2-periodic resolution
     ... --(* N)--> R --(* (t - 1))--> R --(* N)--> R --(* (t - 1))--> R --aug--> Z -> 0,
   where t = single 1 1, N = sum_{i : ZMod n} single i 1, and aug p = sum_{i : ZMod n} p.coeff i
   is a surjective ring homomorphism:
   - aug (t - 1) = 0, (t - 1) * N = 0, N * (t - 1) = 0;
   - ker(aug) = range(* (t - 1)) = ker(* N);
   - ker(* (t - 1)) = range(* N).
2. Dualizing into Z (with trivial Z/n-action via aug) gives the cochain complex
     0 -> Z --0--> Z --(* n)--> Z --0--> Z --(* n)--> ...
   whose cohomology satisfies H^0 = Z, H^{2j+1} = 0, and H^{2j+2} = ZMod n for all j : Nat.
3. The polynomial quotient ring Q = Z[T] / (n T) (representing H^*(Z/n, Z) with deg T = 2)
   admits an additive equivalence Q ≃+ Z x (Nat ->0 ZMod n) matching the degree-0 group Z and
   the even-degree groups ZMod n for all j >= 1, with generator T^k having additive order n
   for every k >= 1.

Note: General characteristic classes of O(n), SO(n), U(n), SU(n), the cup-product computation
on the bar resolution, and the Kunneth formula are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_410687

noncomputable def cycT (n : ℕ) [NeZero n] : AddMonoidAlgebra ℤ (ZMod n) :=
  AddMonoidAlgebra.single (1 : ZMod n) (1 : ℤ)

noncomputable def cycN (n : ℕ) [NeZero n] : AddMonoidAlgebra ℤ (ZMod n) :=
  ∑ i : ZMod n, AddMonoidAlgebra.single i (1 : ℤ)

def cycAug (n : ℕ) [NeZero n] : AddMonoidAlgebra ℤ (ZMod n) →+* ℤ where
  toFun p := ∑ i : ZMod n, p.coeff i
  map_one' := by
    rw [show (1 : AddMonoidAlgebra ℤ (ZMod n)) = AddMonoidAlgebra.single 0 1 from rfl,
      AddMonoidAlgebra.coeff_single, Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd (Finset.mem_univ 0) h
  map_zero' := by simp
  map_add' p q := by
    change ∑ i : ZMod n, (p.coeff i + q.coeff i) = _
    exact Finset.sum_add_distrib
  map_mul' p q := by
    have hcoeff : ∀ i : ZMod n, (p * q).coeff i = ∑ a : ZMod n, p.coeff a * q.coeff (i - a) := by
      intro i
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      rw [Finset.sum_subset (Finset.subset_univ p.coeff.support)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.sum]
        rw [Finset.sum_eq_single (i - a)]
        · simp [add_sub_cancel]
        · intro b _ hb
          have hne : a + b ≠ i := fun h => hb (eq_sub_of_add_eq' h)
          simp [hne]
        · intro hnot
          have h0 : q.coeff (i - a) = 0 := Finsupp.notMem_support_iff.mp hnot
          simp [h0]
      · intro a _ hnot
        have h0 : p.coeff a = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [h0]
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

def cycCobound (n : ℕ) (k : ℕ) : ℤ →ₗ[ℤ] ℤ :=
  if k % 2 = 0 then 0 else (n : ℤ) • LinearMap.id

theorem main : ∀ (n : ℕ) [NeZero n], (Function.Surjective (cycAug n) ∧ cycAug n (cycT n - 1) = 0 ∧ (cycT n - 1) * cycN n = 0 ∧ cycN n * (cycT n - 1) = 0 ∧ (∀ p : AddMonoidAlgebra ℤ (ZMod n), cycAug n p = 0 ↔ ∃ q, (cycT n - 1) * q = p) ∧ (∀ p : AddMonoidAlgebra ℤ (ZMod n), cycN n * p = 0 ↔ ∃ q, (cycT n - 1) * q = p) ∧ (∀ p : AddMonoidAlgebra ℤ (ZMod n), (cycT n - 1) * p = 0 ↔ ∃ q, cycN n * q = p)) ∧ (∀ k : ℕ, cycCobound n (k + 1) ∘ₗ cycCobound n k = 0) ∧ Nonempty (LinearMap.ker (cycCobound n 0) ≃+ ℤ) ∧ (∀ j : ℕ, Subsingleton (↥(LinearMap.ker (cycCobound n (2 * j + 1))) ⧸ (LinearMap.range (cycCobound n (2 * j))).comap (LinearMap.ker (cycCobound n (2 * j + 1))).subtype)) ∧ (∀ j : ℕ, Nonempty ((↥(LinearMap.ker (cycCobound n (2 * j + 2))) ⧸ (LinearMap.range (cycCobound n (2 * j + 1))).comap (LinearMap.ker (cycCobound n (2 * j + 2))).subtype) ≃+ ZMod n)) ∧ (let Q := Polynomial ℤ ⧸ Ideal.span {Polynomial.C (n : ℤ) * Polynomial.X}; ∃ (e : Q ≃+ ℤ × (ℕ →₀ ZMod n)), e (Ideal.Quotient.mk _ 1) = (1, 0) ∧ (∀ j : ℕ, e (Ideal.Quotient.mk _ (Polynomial.X ^ (j + 1))) = (0, Finsupp.single j 1)) ∧ (∀ j : ℕ, addOrderOf (Ideal.Quotient.mk (Ideal.span {Polynomial.C (n : ℤ) * Polynomial.X}) (Polynomial.X ^ (j + 1))) = n)) := by sorry

end OMA.S_mo_410687
