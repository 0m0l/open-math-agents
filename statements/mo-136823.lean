/-
Absolute irreducibility of connected components of fibers of W^{gal} (Serre)

Source: https://mathoverflow.net/questions/136823
In Serre's "Topics in Galois Theory" (Theorem 3.6.2), given a finite normal
variety W^{gal} over a number field K, let K' be the algebraic closure of K in
the function field K(W^{gal}). For a prime v of K splitting completely in K',
Serre states that the connected components of the fiber of W^{gal} at v are
absolutely irreducible.

We formalize the exact field-theoretic and scheme-theoretic (product-of-fields
and prime-spectrum) mechanism behind this splitting statement:
1. The relative algebraic closure K' = integralClosure K L of a field K inside
   any field extension L/K is itself a field (every nonzero element of
   integralClosure K L has its inverse in integralClosure K L!).
2. Complete-splitting fiber algebra K' otimes_K F_v ~= (Fin n -> F_v):
   For any field F and any n >= 1, consider the product ring R = Fin n -> F
   (the coordinate ring of the completely split fiber Spec(K' otimes_K F)):
   - For each i : Fin n, the projection kernel p_i = {f : R | f i = 0} is a
     maximal ideal (hence prime!), pairwise distinct for i != j;
   - Every prime ideal P of R equals p_i for a UNIQUE i : Fin n (so the fiber
     has EXACTLY n points / connected components!);
   - Each residue ring R / p_i is ring-isomorphic to F itself (degree 1 over F,
     matching absolute irreducibility of each connected component!).
   - The standard basis indicators e_i are pairwise orthogonal idempotents
     summing to 1 (splitting the fiber into n clopen connected components!).
3. Inert contrast (why complete splitting in K' is necessary!):
   Over F_3 = ZMod 3, the polynomial X^2 + 1 is irreducible, so the quotient
   F_3[X]/(X^2 + 1) is a field of cardinality 9 (strictly larger than 3):
   its Spec is connected, yet its residue field is a proper degree-2 extension
   of F_3 (so the fiber is NOT geometrically irreducible over F_3!).

Not formalized: Lang-Weil point counts and Bertini/spreading-out theorem for
geometrically integral generic fibers over a Dedekind domain O_K.

Conventions: fields and rings live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_136823

/-- Evaluation-kernel ideal {f : Fin n -> F | f i = 0} of the i-th component. -/
def compIdeal (F : Type) [Field F] (n : ℕ) (i : Fin n) : Ideal (Fin n → F) :=
  RingHom.ker (Pi.evalRingHom (fun _ : Fin n => F) i)

theorem main : (∀ (K L : Type) [Field K] [Field L] [Algebra K L], ∀ x : L, x ∈ integralClosure K L → x ≠ 0 → x⁻¹ ∈ integralClosure K L) ∧ (∀ (F : Type) [Field F] (n : ℕ), (∀ i : Fin n, (compIdeal F n i).IsMaximal ∧ Nonempty (((Fin n → F) ⧸ compIdeal F n i) ≃+* F)) ∧ (∀ i j : Fin n, compIdeal F n i = compIdeal F n j → i = j) ∧ (∀ P : Ideal (Fin n → F), P.IsPrime → ∃! i : Fin n, P = compIdeal F n i) ∧ ((∑ i : Fin n, Pi.single i (1 : F)) = (1 : Fin n → F))) ∧ (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))) := by sorry

end OMA.S_mo_136823
