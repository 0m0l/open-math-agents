import Mathlib
/-! # Multiplier algebra of Fock space
https://mathoverflow.net/questions/428889

Finite-section characterization in graded coordinates. For the full Fock
space take E n to be the n-th tensor power and L k l to be left tensoring
with the k-th symbol coefficient. The test uses only finite triangular
matrices and their Hilbert norms, with no quantification over infinite
square-summable test vectors.
-/
namespace OMA.S_mo_428889
variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
noncomputable def entry (L : ∀ k l : ℕ, E l →L[ℂ] E (k+l)) (n l : ℕ) : E l →L[ℂ] E n :=
 if h : n-l+l=n then h ▸ L (n-l) l else 0
noncomputable def coeff (L : ∀ k l : ℕ, E l →L[ℂ] E (k+l)) (x : ∀ n, E n) (n : ℕ) : E n :=
 ∑ l ∈ Finset.range (n+1), entry E L n l (x l)
/-- In an orthonormal basis indexed by I of the one-particle space, the
basis of grade n consists of the words of length n. Tensoring basis
vectors concatenates their words; continuity and bilinearity uniquely
determine tensoring on each pair of completed grades. -/
structure WordFock (I : Type*) where
 basis : ∀ n, HilbertBasis (Fin n → I) ℂ (E n)
 tensor : ∀ k l : ℕ, E k →L[ℂ] E l →L[ℂ] E (k+l)
 on_words : ∀ k l (u : Fin k → I) (v : Fin l → I),
   tensor k l (basis k u) (basis l v) = basis (k+l) (Fin.append u v)
theorem main : ∀ (I : Type*) (F : WordFock E I) (a : lp E 2),
 let L := fun k l => F.tensor k l (a k)
 (∀ x : lp E 2, Summable (fun n => ‖coeff E L x n‖ ^ 2)) ↔
 ∃ C : ℝ, ∀ N (x : ∀ n, E n),
 (∑ n ∈ Finset.range N, ‖coeff E L x n‖ ^ 2) ≤ C * ∑ n ∈ Finset.range N, ‖x n‖ ^ 2 := by sorry
end OMA.S_mo_428889
