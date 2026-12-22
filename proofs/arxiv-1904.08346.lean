import OMAStatements.S_arxiv_1904_08346

/-!
# Squarefree spanning for the Dot–Line algebra
Credit: @Oceanswave

Multiplying a squarefree monomial by a generator either inserts a new
index or creates a square. The quadratic relation replaces that square
by products with strictly smaller indices. Induction on the index gives
stability of the squarefree span under each generator. Polynomial
induction then gives the whole quotient.
-/
namespace DotLineSpan
open OMA.S_arxiv_1904_08346
open Finset

lemma quadratic {n : ℕ} (i : Fin n) :
    generator i ^ 2 + 2 * generator i * ∑ j ∈ univ.filter (· < i), generator j = 0 := by
  let f := Ideal.Quotient.mk (relations n)
  have h : f (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ univ.filter (· < i), MvPolynomial.X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  simpa only [f,map_add,map_pow,map_mul,map_ofNat,map_sum,generator] using h

lemma insert_generator {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    generator i * squarefree s ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  let S := Submodule.span ℂ (Set.range (squarefree (n := n)))
  change _ ∈ S
  induction i using WellFoundedLT.induction generalizing s with
  | ind i ih =>
    by_cases hi : i ∈ s
    · have split : squarefree s = generator i * squarefree (s.erase i) := by
        unfold squarefree
        exact (mul_prod_erase _ _ hi).symm
      have eq : generator i * squarefree s =
          (-2 : ℂ) • ∑ j ∈ univ.filter (· < i), generator j * squarefree s := by
        rw [← Finset.sum_mul]
        have q := congrArg (fun x : DotLine n => x * squarefree (s.erase i)) (quadratic i)
        simp only [zero_mul] at q
        rw [split,neg_smul,two_smul ℂ]
        linear_combination q
      rw [eq]
      exact S.smul_mem _ (S.sum_mem fun j hj => ih j (mem_filter.mp hj).2 s)
    · have he : squarefree (insert i s) = generator i * squarefree s := by
        simp [squarefree,hi]
      rw [← he]
      exact Submodule.subset_span ⟨_,rfl⟩

lemma spanning (n : ℕ) : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (squarefree (n := n)))
  have closed (i : Fin n) {x : DotLine n} (hx : x ∈ S) : x * generator i ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s,rfl⟩ := hx
      simpa [mul_comm] using insert_generator i s
    | zero => simp
    | add x y _ _ hx hy => simpa [add_mul] using S.add_mem hx hy
    | smul a x _ hx => simpa [smul_mul_assoc] using S.smul_mem a hx
  have one : (1 : DotLine n) ∈ S := by
    apply Submodule.subset_span
    exact ⟨∅,by simp [squarefree]⟩
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (relations n) p ∈ S
  induction p using MvPolynomial.induction_on with
  | C a =>
    change algebraMap ℂ (DotLine n) a ∈ S
    rw [Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem a one
  | add p q hp hq => simpa only [map_add] using S.add_mem hp hq
  | mul_X p i hp => simpa only [map_mul,generator] using closed i hp

end DotLineSpan

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have h := DotLineSpan.spanning n
  exact ⟨h, by simpa using finrank_le_of_span_eq_top h⟩
