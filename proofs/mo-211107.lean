import OMAStatements.S_mo_211107
import Mathlib
open Finset

-- Source: https://mathoverflow.net/questions/211107 (first counting question)
-- Credit: Sudharsan Rajendiran (statement), Max Alekseyev (https://mathoverflow.net/a/211120),
-- @Masquer (#44456) and @Pascallisch (#160771) for the earlier Lean proofs.

/-!
Each choice of at most `j` cells in one row contributes one monomial, whose degree
is the number of cells chosen. Multiplying over the rows and taking the coefficient
of degree `k` counts exactly the permitted subsets of the grid.
-/

namespace OMA.MO211107

open OMA.S_mo_211107 Finset

variable {m k : ℕ}

/-- Row `i` of a set of cells. -/
def fib (C : Finset (Fin m × Fin k)) (i : Fin m) : Finset (Fin k) :=
  univ.filter (fun x => (i, x) ∈ C)

/-- The set of cells with prescribed rows. -/
def unfib (f : Fin m → Finset (Fin k)) : Finset (Fin m × Fin k) :=
  univ.filter (fun p => p.2 ∈ f p.1)

lemma fib_unfib (f : Fin m → Finset (Fin k)) : fib (unfib f) = f := by
  funext i
  ext x
  simp [fib, unfib]

lemma unfib_fib (C : Finset (Fin m × Fin k)) : unfib (fib C) = C := by
  ext ⟨i, x⟩
  simp [fib, unfib]

lemma card_block_inter (C : Finset (Fin m × Fin k)) (i : Fin m) :
    (block m k i ∩ C).card = (fib C i).card := by
  have h : block m k i ∩ C = ({i} : Finset (Fin m)) ×ˢ fib C i := by
    ext ⟨a, x⟩
    by_cases ha : i = a <;> simp [block, fib, ha]
  rw [h, card_product, card_singleton, one_mul]

lemma card_eq_sum (C : Finset (Fin m × Fin k)) : C.card = ∑ i, (fib C i).card := by
  have h := card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin k => p.1) (s := C)
    (t := univ) (by intro x _; simp)
  rw [h]
  apply sum_congr rfl
  intro i _
  rw [← card_block_inter]
  congr 1
  ext ⟨a, x⟩
  simp only [block, mem_filter, mem_inter, mem_product, mem_singleton,
    mem_univ, and_true]
  tauto

/-- Group the allowed subsets of a single row by their sizes. -/
lemma row_poly (k j : ℕ) :
    blockPoly k j = ∑ A ∈ (univ : Finset (Finset (Fin k))).filter (fun A => A.card ≤ j),
      (Polynomial.X : Polynomial ℕ) ^ A.card := by
  simpa only [blockPoly, univ_filter_card_eq, sum_const, nsmul_eq_mul, card_powersetCard,
    card_univ, Fintype.card_fin, ← Polynomial.C_eq_natCast, Nat.cast_id, mem_range,
    Nat.lt_succ_iff] using
    (sum_fiberwise_eq_sum_filter' (univ : Finset (Finset (Fin k))) (range (j + 1))
      Finset.card (fun n => (Polynomial.X : Polynomial ℕ) ^ n))

lemma bigN_eq (m k j : ℕ) :
    bigN m k j = ((blockPoly k j) ^ m).coeff k := by
  rw [bigN, row_poly, Finset.sum_pow', Polynomial.finsetSum_coeff]
  simp_rw [prod_pow_eq_pow_sum, Polynomial.coeff_X_pow]
  rw [← Finset.card_filter (fun f : Fin m → Finset (Fin k) => k = ∑ i, (f i).card)]
  refine Finset.card_equiv ⟨fib, unfib, unfib_fib, fib_unfib⟩ ?_
  intro C
  simp [maxMeet, Finset.sup_le_iff, card_eq_sum C, card_block_inter, Fintype.mem_piFinset,
    and_comm, eq_comm]

end OMA.MO211107

open OMA.S_mo_211107 OMA.MO211107 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_211107.main := by
  intro m k j
  constructor
  · exact bigN_eq m k j
  · intro hj
    have hsplit : bigN m k j = smallN m k j + bigN m k (j - 1) := by
      unfold bigN smallN
      rw [← card_union_of_disjoint]
      · congr 1
        ext C
        simp only [mem_filter, mem_union, ← and_or_left]
        exact and_congr_right fun _ => by omega
      · rw [disjoint_filter]
        intro C _ h1 h2
        omega
    omega
