import OMAStatements.S_mo_428504
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

open OMA.S_mo_428504

namespace OMA.P_mo_428504
open Finset MvPolynomial

noncomputable def poly {n : ℕ} (L : List (Exponent n)) : MvPolynomial (Edge n) ℚ :=
  (L.map fun a => monomial a (1 : ℚ)).sum

lemma poly_map_add {n : ℕ} (a : Exponent n) (L : List (Exponent n)) :
    poly (L.map (a + ·)) = monomial a 1 * poly L := by
  simp [poly, Function.comp_def, ← List.sum_map_mul_left, monomial_mul]

lemma poly_productRows {n : ℕ} (Ls : List (List (Exponent n))) :
    poly (productRows Ls) = (Ls.map poly).prod := by
  induction Ls with
  | nil => simp [productRows, poly]
  | cons l Ls ih =>
    rw [productRows, List.map_cons, List.prod_cons, ← ih, combine]
    induction l with
    | nil => simp [poly]
    | cons u l ih =>
      have := poly_map_add u (productRows Ls)
      simp_all [poly, add_mul]

noncomputable def G {n : ℕ} (S : Finset (VertexSet n)) : MvPolynomial (Edge n) ℚ :=
  ∏ U ∈ insert Finset.univ S, poly (matchingRows U)

noncomputable def I {n : ℕ} (S : Finset (VertexSet n)) : Ideal (MvPolynomial (Edge n) ℚ) :=
  Ideal.span (Set.range fun U : Bad S => poly (matchingRows U.val))

lemma coeff_term {n : ℕ} (c : MvPolynomial (Edge n) ℚ) (L : List (Exponent n)) (z : Exponent n) :
    ((AddMonoidAlgebra.coeff c).sum fun a q => q * ((L.map (a + ·)).count z : ℚ)) =
      coeff z (c * poly L) := by
  have h : ∀ L : List (Exponent n), coeff z (poly L) = L.count z := fun L => by
    induction L with
    | nil => simp [poly]
    | cons a L ih => simp_all [poly, List.count_cons, add_comm]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single c]
  rw [Finsupp.sum_mul, Finsupp.sum, Finsupp.sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← h, poly_map_add, single_eq_monomial, ← coeff_C_mul, ← mul_assoc, C_mul_monomial, mul_one]

lemma trade_iff {n : ℕ} (S : Finset (VertexSet n)) (k : ℕ) :
    trade S k ↔ G S ^ k ∈ I S := by
  have h : poly (positiveRows S k) = G S ^ k := by
    simp [positiveRows, poly_productRows, G, ← Finset.prod_map_toList, Function.comp_def]
  rw [I, Ideal.mem_span_range_iff_exists_fun, ← h]
  have e : ∀ f : Bad S → MvPolynomial (Edge n) ℚ,
      ∑ U, f U * poly (matchingRows U.val) = poly (positiveRows S k) ↔
      ∀ z : Exponent n, ((positiveRows S k).count z : ℚ) =
        ∑ U, (AddMonoidAlgebra.coeff (f U)).sum fun a q => q * (((matchingRows U.val).map (a + ·)).count z : ℚ) := by
    intro f
    have h : ∀ z, coeff z (poly (positiveRows S k)) = (positiveRows S k).count z := fun z => by
      rw [← one_mul (poly _), ← coeff_term, ← map_one C]
      simp [C_apply, ← single_eq_monomial]
    simp only [MvPolynomial.ext_iff, h, coeff_term, coeff_sum, eq_comm]
  simp only [e]
  exact ⟨fun ⟨c, hc⟩ => ⟨fun U => .ofCoeff (c U), hc⟩, fun ⟨f, hf⟩ => ⟨_, hf⟩⟩

lemma part1 {n : ℕ} (S : Finset (VertexSet n)) :
    realizes S ↔ S ⊆ admissible n ∧ ∀ k : ℕ, ¬ G S ^ k ∈ I S := by
  have a : ∀ (w : Edge n → ℂ) U, aeval w (poly (matchingRows U)) = weight w U := by
    intro w U
    simp [poly, matchingRows, weight, matchingExponent, monomial_sum_one, map_list_sum,
      Function.comp_def, show ∀ e : Edge n, monomial (Finsupp.single e 1) (1 : ℚ) = X e from
        fun _ => rfl, Finset.sum_map_toList]
  rw [← not_exists, ← Ideal.mem_radical_iff, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  simp only [mem_vanishingIdeal_iff, I, zeroLocus_span, Set.forall_mem_range, Set.mem_setOf_eq,
    G, map_prod, a, not_forall, exists_prop, Finset.prod_ne_zero_iff,
    Finset.forall_mem_insert, Subtype.forall, Finset.mem_sdiff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Finset.filter_subset _ _, w, ?_, hw, ?_⟩ <;> simp_all
  · rintro ⟨hsub, w, hw, hu, hS⟩
    refine ⟨w, hu, ?_⟩
    ext U
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hsub h, hS U h⟩, fun h => by_contra fun hU => h.2 (hw U ⟨h.1, hU⟩)⟩

end OMA.P_mo_428504

open OMA.P_mo_428504 in
theorem OMA.solution : type_of% @OMA.S_mo_428504.main := by
  classical
  have h1 : ∀ (n : ℕ) (S : Finset (VertexSet n)),
      realizes S ↔ S ⊆ admissible n ∧ ∀ k : ℕ, ¬trade S k := by
    simp only [part1, trade_iff, implies_true]
  refine ⟨h1, fun n => ?_⟩
  choose N hN using fun S : Finset (VertexSet n) =>
    (I S).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨∑ S, N S, fun S => (h1 n S).trans (and_congr_right' ⟨fun h => h _, fun h k hk => h ?_⟩)⟩
  rw [trade_iff] at hk ⊢
  exact Ideal.pow_mem_of_pow_mem _ (hN S (Ideal.pow_mem_pow (show G S ∈ (I S).radical from ⟨k, hk⟩) _))
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ S))
