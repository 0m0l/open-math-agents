import OMAStatements.S_mo_62498
import Mathlib

open OMA.S_mo_62498 Polynomial

private lemma lens (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly) : (samples xs k a).length = xs.length.choose k := by
  induction xs generalizing k a with
  | nil => cases k <;> simp [samples]
  | cons x xs ih =>
    cases k with
    | zero => simp [samples, ih]
    | succ k =>
      simp only [samples, List.length_append, ih]
      exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ xs.length k).symm

open Classical in
private lemma counts (F : Finset BinaryPoly) (M : BinaryPoly) (hm : M.Monic)
    (hF : ∀ a : BinaryPoly, (∃ q ∈ F, q ∣ a) ↔ ¬ IsCoprime M a)
    (xs : List BinaryPoly) (k : ℕ) (a : BinaryPoly) :
    ((samples xs k a).filter (fun p => decide (∃ q ∈ F, q ∣ p))).length = countHits M xs k (a %ₘ M) := by
  classical
  induction xs generalizing k a with
  | nil =>
    have hc : IsCoprime M (a %ₘ M) ↔ IsCoprime M a := by
      rw [modByMonic_eq_sub_mul_div]
      simp
    cases k <;> by_cases h : IsCoprime M a <;> simp [samples, countHits, List.filter_cons, hF, hc, h]
  | cons x xs ih =>
    cases k with
    | zero => simpa [samples, countHits] using ih 0 a
    | succ k => simp [samples, countHits, List.filter_append, ih, add_modByMonic, (modByMonic_eq_self_iff hm).2 (degree_modByMonic_lt a hm)]

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_62498.main := by
  intro lo hi d w F hF
  dsimp only
  have hir : ∀ q ∈ F, Irreducible q := fun q h => ((hF q).mp h).1
  have hm : (∏ q ∈ F, q).Monic := by
    apply monic_prod_of_monic
    intro q h
    have hn := (hir q h).ne_zero
    have hh := leadingCoeff_ne_zero.mpr hn
    change q.leadingCoeff = 1
    revert hh
    generalize q.leadingCoeff = c
    revert c
    decide
  have hc (a : BinaryPoly) : (∃ q ∈ F, q ∣ a) ↔ ¬ IsCoprime (∏ q ∈ F, q) a := by
    rw [IsCoprime.prod_left_iff]
    simp only [not_forall]
    apply exists_congr
    intro q
    by_cases h : q ∈ F
    · simp [h, (hir q h).coprime_iff_not_dvd]
    · simp [h]
  constructor
  · simp [lens]
  · rw [counts F _ hm hc]
