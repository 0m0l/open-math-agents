import OMAStatements.S_oeis_a183635

-- A183635 by R. H. Hardin, formulas by Colin Barker, proof by Christian Krause.
-- https://oeis.org/A183635
-- Lean statement and first proof by physbuzz (#21017, #27447).
-- Shortened by science-prince from colorcatalyst's proof (#53385).
-- The degree method and coefficient normalization draw on the related A183644
-- proofs by 1-13rm0d (#223873) and science-prince (#283448).
-- https://github.com/lefttosolve2/open-math-agents/pull/53385
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted under Apache-2.0. See LICENSE and NOTICE in open-math-agents.

open OMA.S_oeis_a183635 Finset PowerSeries
open scoped Classical

abbrev Row := Fin 3 → Fin 4

def adj (r s : Row) := ∀ j : Fin 2,
  (r j.castSucc : ℕ) + r j.succ + s j.castSucc + s j.succ = 6

instance (r s : Row) : Decidable (adj r s) := by unfold adj; infer_instance

def d (r : Row) := #{s | adj r s}

-- Split off the top row, keeping the original list predicate.
lemma split_rows (n : ℕ) (p : List Row → Prop) :
    (∑ v : List.Vector Row (n + 1), if p v.val then 1 else 0 : ℕ) =
      ∑ r : Row, ∑ v : List.Vector Row n, if p (r :: v.val) then 1 else 0 := by
  let e : Row × List.Vector Row n ≃ List.Vector Row (n + 1) :=
    ⟨fun x => List.Vector.cons x.1 x.2, fun v => (v.head, v.tail),
     by intro x; simp, by intro v; simp⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [e]

-- Every neighbor has the same degree, so each extra row multiplies the count by d r.
set_option maxHeartbeats 8000000 in
lemma extensions (n : ℕ) (r : Row) :
    (∑ v : List.Vector Row n, if IsSolution (r :: v.val) then 1 else 0) = d r ^ n := by
  induction n generalizing r with
  | zero =>
    rw [Fintype.sum_subsingleton _ List.Vector.nil]
    simp [List.Vector.nil, IsSolution]
  | succ n ih =>
    have h : ∀ r s, adj r s → d s = d r := by decide +kernel
    have pair (s : Row) (l : List Row) :
        IsSolution (r :: s :: l) ↔ adj r s ∧ IsSolution (s :: l) := List.isChain_cons_cons
    rw [split_rows n (fun l => IsSolution (r :: l))]
    simp only [pair, ite_and, sum_ite_irrel, sum_const_zero, ih]
    rw [← sum_filter, sum_congr rfl fun s hs => by rw [h r s (mem_filter.mp hs).2],
      sum_const, smul_eq_mul, pow_succ']
    rfl

set_option maxHeartbeats 4000000 in
lemma count_rows (n : ℕ) : a n = 18 + 24 * 2 ^ n + 18 * 3 ^ n + 4 * 4 ^ n := by
  have h := congrArg (fun s => (s.map (· ^ n)).sum) (show univ.val.map d =
    Multiset.replicate 18 1 + Multiset.replicate 24 2 + Multiset.replicate 18 3 +
    Multiset.replicate 4 4 by decide +kernel)
  simp only [Multiset.map_map, Function.comp_def, sum_map_val, Multiset.map_add,
    Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
    smul_eq_mul, one_pow, mul_one] at h
  rw [a, ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun l : List Row => l.length = n + 1) IsSolution)]
  change Nat.card {v : List.Vector Row (n + 1) // IsSolution v.val} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, split_rows n IsSolution]
  simp_rw [extensions]
  exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a183635.main := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp [count_rows]
    ring
  · ring_nf
    ext n
    simp only [← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_mul_C,
      coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_mk]
    rcases n with _ | _ | _ | _ | j <;> simp [count_rows, coeff_succ_mul_X] <;> ring
  · simp [count_rows]
    ring
