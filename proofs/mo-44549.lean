import OMAStatements.S_mo_44549
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Uses the upstream Laguerre–Samuelson reduction and applies the library
-- Cauchy–Schwarz inequality to a finite enumeration of the remaining roots.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-44549.lean

open Nat Real Multiset

open Polynomial

private theorem cs_aux (t : Multiset ℝ) :
    (t.sum) ^ 2 ≤ (card t : ℝ) * (t.map (fun z => z ^ 2)).sum := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep t
  change l.sum ^ 2 ≤ (l.length : ℝ) * (l.map fun x => x ^ 2).sum
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := l.get)
  rw [Finset.card_fin, ← List.sum_ofFn, ← List.sum_ofFn] at h
  change _ ≤ _ * (List.ofFn ((fun x : ℝ => x ^ 2) ∘ l.get)).sum at h
  rwa [← List.map_ofFn, List.ofFn_get] at h

private theorem esymm_two (s : Multiset ℝ) :
    s.sum ^ 2 = (s.map (fun z => z ^ 2)).sum + 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [esymm, powersetCard_eq_empty (n := 2) (s := (0 : Multiset ℝ)) (by simp)]
  | cons a s ih =>
    have h2 : (a ::ₘ s).esymm 2 = s.esymm 2 + a * s.esymm 1 := by
      simp [esymm, powersetCard_cons, prod_cons, sum_map_mul_left]
    have h1 : s.esymm 1 = s.sum := by
      simp [esymm, powersetCard_one]
    rw [h2, h1, sum_cons, map_cons, sum_cons]
    nlinarith [ih]

private theorem samuelson (s : Multiset ℝ) (y : ℝ) (hy : y ∈ s) :
    ((card s : ℝ) * y - s.sum) ^ 2 ≤
      ((card s : ℝ) - 1) * ((card s : ℝ) * (s.map (fun z => z ^ 2)).sum - s.sum ^ 2) := by
  obtain ⟨t, rfl⟩ := exists_cons_of_mem hy
  have hcs := cs_aux t
  simp only [sum_cons, card_cons, map_cons, cast_add, cast_one]
  set T := t.sum
  set Q := (t.map (fun z => z ^ 2)).sum
  set m : ℝ := (card t : ℝ)
  have hm : (0:ℝ) ≤ m := by positivity
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m + 1) (by linarith : (0:ℝ) ≤ m * Q - T ^ 2)]

theorem OMA.solution : type_of% @OMA.S_mo_44549.main := by
  intro n hn p hmon hdeg hcard x hx
  have hp : (p.roots.map fun a => X - C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [hcard, hdeg])
  set s := p.roots with hs
  have ha : p.coeff (n - 1) = -s.sum := by
    rw [← hp, prod_X_sub_C_coeff s (by omega)]
    rw [hcard, show n - (n - 1) = 1 by omega]
    simp [esymm, powersetCard_one]
  have hb : p.coeff (n - 2) = s.esymm 2 := by
    rw [← hp, prod_X_sub_C_coeff s (by omega)]
    rw [hcard, show n - (n - 2) = 2 by omega]
    simp
  have hsam := samuelson s x hx
  rw [hcard] at hsam
  have he := esymm_two s
  rw [ha, hb]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  set S := s.sum
  set Q := (s.map (fun z => z ^ 2)).sum
  set e := s.esymm 2
  have hpos : (0:ℝ) < n - 1 := by linarith
  have key : (-S) ^ 2 - 2 * n / (n - 1) * e = (n * Q - S ^ 2) / (n - 1) := by
    rw [eq_div_iff hpos.ne']
    have h3 : 2 * (n:ℝ) / (n - 1) * e * (n - 1) = 2 * n * e := by field_simp
    linear_combination (n:ℝ) * he - h3
  rw [key]
  have hnn : (0:ℝ) ≤ n * Q - S ^ 2 := by
    nlinarith [sq_nonneg ((n:ℝ) * x - S)]
  have hsq : Real.sqrt ((n * Q - S ^ 2) / (n - 1)) * (n - 1) = Real.sqrt ((n - 1) * (n * Q - S ^ 2)) := by
    rw [show (n - 1) * (n * Q - S ^ 2) = ((n * Q - S ^ 2) / (n - 1)) * ((n - 1) ^ 2) by field_simp]
    rw [sqrt_mul (div_nonneg hnn hpos.le), sqrt_sq hpos.le]
  have habs : |(n:ℝ) * x - S| ≤ Real.sqrt ((n - 1) * (n * Q - S ^ 2)) :=
    abs_le_sqrt hsam
  rw [abs_le] at habs
  have hn0 : (0:ℝ) < n := by linarith
  set R := Real.sqrt ((n * Q - S ^ 2) / (n - 1))
  have hR : (n - 1) / n * R = R * (n - 1) / n := by ring
  rw [hR]
  constructor
  · rw [div_sub_div_same, div_le_iff₀ hn0]
    nlinarith [hsq]
  · rw [← add_div, le_div_iff₀ hn0]
    nlinarith [hsq]
