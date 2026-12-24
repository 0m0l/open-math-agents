import OMAStatements.S_smallest_polyomino_with_all_colour_contacts
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Smallest polyomino realizing all contacts among 23 colors (OEIS A278299)

Proves `a(23) = 139` constructively and unconditionally:
- **Upper bound:** An explicit 23-coloring of the 139-cell polyomino
  `([0, 10] × [0, 11]) ∪ ({11} × [2, 8])` (254 interior unit edges, realizing
  all 253 unordered pairs of distinct colors with a single duplicate edge `(20, 21)`
  and zero monochromatic edges).
- **Lower bound:** Every connected polyomino realizing all 253 pairs has
  `253 + |X| + |Y| ≤ 2|P|` and `|P| ≤ |X||Y|`, forcing `|P| ≥ 139`.
-/

namespace Poly23Proof

open OMA.S_smallest_polyomino_with_all_colour_contacts

/-- The 139-cell polyomino `([0, 10] × [0, 11]) ∪ ({11} × [2, 8])`. -/
private noncomputable def P : Finset Cell :=
  (Finset.Icc (0 : ℤ) 10 ×ˢ Finset.Icc (0 : ℤ) 11) ∪
  ({(11 : ℤ)} ×ˢ Finset.Icc (2 : ℤ) 8)

/-- Row-major lookup table for the 23-coloring of `P`. -/
private def colorNat : ℕ → ℕ → Fin 23
  | 0, x => match x with
    | 0 => 18
    | 1 => 2
    | 2 => 5
    | 3 => 12
    | 4 => 17
    | 5 => 2
    | 6 => 6
    | 7 => 16
    | 8 => 3
    | 9 => 11
    | 10 => 0
    | _ => 0
  | 1, x => match x with
    | 0 => 13
    | 1 => 12
    | 2 => 19
    | 3 => 22
    | 4 => 20
    | 5 => 7
    | 6 => 19
    | 7 => 18
    | 8 => 5
    | 9 => 9
    | 10 => 22
    | _ => 0
  | 2, x => match x with
    | 0 => 7
    | 1 => 14
    | 2 => 16
    | 3 => 17
    | 4 => 21
    | 5 => 4
    | 6 => 17
    | 7 => 14
    | 8 => 10
    | 9 => 6
    | 10 => 15
    | 11 => 4
    | _ => 0
  | 3, x => match x with
    | 0 => 0
    | 1 => 3
    | 2 => 4
    | 3 => 13
    | 4 => 5
    | 5 => 14
    | 6 => 15
    | 7 => 2
    | 8 => 9
    | 9 => 4
    | 10 => 1
    | 11 => 8
    | _ => 0
  | 4, x => match x with
    | 0 => 1
    | 1 => 13
    | 2 => 0
    | 3 => 21
    | 4 => 16
    | 5 => 22
    | 6 => 18
    | 7 => 3
    | 8 => 15
    | 9 => 12
    | 10 => 18
    | 11 => 17
    | _ => 0
  | 5, x => match x with
    | 0 => 12
    | 1 => 16
    | 2 => 9
    | 3 => 14
    | 4 => 0
    | 5 => 2
    | 6 => 11
    | 7 => 19
    | 8 => 13
    | 9 => 20
    | 10 => 0
    | 11 => 5
    | _ => 0
  | 6, x => match x with
    | 0 => 0
    | 1 => 8
    | 2 => 21
    | 3 => 6
    | 4 => 17
    | 5 => 1
    | 6 => 20
    | 7 => 4
    | 8 => 10
    | 9 => 19
    | 10 => 15
    | 11 => 7
    | _ => 0
  | 7, x => match x with
    | 0 => 6
    | 1 => 7
    | 2 => 3
    | 3 => 12
    | 4 => 9
    | 5 => 3
    | 6 => 6
    | 7 => 18
    | 8 => 8
    | 9 => 2
    | 10 => 10
    | 11 => 16
    | _ => 0
  | 8, x => match x with
    | 0 => 22
    | 1 => 10
    | 2 => 17
    | 3 => 11
    | 4 => 13
    | 5 => 22
    | 6 => 1
    | 7 => 7
    | 8 => 11
    | 9 => 16
    | 10 => 20
    | 11 => 15
    | _ => 0
  | 9, x => match x with
    | 0 => 21
    | 1 => 12
    | 2 => 7
    | 3 => 21
    | 4 => 2
    | 5 => 4
    | 6 => 11
    | 7 => 22
    | 8 => 5
    | 9 => 1
    | 10 => 14
    | _ => 0
  | 10, x => match x with
    | 0 => 20
    | 1 => 8
    | 2 => 9
    | 3 => 18
    | 4 => 20
    | 5 => 5
    | 6 => 6
    | 7 => 8
    | 8 => 15
    | 9 => 21
    | 10 => 19
    | _ => 0
  | 11, x => match x with
    | 0 => 9
    | 1 => 19
    | 2 => 1
    | 3 => 10
    | 4 => 3
    | 5 => 8
    | 6 => 13
    | 7 => 14
    | 8 => 11
    | 9 => 10
    | 10 => 0
    | _ => 0
  | _, _ => 0

private def col (u : Cell) : Fin 23 := colorNat u.2.toNat u.1.toNat

private lemma mem_P_iff (u : Cell) :
    u ∈ P ↔ (0 ≤ u.1 ∧ u.1 ≤ 10 ∧ 0 ≤ u.2 ∧ u.2 ≤ 11) ∨
            (u.1 = 11 ∧ 2 ≤ u.2 ∧ u.2 ≤ 8) := by
  simp only [P, Finset.mem_union, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
  tauto

private lemma hP_card : P.card = 139 := by
  dsimp only [P]
  rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
  · simp only [Finset.card_singleton, Int.card_Icc]
    rfl
  · rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton] at hu1 hu2
    omega

private abbrev Step (x y : Cell) : Prop := x ∈ P ∧ y ∈ P ∧ Adj x y

private lemma path_vert (n : ℕ) (hn : n ≤ 11) :
    Relation.ReflTransGen Step (0, 0) (0, (n : ℤ)) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine Relation.ReflTransGen.tail (ih (by omega)) ⟨?_, ?_, Or.inl (Or.inr ?_)⟩
    · rw [mem_P_iff]; left; omega
    · rw [mem_P_iff]; left; omega
    · push_cast; rfl

private lemma path_horiz (y : ℤ) (hy0 : 0 ≤ y) (hy1 : y ≤ 11) (n : ℕ) (hn : n ≤ 10) :
    Relation.ReflTransGen Step (0, y) ((n : ℤ), y) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine Relation.ReflTransGen.tail (ih (by omega)) ⟨?_, ?_, Or.inl (Or.inl ?_)⟩
    · rw [mem_P_iff]; left; omega
    · rw [mem_P_iff]; left; omega
    · push_cast; rfl

private lemma path_from_origin (u : Cell) (hu : u ∈ P) :
    Relation.ReflTransGen Step (0, 0) u := by
  rw [mem_P_iff] at hu
  rcases hu with ⟨hx0, hx1, hy0, hy1⟩ | ⟨hx, hy0, hy1⟩
  · have hv := path_vert u.2.toNat (by omega)
    have hh := path_horiz u.2 hy0 hy1 u.1.toNat (by omega)
    have hyeq : (u.2.toNat : ℤ) = u.2 := Int.toNat_of_nonneg hy0
    have hxeq : (u.1.toNat : ℤ) = u.1 := Int.toNat_of_nonneg hx0
    rw [hyeq] at hv; rw [hxeq] at hh
    exact hv.trans hh
  · have hv := path_vert u.2.toNat (by omega)
    have hh := path_horiz u.2 (by omega) (by omega) 10 (by omega)
    have hyeq : (u.2.toNat : ℤ) = u.2 := Int.toNat_of_nonneg (by omega)
    rw [hyeq] at hv
    have h10 : ((10 : ℕ) : ℤ) = 10 := rfl
    rw [h10] at hh
    have hstep : Step (10, u.2) u := by
      refine ⟨?_, ?_, Or.inl (Or.inl ?_)⟩
      · rw [mem_P_iff]; left; omega
      · rw [mem_P_iff]; right; omega
      · ext <;> omega
    exact (hv.trans hh).tail hstep

private lemma path_rev {x y : Cell} (h : Relation.ReflTransGen Step x y) :
    Relation.ReflTransGen Step y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, hb, hadj⟩
    exact Relation.ReflTransGen.head ⟨hb, ha, hadj.symm⟩ ih

private lemma hP_conn : Connected P := by
  refine ⟨⟨(0, 0), by rw [mem_P_iff]; left; omega⟩, ?_⟩
  intro u hu v hv
  exact (path_rev (path_from_origin u hu)).trans (path_from_origin v hv)

private def inPBool (u : Cell) : Bool :=
  decide ((0 ≤ u.1 ∧ u.1 ≤ 10 ∧ 0 ≤ u.2 ∧ u.2 ≤ 11) ∨ (u.1 = 11 ∧ 2 ≤ u.2 ∧ u.2 ≤ 8))

private def adjBool (u v : Cell) : Bool :=
  decide (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1) ∨ u = (v.1 + 1, v.2) ∨ u = (v.1, v.2 + 1))

private def validWitness (u v : Cell) (i j : Fin 23) : Bool :=
  inPBool u && inPBool v && adjBool u v && (col u == i) && (col v == j)

private lemma mk_pair {i j : Fin 23} (u v : Cell) (h : validWitness u v i j = true) :
    ∃ x ∈ P, ∃ y ∈ P, Adj x y ∧ col x = i ∧ col y = j := by
  simp only [validWitness, Bool.and_eq_true, inPBool, adjBool, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hu, hv⟩, hadj⟩, hcu⟩, hcv⟩
  refine ⟨u, (mem_P_iff u).mpr hu, v, (mem_P_iff v).mpr hv, ?_, hcu, hcv⟩
  rcases hadj with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private lemma hP_real : Realizes P col := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact absurd hij (by decide)
    · exact mk_pair (0, 3) (0, 4) rfl
    · exact mk_pair (4, 5) (5, 5) rfl
    · exact mk_pair (0, 3) (1, 3) rfl
    · exact mk_pair (2, 4) (2, 3) rfl
    · exact mk_pair (10, 5) (11, 5) rfl
    · exact mk_pair (0, 6) (0, 7) rfl
    · exact mk_pair (0, 3) (0, 2) rfl
    · exact mk_pair (0, 6) (1, 6) rfl
    · exact mk_pair (2, 4) (2, 5) rfl
    · exact mk_pair (10, 11) (9, 11) rfl
    · exact mk_pair (10, 0) (9, 0) rfl
    · exact mk_pair (0, 6) (0, 5) rfl
    · exact mk_pair (2, 4) (1, 4) rfl
    · exact mk_pair (4, 5) (3, 5) rfl
    · exact mk_pair (10, 5) (10, 6) rfl
    · exact mk_pair (4, 5) (4, 4) rfl
    · exact mk_pair (4, 5) (4, 6) rfl
    · exact mk_pair (10, 5) (10, 4) rfl
    · exact mk_pair (10, 11) (10, 10) rfl
    · exact mk_pair (10, 5) (9, 5) rfl
    · exact mk_pair (2, 4) (3, 4) rfl
    · exact mk_pair (10, 0) (10, 1) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (5, 6) (5, 5) rfl
    · exact mk_pair (5, 6) (5, 7) rfl
    · exact mk_pair (10, 3) (9, 3) rfl
    · exact mk_pair (9, 9) (8, 9) rfl
    · exact mk_pair (6, 8) (6, 7) rfl
    · exact mk_pair (6, 8) (7, 8) rfl
    · exact mk_pair (10, 3) (11, 3) rfl
    · exact mk_pair (2, 11) (2, 10) rfl
    · exact mk_pair (2, 11) (3, 11) rfl
    · exact mk_pair (6, 8) (6, 9) rfl
    · exact mk_pair (0, 4) (0, 5) rfl
    · exact mk_pair (0, 4) (1, 4) rfl
    · exact mk_pair (9, 9) (10, 9) rfl
    · exact mk_pair (10, 3) (10, 2) rfl
    · exact mk_pair (9, 9) (9, 8) rfl
    · exact mk_pair (5, 6) (4, 6) rfl
    · exact mk_pair (10, 3) (10, 4) rfl
    · exact mk_pair (2, 11) (1, 11) rfl
    · exact mk_pair (5, 6) (6, 6) rfl
    · exact mk_pair (9, 9) (9, 10) rfl
    · exact mk_pair (6, 8) (5, 8) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (7, 3) (7, 4) rfl
    · exact mk_pair (4, 9) (5, 9) rfl
    · exact mk_pair (1, 0) (2, 0) rfl
    · exact mk_pair (5, 0) (6, 0) rfl
    · exact mk_pair (5, 0) (5, 1) rfl
    · exact mk_pair (9, 7) (8, 7) rfl
    · exact mk_pair (7, 3) (8, 3) rfl
    · exact mk_pair (9, 7) (10, 7) rfl
    · exact mk_pair (5, 5) (6, 5) rfl
    · exact mk_pair (1, 0) (1, 1) rfl
    · exact mk_pair (4, 9) (4, 8) rfl
    · exact mk_pair (7, 3) (7, 2) rfl
    · exact mk_pair (7, 3) (6, 3) rfl
    · exact mk_pair (9, 7) (9, 8) rfl
    · exact mk_pair (5, 0) (4, 0) rfl
    · exact mk_pair (1, 0) (0, 0) rfl
    · exact mk_pair (9, 7) (9, 6) rfl
    · exact mk_pair (4, 9) (4, 10) rfl
    · exact mk_pair (4, 9) (3, 9) rfl
    · exact mk_pair (5, 5) (5, 4) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (1, 3) (2, 3) rfl
    · exact mk_pair (8, 0) (8, 1) rfl
    · exact mk_pair (5, 7) (6, 7) rfl
    · exact mk_pair (2, 7) (1, 7) rfl
    · exact mk_pair (4, 11) (5, 11) rfl
    · exact mk_pair (5, 7) (4, 7) rfl
    · exact mk_pair (4, 11) (3, 11) rfl
    · exact mk_pair (8, 0) (9, 0) rfl
    · exact mk_pair (2, 7) (3, 7) rfl
    · exact mk_pair (1, 3) (1, 4) rfl
    · exact mk_pair (1, 3) (1, 2) rfl
    · exact mk_pair (7, 4) (8, 4) rfl
    · exact mk_pair (8, 0) (7, 0) rfl
    · exact mk_pair (2, 7) (2, 8) rfl
    · exact mk_pair (7, 4) (6, 4) rfl
    · exact mk_pair (7, 4) (7, 5) rfl
    · exact mk_pair (4, 11) (4, 10) rfl
    · exact mk_pair (2, 7) (2, 6) rfl
    · exact mk_pair (5, 7) (5, 8) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (5, 9) (5, 10) rfl
    · exact mk_pair (9, 3) (9, 2) rfl
    · exact mk_pair (5, 2) (5, 1) rfl
    · exact mk_pair (11, 2) (11, 3) rfl
    · exact mk_pair (9, 3) (8, 3) rfl
    · exact mk_pair (7, 6) (8, 6) rfl
    · exact mk_pair (5, 9) (6, 9) rfl
    · exact mk_pair (9, 3) (9, 4) rfl
    · exact mk_pair (2, 3) (3, 3) rfl
    · exact mk_pair (5, 2) (5, 3) rfl
    · exact mk_pair (11, 2) (10, 2) rfl
    · exact mk_pair (2, 3) (2, 2) rfl
    · exact mk_pair (5, 2) (6, 2) rfl
    · exact mk_pair (7, 6) (7, 7) rfl
    · exact mk_pair (7, 6) (7, 5) rfl
    · exact mk_pair (7, 6) (6, 6) rfl
    · exact mk_pair (5, 2) (4, 2) rfl
    · exact mk_pair (5, 9) (5, 8) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (5, 10) (6, 10) rfl
    · exact mk_pair (11, 5) (11, 6) rfl
    · exact mk_pair (5, 10) (5, 11) rfl
    · exact mk_pair (8, 1) (9, 1) rfl
    · exact mk_pair (8, 1) (8, 2) rfl
    · exact mk_pair (8, 9) (8, 8) rfl
    · exact mk_pair (2, 0) (3, 0) rfl
    · exact mk_pair (4, 3) (3, 3) rfl
    · exact mk_pair (4, 3) (5, 3) rfl
    · exact mk_pair (8, 9) (8, 10) rfl
    · exact mk_pair (4, 3) (4, 4) rfl
    · exact mk_pair (11, 5) (11, 4) rfl
    · exact mk_pair (8, 1) (7, 1) rfl
    · exact mk_pair (2, 0) (2, 1) rfl
    · exact mk_pair (5, 10) (4, 10) rfl
    · exact mk_pair (4, 3) (4, 2) rfl
    · exact mk_pair (8, 9) (7, 9) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (0, 7) (1, 7) rfl
    · exact mk_pair (6, 10) (7, 10) rfl
    · exact mk_pair (9, 2) (9, 1) rfl
    · exact mk_pair (9, 2) (8, 2) rfl
    · exact mk_pair (6, 10) (6, 9) rfl
    · exact mk_pair (3, 6) (3, 7) rfl
    · exact mk_pair (6, 10) (6, 11) rfl
    · exact mk_pair (3, 6) (3, 5) rfl
    · exact mk_pair (9, 2) (10, 2) rfl
    · exact mk_pair (6, 0) (7, 0) rfl
    · exact mk_pair (3, 6) (4, 6) rfl
    · exact mk_pair (6, 7) (7, 7) rfl
    · exact mk_pair (6, 0) (6, 1) rfl
    · exact mk_pair (6, 7) (6, 6) rfl
    · exact mk_pair (3, 6) (2, 6) rfl
    · exact mk_pair (0, 7) (0, 8) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (1, 7) (1, 6) rfl
    · exact mk_pair (2, 9) (2, 10) rfl
    · exact mk_pair (1, 7) (1, 8) rfl
    · exact mk_pair (7, 8) (8, 8) rfl
    · exact mk_pair (2, 9) (1, 9) rfl
    · exact mk_pair (0, 2) (0, 1) rfl
    · exact mk_pair (0, 2) (1, 2) rfl
    · exact mk_pair (11, 6) (10, 6) rfl
    · exact mk_pair (11, 6) (11, 7) rfl
    · exact mk_pair (2, 9) (2, 8) rfl
    · exact mk_pair (7, 8) (7, 7) rfl
    · exact mk_pair (5, 1) (6, 1) rfl
    · exact mk_pair (5, 1) (4, 1) rfl
    · exact mk_pair (2, 9) (3, 9) rfl
    · exact mk_pair (7, 8) (7, 9) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (1, 10) (2, 10) rfl
    · exact mk_pair (8, 7) (8, 6) rfl
    · exact mk_pair (8, 7) (8, 8) rfl
    · exact mk_pair (1, 10) (1, 9) rfl
    · exact mk_pair (5, 11) (6, 11) rfl
    · exact mk_pair (7, 10) (7, 11) rfl
    · exact mk_pair (7, 10) (8, 10) rfl
    · exact mk_pair (1, 6) (1, 5) rfl
    · exact mk_pair (11, 3) (11, 4) rfl
    · exact mk_pair (8, 7) (7, 7) rfl
    · exact mk_pair (1, 10) (1, 11) rfl
    · exact mk_pair (1, 10) (0, 10) rfl
    · exact mk_pair (1, 6) (2, 6) rfl
    · exact mk_pair (7, 10) (7, 9) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (8, 3) (8, 2) rfl
    · exact mk_pair (9, 1) (9, 0) rfl
    · exact mk_pair (4, 7) (3, 7) rfl
    · exact mk_pair (4, 7) (4, 8) rfl
    · exact mk_pair (2, 5) (3, 5) rfl
    · exact mk_pair (8, 3) (8, 4) rfl
    · exact mk_pair (2, 5) (1, 5) rfl
    · exact mk_pair (4, 7) (4, 6) rfl
    · exact mk_pair (2, 10) (3, 10) rfl
    · exact mk_pair (0, 11) (1, 11) rfl
    · exact mk_pair (0, 11) (0, 10) rfl
    · exact mk_pair (2, 5) (2, 6) rfl
    · exact mk_pair (9, 1) (10, 1) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (9, 11) (8, 11) rfl
    · exact mk_pair (1, 8) (1, 9) rfl
    · exact mk_pair (8, 6) (8, 5) rfl
    · exact mk_pair (8, 2) (7, 2) rfl
    · exact mk_pair (10, 7) (10, 6) rfl
    · exact mk_pair (10, 7) (11, 7) rfl
    · exact mk_pair (1, 8) (2, 8) rfl
    · exact mk_pair (3, 11) (3, 10) rfl
    · exact mk_pair (8, 6) (9, 6) rfl
    · exact mk_pair (10, 7) (10, 8) rfl
    · exact mk_pair (9, 11) (9, 10) rfl
    · exact mk_pair (1, 8) (0, 8) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (3, 8) (3, 7) rfl
    · exact mk_pair (3, 8) (4, 8) rfl
    · exact mk_pair (8, 11) (7, 11) rfl
    · exact mk_pair (8, 11) (8, 10) rfl
    · exact mk_pair (8, 8) (9, 8) rfl
    · exact mk_pair (3, 8) (2, 8) rfl
    · exact mk_pair (6, 5) (6, 4) rfl
    · exact mk_pair (6, 5) (7, 5) rfl
    · exact mk_pair (6, 5) (6, 6) rfl
    · exact mk_pair (3, 8) (3, 9) rfl
    · exact mk_pair (6, 9) (7, 9) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (1, 1) (0, 1) rfl
    · exact mk_pair (1, 1) (1, 2) rfl
    · exact mk_pair (9, 4) (8, 4) rfl
    · exact mk_pair (0, 5) (1, 5) rfl
    · exact mk_pair (3, 0) (4, 0) rfl
    · exact mk_pair (9, 4) (10, 4) rfl
    · exact mk_pair (1, 1) (2, 1) rfl
    · exact mk_pair (9, 4) (9, 5) rfl
    · exact mk_pair (1, 9) (0, 9) rfl
    · exact mk_pair (3, 0) (3, 1) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (6, 11) (7, 11) rfl
    · exact mk_pair (8, 5) (8, 4) rfl
    · exact mk_pair (1, 4) (1, 5) rfl
    · exact mk_pair (3, 3) (3, 2) rfl
    · exact mk_pair (0, 1) (0, 0) rfl
    · exact mk_pair (8, 5) (7, 5) rfl
    · exact mk_pair (8, 5) (9, 5) rfl
    · exact mk_pair (3, 3) (3, 4) rfl
    · exact mk_pair (4, 8) (5, 8) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (5, 3) (6, 3) rfl
    · exact mk_pair (1, 2) (2, 2) rfl
    · exact mk_pair (7, 2) (6, 2) rfl
    · exact mk_pair (7, 2) (7, 1) rfl
    · exact mk_pair (10, 9) (10, 10) rfl
    · exact mk_pair (10, 9) (10, 8) rfl
    · exact mk_pair (3, 5) (3, 4) rfl
    · exact mk_pair (5, 3) (5, 4) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (11, 8) (11, 7) rfl
    · exact mk_pair (6, 3) (6, 2) rfl
    · exact mk_pair (6, 3) (6, 4) rfl
    · exact mk_pair (10, 6) (9, 6) rfl
    · exact mk_pair (11, 8) (10, 8) rfl
    · exact mk_pair (8, 10) (9, 10) rfl
    · exact mk_pair (10, 2) (10, 1) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (2, 2) (3, 2) rfl
    · exact mk_pair (7, 0) (7, 1) rfl
    · exact mk_pair (2, 2) (2, 1) rfl
    · exact mk_pair (9, 8) (10, 8) rfl
    · exact mk_pair (4, 4) (3, 4) rfl
    · exact mk_pair (4, 4) (5, 4) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (11, 4) (10, 4) rfl
    · exact mk_pair (6, 2) (6, 1) rfl
    · exact mk_pair (4, 0) (4, 1) rfl
    · exact mk_pair (3, 2) (4, 2) rfl
    · exact mk_pair (3, 2) (3, 1) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (7, 1) (6, 1) rfl
    · exact mk_pair (3, 10) (4, 10) rfl
    · exact mk_pair (3, 10) (3, 9) rfl
    · exact mk_pair (6, 4) (5, 4) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (9, 6) (9, 5) rfl
    · exact mk_pair (10, 10) (9, 10) rfl
    · exact mk_pair (2, 1) (3, 1) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (0, 10) (0, 9) rfl
    · exact mk_pair (4, 1) (3, 1) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact mk_pair (0, 9) (0, 8) rfl
  · fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

/-- Lower bound: any connected polyomino realizing all 253 color pairs has at least 139 cells. -/
private lemma lower_bound (Q : Finset Cell) (c : Cell → Fin 23)
    (_hconn : Connected Q) (hreal : Realizes Q c) :
    139 ≤ Q.card := by
  classical
  let E : Finset (Cell × Cell) := (Q ×ˢ Q).filter (fun e => Forward e.1 e.2)
  let Eh : Finset (Cell × Cell) := E.filter (fun e => e.2 = (e.1.1 + 1, e.1.2))
  let Ev : Finset (Cell × Cell) := E.filter (fun e => e.2 = (e.1.1, e.1.2 + 1))
  let pairs : Finset (Fin 23 × Fin 23) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  have hpairs : pairs.card = 253 := by
    let pairs' : Finset (Fin 23 × Fin 23) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint pairs pairs' := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : pairs ∪ pairs' = (Finset.univ : Finset (Fin 23)).offDiag := by
      ext ⟨a, b⟩
      simp only [pairs, pairs', Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, Finset.mem_offDiag]
      exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => lt_or_gt_of_ne h⟩
    have hcard_eq : pairs.card = pairs'.card := by
      have himg : pairs' = pairs.image Prod.swap := by
        ext ⟨a, b⟩
        simp only [pairs, pairs', Finset.mem_image, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        exact ⟨fun h => ⟨b, a, h, rfl, rfl⟩, fun ⟨_, _, h, rfl, rfl⟩ => h⟩
      rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]
    have htot : pairs.card + pairs'.card = 23 * 23 - 23 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card, Finset.card_fin]
    omega
  let φ : Cell × Cell → Fin 23 × Fin 23 :=
    fun e => if c e.1 ≤ c e.2 then (c e.1, c e.2) else (c e.2, c e.1)
  have hsub : pairs ⊆ E.image φ := by
    intro ⟨i, j⟩ hp
    have hij : i < j := (Finset.mem_filter.mp hp).2
    rcases hreal i j hij with ⟨u, hu, v, hv, hadj, hcu, hcv⟩
    rw [Finset.mem_image]
    rcases hadj with hfv | hfu
    · refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hfv⟩, ?_⟩
      simp [φ, hcu, hcv, le_of_lt hij]
    · refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hfu⟩, ?_⟩
      simp [φ, hcu, hcv, not_le_of_gt hij]
  have hE_ge : 253 ≤ E.card :=
    hpairs ▸ (Finset.card_le_card hsub).trans Finset.card_image_le
  have hE_le : E.card ≤ Eh.card + Ev.card := by
    have : E ⊆ Eh ∪ Ev := by
      intro e he
      have hf : Forward e.1 e.2 := (Finset.mem_filter.mp he).2
      rw [Finset.mem_union]
      rcases hf with h | h
      · left; exact Finset.mem_filter.mpr ⟨he, h⟩
      · right; exact Finset.mem_filter.mpr ⟨he, h⟩
    exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  let X : Finset ℤ := Q.image Prod.fst
  let Y : Finset ℤ := Q.image Prod.snd
  have hQ_le_XY : Q.card ≤ X.card * Y.card := by
    calc Q.card ≤ (X ×ˢ Y).card := Finset.card_le_card (fun u hu =>
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩)
      _ = X.card * Y.card := Finset.card_product X Y
  let BR : Finset Cell := Q.filter (fun u => (u.1 + 1, u.2) ∉ Q)
  let IR : Finset Cell := Q.filter (fun u => (u.1 + 1, u.2) ∈ Q)
  have hEh_eq : Eh.card = IR.card := by
    have heq : Eh = IR.image (fun u => (u, (u.1 + 1, u.2))) := by
      ext ⟨u, v⟩
      constructor
      · intro h
        have h1 := Finset.mem_filter.mp h
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_product.mp h2.1
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨h3.1, ?_⟩, ?_⟩
        · exact h1.2 ▸ h3.2
        · exact Prod.ext rfl h1.2.symm
      · intro h
        rcases Finset.mem_image.mp h with ⟨w, hw, heq⟩
        have hw' := Finset.mem_filter.mp hw
        cases heq
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw'.1, hw'.2⟩, Or.inl rfl⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  have hIR_BR : IR.card + BR.card = Q.card := by
    simpa [IR, BR] using Finset.card_filter_add_card_filter_not (s := Q) (p := fun u => (u.1 + 1, u.2) ∈ Q)
  have hY_le_BR : Y.card ≤ BR.card := by
    have hsubY : Y ⊆ BR.image Prod.snd := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨u0, hu0, rfl⟩
      let row := (Q.filter (fun u => u.2 = u0.2)).image Prod.fst
      have hne : row.Nonempty := ⟨u0.1, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu0, rfl⟩)⟩
      let mx := row.max' hne
      have hmx_mem : mx ∈ row := Finset.max'_mem row hne
      rcases Finset.mem_image.mp hmx_mem with ⟨u, hu_filt, hux⟩
      have huQ : u ∈ Q := (Finset.mem_filter.mp hu_filt).1
      have huy : u.2 = u0.2 := (Finset.mem_filter.mp hu_filt).2
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huQ, ?_⟩, huy⟩
      intro hnext
      have : u.1 + 1 ∈ row := Finset.mem_image.mpr ⟨(u.1 + 1, u.2), Finset.mem_filter.mpr ⟨hnext, huy⟩, rfl⟩
      have hle : u.1 + 1 ≤ mx := Finset.le_max' row (u.1 + 1) this
      omega
    exact (Finset.card_le_card hsubY).trans Finset.card_image_le
  let BU : Finset Cell := Q.filter (fun u => (u.1, u.2 + 1) ∉ Q)
  let IU : Finset Cell := Q.filter (fun u => (u.1, u.2 + 1) ∈ Q)
  have hEv_eq : Ev.card = IU.card := by
    have heq : Ev = IU.image (fun u => (u, (u.1, u.2 + 1))) := by
      ext ⟨u, v⟩
      constructor
      · intro h
        have h1 := Finset.mem_filter.mp h
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_product.mp h2.1
        refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨h3.1, ?_⟩, ?_⟩
        · exact h1.2 ▸ h3.2
        · exact Prod.ext rfl h1.2.symm
      · intro h
        rcases Finset.mem_image.mp h with ⟨w, hw, heq⟩
        have hw' := Finset.mem_filter.mp hw
        cases heq
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw'.1, hw'.2⟩, Or.inr rfl⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  have hIU_BU : IU.card + BU.card = Q.card := by
    simpa [IU, BU] using Finset.card_filter_add_card_filter_not (s := Q) (p := fun u => (u.1, u.2 + 1) ∈ Q)
  have hX_le_BU : X.card ≤ BU.card := by
    have hsubX : X ⊆ BU.image Prod.fst := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u0, hu0, rfl⟩
      let colS := (Q.filter (fun u => u.1 = u0.1)).image Prod.snd
      have hne : colS.Nonempty := ⟨u0.2, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu0, rfl⟩)⟩
      let my := colS.max' hne
      have hmy_mem : my ∈ colS := Finset.max'_mem colS hne
      rcases Finset.mem_image.mp hmy_mem with ⟨u, hu_filt, huy⟩
      have huQ : u ∈ Q := (Finset.mem_filter.mp hu_filt).1
      have hux : u.1 = u0.1 := (Finset.mem_filter.mp hu_filt).2
      refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huQ, ?_⟩, hux⟩
      intro hnext
      have : u.2 + 1 ∈ colS := Finset.mem_image.mpr ⟨(u.1, u.2 + 1), Finset.mem_filter.mpr ⟨hnext, hux⟩, rfl⟩
      have hle : u.2 + 1 ≤ my := Finset.le_max' colS (u.2 + 1) this
      omega
    exact (Finset.card_le_card hsubX).trans Finset.card_image_le
  have hsum : 253 + X.card + Y.card ≤ 2 * Q.card := by omega
  by_contra hlt
  push Not at hlt
  have hQ138 : Q.card ≤ 138 := by omega
  have h1 : 4 * (X.card * Y.card) ≤ (X.card + Y.card) ^ 2 := by
    nlinarith [sq_nonneg ((X.card : ℤ) - Y.card)]
  have h2 : 4 * Q.card ≤ (X.card + Y.card) ^ 2 := by omega
  have h3 : X.card + Y.card ≤ 2 * Q.card - 253 := by omega
  have h4 : 127 ≤ Q.card := by omega
  have h5 : (X.card + Y.card) ^ 2 ≤ (2 * Q.card - 253) ^ 2 := Nat.pow_le_pow_left h3 2
  have h6 : 4 * Q.card ≤ (2 * Q.card - 253) ^ 2 := h2.trans h5
  interval_cases hQ : Q.card <;> norm_num at h6

end Poly23Proof

theorem OMA.solution : type_of% @OMA.S_smallest_polyomino_with_all_colour_contacts.main :=
  ⟨⟨Poly23Proof.P, Poly23Proof.col, Poly23Proof.hP_card, Poly23Proof.hP_conn, Poly23Proof.hP_real⟩,
   Poly23Proof.lower_bound⟩
