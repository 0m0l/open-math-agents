import OMAStatements.S_mo_360945
import Mathlib

open OMA.S_mo_360945 Polynomial

abbrev q0 := Option (ZMod 31)

/-- Zech logarithms of `F_32 = F_2[α]/(α^5 + α^2 + 1)`: `α^k + 1 = α^(q1 k)` for `k ≠ 0`. -/
def q1 (k : ZMod 31) : ZMod 31 :=
  (![0, 18, 5, 29, 10, 2, 27, 22, 20, 16, 4, 19, 23, 14, 13, 24, 9, 30, 1, 11, 8, 25, 7, 12, 15,
    21, 28, 6, 26, 3, 17] : Fin 31 → ZMod 31) k

/-- Addition in `F_32`, with `none = 0` and `some k = α^k`. -/
def q2 : q0 → q0 → q0
  | none, y => y
  | some i, none => some i
  | some i, some j => if i = j then none else some (i + q1 (j - i))

/-- Multiplication in `F_32`. -/
def q3 : q0 → q0 → q0
  | some i, some j => some (i + j)
  | _, _ => none

theorem q4 : ∀ y z : q0, q2 (q2 (some 0) y) z = q2 (some 0) (q2 y z) := by
  decide +kernel

theorem q5 : ∀ x y : q0, q2 x y = q2 y x := by
  decide +kernel

theorem q6 (k : ZMod 31) (x y : q0) :
    q3 (some k) (q2 x y) = q2 (q3 (some k) x) (q3 (some k) y) := by
  rcases x with _ | i <;> rcases y with _ | j
  · rfl
  · rfl
  · rfl
  · by_cases h : i = j
    · subst h; simp [q2, q3]
    · have h' : k + i ≠ k + j := fun e => h (add_left_cancel e)
      simp only [q2, q3, if_neg h, if_neg h']
      rw [show k + j - (k + i) = j - i by ring]
      congr 1
      ring

theorem q7 (i : ZMod 31) (y : q0) : q3 (some i) (q3 (some (-i)) y) = y := by
  rcases y with _ | j
  · rfl
  · simp only [q3, Option.some.injEq]; ring

theorem q8 (i : ZMod 31) (y z : q0) :
    q2 (q2 (q3 (some i) (some 0)) (q3 (some i) y)) (q3 (some i) z) =
      q2 (q3 (some i) (some 0)) (q2 (q3 (some i) y) (q3 (some i) z)) := by
  rw [← q6, ← q6, ← q6, ← q6, q4]

theorem q9 (x y z : q0) : q2 (q2 x y) z = q2 x (q2 y z) := by
  rcases x with _ | i
  · rfl
  · have h := q8 i (q3 (some (-i)) y) (q3 (some (-i)) z)
    rw [q7, q7, show q3 (some i) (some 0) = some i by simp [q3]] at h
    exact h

theorem q10 (x : q0) : q2 x none = x := by rcases x with _ | i <;> rfl

theorem q11 (x : q0) : q2 x x = none := by
  rcases x with _ | i
  · rfl
  · simp [q2]

theorem q12 (a b : q0) : q3 a b = q3 b a := by
  rcases a with _ | i <;> rcases b with _ | j <;> first | rfl | simp [q3, add_comm]

theorem q13 (a b c : q0) : q3 (q3 a b) c = q3 a (q3 b c) := by
  rcases a with _ | i <;> rcases b with _ | j <;> rcases c with _ | k <;>
    first | rfl | simp [q3, add_assoc]

theorem q14 (x : q0) : q3 x (some 0) = x := by
  rcases x with _ | i <;> first | rfl | simp [q3]

theorem q15 (x : q0) : q3 (some 0) x = x := by
  rcases x with _ | i <;> first | rfl | simp [q3]

theorem q16 (x : q0) : q3 x none = none := by rcases x with _ | i <;> rfl

theorem q17 (a b c : q0) : q3 a (q2 b c) = q2 (q3 a b) (q3 a c) := by
  rcases a with _ | k
  · rfl
  · exact q6 k b c

theorem q18 (a b c : q0) : q3 (q2 a b) c = q2 (q3 a c) (q3 b c) := by
  rw [q12, q17, q12 c a, q12 c b]

/-- The ring structure of `F_32`. -/
def q19 : CommRing q0 :=
  letI : Zero q0 := ⟨none⟩
  letI : Add q0 := ⟨q2⟩
  letI : Neg q0 := ⟨id⟩
  letI : Mul q0 := ⟨q3⟩
  letI : One q0 := ⟨some 0⟩
  { add := q2
    add_assoc := q9
    zero := none
    zero_add := fun _ => rfl
    add_zero := q10
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg := id
    neg_add_cancel := q11
    add_comm := q5
    mul := q3
    left_distrib := q17
    right_distrib := q18
    zero_mul := fun _ => rfl
    mul_zero := q16
    mul_assoc := q13
    one := some 0
    one_mul := q15
    mul_one := q14
    mul_comm := q12 }

theorem q20 : ∀ a ∈ ({some 0, some 19, some 11} : Finset q0), ∀ x : q0,
    q2 (q2 (q3 x x) (q3 a x)) (some 0) ≠ none := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360945.main) := by
  intro h
  letI : CommRing q0 := q19
  have hF : IsField q0 := by
    refine ⟨⟨none, some 0, by simp⟩, fun a b => mul_comm a b, fun {a} ha => ?_⟩
    rcases a with _ | i
    · exact absurd rfl ha
    · exact ⟨some (-i), by show q3 (some i) (some (-i)) = some 0; simp [q3]⟩
  letI : Field q0 := hF.toField
  have hcard : Fintype.card q0 = 2 ^ 5 := by simp
  have hne : (some 0 : q0) ^ 2 ≠ some 19 := by
    rw [pow_two]
    show q3 (some 0) (some 0) ≠ some 19
    decide
  obtain ⟨k, -, hk⟩ := h 5 (by norm_num) q0 hcard (some 0) (some 19) hne
  apply hk
  have key : ∀ n, seq (some 0 : q0) (some 19) (3 * n) = some 0 ∧
      seq (some 0 : q0) (some 19) (3 * n + 1) = some 19 ∧
      seq (some 0 : q0) (some 19) (3 * n + 2) = some 11 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, by rw [show 3 * 0 + 2 = 0 + 2 by rfl, seq]; rfl⟩
    | succ n ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have e0 : seq (some 0 : q0) (some 19) (3 * (n + 1)) = some 0 := by
        rw [show 3 * (n + 1) = (3 * n + 1) + 2 by ring, seq, h2, h1]
        show q2 (q3 (some 0) (some 11)) (some 19) = some 0
        decide
      have e1 : seq (some 0 : q0) (some 19) (3 * (n + 1) + 1) = some 19 := by
        rw [show 3 * (n + 1) + 1 = (3 * n + 2) + 2 by ring, seq,
          show 3 * n + 2 + 1 = 3 * (n + 1) by ring, e0, h2]
        show q2 (q3 (some 0) (some 0)) (some 11) = some 19
        decide
      have e2 : seq (some 0 : q0) (some 19) (3 * (n + 1) + 2) = some 11 := by
        rw [seq, e1, e0]
        show q2 (q3 (some 0) (some 19)) (some 0) = some 11
        decide
      exact ⟨e0, e1, e2⟩
  have hseq : seq (some 0 : q0) (some 19) k ∈ ({some 0, some 19, some 11} : Finset q0) := by
    have hk3 : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
    have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> rw [hk3, hr]
    · rw [add_zero, (key _).1]; simp
    · rw [(key _).2.1]; simp
    · rw [(key _).2.2]; simp
  have hirr : ∀ a ∈ ({some 0, some 19, some 11} : Finset q0),
      Irreducible (X ^ 2 + C a * X + 1 : q0[X]) := by
    intro a ha
    have hp : (X ^ 2 + C a * X + 1 : q0[X]) = C 1 * X ^ 2 + C a * X + C 1 := by simp
    have hdeg : (X ^ 2 + C a * X + 1 : q0[X]).natDegree = 2 := by
      rw [hp]; exact natDegree_quadratic one_ne_zero
    have hp0 : (X ^ 2 + C a * X + 1 : q0[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hdeg; exact absurd hdeg (by norm_num)
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    refine Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => ?_
    rw [mem_roots hp0, IsRoot.def] at hx
    have hx' : x ^ 2 + a * x + 1 = 0 := by simpa using hx
    rw [pow_two] at hx'
    exact q20 a ha x hx'
  exact hirr _ hseq
