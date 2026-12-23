import OMAReductions.R_oeis_a360931_R1_H2_R1
import Mathlib

-- Step oeis-a360931.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a360931.R1.H2.R1
-- The terms a(3), ..., a(68) are listed; for each listed term a kernel check confirms that it lies in the set
-- whose infimum defines `next` and that no smaller number does. Induction along the list identifies
-- `terms n`, and then a 10 = 10, a 16 = 16, a 42 = 42, a 52 = 52, a 66 = 66 are read off.

namespace A360931Aux

/-- The membership test of the set in `next l`. -/
def Pb (l : List ℕ) (m : ℕ) : Bool :=
  decide (1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0))

/-- `v` is in the set and no smaller number is. -/
def GoodAt (l : List ℕ) (v : ℕ) : Bool :=
  Pb l v && (List.range v).all (fun m => !Pb l m)

/-- Check a list `pre` (oldest first) of successive terms following `rest` (newest first). -/
def chk : List ℕ → List ℕ → Bool
  | [], _ => true
  | v :: vs, rest => GoodAt rest v && chk vs (v :: rest)

/-- The terms a(3), ..., a(68). -/
def P : List ℕ :=
  [5, 8, 13, 7, 20, 6, 4, 10, 12, 14, 11, 9, 31, 16, 47, 15, 62,
    17, 19, 36, 55, 21, 26, 23, 25, 48, 18, 22, 24, 28, 30, 32, 27, 29,
    35, 64, 34, 38, 40, 42, 37, 33, 70, 43, 39, 82, 46, 44, 50, 52, 54,
    41, 45, 86, 51, 49, 58, 65, 53, 63, 116, 56, 60, 66, 57, 59]

lemma next_eq (l : List ℕ) (v : ℕ) (h : GoodAt l v = true) : OMA.S_oeis_a360931.next l = v := by
  unfold GoodAt at h
  rw [Bool.and_eq_true] at h
  have hv : 1 < v ∧ v ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((v : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0) :=
    of_decide_eq_true h.1
  have hmin : ∀ m, m < v →
      ¬ (1 < m ∧ m ∉ l ∧ 1 < Nat.gcd (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ))) (l.getD 1 0)) := by
    intro m hm hP
    have h2 := (List.all_eq_true.mp h.2) m (List.mem_range.mpr hm)
    have h3 : Pb l m = true := decide_eq_true hP
    rw [h3] at h2
    exact absurd h2 (by decide)
  unfold OMA.S_oeis_a360931.next
  apply le_antisymm
  · exact Nat.sInf_le hv
  · apply le_csInf ⟨v, hv⟩
    intro m hm
    by_contra hlt
    push_neg at hlt
    exact hmin m hlt hm

lemma key : ∀ (pre rest : List ℕ) (k : ℕ), OMA.S_oeis_a360931.terms k = rest → chk pre rest = true →
    OMA.S_oeis_a360931.terms (k + pre.length) = pre.reverse ++ rest := by
  intro pre
  induction pre with
  | nil =>
    intro rest k h _
    simpa using h
  | cons v vs ih =>
    intro rest k h hc
    simp only [chk, Bool.and_eq_true] at hc
    have hn : OMA.S_oeis_a360931.terms (k + 1) = v :: rest := by
      show OMA.S_oeis_a360931.next (OMA.S_oeis_a360931.terms k) :: OMA.S_oeis_a360931.terms k = v :: rest
      rw [h, next_eq rest v hc.1]
    have h' := ih (v :: rest) (k + 1) hn hc.2
    rw [show k + (v :: vs).length = k + 1 + vs.length by simp only [List.length_cons]; omega, h']
    simp

lemma fix (n : ℕ) (h1 : 1 ≤ n) (hc : chk (P.take n) [3, 2] = true) (hlen : (P.take n).length = n)
    (hv : ((P.take n).reverse ++ [3, 2]).reverse.getD (n - 1) 0 = n) :
    n ∈ {n | 1 ≤ n ∧ OMA.S_oeis_a360931.a n = n} := by
  have ht := key (P.take n) [3, 2] 0 rfl hc
  rw [hlen, Nat.zero_add] at ht
  refine ⟨h1, ?_⟩
  show (OMA.S_oeis_a360931.terms n).reverse.getD (n - 1) 0 = n
  rw [ht]
  exact hv

end A360931Aux

theorem OMA.solution : OMA.R_oeis_a360931_R1_H2_R1.H2 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact A360931Aux.fix 10 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A360931Aux.fix 16 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A360931Aux.fix 42 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A360931Aux.fix 52 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact A360931Aux.fix 66 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
