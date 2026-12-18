import OMAStatements.S_oeis_a083462
import Mathlib

namespace OMA.R_oeis_a083462_R1

open OMA.S_oeis_a083462

private def Used (n e : ℕ) : Prop :=
  ∃ x ∈ seqRev n, x.map Prod.snd = some e

private def candidates (n : ℕ) : Set ℕ :=
  {j | isPalindrome (n + 1 + 2 ^ j) ∧
    ∀ x ∈ seqRev n, x.map Prod.snd ≠ some j}

private theorem used_succ {n e : ℕ} : Used n e → Used (n + 1) e := by
  classical
  rintro ⟨x, hx, found⟩
  refine ⟨x, ?_, found⟩
  let S := candidates n
  change x ∈ (if S.Nonempty then some (n + 1 + 2 ^ sInf S, sInf S) else none) :: seqRev n
  exact List.mem_cons_of_mem _ hx

private theorem used_later {m n e : ℕ} (h : m ≤ n) (u : Used m e) : Used n e := by
  induction n, h using Nat.le_induction with
  | base => exact u
  | succ _ _ ih => exact used_succ ih

private theorem used_zero : Used 0 0 := by
  have pal : isPalindrome (2 ^ (0 : ℕ)) := by
    change (Nat.digits 10 1).reverse = Nat.digits 10 1
    decide +kernel
  classical
  let S : Set ℕ := {e | isPalindrome (2 ^ e)}
  have z : 0 ∈ S := pal
  have hS : S.Nonempty := ⟨0, z⟩
  have least : sInf S = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le z)
  refine ⟨some (1, 0), ?_, rfl⟩
  change some (1, 0) ∈ [if S.Nonempty then some (2 ^ sInf S, sInf S) else none]
  rw [if_pos hS, least]
  simp

private theorem force_used {n e : ℕ} (pal : isPalindrome (n + 1 + 2 ^ e))
    (earlier : ∀ j < e, isPalindrome (n + 1 + 2 ^ j) → Used n j) :
    Used (n + 1) e := by
  classical
  by_cases already : Used n e
  · exact used_succ already
  let S := candidates n
  have he : e ∈ S := ⟨pal, fun x hx heq => already ⟨x, hx, heq⟩⟩
  have hS : S.Nonempty := ⟨e, he⟩
  have least : sInf S = e := by
    apply le_antisymm (Nat.sInf_le he)
    by_contra! lower
    have h := Nat.sInf_mem hS
    obtain ⟨x, hx, heq⟩ := earlier _ lower h.1
    exact h.2 x hx heq
  refine ⟨some (n + 1 + 2 ^ e, e), ?_, rfl⟩
  change some (n + 1 + 2 ^ e, e) ∈
    (if S.Nonempty then some (n + 1 + 2 ^ sInf S, sInf S) else none) :: seqRev n
  rw [if_pos hS, least]
  exact List.mem_cons_self

private theorem positive_has_fresh {n : ℕ} (h : 0 < a (n + 1)) :
    ∃ e, isPalindrome (n + 1 + 2 ^ e) ∧ ¬ Used n e := by
  classical
  let S := candidates n
  by_cases hS : S.Nonempty
  · obtain ⟨e, he⟩ := hS
    exact ⟨e, he.1, fun ⟨x, hx, eq⟩ => he.2 x hx eq⟩
  · have value : a (n + 1) = 0 := by
      change (match ((if S.Nonempty then some (n + 1 + 2 ^ sInf S, sInf S) else none)
          :: seqRev n).headD none with
        | some (k, _) => k
        | none => 0) = 0
      simp [hS]
    omega

private def mirror (m : ℕ) : Bool :=
  decide ((Nat.digits 10 m).reverse = Nat.digits 10 m)

private theorem mirror_iff (m : ℕ) : mirror m = true ↔ isPalindrome m := by
  simp [mirror, isPalindrome]

/-- A time by which the exponent has been used. The sentinel lies beyond the question's range. -/
private def booked (e : ℕ) : ℕ :=
  ([0, 1, 2, 3, 6, 12, 13, 23, 16, 33, 87, 64, 18, 36, 77, 55,
    20, 59, 118, 137, 825, 750, 610, 230, 545] : List ℕ).getD e 1001

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem booked_data : ∀ e : Fin 33, booked e.val ≤ 1000 →
    (booked e.val = 0 → e.val = 0) ∧
    mirror (booked e.val + 2 ^ e.val) = true ∧
    (∀ j : Fin 33, j.val < e.val →
      mirror (booked e.val + 2 ^ j.val) = true → booked j.val < booked e.val) := by
  decide +kernel

private theorem booked_is_used (e : ℕ) (he : e < 33) (ht : booked e ≤ 1000) :
    Used (booked e) e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    have data := booked_data ⟨e, he⟩ ht
    have pal := (mirror_iff _).mp data.2.1
    by_cases hz : booked e = 0
    · have he0 : e = 0 := data.1 hz
      subst e
      exact used_zero
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [hm] at pal ⊢
      apply force_used pal
      intro j hj hp
      have hj33 : j < 33 := hj.trans he
      have hind : booked j < booked e := data.2.2 ⟨j, hj33⟩ hj
        ((mirror_iff _).mpr (by simpa only [hm] using hp))
      have ju := ih j hj hj33 (by omega)
      exact used_later (by omega) ju

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem bounded_pairs : ∀ (e : Fin 33) (n : Fin 1001),
    n.val ∉ knownPositives → mirror (n.val + 2 ^ e.val) = true →
    booked e.val < n.val := by
  intro e
  fin_cases e <;> decide +kernel

/-- Large even exponents, which are squares, cannot supply an unlisted index. -/
def H1 : Prop :=
  ∀ e n : ℕ, 33 ≤ e → Even e → n ≤ 1000 → n ∉ knownPositives →
    ¬ isPalindrome (n + 2 ^ e)

/-- The corresponding assertion for twice a square. -/
def H2 : Prop :=
  ∀ e n : ℕ, 33 ≤ e → Odd e → n ≤ 1000 → n ∉ knownPositives →
    ¬ isPalindrome (n + 2 ^ e)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083462.main := by
  intro evenTail oddTail n bound positive
  by_contra absent
  cases n with
  | zero => exact absent (by decide)
  | succ m =>
    obtain ⟨e, pal, fresh⟩ := positive_has_fresh positive
    by_cases small : e < 33
    · have time : booked e < m + 1 :=
        bounded_pairs ⟨e, small⟩ ⟨m+1, by omega⟩ absent ((mirror_iff _).mpr pal)
      have occurred := booked_is_used e small (by omega)
      exact fresh (used_later (by omega) occurred)
    · rcases Nat.even_or_odd e with parity | parity
      · exact (evenTail e (m+1) (by omega) parity bound absent) pal
      · exact (oddTail e (m+1) (by omega) parity bound absent) pal

end OMA.R_oeis_a083462_R1
