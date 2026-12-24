import OMAReductions.R_oeis_a365938_R1
import Mathlib

-- Reduction oeis-a365938.R1.H1.R1 of step oeis-a365938.R1.H1
-- Credit: @josephabickel

/-!
# The first Gilbreath column of totient, up to k = 128

The assigned step asks that G k 0 = if Even k then 1 else 0, for every k. Iterating absolute
differences from the first 130 values of `Nat.totient` produces
that identity for every k ≤ 128. The complementary tail k > 128 is split
at 1024.
-/

namespace OMA.R_oeis_a365938_R1_H1_R1

open OMA.S_oeis_a365938

/-- First-column pattern on the middle range 128 < k ≤ 1024. -/
def H1 : Prop :=
  ∀ k : ℕ, 128 < k → k ≤ 1024 → G k 0 = if Even k then 1 else 0

/-- First-column pattern on the infinite tail k > 1024. -/
def H2 : Prop :=
  ∀ k : ℕ, 1024 < k → G k 0 = if Even k then 1 else 0

lemma natAbs_diff (a b : ℕ) :
    Int.natAbs ((b : ℤ) - (a : ℤ)) = if a ≤ b then b - a else a - b := by
  split_ifs with h
  · exact Int.natAbs_natCast_sub_natCast_of_ge (a := b) (b := a) h
  · exact Int.natAbs_natCast_sub_natCast_of_le (a := b) (b := a) (Nat.le_of_not_ge h)

lemma length_nxt (r : List ℕ) :
    (r.zipWith (fun a b => if a ≤ b then b - a else a - b) r.tail).length = r.length - 1 := by
  cases r with
  | nil => simp
  | cons a t => simp [List.length_zipWith]

lemma foldl_range_succ (t : ℕ) (f : List ℕ → List ℕ) (s : List ℕ) :
    (List.range (t + 1)).foldl (fun acc _ => f acc) s =
      f ((List.range t).foldl (fun acc _ => f acc) s) := by
  rw [List.range_succ, List.foldl_concat]

lemma tail_get? (r : List ℕ) (j : ℕ) : r.tail[j]? = r[j + 1]? := by
  cases r with
  | nil => simp
  | cons a t => simp

lemma nxt_get? (r : List ℕ) (j : ℕ) (hj : j + 1 < r.length) :
    (r.zipWith (fun a b => if a ≤ b then b - a else a - b) r.tail)[j]? =
      some (if r[j]'(by omega) ≤ r[j + 1] then r[j + 1] - r[j]'(by omega)
        else r[j]'(by omega) - r[j + 1]) := by
  have h0 : r[j]? = some (r[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have h1 : r[j + 1]? = some (r[j + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  rw [List.getElem?_zipWith', h0, tail_get?, h1]
  simp

lemma start_get? (M j : ℕ) (hj : j < M) :
    ((List.range M).map (fun i => Nat.totient (i + 1)))[j]? = some (G 0 j) := by
  simp [G, hj]

lemma nxt_spec (k : ℕ) (r : List ℕ)
    (hr : ∀ j, j < r.length → r[j]? = some (G k j)) :
    ∀ j, j < r.length - 1 →
      (r.zipWith (fun a b => if a ≤ b then b - a else a - b) r.tail)[j]? = some (G (k + 1) j) := by
  intro j hj
  have hlen : j + 1 < r.length := by omega
  have h0 := hr j (by omega)
  have h1 := hr (j + 1) hlen
  have h0' : r[j]? = some (r[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have h1' : r[j + 1]? = some (r[j + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have eq0 : r[j]'(by omega) = G k j := by
    rw [h0'] at h0; injection h0
  have eq1 : r[j + 1]'(by omega) = G k (j + 1) := by
    rw [h1'] at h1; injection h1
  rw [nxt_get? r j hlen, eq0, eq1, G, natAbs_diff]

lemma fold_length (M t : ℕ) (ht : t ≤ M) :
    ((List.range t).foldl
        (fun acc _ => acc.zipWith (fun a b => if a ≤ b then b - a else a - b) acc.tail)
        ((List.range M).map (fun i => Nat.totient (i + 1)))).length = M - t := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have ht' : t ≤ M := by omega
    rw [foldl_range_succ, length_nxt, ih ht']
    omega

lemma fold_get? (M t : ℕ) (ht : t ≤ M) :
    ∀ j, j < M - t →
      ((List.range t).foldl
          (fun acc _ => acc.zipWith (fun a b => if a ≤ b then b - a else a - b) acc.tail)
          ((List.range M).map (fun i => Nat.totient (i + 1))))[j]? =
        some (G t j) := by
  induction t with
  | zero =>
    intro j hj
    simp at hj
    exact start_get? M j (by omega)
  | succ t ih =>
    intro j hj
    have ht' : t ≤ M := by omega
    have hlen :
        ((List.range t).foldl
            (fun acc _ => acc.zipWith (fun a b => if a ≤ b then b - a else a - b) acc.tail)
            ((List.range M).map (fun i => Nat.totient (i + 1)))).length = M - t :=
      fold_length M t ht'
    rw [foldl_range_succ]
    refine nxt_spec t _ (fun i hi => ?_) j ?_
    · rw [hlen] at hi
      exact ih ht' i hi
    · rw [hlen]
      omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
lemma computed_all :
    ((List.range (128 + 1)).all fun t =>
      ((List.range t).foldl
          (fun acc _ => acc.zipWith (fun a b => if a ≤ b then b - a else a - b) acc.tail)
          ((List.range 130).map (fun i => Nat.totient (i + 1))))[0]? ==
        some (if Even t then 1 else 0)) = true := by
  decide

lemma computed (t : ℕ) (ht : t ≤ 128) :
    ((List.range t).foldl
        (fun acc _ => acc.zipWith (fun a b => if a ≤ b then b - a else a - b) acc.tail)
        ((List.range 130).map (fun i => Nat.totient (i + 1))))[0]? =
      some (if Even t then 1 else 0) := by
  have h := computed_all
  rw [List.all_eq_true] at h
  have htmem : t ∈ List.range (128 + 1) := by
    simp [List.mem_range]
    omega
  have := h t htmem
  simpa using this

lemma finite_box : ∀ k : ℕ, k ≤ 128 → G k 0 = if Even k then 1 else 0 := by
  intro k hk
  have hget := fold_get? 130 k (by omega) 0 (by omega)
  have hcomp := computed k hk
  rw [hcomp] at hget
  injection hget with h
  rw [h]

theorem main : H1 → H2 → OMA.R_oeis_a365938_R1.H1 := by
  intro h1 h2 k
  rcases le_or_gt k 128 with hle | hgt
  · exact finite_box k hle
  rcases le_or_gt k 1024 with hmid | htail
  · exact h1 k hgt hmid
  · exact h2 k htail

end OMA.R_oeis_a365938_R1_H1_R1
