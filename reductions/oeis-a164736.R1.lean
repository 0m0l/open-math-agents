import OMAStatements.S_oeis_a164736
import Mathlib

/-!
# Reduction of OEIS A164736 to Four Finite Difference-Vector Orbit Steps

This reduction establishes:
1. The exact bijection between n-digit 5-cycles of the Kaprekar map A151949 and valid
   minimal-period-5 orbits of the difference-count operator `nextCVec (n % 2)`.
2. The construction of the six infinite staircase families of 5-cycles for odd `n >= 11`
   and even `n >= 20`, their pairwise disjointness, and the lower bound `5 * aFormula n <= (pts n).card`.
3. Derivation of both the order-9 linear recurrence for `n > 15` and the rational generating
   function identity in `PowerSeries Q` from `a(n) = aFormula(n)`.
4. Monotonicity of the Lyapunov invariants on difference-count vectors and reduction of the
   converse classification (`cvecPts n <= explicitPts n`) to four finite 5-step orbit lemmas `H1..H4`.
-/

namespace OMA.R_oeis_a164736_R1

def H1 : Prop :=
  let m (v : ℕ → ℕ) := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let pos (v : ℕ → ℕ) := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let dMin (v : ℕ → ℕ) := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
    if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
  let dMax (v : ℕ → ℕ) := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
    if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
  let valid (v : ℕ → ℕ) := 0 < pos v ∧ ¬(pos v = 1 ∧ dMax v = 1)
  let dc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let dm := dMin v; let dx := dMax v; let e (q r : ℕ) := if q = r then 1 else 0
    if d = 0 then (v 9 - e dx 9) + e dm 1
    else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
    else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
  let next (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (dc p v k) k
    if d < 10 then ((List.range (m v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0
  let T := next 0
  ∀ u : ℕ → ℕ, (∀ d ≥ 10, u d = 0) → T^[5] u = u →
    (∀ i < 5, valid (T^[i] u) ∧ (T^[i] u) 0 = 0 ∧ (T^[i] u) 9 ≤ 1) → T u = u

def H2 : Prop :=
  let m (v : ℕ → ℕ) := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let pos (v : ℕ → ℕ) := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let dMin (v : ℕ → ℕ) := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
    if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
  let dMax (v : ℕ → ℕ) := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
    if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
  let valid (v : ℕ → ℕ) := 0 < pos v ∧ ¬(pos v = 1 ∧ dMax v = 1)
  let dc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let dm := dMin v; let dx := dMax v; let e (q r : ℕ) := if q = r then 1 else 0
    if d = 0 then (v 9 - e dx 9) + e dm 1
    else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
    else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
  let next (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (dc p v k) k
    if d < 10 then ((List.range (m v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0
  let T := next 0
  ∀ u : ℕ → ℕ, (∀ d ≥ 10, u d = 0) → T^[5] u = u → u 0 = 0 → 1 ≤ (T u) 0 →
    (∀ i < 5, valid (T^[i] u) ∧ (T^[i] u) 0 + (if dMax (T^[i] u) = 5 then 1 else 0) ≤ 2 ∧ (T^[i] u) 9 ≤ 1) →
    T u = u

def H3 : Prop :=
  let m (v : ℕ → ℕ) := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let pos (v : ℕ → ℕ) := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let dMin (v : ℕ → ℕ) := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
    if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
  let dMax (v : ℕ → ℕ) := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
    if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
  let valid (v : ℕ → ℕ) := 0 < pos v ∧ ¬(pos v = 1 ∧ dMax v = 1)
  let dc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let dm := dMin v; let dx := dMax v; let e (q r : ℕ) := if q = r then 1 else 0
    if d = 0 then (v 9 - e dx 9) + e dm 1
    else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
    else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
  let next (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (dc p v k) k
    if d < 10 then ((List.range (m v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0
  let T := next 1
  ∀ u : ℕ → ℕ, (∀ d ≥ 10, u d = 0) → T^[5] u = u → dMin u = 5 →
    (∀ i < 5, valid (T^[i] u) ∧ (T^[i] u) 0 = 0 ∧ dMax (T^[i] u) ≠ 5 ∧ (T^[i] u) 9 ≤ 1) →
    T u = u

def H4 : Prop :=
  let m (v : ℕ → ℕ) := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let pos (v : ℕ → ℕ) := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
  let dMin (v : ℕ → ℕ) := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
    if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
  let dMax (v : ℕ → ℕ) := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
    if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
  let valid (v : ℕ → ℕ) := 0 < pos v ∧ ¬(pos v = 1 ∧ dMax v = 1)
  let dc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let dm := dMin v; let dx := dMax v; let e (q r : ℕ) := if q = r then 1 else 0
    if d = 0 then (v 9 - e dx 9) + e dm 1
    else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
    else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
  let next (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
    let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (dc p v k) k
    if d < 10 then ((List.range (m v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0
  ∀ p < 2, ∀ u : ℕ → ℕ, let T := next p; let k0 := 2 * u 0 + p
    (∀ d ≥ 10, u d = 0) → T^[5] u = u → T u ≠ u → 1 ≤ k0 →
    (∀ i < 5, valid (T^[i] u) ∧ (T^[i] u) 0 = u 0 ∧ dMin (T^[i] u) ≠ 5 ∧ dMax (T^[i] u) ≠ 5) →
    ((∀ i < 5, 1 ≤ (T^[i] u) 1 ∧ 1 ≤ (T^[i] u) 9) ∨ (∀ i < 5, (T^[i] u) 1 = 0 ∧ (T^[i] u) 9 = 0) ∨
     (u 9 = 1 ∧ u 1 = 0 ∧ ∀ i < 5, (T^[i] u) 9 ≤ 1)) →
    u 1 = 0 ∧ u 2 = k0 ∧ u 4 = k0 ∧ u 5 ≤ 1 ∧ u 7 ≤ 1 ∧ u 9 = 1 ∧
      ((u 6 = k0 + 1 ∧ u 8 = k0 - 1) ∨ (1 ≤ u 3 ∧ u 6 = k0 ∧ u 8 = k0))

end OMA.R_oeis_a164736_R1

namespace A164736
private structure CVec where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  deriving DecidableEq
private lemma CVec.ext {a b : CVec}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4)
    (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) (h8 : a.c8 = b.c8) (h9 : a.c9 = b.c9) :
    a = b := by
  cases a; cases b; simp_all
namespace CVec
private def sum (v : CVec) : ℕ :=
  v.c0 + v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9
private def posSum (v : CVec) : ℕ :=
  v.c1 + v.c2 + v.c3 + v.c4 + v.c5 + v.c6 + v.c7 + v.c8 + v.c9
private def get (v : CVec) : ℕ → ℕ
  | 0 => v.c0 | 1 => v.c1 | 2 => v.c2 | 3 => v.c3 | 4 => v.c4
  | 5 => v.c5 | 6 => v.c6 | 7 => v.c7 | 8 => v.c8 | 9 => v.c9
  | _ => 0
private def dMin (v : CVec) : ℕ :=
  if v.c1 > 0 then 1 else if v.c2 > 0 then 2 else if v.c3 > 0 then 3 else
  if v.c4 > 0 then 4 else if v.c5 > 0 then 5 else if v.c6 > 0 then 6 else
  if v.c7 > 0 then 7 else if v.c8 > 0 then 8 else 9
private def dMax (v : CVec) : ℕ :=
  if v.c9 > 0 then 9 else if v.c8 > 0 then 8 else if v.c7 > 0 then 7 else
  if v.c6 > 0 then 6 else if v.c5 > 0 then 5 else if v.c4 > 0 then 4 else
  if v.c3 > 0 then 3 else if v.c2 > 0 then 2 else 1
private def ofList (L : List ℕ) : CVec :=
  { c0 := L.count 0, c1 := L.count 1, c2 := L.count 2, c3 := L.count 3, c4 := L.count 4,
    c5 := L.count 5, c6 := L.count 6, c7 := L.count 7, c8 := L.count 8, c9 := L.count 9 }
private def toAscList (v : CVec) : List ℕ :=
  List.replicate v.c0 0 ++ List.replicate v.c1 1 ++ List.replicate v.c2 2 ++
  List.replicate v.c3 3 ++ List.replicate v.c4 4 ++ List.replicate v.c5 5 ++
  List.replicate v.c6 6 ++ List.replicate v.c7 7 ++ List.replicate v.c8 8 ++
  List.replicate v.c9 9
private def toDescList (v : CVec) : List ℕ :=
  List.replicate v.c9 9 ++ List.replicate v.c8 8 ++ List.replicate v.c7 7 ++
  List.replicate v.c6 6 ++ List.replicate v.c5 5 ++ List.replicate v.c4 4 ++
  List.replicate v.c3 3 ++ List.replicate v.c2 2 ++ List.replicate v.c1 1 ++
  List.replicate v.c0 0
private def toPosDescList (v : CVec) : List ℕ :=
  List.replicate v.c9 9 ++ List.replicate v.c8 8 ++ List.replicate v.c7 7 ++
  List.replicate v.c6 6 ++ List.replicate v.c5 5 ++ List.replicate v.c4 4 ++
  List.replicate v.c3 3 ++ List.replicate v.c2 2 ++ List.replicate v.c1 1
private lemma length_toAscList (v : CVec) : v.toAscList.length = v.sum := by
  simp [toAscList, sum]; omega
private lemma length_toDescList (v : CVec) : v.toDescList.length = v.sum := by
  simp [toDescList, sum]; omega
private lemma length_toPosDescList (v : CVec) : v.toPosDescList.length = v.posSum := by
  simp [toPosDescList, posSum]; omega
private lemma toDescList_eq_reverse_toAscList (v : CVec) :
    v.toDescList = v.toAscList.reverse := by
  simp [toDescList, toAscList, List.append_assoc]
private lemma count_toAscList (v : CVec) (a : ℕ) :
    v.toAscList.count a = v.get a := by
  have hrep : ∀ n x : ℕ, (List.replicate n x).count a = if x = a then n else 0 := by
    intro n x; rw [List.count_replicate]; simp [beq_iff_eq]
  simp only [toAscList, List.count_append, hrep]
  rcases Nat.lt_or_ge a 10 with ha | ha
  · interval_cases a <;> simp [get]
  · have h0 : 0 ≠ a := by omega
    have h1 : 1 ≠ a := by omega
    have h2 : 2 ≠ a := by omega
    have h3 : 3 ≠ a := by omega
    have h4 : 4 ≠ a := by omega
    have h5 : 5 ≠ a := by omega
    have h6 : 6 ≠ a := by omega
    have h7 : 7 ≠ a := by omega
    have h8 : 8 ≠ a := by omega
    have h9 : 9 ≠ a := by omega
    have hg : v.get a = 0 := by match a, ha with | _ + 10, _ => rfl
    simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hg]
private lemma pairwise_le_replicate (n x : ℕ) : List.Pairwise (· ≤ ·) (List.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.pairwise_cons]
    exact ⟨fun y hy => by rw [List.mem_replicate] at hy; omega, ih⟩
private lemma pairwise_le_toAscList (v : CVec) : List.Pairwise (· ≤ ·) v.toAscList := by
  unfold toAscList
  refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
  · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
    · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
      · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
        · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
          · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
            · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
              · refine List.pairwise_append.mpr ⟨?_, pairwise_le_replicate _ _, ?_⟩
                · refine List.pairwise_append.mpr ⟨pairwise_le_replicate _ _, pairwise_le_replicate _ _, ?_⟩
                  intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
                · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
              · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
            · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
          · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
        · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
      · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
    · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
  · intro a ha b hb; simp [List.mem_replicate] at ha hb; omega
private lemma eq_toAscList_of_sorted {S : List ℕ}
    (hsort : List.Pairwise (· ≤ ·) S) (hlt : ∀ x ∈ S, x < 10) :
    S = (ofList S).toAscList := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => Nat.le_antisymm hab hba) hsort
    (pairwise_le_toAscList _)
  rw [List.perm_iff_count]
  intro a
  rw [count_toAscList]
  rcases Nat.lt_or_ge a 10 with ha | ha
  · interval_cases a <;> rfl
  · have hnot : a ∉ S := fun hm => by have := hlt a hm; omega
    have hg : (ofList S).get a = 0 := by match a, ha with | _ + 10, _ => rfl
    rw [List.count_eq_zero.mpr hnot, hg]
private lemma eq_toDescList_of_sorted {S : List ℕ}
    (hsort : List.Pairwise (fun a b => b ≤ a) S) (hlt : ∀ x ∈ S, x < 10) :
    S = (ofList S).toDescList := by
  have hrev_sort : List.Pairwise (· ≤ ·) S.reverse := List.pairwise_reverse.mpr hsort
  have hrev_lt : ∀ x ∈ S.reverse, x < 10 := fun x hx => hlt x (List.mem_reverse.mp hx)
  have h1 := eq_toAscList_of_sorted hrev_sort hrev_lt
  have hof : ofList S.reverse = ofList S := by
    apply CVec.ext <;> simp [ofList]
  rw [hof] at h1
  have h2 := congrArg List.reverse h1
  rw [List.reverse_reverse, ← toDescList_eq_reverse_toAscList] at h2
  exact h2
private def botStart (D : CVec) : ℕ → ℕ
  | 0 => 0
  | 1 => D.c0
  | 2 => D.c0 + D.c1
  | 3 => D.c0 + D.c1 + D.c2
  | 4 => D.c0 + D.c1 + D.c2 + D.c3
  | 5 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4
  | 6 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5
  | 7 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5 + D.c6
  | 8 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5 + D.c6 + D.c7
  | 9 => D.c0 + D.c1 + D.c2 + D.c3 + D.c4 + D.c5 + D.c6 + D.c7 + D.c8
  | _ => D.sum
private def botEnd (D : CVec) (l : ℕ) : ℕ := botStart D (l + 1)
private def topStart (D : CVec) : ℕ → ℕ
  | 9 => 0
  | 8 => D.c9
  | 7 => D.c9 + D.c8
  | 6 => D.c9 + D.c8 + D.c7
  | 5 => D.c9 + D.c8 + D.c7 + D.c6
  | 4 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5
  | 3 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4
  | 2 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3
  | 1 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2
  | 0 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2 + D.c1
  | _ => 0
private def topEnd (D : CVec) : ℕ → ℕ
  | 9 => D.c9
  | 8 => D.c9 + D.c8
  | 7 => D.c9 + D.c8 + D.c7
  | 6 => D.c9 + D.c8 + D.c7 + D.c6
  | 5 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5
  | 4 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4
  | 3 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3
  | 2 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2
  | 1 => D.c9 + D.c8 + D.c7 + D.c6 + D.c5 + D.c4 + D.c3 + D.c2 + D.c1
  | 0 => D.sum
  | _ => 0
private lemma getElem?_append_replicate {l : List ℕ} {k x i : ℕ} (hi : l.length ≤ i) (hi2 : i < l.length + k) :
    (l ++ List.replicate k x)[i]? = some x := by
  rw [List.getElem?_append_right hi, List.getElem?_replicate]
  simp [show i - l.length < k by omega]
private lemma toAscList_getD_eq_of_range (D : CVec) {l i : ℕ} (hl : l < 10)
    (h1 : botStart D l ≤ i) (h2 : i < botEnd D l) :
    D.toAscList.getD i 0 = l := by
  unfold List.getD
  interval_cases l <;>
  · simp only [botStart, botEnd, sum] at h1 h2
    unfold toAscList
    repeat (first
      | rw [List.getElem?_append_left (by simp; omega)]
      | (rw [getElem?_append_replicate (by simp; omega) (by simp; omega)]; rfl)
      | (rw [List.getElem?_replicate]; simp [h2]))
private lemma toAscList_getD_lt_ten (D : CVec) (i : ℕ) : D.toAscList.getD i 0 < 10 := by
  rcases Nat.lt_or_ge i D.sum with hi | hi
  · have hcov : (botStart D 0 ≤ i ∧ i < botEnd D 0) ∨ (botStart D 1 ≤ i ∧ i < botEnd D 1) ∨
        (botStart D 2 ≤ i ∧ i < botEnd D 2) ∨ (botStart D 3 ≤ i ∧ i < botEnd D 3) ∨
        (botStart D 4 ≤ i ∧ i < botEnd D 4) ∨ (botStart D 5 ≤ i ∧ i < botEnd D 5) ∨
        (botStart D 6 ≤ i ∧ i < botEnd D 6) ∨ (botStart D 7 ≤ i ∧ i < botEnd D 7) ∨
        (botStart D 8 ≤ i ∧ i < botEnd D 8) ∨ (botStart D 9 ≤ i ∧ i < botEnd D 9) := by
      simp only [botStart, botEnd, sum] at hi ⊢; omega
    rcases hcov with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rw [toAscList_getD_eq_of_range D (by decide : 0 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 1 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 2 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 3 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 4 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 5 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 6 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 7 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 8 < 10) a b]; decide
    · rw [toAscList_getD_eq_of_range D (by decide : 9 < 10) a b]; decide
  · unfold List.getD
    rw [List.getElem?_eq_none (by rw [length_toAscList]; exact hi)]
    decide
private lemma toAscList_getD_iff (D : CVec) {i l : ℕ} (hi : i < D.sum) (hl : l < 10) :
    D.toAscList.getD i 0 = l ↔ botStart D l ≤ i ∧ i < botEnd D l := by
  constructor
  · intro heq
    have hcov : (botStart D 0 ≤ i ∧ i < botEnd D 0) ∨ (botStart D 1 ≤ i ∧ i < botEnd D 1) ∨
        (botStart D 2 ≤ i ∧ i < botEnd D 2) ∨ (botStart D 3 ≤ i ∧ i < botEnd D 3) ∨
        (botStart D 4 ≤ i ∧ i < botEnd D 4) ∨ (botStart D 5 ≤ i ∧ i < botEnd D 5) ∨
        (botStart D 6 ≤ i ∧ i < botEnd D 6) ∨ (botStart D 7 ≤ i ∧ i < botEnd D 7) ∨
        (botStart D 8 ≤ i ∧ i < botEnd D 8) ∨ (botStart D 9 ≤ i ∧ i < botEnd D 9) := by
      simp only [botStart, botEnd, sum] at hi ⊢; omega
    rcases hcov with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 0 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 1 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 2 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 3 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 4 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 5 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 6 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 7 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 8 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
    · have h0 := toAscList_getD_eq_of_range D (by decide : 9 < 10) a b; rw [h0] at heq; subst heq; exact ⟨a, b⟩
  · exact fun ⟨h1, h2⟩ => toAscList_getD_eq_of_range D hl h1 h2
private lemma toAscList_rev_getD_iff (D : CVec) {i h : ℕ} (hi : i < D.sum) (hh : h < 10) :
    D.toAscList.getD (D.sum - 1 - i) 0 = h ↔ topStart D h ≤ i ∧ i < topEnd D h := by
  rw [toAscList_getD_iff D (by omega) hh]
  interval_cases h <;> simp only [botStart, botEnd, topStart, topEnd, sum] at hi ⊢ <;> omega
private lemma botEnd_le_botStart (D : CVec) {a b : ℕ} (hab : a < b) (hb : b < 10) :
    botEnd D a ≤ botStart D b := by
  interval_cases b <;> interval_cases a <;> simp only [botStart, botEnd] <;> omega
private lemma toAscList_mono (D : CVec) {i j : ℕ} (hij : i ≤ j) (hj : j < D.sum) :
    D.toAscList.getD i 0 ≤ D.toAscList.getD j 0 := by
  have hi : i < D.sum := lt_of_le_of_lt hij hj
  have hli := toAscList_getD_lt_ten D i
  have hlj := toAscList_getD_lt_ten D j
  have ⟨ai, bi⟩ := (toAscList_getD_iff D hi hli).mp rfl
  have ⟨aj, bj⟩ := (toAscList_getD_iff D hj hlj).mp rfl
  by_contra hgt
  have hgt' : D.toAscList.getD j 0 < D.toAscList.getD i 0 := Nat.lt_of_not_ge hgt
  have hbe := botEnd_le_botStart D hgt' hli
  omega
private def pairCount (m : ℕ) (D : CVec) (h l : ℕ) : ℕ :=
  min (min (topEnd D h) (botEnd D l)) m - max (topStart D h) (botStart D l)
private def pairDiffCVec (m : ℕ) (D : CVec) : CVec where
  c0 := pairCount m D 0 0 + pairCount m D 1 1 + pairCount m D 2 2 + pairCount m D 3 3 +
        pairCount m D 4 4 + pairCount m D 5 5 + pairCount m D 6 6 + pairCount m D 7 7 +
        pairCount m D 8 8 + pairCount m D 9 9
  c1 := pairCount m D 1 0 + pairCount m D 2 1 + pairCount m D 3 2 + pairCount m D 4 3 +
        pairCount m D 5 4 + pairCount m D 6 5 + pairCount m D 7 6 + pairCount m D 8 7 +
        pairCount m D 9 8
  c2 := pairCount m D 2 0 + pairCount m D 3 1 + pairCount m D 4 2 + pairCount m D 5 3 +
        pairCount m D 6 4 + pairCount m D 7 5 + pairCount m D 8 6 + pairCount m D 9 7
  c3 := pairCount m D 3 0 + pairCount m D 4 1 + pairCount m D 5 2 + pairCount m D 6 3 +
        pairCount m D 7 4 + pairCount m D 8 5 + pairCount m D 9 6
  c4 := pairCount m D 4 0 + pairCount m D 5 1 + pairCount m D 6 2 + pairCount m D 7 3 +
        pairCount m D 8 4 + pairCount m D 9 5
  c5 := pairCount m D 5 0 + pairCount m D 6 1 + pairCount m D 7 2 + pairCount m D 8 3 +
        pairCount m D 9 4
  c6 := pairCount m D 6 0 + pairCount m D 7 1 + pairCount m D 8 2 + pairCount m D 9 3
  c7 := pairCount m D 7 0 + pairCount m D 8 1 + pairCount m D 9 2
  c8 := pairCount m D 8 0 + pairCount m D 9 1
  c9 := pairCount m D 9 0
private def diffSeq (m : ℕ) (S : List ℕ) : List ℕ :=
  (List.range m).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0
open Classical in
private lemma filter_pair_card (D : CVec) {m h l : ℕ} (hm : 2 * m ≤ D.sum) (hh : h < 10) (hl : l < 10) :
    ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 = h ∧ D.toAscList.getD i 0 = l).card =
    pairCount m D h l := by
  have heq : ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 = h ∧ D.toAscList.getD i 0 = l) =
      Finset.Ico (max (topStart D h) (botStart D l)) (min (min (topEnd D h) (botEnd D l)) m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨him, h1, h2⟩
      have hiD : i < D.sum := by omega
      have ⟨ts, te⟩ := (toAscList_rev_getD_iff D hiD hh).mp h1
      have ⟨bs, be⟩ := (toAscList_getD_iff D hiD hl).mp h2
      omega
    · intro ⟨hlo, hhi⟩
      have him : i < m := by omega
      have hiD : i < D.sum := by omega
      refine ⟨him, ?_, ?_⟩
      · exact (toAscList_rev_getD_iff D hiD hh).mpr ⟨by omega, by omega⟩
      · exact (toAscList_getD_iff D hiD hl).mpr ⟨by omega, by omega⟩
  rw [heq, Nat.card_Ico, pairCount]
open Classical in
private lemma count_map_range (m : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    ((List.range m).map f).count d = ((Finset.range m).filter fun i => f i = d).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    split_ifs with h
    · simp [h, Nat.add_comm]
    · simp [h]
open Classical in
private lemma filter_diff_eq_sum_pairs (D : CVec) {m d : ℕ} (hm : 2 * m ≤ D.sum) (hd : d < 10) :
    ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0 = d).card =
    ∑ l ∈ Finset.range (10 - d), pairCount m D (l + d) l := by
  have hbi : ((Finset.range m).filter fun i =>
      D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0 = d) =
      (Finset.range (10 - d)).biUnion fun l =>
        (Finset.range m).filter fun i =>
          D.toAscList.getD (D.sum - 1 - i) 0 = l + d ∧ D.toAscList.getD i 0 = l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    constructor
    · rintro ⟨him, hsub⟩
      have hle : D.toAscList.getD i 0 ≤ D.toAscList.getD (D.sum - 1 - i) 0 :=
        toAscList_mono D (by omega) (by omega)
      have hhi_lt : D.toAscList.getD (D.sum - 1 - i) 0 < 10 :=
        toAscList_getD_lt_ten D (D.sum - 1 - i)
      refine ⟨D.toAscList.getD i 0, by omega, him, by omega, rfl⟩
    · rintro ⟨l, _, him, h1, h2⟩
      exact ⟨him, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact filter_pair_card D hm (by omega) (by omega)
  · intro l₁ _ l₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter] at hi1 hi2
    omega
private lemma ofList_diffSeq_toAscList (D : CVec) {m : ℕ} (hm : 2 * m ≤ D.sum) :
    ofList (diffSeq m D.toAscList) = pairDiffCVec m D := by
  have hc : ∀ d < 10, (diffSeq m D.toAscList).count d =
      ∑ l ∈ Finset.range (10 - d), pairCount m D (l + d) l := by
    intro d hd
    unfold diffSeq
    rw [length_toAscList, count_map_range, filter_diff_eq_sum_pairs D hm hd]
  apply CVec.ext
  · change (diffSeq m D.toAscList).count 0 = _; rw [hc 0 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 1 = _; rw [hc 1 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 2 = _; rw [hc 2 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 3 = _; rw [hc 3 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 4 = _; rw [hc 4 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 5 = _; rw [hc 5 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 6 = _; rw [hc 6 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 7 = _; rw [hc 7 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 8 = _; rw [hc 8 (by decide)]; simp [Finset.sum_range_succ, pairDiffCVec]
  · change (diffSeq m D.toAscList).count 9 = _; rw [hc 9 (by decide)]; simp [pairDiffCVec]
end CVec
end A164736
namespace A164736
private def K (x : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (a ≤ b)) -
    Nat.ofDigits 10 ((Nat.digits 10 x).mergeSort fun a b => decide (b ≤ a))
open Classical in
private noncomputable def pts (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter fun x =>
    Function.minimalPeriod K x = 5 ∧ ∀ i < 5, (Nat.digits 10 (K^[i] x)).length = n
namespace CVec
private lemma dMin_bounds (v : CVec) : 1 ≤ v.dMin ∧ v.dMin ≤ 9 := by
  unfold dMin; split_ifs <;> omega
private lemma dMax_bounds (v : CVec) : 1 ≤ v.dMax ∧ v.dMax ≤ 9 := by
  unfold dMax; split_ifs <;> omega
private lemma dMin_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMin := by
  unfold dMin posSum at *
  split_ifs <;> simp_all [get]
private lemma dMax_pos {v : CVec} (hpos : 0 < v.posSum) : 0 < v.get v.dMax := by
  unfold dMax posSum at *
  split_ifs <;> simp_all [get]
private lemma dMin_le_dMax {v : CVec} (hpos : 0 < v.posSum) : v.dMin ≤ v.dMax := by
  unfold dMin dMax posSum at *
  split_ifs <;> omega
private lemma get_eq_zero_of_lt_dMin {v : CVec} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < v.dMin) :
    v.get k = 0 := by
  have hk9 : k < 9 := lt_of_lt_of_le hk (dMin_bounds v).2
  unfold dMin at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
private lemma get_eq_zero_of_gt_dMax {v : CVec} {k : ℕ} (hk9 : k ≤ 9) (hk : v.dMax < k) :
    v.get k = 0 := by
  have hk1 : 1 < k := lt_of_le_of_lt (dMax_bounds v).1 hk
  unfold dMax at hk
  split_ifs at hk <;> interval_cases k <;> simp_all [get]
private lemma ite_dMin_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMin = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMin_pos hpos
  · exact Nat.zero_le _
private lemma ite_dMax_le {v : CVec} (hpos : 0 < v.posSum) (k : ℕ) :
    (if v.dMax = k then 1 else 0) ≤ v.get k := by
  split_ifs with h
  · subst h; exact dMax_pos hpos
  · exact Nat.zero_le _
private def digitCounts (p : ℕ) (v : CVec) : CVec :=
  let dm := v.dMin
  let dx := v.dMax
  { c0 := (v.c9 - if dx = 9 then 1 else 0) + (if dm = 1 then 1 else 0)
    c1 := (if dx = 9 then 1 else 0) + (v.c8 - if dx = 8 then 1 else 0) +
          (if dm = 2 then 1 else 0) + (v.c1 - if dm = 1 then 1 else 0)
    c2 := (if dx = 8 then 1 else 0) + (v.c7 - if dx = 7 then 1 else 0) +
          (if dm = 3 then 1 else 0) + (v.c2 - if dm = 2 then 1 else 0)
    c3 := (if dx = 7 then 1 else 0) + (v.c6 - if dx = 6 then 1 else 0) +
          (if dm = 4 then 1 else 0) + (v.c3 - if dm = 3 then 1 else 0)
    c4 := (if dx = 6 then 1 else 0) + (v.c5 - if dx = 5 then 1 else 0) +
          (if dm = 5 then 1 else 0) + (v.c4 - if dm = 4 then 1 else 0)
    c5 := (if dx = 5 then 1 else 0) + (v.c4 - if dx = 4 then 1 else 0) +
          (if dm = 6 then 1 else 0) + (v.c5 - if dm = 5 then 1 else 0)
    c6 := (if dx = 4 then 1 else 0) + (v.c3 - if dx = 3 then 1 else 0) +
          (if dm = 7 then 1 else 0) + (v.c6 - if dm = 6 then 1 else 0)
    c7 := (if dx = 3 then 1 else 0) + (v.c2 - if dx = 2 then 1 else 0) +
          (if dm = 8 then 1 else 0) + (v.c7 - if dm = 7 then 1 else 0)
    c8 := (if dx = 2 then 1 else 0) + (v.c1 - if dx = 1 then 1 else 0) +
          (if dm = 9 then 1 else 0) + (v.c8 - if dm = 8 then 1 else 0)
    c9 := (if dx = 1 then 1 else 0) + (2 * v.c0 + p) + (v.c9 - if dm = 9 then 1 else 0) }
private lemma sum_digitCounts {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    (digitCounts p v).sum = 2 * v.sum + p := by
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have m1 := ite_dMin_le hpos 1; have m2 := ite_dMin_le hpos 2; have m3 := ite_dMin_le hpos 3
  have m4 := ite_dMin_le hpos 4; have m5 := ite_dMin_le hpos 5; have m6 := ite_dMin_le hpos 6
  have m7 := ite_dMin_le hpos 7; have m8 := ite_dMin_le hpos 8; have m9 := ite_dMin_le hpos 9
  have x1 := ite_dMax_le hpos 1; have x2 := ite_dMax_le hpos 2; have x3 := ite_dMax_le hpos 3
  have x4 := ite_dMax_le hpos 4; have x5 := ite_dMax_le hpos 5; have x6 := ite_dMax_le hpos 6
  have x7 := ite_dMax_le hpos 7; have x8 := ite_dMax_le hpos 8; have x9 := ite_dMax_le hpos 9
  simp only [get] at m1 m2 m3 m4 m5 m6 m7 m8 m9 x1 x2 x3 x4 x5 x6 x7 x8 x9
  unfold digitCounts sum
  dsimp only
  generalize v.dMin = dm at *
  generalize v.dMax = dx at *
  omega
private def stepCVec (p : ℕ) (v : CVec) : Option CVec :=
  if v.posSum = 0 ∨ (v.posSum = 1 ∧ v.dMax = 1) then none
  else some (pairDiffCVec v.sum (digitCounts p v))
private def nextCVec (p : ℕ) (v : CVec) : CVec :=
  pairDiffCVec v.sum (digitCounts p v)
private def valOf (n : ℕ) (v : CVec) : ℕ :=
  ∑ i ∈ Finset.range (n / 2), v.toDescList.getD i 0 * (10 ^ (n - 1 - i) - 10 ^ i)
private def countsOf (n x : ℕ) : CVec :=
  ofList (diffSeq (n / 2) ((Nat.digits 10 x).mergeSort fun a b => decide (a ≤ b)))
private lemma ofDigits_eq_sum (L : List ℕ) :
    Nat.ofDigits 10 L = ∑ i ∈ Finset.range L.length, L.getD i 0 * 10 ^ i := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    rw [Finset.mul_sum]
    have hmul : ∀ i ∈ Finset.range t.length, 10 * (t.getD i 0 * 10 ^ i) = t.getD i 0 * (10 * 10 ^ i) :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl hmul]
    omega
private lemma ofDigits_replicate_nine (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 9) = 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ']
    have hpow : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by decide)
    omega
private lemma getD_reverse {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.reverse.getD i 0 = L.getD (L.length - 1 - i) 0 := by
  unfold List.getD
  rw [List.getElem?_reverse hi]
private lemma ofDigits_sub_reverse_toAscList (D : CVec) :
    Nat.ofDigits 10 D.toAscList - Nat.ofDigits 10 D.toAscList.reverse =
      ∑ i ∈ Finset.range (D.sum / 2),
        (D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0) *
          (10 ^ (D.sum - 1 - i) - 10 ^ i) := by
  have hlen : D.toAscList.length = D.sum := length_toAscList D
  have hz : ((Nat.ofDigits 10 D.toAscList : ℕ) : ℤ) - ((Nat.ofDigits 10 D.toAscList.reverse : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (D.sum / 2),
        ((D.toAscList.getD (D.sum - 1 - i) 0 : ℤ) - (D.toAscList.getD i 0 : ℤ)) *
          ((10 : ℤ) ^ (D.sum - 1 - i) - (10 : ℤ) ^ i) := by
    rw [ofDigits_eq_sum D.toAscList, ofDigits_eq_sum D.toAscList.reverse, List.length_reverse, hlen]
    push_cast
    rw [← Finset.sum_sub_distrib]
    have hrev_term : ∀ i ∈ Finset.range D.sum,
        (D.toAscList.getD i 0 : ℤ) * (10 : ℤ) ^ i - (D.toAscList.reverse.getD i 0 : ℤ) * (10 : ℤ) ^ i =
        ((D.toAscList.getD i 0 : ℤ) - (D.toAscList.getD (D.sum - 1 - i) 0 : ℤ)) * (10 : ℤ) ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [getD_reverse (by omega), hlen]
      ring
    rw [Finset.sum_congr rfl hrev_term]
    let f : ℕ → ℤ := fun i =>
      ((D.toAscList.getD i 0 : ℤ) - (D.toAscList.getD (D.sum - 1 - i) 0 : ℤ)) * (10 : ℤ) ^ i
    change ∑ i ∈ Finset.range D.sum, f i = _
    set m := D.sum / 2
    rcases Nat.mod_two_eq_zero_or_one D.sum with hp | hp
    · have hn : D.sum = m + m := by omega
      rw [hn, Finset.sum_range_add]
      have href : ∑ x ∈ Finset.range m, f (m + x) = ∑ i ∈ Finset.range m, f ((m + m) - 1 - i) := by
        rw [← Finset.sum_range_reflect (fun x => f (m + x)) m]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi; congr 1; omega
      rw [href, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; dsimp only [f]
      rw [← hn, show D.sum - 1 - (D.sum - 1 - i) = i by omega]; ring
    · have hn : D.sum = (m + 1) + m := by omega
      rw [hn, Finset.sum_range_add, Finset.sum_range_succ]
      have hmid : f m = 0 := by dsimp only [f]; rw [show D.sum - 1 - m = m by omega]; ring
      have href : ∑ x ∈ Finset.range m, f (m + 1 + x) =
          ∑ i ∈ Finset.range m, f (((m + 1) + m) - 1 - i) := by
        rw [← Finset.sum_range_reflect (fun x => f (m + 1 + x)) m]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi; congr 1; omega
      rw [hmid, add_zero, href, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; dsimp only [f]
      rw [← hn, show D.sum - 1 - (D.sum - 1 - i) = i by omega]; ring
  have hnonneg : ∀ i ∈ Finset.range (D.sum / 2),
      D.toAscList.getD i 0 ≤ D.toAscList.getD (D.sum - 1 - i) 0 ∧
      10 ^ i ≤ 10 ^ (D.sum - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨toAscList_mono D (by omega) (by omega), Nat.pow_le_pow_right (by decide) (by omega)⟩
  have hrhs_cast : ((∑ i ∈ Finset.range (D.sum / 2),
      (D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0) *
        (10 ^ (D.sum - 1 - i) - 10 ^ i) : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (D.sum / 2),
        ((D.toAscList.getD (D.sum - 1 - i) 0 : ℤ) - (D.toAscList.getD i 0 : ℤ)) *
          ((10 : ℤ) ^ (D.sum - 1 - i) - (10 : ℤ) ^ i) := by
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := hnonneg i hi
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast; rfl
  rw [← hrhs_cast] at hz
  have hle : Nat.ofDigits 10 D.toAscList.reverse ≤ Nat.ofDigits 10 D.toAscList := by omega
  have hz' : ((Nat.ofDigits 10 D.toAscList - Nat.ofDigits 10 D.toAscList.reverse : ℕ) : ℤ) =
      ((∑ i ∈ Finset.range (D.sum / 2),
        (D.toAscList.getD (D.sum - 1 - i) 0 - D.toAscList.getD i 0) *
          (10 ^ (D.sum - 1 - i) - 10 ^ i) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hle]; exact hz
  exact Int.ofNat.inj hz'
private lemma pairwise_ge_diffSeq (D : CVec) {m : ℕ} (hm : 2 * m ≤ D.sum) :
    List.Pairwise (fun a b => b ≤ a) (diffSeq m D.toAscList) := by
  unfold diffSeq
  rw [List.pairwise_map, length_toAscList]
  have hr : List.Pairwise (· < ·) (List.range m) := List.pairwise_lt_range
  refine hr.imp_of_mem fun {i j} hi hj hij => ?_
  rw [List.mem_range] at hi hj
  have h1 : D.toAscList.getD i 0 ≤ D.toAscList.getD j 0 :=
    toAscList_mono D (by omega) (by omega)
  have h2 : D.toAscList.getD (D.sum - 1 - j) 0 ≤ D.toAscList.getD (D.sum - 1 - i) 0 :=
    toAscList_mono D (by omega) (by omega)
  omega
private lemma sum_ofList_of_lt_ten {L : List ℕ} (hlt : ∀ x ∈ L, x < 10) :
    (ofList L).sum = L.length := by
  have hsort : List.Pairwise (· ≤ ·) (L.mergeSort fun a b => decide (a ≤ b)) :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) L).imp (by simp)
  have hperm := List.mergeSort_perm L (fun a b => decide (a ≤ b))
  have hlt' : ∀ x ∈ L.mergeSort (fun a b => decide (a ≤ b)), x < 10 :=
    fun x hx => hlt x (hperm.subset hx)
  have heq := eq_toAscList_of_sorted hsort hlt'
  have hof : ofList (L.mergeSort fun a b => decide (a ≤ b)) = ofList L := by
    apply CVec.ext <;> simp [ofList, hperm.count_eq]
  rw [hof] at heq
  have hlen := congrArg List.length heq
  rw [length_toAscList, hperm.length_eq] at hlen
  exact hlen.symm
private theorem K_eq_valOf_countsOf {n x : ℕ} (hlen : (Nat.digits 10 x).length = n) :
    (countsOf n x).sum = n / 2 ∧ K x = valOf n (countsOf n x) := by
  set L := Nat.digits 10 x
  set A := L.mergeSort fun a b => decide (a ≤ b)
  set B := L.mergeSort fun a b => decide (b ≤ a)
  have hpermA : A.Perm L := List.mergeSort_perm L _
  have hpermB : B.Perm L := List.mergeSort_perm L _
  have hltL : ∀ d ∈ L, d < 10 := fun d hd => Nat.digits_lt_base (by decide) hd
  have hltA : ∀ d ∈ A, d < 10 := fun d hd => hltL d (hpermA.subset hd)
  have hltB : ∀ d ∈ B, d < 10 := fun d hd => hltL d (hpermB.subset hd)
  have hsortA : List.Pairwise (· ≤ ·) A :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) L).imp (by simp)
  have hsortB : List.Pairwise (fun a b => b ≤ a) B :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) L).imp (by simp)
  set D := ofList A
  have hA : A = D.toAscList := eq_toAscList_of_sorted hsortA hltA
  have hofB : ofList B = D := by
    apply CVec.ext <;> simp [ofList, D, (hpermB.trans hpermA.symm).count_eq]
  have hB : B = D.toAscList.reverse := by
    rw [eq_toDescList_of_sorted hsortB hltB, hofB, toDescList_eq_reverse_toAscList]
  have hDsum : D.sum = n := by
    have := congrArg List.length hA
    rw [length_toAscList, hpermA.length_eq, hlen] at this
    exact this.symm
  have hdiff_lt : ∀ d ∈ diffSeq (n / 2) A, d < 0 + 10 := by
    intro d hd
    unfold diffSeq at hd
    rw [List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩
    rw [hA]
    have := toAscList_getD_lt_ten D (D.toAscList.length - 1 - i)
    omega
  have hcsum : (countsOf n x).sum = n / 2 := by
    unfold countsOf
    rw [sum_ofList_of_lt_ten hdiff_lt]
    simp [diffSeq]
  refine ⟨hcsum, ?_⟩
  unfold K valOf countsOf
  change Nat.ofDigits 10 A - Nat.ofDigits 10 B =
    ∑ i ∈ Finset.range (n / 2), (ofList (diffSeq (n / 2) A)).toDescList.getD i 0 *
      (10 ^ (n - 1 - i) - 10 ^ i)
  rw [hA, hB, ofDigits_sub_reverse_toAscList D, hDsum]
  have hdiff_eq : diffSeq (n / 2) D.toAscList = (ofList (diffSeq (n / 2) D.toAscList)).toDescList := by
    apply eq_toDescList_of_sorted
    · rw [← hDsum]; exact pairwise_ge_diffSeq D (by omega)
    · rw [← hA]; exact hdiff_lt
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← hdiff_eq]
  unfold diffSeq
  rw [length_toAscList, hDsum]
  unfold List.getD
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl
end CVec
end A164736
namespace A164736
private lemma minimalPeriod_eq_five_iff {α : Type*} (f : α → α) (x : α) :
    Function.minimalPeriod f x = 5 ↔ f^[5] x = x ∧ f x ≠ x := by
  constructor
  · intro h
    have hp : Function.IsPeriodicPt f 5 x := h ▸ Function.isPeriodicPt_minimalPeriod f x
    refine ⟨hp, fun h1 => ?_⟩
    have hp1 : Function.IsPeriodicPt f 1 x := h1
    have hdvd : Function.minimalPeriod f x = 1 := Nat.dvd_one.mp hp1.minimalPeriod_dvd
    omega
  · rintro ⟨h5, h1⟩
    have hp : Function.IsPeriodicPt f 5 x := h5
    have hdvd : Function.minimalPeriod f x ∣ 5 := hp.minimalPeriod_dvd
    have hpos : 0 < Function.minimalPeriod f x := hp.minimalPeriod_pos (by decide)
    have hle : Function.minimalPeriod f x ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    have hne1 : Function.minimalPeriod f x ≠ 1 := by
      intro he1
      have hp1 : Function.IsPeriodicPt f 1 x := he1 ▸ Function.isPeriodicPt_minimalPeriod f x
      exact h1 hp1
    set d := Function.minimalPeriod f x
    interval_cases d
    · contradiction
    · exfalso; revert hdvd; decide
    · exfalso; revert hdvd; decide
    · exfalso; revert hdvd; decide
    · rfl
namespace CVec
private def isValidCVec (v : CVec) : Prop :=
  0 < v.posSum ∧ ¬(v.posSum = 1 ∧ v.dMax = 1)
private instance : DecidablePred isValidCVec := fun v => by
  unfold isValidCVec; infer_instance
private lemma toDescList_eq_toPosDescList_append (v : CVec) :
    v.toDescList = v.toPosDescList ++ List.replicate v.c0 0 := by
  simp [toDescList, toPosDescList, List.append_assoc]
private lemma count_toPosDescList (v : CVec) {k : ℕ} (hk1 : 1 ≤ k) :
    v.toPosDescList.count k = v.get k := by
  have h1 : v.toDescList.count k = v.get k := by
    rw [toDescList_eq_reverse_toAscList, List.count_reverse, count_toAscList]
  rw [toDescList_eq_toPosDescList_append, List.count_append, List.count_replicate] at h1
  have h0 : (0 == k) = false := beq_false_of_ne (by omega)
  rw [h0] at h1
  simpa using h1
private lemma mem_toPosDescList_bounds {v : CVec} {x : ℕ} (hx : x ∈ v.toPosDescList) :
    1 ≤ x ∧ x ≤ 9 := by
  unfold toPosDescList at hx
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ((((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) |
    ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega
private lemma pairwise_ge_toPosDescList (v : CVec) :
    List.Pairwise (fun a b => b ≤ a) v.toPosDescList := by
  have hrev : List.Pairwise (fun a b => b ≤ a) v.toAscList.reverse :=
    List.pairwise_reverse.mpr (pairwise_le_toAscList v)
  rw [← toDescList_eq_reverse_toAscList, toDescList_eq_toPosDescList_append] at hrev
  exact (List.pairwise_append.mp hrev).1
private lemma head_toPosDescList {v : CVec} (hpos : 0 < v.posSum) :
    v.toPosDescList = v.dMax :: v.toPosDescList.tail := by
  have hlen : v.toPosDescList.length = v.posSum := length_toPosDescList v
  cases hP : v.toPosDescList with
  | nil => rw [hP] at hlen; simp at hlen; omega
  | cons a t =>
    simp only [List.tail_cons, List.cons.injEq, and_true]
    have ha_mem : a ∈ v.toPosDescList := by rw [hP]; simp
    have ⟨ha1, ha9⟩ := mem_toPosDescList_bounds ha_mem
    have ha_cnt : 0 < v.get a := by
      rw [← count_toPosDescList v ha1]
      exact List.count_pos_iff.mpr ha_mem
    have ha_le : a ≤ v.dMax := by
      by_contra hgt
      have := get_eq_zero_of_gt_dMax ha9 (Nat.lt_of_not_ge hgt)
      omega
    have hdx_mem : v.dMax ∈ a :: t := by
      rw [← hP, ← List.count_pos_iff, count_toPosDescList v (dMax_bounds v).1]
      exact dMax_pos hpos
    have hpw := pairwise_ge_toPosDescList v
    rw [hP, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hdx_mem with rfl | ht
    · rfl
    · have := hpw.1 v.dMax ht; omega
private lemma reverse_toPosDescList {v : CVec} (hpos : 0 < v.posSum) :
    v.toPosDescList.reverse = v.dMin :: v.toPosDescList.dropLast.reverse := by
  have hlen : v.toPosDescList.length = v.posSum := length_toPosDescList v
  have hne : v.toPosDescList ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
  have hdl := List.dropLast_append_getLast hne
  set b := v.toPosDescList.getLast hne
  have hrev_eq : v.toPosDescList.reverse = b :: v.toPosDescList.dropLast.reverse := by
    conv_lhs => rw [← hdl]
    simp
  rw [hrev_eq]
  simp only [List.cons.injEq, and_true]
  have hb_mem : b ∈ v.toPosDescList := List.getLast_mem hne
  have ⟨hb1, _⟩ := mem_toPosDescList_bounds hb_mem
  have hb_cnt : 0 < v.get b := by
    rw [← count_toPosDescList v hb1]
    exact List.count_pos_iff.mpr hb_mem
  have hdm_le : v.dMin ≤ b := by
    by_contra hlt
    have := get_eq_zero_of_lt_dMin hb1 (Nat.lt_of_not_ge hlt)
    omega
  have hdm_mem : v.dMin ∈ b :: v.toPosDescList.dropLast.reverse := by
    rw [← hrev_eq, List.mem_reverse, ← List.count_pos_iff, count_toPosDescList v (dMin_bounds v).1]
    exact dMin_pos hpos
  have hpw : List.Pairwise (· ≤ ·) (b :: v.toPosDescList.dropLast.reverse) := by
    rw [← hrev_eq, List.pairwise_reverse]
    exact pairwise_ge_toPosDescList v
  rw [List.pairwise_cons] at hpw
  rcases List.mem_cons.mp hdm_mem with heq | ht
  · exact heq.symm
  · have := hpw.1 v.dMin ht; omega
private lemma ofDigits_append_ten (A B : List ℕ) :
    Nat.ofDigits 10 (A ++ B) = Nat.ofDigits 10 A + 10 ^ A.length * Nat.ofDigits 10 B := by
  induction A with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']
    ring
private lemma ofDigits_lt_pow {L : List ℕ} (hlt : ∀ d ∈ L, d < 10) :
    Nat.ofDigits 10 L < 10 ^ L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    have ha : a < 10 := hlt a (by simp)
    have ht : Nat.ofDigits 10 t < 10 ^ t.length := ih (fun d hd => hlt d (by simp [hd]))
    omega
private lemma pow_pred_le_of_digits_len {n x : ℕ} (hn : 1 ≤ n) (hlen : (Nat.digits 10 x).length = n) :
    10 ^ (n - 1) ≤ x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hlen
    omega
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx0
  have hlast_ne : (Nat.digits 10 x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hx0
  have hlast_pos : 1 ≤ (Nat.digits 10 x).getLast hne := by omega
  have hdl := (List.dropLast_append_getLast hne).symm
  have hx_eq : x = Nat.ofDigits 10 (Nat.digits 10 x) := (Nat.ofDigits_digits 10 x).symm
  rw [hx_eq, hdl, ofDigits_append_ten]
  have hdlen : (Nat.digits 10 x).dropLast.length = n - 1 := by
    rw [List.length_dropLast, hlen]
  rw [hdlen, Nat.ofDigits_singleton]
  have hmul : 10 ^ (n - 1) * 1 ≤ 10 ^ (n - 1) * (Nat.digits 10 x).getLast hne :=
    Nat.mul_le_mul_left _ hlast_pos
  omega
private lemma valOf_eq_posDesc_sum {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) :
    valOf n v = ∑ i ∈ Finset.range v.posSum, v.toPosDescList.getD i 0 * (10 ^ (n - 1 - i) - 10 ^ i) := by
  unfold valOf
  have hm : v.posSum ≤ n / 2 := by unfold sum posSum at *; omega
  have hsplit : n / 2 = v.posSum + (n / 2 - v.posSum) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (n / 2 - v.posSum),
      v.toDescList.getD (v.posSum + x) 0 * (10 ^ (n - 1 - (v.posSum + x)) - 10 ^ (v.posSum + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    have hget : v.toDescList.getD (v.posSum + x) 0 = 0 := by
      rw [toDescList_eq_toPosDescList_append]
      unfold List.getD
      rw [List.getElem?_append_right (by rw [length_toPosDescList]; omega), List.getElem?_replicate]
      split_ifs <;> rfl
    rw [hget, zero_mul]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [toDescList_eq_toPosDescList_append]
  unfold List.getD
  rw [List.getElem?_append_left (by rw [length_toPosDescList]; exact hi)]
private lemma digits_valOf_len_ne_of_invalid {n : ℕ} {v : CVec} (hn : 1 ≤ n)
    (hsum : v.sum = n / 2) (hinv : ¬isValidCVec v) :
    (Nat.digits 10 (valOf n v)).length ≠ n := by
  intro hlen
  have hge := pow_pred_le_of_digits_len hn hlen
  unfold isValidCVec at hinv
  rcases Nat.eq_zero_or_pos v.posSum with h0 | hpos
  · rw [valOf_eq_posDesc_sum hsum, h0] at hge
    simp at hge
  · have h1 : v.posSum = 1 ∧ v.dMax = 1 := by tauto
    rcases h1 with ⟨hp1, hdx1⟩
    have hhead := head_toPosDescList hpos
    have htl_len : v.toPosDescList.tail.length = 0 := by
      rw [List.length_tail, length_toPosDescList, hp1]
    have htl_nil : v.toPosDescList.tail = [] := List.eq_nil_of_length_eq_zero htl_len
    rw [hdx1, htl_nil] at hhead
    rw [valOf_eq_posDesc_sum hsum, hp1, Finset.sum_range_one, hhead] at hge
    simp only [List.getD_cons_zero, one_mul, pow_zero, Nat.sub_zero] at hge
    have : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ 10 (by decide)
    omega
private def explicitDigits (p : ℕ) (v : CVec) : List ℕ :=
  ([10 - v.dMax] ++ v.toPosDescList.tail.map (9 - ·)) ++
    List.replicate (2 * v.c0 + p) 9 ++
    ([v.dMin - 1] ++ v.toPosDescList.dropLast.reverse)
private lemma ofDigits_nine_sub_map {t : List ℕ} (ht : ∀ x ∈ t, x ≤ 9) :
    Nat.ofDigits 10 (t.map (9 - ·)) + Nat.ofDigits 10 t = 10 ^ t.length - 1 := by
  induction t with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ']
    have ha : a ≤ 9 := ht a (by simp)
    have hs := ih (fun x hx => ht x (by simp [hx]))
    have hpow : 1 ≤ 10 ^ s.length := Nat.one_le_pow _ 10 (by decide)
    omega
private lemma ofDigits_explicitDigits {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) (hpos : 0 < v.posSum) :
    Nat.ofDigits 10 (explicitDigits (n % 2) v) = valOf n v := by
  set p := n % 2
  set m' := v.posSum
  set k0 := 2 * v.c0 + p
  have hn_eq : n = 2 * m' + k0 := by
    have : v.sum = v.c0 + m' := by dsimp only [m']; unfold sum posSum; omega
    omega
  set P := v.toPosDescList
  have hPlen : P.length = m' := length_toPosDescList v
  have hPhead : P = v.dMax :: P.tail := head_toPosDescList hpos
  have hPrev : P.reverse = v.dMin :: P.dropLast.reverse := reverse_toPosDescList hpos
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have htail_le : ∀ x ∈ P.tail, x ≤ 9 := by
    intro x hx
    have hxP : x ∈ P := by rw [hPhead]; exact List.mem_cons_of_mem _ hx
    exact (mem_toPosDescList_bounds hxP).2
  have hlow : Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·)) + Nat.ofDigits 10 P = 10 ^ m' := by
    have h1 := ofDigits_nine_sub_map htail_le
    have htl_len : P.tail.length = m' - 1 := by rw [List.length_tail, hPlen]
    rw [htl_len] at h1
    have hP_ofd : Nat.ofDigits 10 P = v.dMax + 10 * Nat.ofDigits 10 P.tail := by
      conv_lhs => rw [hPhead]
      rw [Nat.ofDigits_cons]
    have hL_ofd : Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·)) =
        (10 - v.dMax) + 10 * Nat.ofDigits 10 (P.tail.map (9 - ·)) := by
      rw [List.singleton_append, Nat.ofDigits_cons]
    have hm'_succ : m' = (m' - 1) + 1 := by omega
    have hpow : 1 ≤ 10 ^ (m' - 1) := Nat.one_le_pow _ 10 (by decide)
    have hpow_succ : 10 ^ m' = 10 * 10 ^ (m' - 1) := by conv_lhs => rw [hm'_succ, pow_succ']
    omega
  have hhigh : Nat.ofDigits 10 ([v.dMin - 1] ++ P.dropLast.reverse) + 1 = Nat.ofDigits 10 P.reverse := by
    rw [List.singleton_append, hPrev, Nat.ofDigits_cons, Nat.ofDigits_cons]
    omega
  unfold explicitDigits
  rw [ofDigits_append_ten, ofDigits_append_ten]
  have hlen1 : ([10 - v.dMax] ++ P.tail.map (9 - ·)).length = m' := by
    simp [hPlen]; omega
  have hlen2 : (([10 - v.dMax] ++ P.tail.map (9 - ·)) ++ List.replicate k0 9).length = m' + k0 := by
    rw [List.length_append, hlen1, List.length_replicate]
  change Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·)) +
      10 ^ ([10 - v.dMax] ++ P.tail.map (9 - ·)).length * Nat.ofDigits 10 (List.replicate k0 9) +
      10 ^ (([10 - v.dMax] ++ P.tail.map (9 - ·)) ++ List.replicate k0 9).length *
        Nat.ofDigits 10 ([v.dMin - 1] ++ P.dropLast.reverse) = valOf n v
  rw [hlen1, hlen2, ofDigits_replicate_nine]
  set A_val : ℕ := Nat.ofDigits 10 ([10 - v.dMax] ++ P.tail.map (9 - ·))
  set B_val : ℕ := Nat.ofDigits 10 ([v.dMin - 1] ++ P.dropLast.reverse)
  set P_val : ℕ := Nat.ofDigits 10 P
  set R_val : ℕ := Nat.ofDigits 10 P.reverse
  have hk0_pow : 1 ≤ 10 ^ k0 := Nat.one_le_pow _ 10 (by decide)
  have hz_lhs : ((A_val + 10 ^ m' * (10 ^ k0 - 1) + 10 ^ (m' + k0) * B_val : ℕ) : ℤ) =
      (10 : ℤ) ^ (m' + k0) * (R_val : ℤ) - (P_val : ℤ) := by
    have hl1 : (A_val : ℤ) + (P_val : ℤ) = ((10 ^ m' : ℕ) : ℤ) := by exact_mod_cast hlow
    have hh1 : (B_val : ℤ) + 1 = (R_val : ℤ) := by exact_mod_cast hhigh
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk0_pow, Nat.cast_one]
    have hpow_m : ((10 ^ m' : ℕ) : ℤ) = (10 : ℤ) ^ m' := by push_cast; rfl
    have hpow_k : ((10 ^ k0 : ℕ) : ℤ) = (10 : ℤ) ^ k0 := by push_cast; rfl
    have hpow_mk : ((10 ^ (m' + k0) : ℕ) : ℤ) = (10 : ℤ) ^ m' * (10 : ℤ) ^ k0 := by
      push_cast; exact pow_add 10 m' k0
    rw [hpow_m] at hl1 ⊢
    rw [hpow_k, hpow_mk, pow_add]
    linear_combination hl1 + (10 : ℤ) ^ m' * (10 : ℤ) ^ k0 * hh1
  rw [valOf_eq_posDesc_sum hsum]
  have hz_rhs : ((∑ i ∈ Finset.range m', P.getD i 0 * (10 ^ (n - 1 - i) - 10 ^ i) : ℕ) : ℤ) =
      (10 : ℤ) ^ (m' + k0) * (R_val : ℤ) - (P_val : ℤ) := by
    dsimp only [R_val, P_val]
    rw [ofDigits_eq_sum P.reverse, ofDigits_eq_sum P, List.length_reverse, hPlen]
    push_cast
    have href : ∑ i ∈ Finset.range m', (P.reverse.getD i 0 : ℤ) * (10 : ℤ) ^ i =
        ∑ i ∈ Finset.range m', (P.getD i 0 : ℤ) * (10 : ℤ) ^ (m' - 1 - i) := by
      conv_lhs => rw [← Finset.sum_range_reflect (fun j => (P.reverse.getD j 0 : ℤ) * (10 : ℤ) ^ j) m']
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [getD_reverse (by rw [hPlen]; omega), hPlen, show m' - 1 - (m' - 1 - i) = i by omega]
    rw [href, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hpow_le : 10 ^ i ≤ 10 ^ (n - 1 - i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.cast_sub hpow_le]
    push_cast
    have hexp : (m' + k0) + (m' - 1 - i) = n - 1 - i := by omega
    rw [← hexp, pow_add]
    ring
  exact Int.ofNat.inj (hz_lhs.trans hz_rhs.symm)
private lemma getLast_eq_of_eq {X Y : List ℕ} (h : X = Y) (hX : X ≠ []) (hY : Y ≠ []) :
    X.getLast hX = Y.getLast hY := by
  subst h; rfl
private lemma getLast_append_right {A B : List ℕ} (hB : B ≠ []) (hAB : A ++ B ≠ []) :
    (A ++ B).getLast hAB = B.getLast hB := by
  induction A with
  | nil => rfl
  | cons a t ih =>
    have htB : t ++ B ≠ [] := by simp [hB]
    exact (List.getLast_cons htB).trans (ih htB)
private lemma getLast_explicitDigits_ne_zero {p : ℕ} {v : CVec} (hval : isValidCVec v)
    (hne : explicitDigits p v ≠ []) :
    (explicitDigits p v).getLast hne ≠ 0 := by
  obtain ⟨hpos, hnot11⟩ := hval
  let L := ([10 - v.dMax] ++ v.toPosDescList.tail.map (9 - ·)) ++ List.replicate (2 * v.c0 + p) 9
  let R := [v.dMin - 1] ++ v.toPosDescList.dropLast.reverse
  have hRne : R ≠ [] := by simp [R]
  have hLRne : L ++ R ≠ [] := by simp [R]
  have hgl : (explicitDigits p v).getLast hne = R.getLast hRne :=
    (getLast_eq_of_eq rfl hne hLRne).trans (getLast_append_right hRne hLRne)
  rw [hgl]
  rcases v.toPosDescList.dropLast.reverse.eq_nil_or_concat with hnil | ⟨pref, last, hcat⟩
  · have hR_sin : R = [v.dMin - 1] := by simp [R, hnil]
    have hRgl : R.getLast hRne = v.dMin - 1 :=
      getLast_eq_of_eq hR_sin hRne (by simp)
    rw [hRgl]
    have hdl_len : v.toPosDescList.dropLast.length = 0 := by
      have := congrArg List.length hnil
      simpa using this
    rw [List.length_dropLast, length_toPosDescList] at hdl_len
    have hp1 : v.posSum = 1 := by omega
    have hdx_ge2 : 2 ≤ v.dMax := by
      have := (dMax_bounds v).1
      by_contra hlt; exact hnot11 ⟨hp1, by omega⟩
    have hP1 := head_toPosDescList hpos
    have htl_nil : v.toPosDescList.tail = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_tail, length_toPosDescList, hp1])
    rw [htl_nil] at hP1
    have hPrev := reverse_toPosDescList hpos
    rw [hP1] at hPrev
    simp at hPrev
    omega
  · have hmem_last : last ∈ v.toPosDescList.dropLast.reverse := by
      rw [hcat]; simp
    have hxP : last ∈ v.toPosDescList := List.dropLast_subset _ (List.mem_reverse.mp hmem_last)
    have ⟨hlast1, _⟩ := mem_toPosDescList_bounds hxP
    have hR_eq : R = ([v.dMin - 1] ++ pref) ++ [last] := by
      simp [R, hcat]
    have hcat_ne : ([v.dMin - 1] ++ pref) ++ [last] ≠ [] := by simp
    have hRgl : R.getLast hRne = last :=
      (getLast_eq_of_eq hR_eq hRne hcat_ne).trans (getLast_append_right (by simp) hcat_ne)
    rw [hRgl]
    omega
private lemma digits_valOf_eq_explicitDigits {n : ℕ} {v : CVec}
    (hsum : v.sum = n / 2) (hval : isValidCVec v) :
    Nat.digits 10 (valOf n v) = explicitDigits (n % 2) v := by
  have hpos : 0 < v.posSum := hval.1
  rw [← ofDigits_explicitDigits hsum hpos]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro d hd
    unfold explicitDigits at hd
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_replicate,
      List.mem_reverse] at hd
    have ⟨hdx1, _⟩ := dMax_bounds v
    have ⟨_, hdm9⟩ := dMin_bounds v
    rcases hd with ((rfl | ⟨x, hx, rfl⟩) | ⟨_, rfl⟩) | (rfl | hx)
    · omega
    · have hxP : x ∈ v.toPosDescList := by
        rw [head_toPosDescList hpos]; exact List.mem_cons_of_mem _ hx
      have := mem_toPosDescList_bounds hxP; omega
    · decide
    · omega
    · have hdP : d ∈ v.toPosDescList := List.dropLast_subset _ hx
      have := mem_toPosDescList_bounds hdP; omega
  · exact fun hne => getLast_explicitDigits_ne_zero hval hne
private lemma length_explicitDigits {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) (hpos : 0 < v.posSum) :
    (explicitDigits (n % 2) v).length = n := by
  unfold explicitDigits
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_tail,
    List.length_replicate, List.length_reverse, List.length_dropLast, length_toPosDescList]
  have : v.sum = v.c0 + v.posSum := by unfold sum posSum; omega
  omega
private lemma count_nine_sub_map {L : List ℕ} (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 9) {d : ℕ} (hd : d ≤ 9) :
    (L.map (9 - ·)).count d = L.count (9 - d) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    have ⟨ha1, ha9⟩ := hL a (by simp)
    have iht := ih (fun x hx => hL x (by simp [hx]))
    rw [iht]
    split_ifs <;> omega
private lemma ofList_explicitDigits {p : ℕ} {v : CVec} (hval : isValidCVec v) :
    ofList (explicitDigits p v) = digitCounts p v := by
  obtain ⟨hpos, _⟩ := hval
  have hPhead : v.toPosDescList = v.dMax :: v.toPosDescList.tail := head_toPosDescList hpos
  have hPrev : v.toPosDescList.reverse = v.dMin :: v.toPosDescList.dropLast.reverse :=
    reverse_toPosDescList hpos
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have hcnt_tail : ∀ k, 1 ≤ k →
      v.toPosDescList.tail.count k = v.get k - (if v.dMax = k then 1 else 0) := by
    intro k hk1
    have h1 := congrArg (fun L => L.count k) hPhead
    simp only [count_toPosDescList v hk1, List.count_cons, beq_iff_eq] at h1
    omega
  have hcnt_dl : ∀ k, 1 ≤ k →
      v.toPosDescList.dropLast.reverse.count k = v.get k - (if v.dMin = k then 1 else 0) := by
    intro k hk1
    have h1 := congrArg (fun L => L.count k) hPrev
    simp only [List.count_reverse, count_toPosDescList v hk1, List.count_cons, beq_iff_eq] at h1
    rw [List.count_reverse]
    omega
  have htail_bds : ∀ x ∈ v.toPosDescList.tail, 1 ≤ x ∧ x ≤ 9 := by
    intro x hx
    have hxP : x ∈ v.toPosDescList := by rw [hPhead]; exact List.mem_cons_of_mem _ hx
    exact mem_toPosDescList_bounds hxP
  have hcnt_rep : ∀ d, (List.replicate (2 * v.c0 + p) 9).count d = if 9 = d then 2 * v.c0 + p else 0 := by
    intro d; rw [List.count_replicate]; simp [beq_iff_eq]
  have hcnt_dl0 : v.toPosDescList.dropLast.reverse.count 0 = 0 := by
    rw [List.count_eq_zero]
    intro h0
    have hxP : 0 ∈ v.toPosDescList := List.dropLast_subset _ (List.mem_reverse.mp h0)
    have := (mem_toPosDescList_bounds hxP).1; omega
  have hcnt_tail0 : v.toPosDescList.tail.count 0 = 0 := by
    rw [List.count_eq_zero]
    intro h0
    have hxP : 0 ∈ v.toPosDescList := by rw [hPhead]; exact List.mem_cons_of_mem _ h0
    have := (mem_toPosDescList_bounds hxP).1; omega
  have hc : ∀ d ≤ 9, (explicitDigits p v).count d =
      (if 10 - v.dMax = d then 1 else 0) + v.toPosDescList.tail.count (9 - d) +
      (if 9 = d then 2 * v.c0 + p else 0) +
      (if v.dMin - 1 = d then 1 else 0) + v.toPosDescList.dropLast.reverse.count d := by
    intro d hd9
    unfold explicitDigits
    simp only [List.count_append, List.count_singleton, beq_iff_eq,
      count_nine_sub_map htail_bds hd9, hcnt_rep d]
    omega
  apply CVec.ext
  · change (explicitDigits p v).count 0 = _; rw [hc 0 (by decide), hcnt_tail 9 (by decide), hcnt_dl0]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show 10 - dx ≠ 0 by omega), if_neg (show (9 : ℕ) ≠ 0 by decide),
      show (dm - 1 = 0) ↔ (dm = 1) by omega]; omega
  · change (explicitDigits p v).count 1 = _; rw [hc 1 (by decide), hcnt_tail 8 (by decide), hcnt_dl 1 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 1 by decide), show (10 - dx = 1) ↔ (dx = 9) by omega,
      show (dm - 1 = 1) ↔ (dm = 2) by omega]; omega
  · change (explicitDigits p v).count 2 = _; rw [hc 2 (by decide), hcnt_tail 7 (by decide), hcnt_dl 2 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 2 by decide), show (10 - dx = 2) ↔ (dx = 8) by omega,
      show (dm - 1 = 2) ↔ (dm = 3) by omega]; omega
  · change (explicitDigits p v).count 3 = _; rw [hc 3 (by decide), hcnt_tail 6 (by decide), hcnt_dl 3 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 3 by decide), show (10 - dx = 3) ↔ (dx = 7) by omega,
      show (dm - 1 = 3) ↔ (dm = 4) by omega]; omega
  · change (explicitDigits p v).count 4 = _; rw [hc 4 (by decide), hcnt_tail 5 (by decide), hcnt_dl 4 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 4 by decide), show (10 - dx = 4) ↔ (dx = 6) by omega,
      show (dm - 1 = 4) ↔ (dm = 5) by omega]; omega
  · change (explicitDigits p v).count 5 = _; rw [hc 5 (by decide), hcnt_tail 4 (by decide), hcnt_dl 5 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 5 by decide), show (10 - dx = 5) ↔ (dx = 5) by omega,
      show (dm - 1 = 5) ↔ (dm = 6) by omega]; omega
  · change (explicitDigits p v).count 6 = _; rw [hc 6 (by decide), hcnt_tail 3 (by decide), hcnt_dl 6 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 6 by decide), show (10 - dx = 6) ↔ (dx = 4) by omega,
      show (dm - 1 = 6) ↔ (dm = 7) by omega]; omega
  · change (explicitDigits p v).count 7 = _; rw [hc 7 (by decide), hcnt_tail 2 (by decide), hcnt_dl 7 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 7 by decide), show (10 - dx = 7) ↔ (dx = 3) by omega,
      show (dm - 1 = 7) ↔ (dm = 8) by omega]; omega
  · change (explicitDigits p v).count 8 = _; rw [hc 8 (by decide), hcnt_tail 1 (by decide), hcnt_dl 8 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [if_neg (show (9 : ℕ) ≠ 8 by decide), show (10 - dx = 8) ↔ (dx = 2) by omega,
      show (dm - 1 = 8) ↔ (dm = 9) by omega]; omega
  · change (explicitDigits p v).count 9 = _; rw [hc 9 (by decide), hcnt_tail0, hcnt_dl 9 (by decide)]
    simp only [digitCounts, get]; generalize v.dMin = dm at *; generalize v.dMax = dx at *
    simp only [ite_true, if_neg (show dm - 1 ≠ 9 by omega),
      show (10 - dx = 9) ↔ (dx = 1) by omega]; omega
private theorem valOf_valid_bridge {n : ℕ} {v : CVec} (hsum : v.sum = n / 2) (hval : isValidCVec v) :
    (Nat.digits 10 (valOf n v)).length = n ∧
      valOf n v < 10 ^ n ∧
      countsOf n (valOf n v) = nextCVec (n % 2) v := by
  have hdig := digits_valOf_eq_explicitDigits hsum hval
  have hlen : (Nat.digits 10 (valOf n v)).length = n := by
    rw [hdig, length_explicitDigits hsum hval.1]
  have hlt_pow : valOf n v < 10 ^ n := by
    have h1 := ofDigits_lt_pow (L := Nat.digits 10 (valOf n v))
      (fun d hd => Nat.digits_lt_base (by decide) hd)
    rw [Nat.ofDigits_digits, hlen] at h1
    exact h1
  refine ⟨hlen, hlt_pow, ?_⟩
  unfold countsOf nextCVec
  set E := explicitDigits (n % 2) v
  rw [hdig, ← hsum]
  set A := E.mergeSort fun a b => decide (a ≤ b)
  have hperm : A.Perm E := List.mergeSort_perm E _
  have hsort : List.Pairwise (· ≤ ·) A :=
    (List.pairwise_mergeSort (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) E).imp (by simp)
  have hltA : ∀ d ∈ A, d < 10 := by
    intro d hd
    have hdE : d ∈ Nat.digits 10 (valOf n v) := by rw [hdig]; exact hperm.subset hd
    exact Nat.digits_lt_base (by decide) hdE
  have hofA : ofList A = digitCounts (n % 2) v := by
    have h1 : ofList A = ofList E := by apply CVec.ext <;> simp [ofList, hperm.count_eq]
    rw [h1, ofList_explicitDigits hval]
  have hA : A = (digitCounts (n % 2) v).toAscList := by
    rw [eq_toAscList_of_sorted hsort hltA, hofA]
  rw [hA]
  apply ofList_diffSeq_toAscList
  rw [sum_digitCounts hval.1]
  omega
private lemma sum_pairDiffCVec {m : ℕ} {D : CVec} (hm : 2 * m ≤ D.sum) :
    (pairDiffCVec m D).sum = m := by
  rw [← ofList_diffSeq_toAscList D hm]
  have hlt : ∀ d ∈ diffSeq m D.toAscList, d < 10 := by
    intro d hd
    unfold diffSeq at hd
    rw [List.mem_map] at hd
    rcases hd with ⟨i, _, rfl⟩
    have := toAscList_getD_lt_ten D (D.toAscList.length - 1 - i)
    omega
  rw [sum_ofList_of_lt_ten hlt]
  simp [diffSeq]
private lemma sum_nextCVec {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    (nextCVec p v).sum = v.sum := by
  unfold nextCVec
  apply sum_pairDiffCVec
  rw [sum_digitCounts hpos]
  omega
private def cvecSet (m : ℕ) : Finset CVec :=
  (Finset.range (m + 1)).biUnion fun c0 =>
  (Finset.range (m - c0 + 1)).biUnion fun c1 =>
  (Finset.range (m - c0 - c1 + 1)).biUnion fun c2 =>
  (Finset.range (m - c0 - c1 - c2 + 1)).biUnion fun c3 =>
  (Finset.range (m - c0 - c1 - c2 - c3 + 1)).biUnion fun c4 =>
  (Finset.range (m - c0 - c1 - c2 - c3 - c4 + 1)).biUnion fun c5 =>
  (Finset.range (m - c0 - c1 - c2 - c3 - c4 - c5 + 1)).biUnion fun c6 =>
  (Finset.range (m - c0 - c1 - c2 - c3 - c4 - c5 - c6 + 1)).biUnion fun c7 =>
  (Finset.range (m - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7 + 1)).biUnion fun c8 =>
    {⟨c0, c1, c2, c3, c4, c5, c6, c7, c8,
        m - c0 - c1 - c2 - c3 - c4 - c5 - c6 - c7 - c8⟩}
private lemma mem_cvecSet_iff (m : ℕ) (v : CVec) : v ∈ cvecSet m ↔ v.sum = m := by
  unfold cvecSet sum
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨c0, _, c1, _, c2, _, c3, _, c4, _, c5, _, c6, _, c7, _, c8, _, rfl⟩
    dsimp only; omega
  · intro h
    refine ⟨v.c0, by omega, v.c1, by omega, v.c2, by omega, v.c3, by omega,
      v.c4, by omega, v.c5, by omega, v.c6, by omega, v.c7, by omega,
      v.c8, by omega, ?_⟩
    apply CVec.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only; omega
private def isValidOrbit5 (T : CVec → CVec) (v : CVec) : Prop :=
  isValidCVec v ∧ isValidCVec (T v) ∧ isValidCVec (T^[2] v) ∧
    isValidCVec (T^[3] v) ∧ isValidCVec (T^[4] v)
private instance (T : CVec → CVec) : DecidablePred (isValidOrbit5 T) := fun v => by
  unfold isValidOrbit5; infer_instance
private lemma isValidOrbit5_iff (T : CVec → CVec) (v : CVec) :
    isValidOrbit5 T v ↔ ∀ i < 5, isValidCVec (T^[i] v) := by
  unfold isValidOrbit5
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i hi
    interval_cases i <;> simpa
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩
private def cvecPtsWith (m : ℕ) (T : CVec → CVec) : Finset CVec :=
  (cvecSet m).filter fun v => isValidOrbit5 T v ∧ T^[5] v = v ∧ T v ≠ v
private def cvecPts (n : ℕ) : Finset CVec :=
  cvecPtsWith (n / 2) (nextCVec (n % 2))
end CVec
private theorem card_pts_zero : (pts 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  simp only [pts, Finset.mem_filter, Finset.mem_range, pow_zero, Nat.lt_one_iff] at hx
  rcases hx with ⟨rfl, hper, _⟩
  rw [minimalPeriod_eq_five_iff] at hper
  have hK0 : K 0 = 0 := by unfold K; simp
  exact hper.2 hK0
private lemma card_pts_eq_card_cvecPtsWith {n : ℕ} (hn : 1 ≤ n) (T : CVec → CVec)
    (hT_bridge : ∀ v : CVec, v.sum = n / 2 → CVec.isValidCVec v →
      (Nat.digits 10 (CVec.valOf n v)).length = n ∧
        CVec.valOf n v < 10 ^ n ∧
        CVec.countsOf n (CVec.valOf n v) = T v)
    (hT_sum : ∀ v : CVec, 0 < v.posSum → (T v).sum = v.sum) :
    (pts n).card = (CVec.cvecPtsWith (n / 2) T).card := by
  have h_fwd : ∀ x : ℕ, K^[5] x = x → (∀ i < 5, (Nat.digits 10 (K^[i] x)).length = n) →
      (∀ j < 5, CVec.countsOf n (K^[j] x) = T^[j] (CVec.countsOf n x) ∧
        CVec.isValidCVec (T^[j] (CVec.countsOf n x)) ∧
        K^[j + 1] x = CVec.valOf n (T^[j] (CVec.countsOf n x))) := by
    intro x hK5 hlen5 j hj
    induction j with
    | zero =>
      dsimp only [Function.iterate_zero, id_eq, zero_add, Function.iterate_one]
      obtain ⟨hcsum, hKeq⟩ := CVec.K_eq_valOf_countsOf (hlen5 0 (by decide))
      have hval : CVec.isValidCVec (CVec.countsOf n x) := by
        by_contra hinv
        have hne := CVec.digits_valOf_len_ne_of_invalid hn hcsum hinv
        rw [← hKeq] at hne
        exact hne (hlen5 1 (by decide))
      exact ⟨rfl, hval, hKeq⟩
    | succ j ih =>
      obtain ⟨ih_c, ih_v, ih_K⟩ := ih (by omega)
      have hsum_j : (T^[j] (CVec.countsOf n x)).sum = n / 2 := by
        rw [← ih_c]; exact (CVec.K_eq_valOf_countsOf (hlen5 j (by omega))).1
      obtain ⟨_, _, hcnt_next⟩ := hT_bridge _ hsum_j ih_v
      have hc_succ : CVec.countsOf n (K^[j + 1] x) = T^[j + 1] (CVec.countsOf n x) := by
        rw [ih_K, hcnt_next, Function.iterate_succ_apply']
      obtain ⟨hcsum_s, hKeq_s⟩ := CVec.K_eq_valOf_countsOf (hlen5 (j + 1) hj)
      have hKj2 : K^[j + 2] x = CVec.valOf n (T^[j + 1] (CVec.countsOf n x)) := by
        rw [Function.iterate_succ_apply', hKeq_s, hc_succ]
      have hval_s : CVec.isValidCVec (T^[j + 1] (CVec.countsOf n x)) := by
        by_contra hinv
        rw [← hc_succ] at hinv
        have hne := CVec.digits_valOf_len_ne_of_invalid hn hcsum_s hinv
        rw [← hKeq_s, ← Function.iterate_succ_apply' K (j + 1) x] at hne
        rcases Nat.lt_or_ge (j + 2) 5 with hj2 | hj2
        · exact hne (hlen5 (j + 2) hj2)
        · have hj5 : j + 2 = 5 := by omega
          change (Nat.digits 10 (K^[j + 2] x)).length ≠ n at hne
          rw [hj5, hK5] at hne
          exact hne (hlen5 0 (by decide))
      exact ⟨hc_succ, hval_s, hKj2⟩
  apply Finset.card_bij (fun x _ => CVec.countsOf n x)
  · intro x hx
    simp only [pts, Finset.mem_filter, Finset.mem_range, minimalPeriod_eq_five_iff] at hx
    rcases hx with ⟨_, ⟨hK5, hK1⟩, hlen5⟩
    have hf := h_fwd x hK5 hlen5
    simp only [CVec.cvecPtsWith, Finset.mem_filter, CVec.mem_cvecSet_iff, CVec.isValidOrbit5_iff]
    have hsum0 : (CVec.countsOf n x).sum = n / 2 :=
      (CVec.K_eq_valOf_countsOf (hlen5 0 (by decide))).1
    have hT5 : T^[5] (CVec.countsOf n x) = CVec.countsOf n x := by
      obtain ⟨hc4, hv4, hK4⟩ := hf 4 (by decide)
      have hsum4 : (T^[4] (CVec.countsOf n x)).sum = n / 2 := by
        rw [← hc4]; exact (CVec.K_eq_valOf_countsOf (hlen5 4 (by decide))).1
      obtain ⟨_, _, hcnt4⟩ := hT_bridge _ hsum4 hv4
      have hx_eq : x = CVec.valOf n (T^[4] (CVec.countsOf n x)) := by
        conv_lhs => rw [← hK5]
        exact hK4
      calc T^[5] (CVec.countsOf n x)
        _ = T (T^[4] (CVec.countsOf n x)) := Function.iterate_succ_apply' T 4 _
        _ = CVec.countsOf n (CVec.valOf n (T^[4] (CVec.countsOf n x))) := hcnt4.symm
        _ = CVec.countsOf n x := by rw [← hx_eq]
    have hT1 : T (CVec.countsOf n x) ≠ CVec.countsOf n x := by
      intro heq
      have hT4_eq : T^[4] (CVec.countsOf n x) = CVec.countsOf n x := by
        have h2 : T^[2] (CVec.countsOf n x) = CVec.countsOf n x := by
          rw [Function.iterate_succ_apply', Function.iterate_one, heq, heq]
        have h3 : T^[3] (CVec.countsOf n x) = CVec.countsOf n x := by
          rw [Function.iterate_succ_apply', h2, heq]
        rw [Function.iterate_succ_apply', h3, heq]
      have hx_eq : x = CVec.valOf n (CVec.countsOf n x) := by
        have := (hf 4 (by decide)).2.2
        rw [hK5, hT4_eq] at this; exact this
      have hKx : K x = CVec.valOf n (CVec.countsOf n x) := (hf 0 (by decide)).2.2
      exact hK1 (hKx.trans hx_eq.symm)
    exact ⟨hsum0, fun i hi => (hf i hi).2.1, hT5, hT1⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [pts, Finset.mem_filter, Finset.mem_range, minimalPeriod_eq_five_iff] at hx₁ hx₂
    have h1 := (h_fwd x₁ hx₁.2.1.1 hx₁.2.2 4 (by decide)).2.2
    have h2 := (h_fwd x₂ hx₂.2.1.1 hx₂.2.2 4 (by decide)).2.2
    rw [hx₁.2.1.1] at h1
    rw [hx₂.2.1.1, ← heq] at h2
    exact h1.trans h2.symm
  · intro v hv
    simp only [CVec.cvecPtsWith, Finset.mem_filter, CVec.mem_cvecSet_iff, CVec.isValidOrbit5_iff] at hv
    rcases hv with ⟨hv_sum, hv_val, hv_T5, hv_T1⟩
    have hv_val_all : ∀ i : ℕ, CVec.isValidCVec (T^[i] v) := by
      intro i
      have hp5 : Function.IsPeriodicPt T 5 v := hv_T5
      have hdiv : i = i % 5 + 5 * (i / 5) := by omega
      have hper_k : T^[5 * (i / 5)] v = v := hp5.mul_const (i / 5)
      rw [hdiv, Function.iterate_add_apply, hper_k]
      exact hv_val (i % 5) (Nat.mod_lt i (by decide))
    have hv_sum_i : ∀ i : ℕ, (T^[i] v).sum = n / 2 := by
      intro i
      induction i with
      | zero => exact hv_sum
      | succ i ih =>
        rw [Function.iterate_succ_apply', hT_sum _ (hv_val_all i).1, ih]
    let x := CVec.valOf n (T^[4] v)
    have hx_iter : ∀ j : ℕ, K^[j] x = CVec.valOf n (T^[4 + j] v) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        obtain ⟨hlen_j, _, hcnt_j⟩ := hT_bridge _ (hv_sum_i (4 + j)) (hv_val_all (4 + j))
        rw [Function.iterate_succ_apply', ih, (CVec.K_eq_valOf_countsOf hlen_j).2, hcnt_j]
        have : T (T^[4 + j] v) = T^[4 + (j + 1)] v := by
          rw [show 4 + (j + 1) = (4 + j) + 1 by omega, Function.iterate_succ_apply']
        rw [this]
    have hcnt_x : CVec.countsOf n x = v := by
      obtain ⟨_, _, hcnt4⟩ := hT_bridge _ (hv_sum_i 4) (hv_val_all 4)
      change CVec.countsOf n (CVec.valOf n (T^[4] v)) = v
      rw [hcnt4, ← Function.iterate_succ_apply' T 4 v, hv_T5]
    have hx_lt : x < 10 ^ n := (hT_bridge _ (hv_sum_i 4) (hv_val_all 4)).2.1
    have hx_len5 : ∀ i < 5, (Nat.digits 10 (K^[i] x)).length = n := by
      intro i _
      rw [hx_iter i]
      exact (hT_bridge _ (hv_sum_i (4 + i)) (hv_val_all (4 + i))).1
    have hK5 : K^[5] x = x := by
      rw [hx_iter 5]
      have h9 : T^[4 + 5] v = T^[4] v := by
        rw [Function.iterate_add_apply, hv_T5]
      rw [h9]
    have hK1 : K x ≠ x := by
      intro heq
      have hc1 : CVec.countsOf n (K x) = T v := by
        change CVec.countsOf n (K^[1] x) = T v
        rw [hx_iter 1]
        obtain ⟨_, _, hcnt5⟩ := hT_bridge _ (hv_sum_i 5) (hv_val_all 5)
        have h5 : T^[4 + 1] v = v := hv_T5
        rw [h5] at hcnt5 ⊢
        exact hcnt5
      rw [heq, hcnt_x] at hc1
      exact hv_T1 hc1.symm
    refine ⟨x, ?_, hcnt_x⟩
    simp only [pts, Finset.mem_filter, Finset.mem_range, minimalPeriod_eq_five_iff]
    exact ⟨hx_lt, ⟨hK5, hK1⟩, hx_len5⟩
private theorem card_pts_eq_card_cvecPts {n : ℕ} (hn : 1 ≤ n) :
    (pts n).card = (CVec.cvecPts n).card :=
  card_pts_eq_card_cvecPtsWith hn (CVec.nextCVec (n % 2))
    (fun _ hsum hval => CVec.valOf_valid_bridge hsum hval)
    (fun _ hpos => CVec.sum_nextCVec hpos)
end A164736
namespace A164736
private def bFormula (n : ℕ) : ℕ :=
  if n < 11 ∨ n % 2 = 0 then 0
  else if n = 11 then 1
  else if n = 13 then 3
  else if n = 15 then 5
  else 6
private def aBase : ℕ → ℕ
  | 11 => 1 | 13 => 3 | 15 => 5 | 17 => 6 | 19 => 6 | 20 => 1
  | 21 => 6 | 22 => 3 | 23 => 6 | 24 => 5
  | _ => 0
private def aFormula (n : ℕ) : ℕ :=
  if n < 11 then 0 else 6 * ((n - 7) / 18) + aBase (7 + (n - 7) % 18)
private lemma aFormula_add_eighteen {n : ℕ} (hn : 7 ≤ n) :
    aFormula (n + 18) = aFormula n + 6 := by
  rcases lt_or_ge n 11 with hlt | hge
  · interval_cases n <;> decide
  · unfold aFormula
    rw [if_neg (by omega), if_neg (by omega)]
    have hdiv : (n + 18 - 7) / 18 = (n - 7) / 18 + 1 := by omega
    have hmod : (n + 18 - 7) % 18 = (n - 7) % 18 := by omega
    rw [hdiv, hmod]
    omega
private lemma aFormula_add_nine (n : ℕ) : aFormula (n + 9) = aFormula n + bFormula (n + 9) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 24 with hle | hgt
    · interval_cases n <;> decide
    · have h1 := ih (n - 18) (by omega)
      have s1 := aFormula_add_eighteen (n := n - 9) (by omega)
      have s2 := aFormula_add_eighteen (n := n - 18) (by omega)
      rw [show n - 9 + 18 = n + 9 by omega] at s1
      rw [show n - 18 + 18 = n by omega] at s2
      rw [show n - 18 + 9 = n - 9 by omega] at h1
      have hb : bFormula (n + 9) = bFormula (n - 9) := by
        unfold bFormula
        have hp : (n + 9) % 2 = (n - 9) % 2 := by omega
        simp [hp, show ¬(n + 9 < 11) by omega, show ¬(n - 9 < 11) by omega,
          show n + 9 ≠ 11 by omega, show n + 9 ≠ 13 by omega, show n + 9 ≠ 15 by omega,
          show n - 9 ≠ 11 by omega, show n - 9 ≠ 13 by omega, show n - 9 ≠ 15 by omega]
      omega
private theorem aFormula_recurrence :
    ∀ n : ℕ, 15 < n →
      (aFormula n : ℤ) = aFormula (n - 1) + aFormula (n - 2) - 2 * aFormula (n - 3) +
        aFormula (n - 4) + aFormula (n - 5) - 2 * aFormula (n - 6) +
        aFormula (n - 7) + aFormula (n - 8) - aFormula (n - 9) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 33 with hle | hgt
    · interval_cases n <;> decide
    · have hn18 : 15 < n - 18 := by omega
      have hrec := ih (n - 18) (by omega) hn18
      have s0 := aFormula_add_eighteen (n := n - 18) (by omega)
      have s1 := aFormula_add_eighteen (n := n - 19) (by omega)
      have s2 := aFormula_add_eighteen (n := n - 20) (by omega)
      have s3 := aFormula_add_eighteen (n := n - 21) (by omega)
      have s4 := aFormula_add_eighteen (n := n - 22) (by omega)
      have s5 := aFormula_add_eighteen (n := n - 23) (by omega)
      have s6 := aFormula_add_eighteen (n := n - 24) (by omega)
      have s7 := aFormula_add_eighteen (n := n - 25) (by omega)
      have s8 := aFormula_add_eighteen (n := n - 26) (by omega)
      have s9 := aFormula_add_eighteen (n := n - 27) (by omega)
      rw [show n - 18 + 18 = n by omega] at s0
      rw [show n - 19 + 18 = n - 1 by omega] at s1
      rw [show n - 20 + 18 = n - 2 by omega] at s2
      rw [show n - 21 + 18 = n - 3 by omega] at s3
      rw [show n - 22 + 18 = n - 4 by omega] at s4
      rw [show n - 23 + 18 = n - 5 by omega] at s5
      rw [show n - 24 + 18 = n - 6 by omega] at s6
      rw [show n - 25 + 18 = n - 7 by omega] at s7
      rw [show n - 26 + 18 = n - 8 by omega] at s8
      rw [show n - 27 + 18 = n - 9 by omega] at s9
      rw [show n - 18 - 1 = n - 19 by omega, show n - 18 - 2 = n - 20 by omega,
          show n - 18 - 3 = n - 21 by omega, show n - 18 - 4 = n - 22 by omega,
          show n - 18 - 5 = n - 23 by omega, show n - 18 - 6 = n - 24 by omega,
          show n - 18 - 7 = n - 25 by omega, show n - 18 - 8 = n - 26 by omega,
          show n - 18 - 9 = n - 27 by omega] at hrec
      omega
open PowerSeries in
private lemma coeff_mul_X_pow_rat (f : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (f * X ^ k) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_comm, PowerSeries.coeff_X_pow_mul']
open PowerSeries in
private theorem main_from_aFormula {a : ℕ → ℕ} (ha : ∀ n : ℕ, 1 ≤ n → a n = aFormula n) :
    (∀ n : ℕ, 15 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 3) + a (n - 4) + a (n - 5) - 2 * a (n - 6)
        + a (n - 7) + a (n - 8) - a (n - 9)) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) * (X ^ 6 + X ^ 3 + 1)) =
      X ^ 11 * (X ^ 2 + 1) * (X ^ 2 - X + 1) := by
  have hrec_a : ∀ n : ℕ, 15 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 3) + a (n - 4) + a (n - 5) - 2 * a (n - 6)
        + a (n - 7) + a (n - 8) - a (n - 9) := by
    intro n hn
    rw [ha n (by omega), ha (n - 1) (by omega), ha (n - 2) (by omega), ha (n - 3) (by omega),
      ha (n - 4) (by omega), ha (n - 5) (by omega), ha (n - 6) (by omega),
      ha (n - 7) (by omega), ha (n - 8) (by omega), ha (n - 9) (by omega)]
    exact aFormula_recurrence n hn
  refine ⟨hrec_a, ?_⟩
  set F : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (aFormula n : ℚ)
  have hF_eq : (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = F := by
    ext n
    simp only [F, PowerSeries.coeff_mk]
    split_ifs with h0
    · rfl
    · rw [ha n (by omega)]
  rw [hF_eq]
  have hden : ((X : PowerSeries ℚ) - 1) ^ 2 * (X + 1) * (X ^ 6 + X ^ 3 + 1) =
      X ^ 9 - X ^ 8 - X ^ 7 + 2 * X ^ 6 - X ^ 5 - X ^ 4 + 2 * X ^ 3 - X ^ 2 - X + 1 := by
    ring
  have hnum : (X : PowerSeries ℚ) ^ 11 * (X ^ 2 + 1) * (X ^ 2 - X + 1) =
      X ^ 15 - X ^ 14 + X ^ 13 + X ^ 13 - X ^ 12 + X ^ 11 := by
    ring
  rw [hden, hnum]
  have hexpand : F * (X ^ 9 - X ^ 8 - X ^ 7 + 2 * X ^ 6 - X ^ 5 - X ^ 4 + 2 * X ^ 3 - X ^ 2 - X + 1) =
      F * X ^ 9 - F * X ^ 8 - F * X ^ 7 + F * X ^ 6 + F * X ^ 6 - F * X ^ 5 - F * X ^ 4 +
        F * X ^ 3 + F * X ^ 3 - F * X ^ 2 - F * X ^ 1 + F * X ^ 0 := by
    ring
  rw [hexpand]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow_rat, PowerSeries.coeff_X_pow, PowerSeries.coeff_mk, F]
  rcases le_or_gt n 15 with hle | hgt
  · have ha_vals : aFormula 1 = 0 ∧ aFormula 2 = 0 ∧ aFormula 3 = 0 ∧ aFormula 4 = 0 ∧
        aFormula 5 = 0 ∧ aFormula 6 = 0 ∧ aFormula 7 = 0 ∧ aFormula 8 = 0 ∧
        aFormula 9 = 0 ∧ aFormula 10 = 0 ∧ aFormula 11 = 1 ∧ aFormula 12 = 0 ∧
        aFormula 13 = 3 ∧ aFormula 14 = 0 ∧ aFormula 15 = 5 := by decide
    rcases ha_vals with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
    interval_cases n <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] <;> norm_num
  · have c0 : n ≠ 0 := by omega
    have c1 : 1 ≤ n ∧ n - 1 ≠ 0 := by omega
    have c2 : 2 ≤ n ∧ n - 2 ≠ 0 := by omega
    have c3 : 3 ≤ n ∧ n - 3 ≠ 0 := by omega
    have c4 : 4 ≤ n ∧ n - 4 ≠ 0 := by omega
    have c5 : 5 ≤ n ∧ n - 5 ≠ 0 := by omega
    have c6 : 6 ≤ n ∧ n - 6 ≠ 0 := by omega
    have c7 : 7 ≤ n ∧ n - 7 ≠ 0 := by omega
    have c8 : 8 ≤ n ∧ n - 8 ≠ 0 := by omega
    have c9 : 9 ≤ n ∧ n - 9 ≠ 0 := by omega
    simp only [Nat.zero_le, Nat.sub_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
      ite_true, ite_false, show n ≠ 15 by omega, show n ≠ 14 by omega,
      show n ≠ 13 by omega, show n ≠ 12 by omega, show n ≠ 11 by omega,
      add_zero, sub_zero]
    have hrec_q : (aFormula n : ℚ) = aFormula (n - 1) + aFormula (n - 2) - 2 * aFormula (n - 3) +
        aFormula (n - 4) + aFormula (n - 5) - 2 * aFormula (n - 6) +
        aFormula (n - 7) + aFormula (n - 8) - aFormula (n - 9) := by
      exact_mod_cast aFormula_recurrence n hgt
    linarith
end A164736
namespace A164736
namespace CVec
private def reducedDiffCVec (m : ℕ) (D : CVec) : CVec where
  c0 := pairCount m D 5 5
  c1 := pairCount m D 5 4
  c2 := pairCount m D 5 3 + pairCount m D 6 4
  c3 := pairCount m D 5 2 + pairCount m D 6 3 + pairCount m D 7 4
  c4 := pairCount m D 5 1 + pairCount m D 6 2 + pairCount m D 7 3 + pairCount m D 8 4
  c5 := pairCount m D 5 0 + pairCount m D 6 1 + pairCount m D 7 2 + pairCount m D 8 3 + pairCount m D 9 4
  c6 := pairCount m D 6 0 + pairCount m D 7 1 + pairCount m D 8 2 + pairCount m D 9 3
  c7 := pairCount m D 7 0 + pairCount m D 8 1 + pairCount m D 9 2
  c8 := pairCount m D 8 0 + pairCount m D 9 1
  c9 := pairCount m D 9 0
private lemma pairCount_zero_of_h_le_4 {m : ℕ} {D : CVec} (h l : ℕ)
    (htop5 : m ≤ topEnd D 5) (hh : h ≤ 4) :
    pairCount m D h l = 0 := by
  interval_cases h <;>
  · simp only [pairCount, topStart, topEnd, sum] at *
    omega
private lemma pairCount_zero_of_h_ge_6_l_ge_5 (m : ℕ) {D : CVec} (h l : ℕ)
    (htop6 : topEnd D 6 ≤ botEnd D 4) (hh6 : 6 ≤ h) (hh9 : h ≤ 9) (hl5 : 5 ≤ l) (hl9 : l ≤ 9) :
    pairCount m D h l = 0 := by
  interval_cases h <;> interval_cases l <;>
  · simp only [pairCount, topStart, topEnd, botStart, botEnd, sum] at *
    omega
private lemma pairDiffCVec_eq_reduced {m : ℕ} {D : CVec}
    (htop6 : topEnd D 6 ≤ botEnd D 4) (htop5 : m ≤ topEnd D 5) :
    pairDiffCVec m D = reducedDiffCVec m D := by
  have z00 := pairCount_zero_of_h_le_4 0 0 htop5 (by decide)
  have z11 := pairCount_zero_of_h_le_4 1 1 htop5 (by decide)
  have z22 := pairCount_zero_of_h_le_4 2 2 htop5 (by decide)
  have z33 := pairCount_zero_of_h_le_4 3 3 htop5 (by decide)
  have z44 := pairCount_zero_of_h_le_4 4 4 htop5 (by decide)
  have z10 := pairCount_zero_of_h_le_4 1 0 htop5 (by decide)
  have z21 := pairCount_zero_of_h_le_4 2 1 htop5 (by decide)
  have z32 := pairCount_zero_of_h_le_4 3 2 htop5 (by decide)
  have z43 := pairCount_zero_of_h_le_4 4 3 htop5 (by decide)
  have z20 := pairCount_zero_of_h_le_4 2 0 htop5 (by decide)
  have z31 := pairCount_zero_of_h_le_4 3 1 htop5 (by decide)
  have z42 := pairCount_zero_of_h_le_4 4 2 htop5 (by decide)
  have z30 := pairCount_zero_of_h_le_4 3 0 htop5 (by decide)
  have z41 := pairCount_zero_of_h_le_4 4 1 htop5 (by decide)
  have z40 := pairCount_zero_of_h_le_4 4 0 htop5 (by decide)
  have z66 := pairCount_zero_of_h_ge_6_l_ge_5 m 6 6 htop6 (by decide) (by decide) (by decide) (by decide)
  have z77 := pairCount_zero_of_h_ge_6_l_ge_5 m 7 7 htop6 (by decide) (by decide) (by decide) (by decide)
  have z88 := pairCount_zero_of_h_ge_6_l_ge_5 m 8 8 htop6 (by decide) (by decide) (by decide) (by decide)
  have z99 := pairCount_zero_of_h_ge_6_l_ge_5 m 9 9 htop6 (by decide) (by decide) (by decide) (by decide)
  have z65 := pairCount_zero_of_h_ge_6_l_ge_5 m 6 5 htop6 (by decide) (by decide) (by decide) (by decide)
  have z76 := pairCount_zero_of_h_ge_6_l_ge_5 m 7 6 htop6 (by decide) (by decide) (by decide) (by decide)
  have z87 := pairCount_zero_of_h_ge_6_l_ge_5 m 8 7 htop6 (by decide) (by decide) (by decide) (by decide)
  have z98 := pairCount_zero_of_h_ge_6_l_ge_5 m 9 8 htop6 (by decide) (by decide) (by decide) (by decide)
  have z75 := pairCount_zero_of_h_ge_6_l_ge_5 m 7 5 htop6 (by decide) (by decide) (by decide) (by decide)
  have z86 := pairCount_zero_of_h_ge_6_l_ge_5 m 8 6 htop6 (by decide) (by decide) (by decide) (by decide)
  have z97 := pairCount_zero_of_h_ge_6_l_ge_5 m 9 7 htop6 (by decide) (by decide) (by decide) (by decide)
  have z85 := pairCount_zero_of_h_ge_6_l_ge_5 m 8 5 htop6 (by decide) (by decide) (by decide) (by decide)
  have z96 := pairCount_zero_of_h_ge_6_l_ge_5 m 9 6 htop6 (by decide) (by decide) (by decide) (by decide)
  have z95 := pairCount_zero_of_h_ge_6_l_ge_5 m 9 5 htop6 (by decide) (by decide) (by decide) (by decide)
  apply CVec.ext <;> simp [pairDiffCVec, reducedDiffCVec, z00, z11, z22, z33, z44, z10, z21, z32, z43,
    z20, z31, z42, z30, z41, z40, z66, z77, z88, z99, z65, z76, z87, z98, z75, z86, z97, z85, z96, z95]
private def famOffset : ℕ → ℕ
  | 0 => 2 | 1 => 4 | 2 => 4 | 3 => 6 | 4 => 6 | _ => 8
private def famVec : ℕ → ℕ → ℕ → ℕ → ℕ → CVec
  | 0, c0, p, rp, 0 => ⟨c0, 0, 2*c0+p, rp,   2*c0+p, 0, 2*c0+p,   1, 2*c0+p,   0⟩
  | 0, c0, p, rp, 1 => ⟨c0, 0, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p,   0, 2*c0+p,   0⟩
  | 0, c0, p, rp, 2 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 0, 2*c0+p,   0, 2*c0+p,   0⟩
  | 0, c0, p, rp, 3 => ⟨c0, 0, 2*c0+p, rp,   2*c0+p, 0, 2*c0+p+1, 0, 2*c0+p-1, 1⟩
  | 0, c0, p, rp, _ => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p-1, 0, 2*c0+p+1, 0⟩
  | 1, c0, p, rp, 0 => ⟨c0, 0, 2*c0+p, rp,   2*c0+p, 0, 2*c0+p+1, 1, 2*c0+p-1, 1⟩
  | 1, c0, p, rp, 1 => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 1, 2*c0+p-1, 0, 2*c0+p+1, 0⟩
  | 1, c0, p, rp, 2 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 0, 2*c0+p,   1, 2*c0+p,   0⟩
  | 1, c0, p, rp, 3 => ⟨c0, 0, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p+1, 0, 2*c0+p-1, 1⟩
  | 1, c0, p, rp, _ => ⟨c0, 1, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p-1, 0, 2*c0+p+1, 0⟩
  | 2, c0, p, rp, 0 => ⟨c0, 0, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p,   1, 2*c0+p,   0⟩
  | 2, c0, p, rp, 1 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p,   0, 2*c0+p,   0⟩
  | 2, c0, p, rp, 2 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 0, 2*c0+p+1, 0, 2*c0+p-1, 1⟩
  | 2, c0, p, rp, 3 => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p,   0, 2*c0+p,   1⟩
  | 2, c0, p, rp, _ => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p-1, 1, 2*c0+p+1, 0⟩
  | 3, c0, p, rp, 0 => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p,   1, 2*c0+p,   1⟩
  | 3, c0, p, rp, 1 => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 1, 2*c0+p-1, 1, 2*c0+p+1, 0⟩
  | 3, c0, p, rp, 2 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p,   1, 2*c0+p,   0⟩
  | 3, c0, p, rp, 3 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p+1, 0, 2*c0+p-1, 1⟩
  | 3, c0, p, rp, _ => ⟨c0, 1, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p,   0, 2*c0+p,   1⟩
  | 4, c0, p, rp, 0 => ⟨c0, 0, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p+1, 1, 2*c0+p-1, 1⟩
  | 4, c0, p, rp, 1 => ⟨c0, 1, 2*c0+p, rp+1, 2*c0+p, 1, 2*c0+p-1, 0, 2*c0+p+1, 0⟩
  | 4, c0, p, rp, 2 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 0, 2*c0+p+1, 1, 2*c0+p-1, 1⟩
  | 4, c0, p, rp, 3 => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 1, 2*c0+p,   0, 2*c0+p,   1⟩
  | 4, c0, p, rp, _ => ⟨c0, 1, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p-1, 1, 2*c0+p+1, 0⟩
  | _, c0, p, rp, 0 => ⟨c0, 0, 2*c0+p, rp+1, 2*c0+p, 1, 2*c0+p,   1, 2*c0+p,   1⟩
  | _, c0, p, rp, 1 => ⟨c0, 1, 2*c0+p, rp+1, 2*c0+p, 1, 2*c0+p-1, 1, 2*c0+p+1, 0⟩
  | _, c0, p, rp, 2 => ⟨c0, 1, 2*c0+p, rp,   2*c0+p, 1, 2*c0+p+1, 1, 2*c0+p-1, 1⟩
  | _, c0, p, rp, 3 => ⟨c0, 1, 2*c0+p, rp+1, 2*c0+p, 1, 2*c0+p,   0, 2*c0+p,   1⟩
  | _, c0, p, rp, _ => ⟨c0, 1, 2*c0+p, rp+1, 2*c0+p, 0, 2*c0+p,   1, 2*c0+p,   1⟩
private lemma dMin_of_c2_pos {v : CVec} (hc2 : 1 ≤ v.c2) :
    v.dMin = if v.c1 > 0 then 1 else 2 := by
  unfold dMin; split_ifs <;> omega
private lemma dMax_of_c8_or_c9 {v : CVec} (h : 1 ≤ v.c9 ∨ 1 ≤ v.c8) :
    v.dMax = if v.c9 > 0 then 9 else 8 := by
  unfold dMax; split_ifs <;> omega
private lemma famVec_c0 {idx c0 p rp step : ℕ} (hidx : idx < 6) (hst : step < 5) :
    (famVec idx c0 p rp step).c0 = c0 := by
  interval_cases idx <;> interval_cases step <;> rfl
private lemma famVec_sum {idx c0 p rp step : ℕ} (_hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p)
    (hidx : idx < 6) (hst : step < 5) :
    2 * (famVec idx c0 p rp step).sum + p = 9 * (2 * c0 + p) + famOffset idx + 2 * rp := by
  interval_cases idx <;> interval_cases step <;>
    simp only [famVec, famOffset, sum] <;> omega
private lemma famVec_valid {idx c0 p rp step : ℕ} (hk0 : 1 ≤ 2 * c0 + p)
    (hidx : idx < 6) (hst : step < 5) :
    isValidCVec (famVec idx c0 p rp step) := by
  interval_cases idx <;> interval_cases step <;>
  · unfold isValidCVec
    rw [dMax_of_c8_or_c9 (by simp only [famVec]; omega)]
    simp only [famVec, posSum]
    split_ifs <;> omega
private def staircaseDiffCVec (m : ℕ) (D : CVec) : CVec where
  c0 := pairCount m D 5 5
  c1 := pairCount m D 5 4
  c2 := pairCount m D 6 4
  c3 := pairCount m D 6 3
  c4 := pairCount m D 7 3
  c5 := pairCount m D 7 2
  c6 := pairCount m D 8 2
  c7 := pairCount m D 8 1
  c8 := pairCount m D 9 1
  c9 := pairCount m D 9 0
private lemma reducedDiffCVec_eq_staircase {m : ℕ} {D : CVec}
    (hb0 : botEnd D 0 ≤ topEnd D 9)
    (ht9 : topEnd D 9 ≤ botEnd D 1)
    (hb1 : botEnd D 1 ≤ topEnd D 8)
    (ht8 : topEnd D 8 ≤ botEnd D 2)
    (hb2 : botEnd D 2 ≤ topEnd D 7)
    (ht7 : topEnd D 7 ≤ botEnd D 3)
    (hb3 : botEnd D 3 ≤ topEnd D 6) :
    reducedDiffCVec m D = staircaseDiffCVec m D := by
  have z50 : pairCount m D 5 0 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z60 : pairCount m D 6 0 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z70 : pairCount m D 7 0 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z80 : pairCount m D 8 0 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z92 : pairCount m D 9 2 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z93 : pairCount m D 9 3 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z94 : pairCount m D 9 4 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z51 : pairCount m D 5 1 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z61 : pairCount m D 6 1 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z71 : pairCount m D 7 1 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z83 : pairCount m D 8 3 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z84 : pairCount m D 8 4 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z52 : pairCount m D 5 2 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z62 : pairCount m D 6 2 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z74 : pairCount m D 7 4 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  have z53 : pairCount m D 5 3 = 0 := by simp only [pairCount, topStart, topEnd, botStart, botEnd] at *; omega
  apply CVec.ext <;> simp [reducedDiffCVec, staircaseDiffCVec, z50, z60, z70, z80, z92, z93, z94,
    z51, z61, z71, z83, z84, z52, z62, z74, z53]
private def digitCounts1289 (p : ℕ) (v : CVec) : CVec :=
  { c0 := (v.c9 - min v.c9 1) + min v.c1 1
    c1 := min v.c9 1 + (v.c8 - (1 - min v.c9 1)) + (1 - min v.c1 1) + (v.c1 - min v.c1 1)
    c2 := (1 - min v.c9 1) + v.c7 + (v.c2 - (1 - min v.c1 1))
    c3 := v.c6 + v.c3
    c4 := v.c5 + v.c4
    c5 := v.c4 + v.c5
    c6 := v.c3 + v.c6
    c7 := v.c2 + v.c7
    c8 := v.c1 + v.c8
    c9 := (2 * v.c0 + p) + v.c9 }
private lemma nextCVec_eq_staircase_1289 {p : ℕ} {v D : CVec}
    (hc2 : 1 ≤ v.c2) (hc89 : 1 ≤ v.c9 ∨ 1 ≤ v.c8)
    (hD : digitCounts1289 p v = D)
    (hcond :
      botEnd D 0 ≤ topEnd D 9 ∧ topEnd D 9 ≤ botEnd D 1 ∧
      botEnd D 1 ≤ topEnd D 8 ∧ topEnd D 8 ≤ botEnd D 2 ∧
      botEnd D 2 ≤ topEnd D 7 ∧ topEnd D 7 ≤ botEnd D 3 ∧
      botEnd D 3 ≤ topEnd D 6 ∧ topEnd D 6 ≤ botEnd D 4 ∧
      v.sum ≤ topEnd D 5) :
    nextCVec p v = staircaseDiffCVec v.sum D := by
  have hd : digitCounts p v = digitCounts1289 p v := by
    unfold digitCounts digitCounts1289
    rw [dMin_of_c2_pos hc2, dMax_of_c8_or_c9 hc89]
    dsimp only
    rcases Nat.eq_zero_or_pos v.c1 with hc1 | hc1 <;>
      rcases Nat.eq_zero_or_pos v.c9 with hc9 | hc9
    · have m9 : min v.c9 1 = 0 := by omega
      simp only [hc1, hc9, Nat.zero_min, gt_iff_lt, Nat.lt_irrefl, ite_false]
      apply CVec.ext <;> (dsimp only; split_ifs <;> omega)
    · have m9 : min v.c9 1 = 1 := by omega
      simp only [hc1, hc9, Nat.zero_min, m9, gt_iff_lt, Nat.lt_irrefl, ite_true, ite_false]
      apply CVec.ext <;> (dsimp only; split_ifs <;> omega)
    · have m1 : min v.c1 1 = 1 := by omega
      simp only [hc1, hc9, m1, Nat.zero_min, gt_iff_lt, Nat.lt_irrefl, ite_true, ite_false]
      apply CVec.ext <;> (dsimp only; split_ifs <;> omega)
    · have m1 : min v.c1 1 = 1 := by omega
      have m9 : min v.c9 1 = 1 := by omega
      simp only [hc1, hc9, m1, m9, ite_true]
      apply CVec.ext <;> (dsimp only; try (split_ifs <;> omega))
  rcases hcond with ⟨hb0, ht9, hb1, ht8, hb2, ht7, hb3, ht6, ht5⟩
  unfold nextCVec
  rw [hd, hD, pairDiffCVec_eq_reduced ht6 ht5,
    reducedDiffCVec_eq_staircase hb0 ht9 hb1 ht8 hb2 ht7 hb3]
private lemma nextCVec_fam_step {p : ℕ} {v w : CVec}
    (hc2 : 1 ≤ v.c2) (hc89 : 1 ≤ v.c9 ∨ 1 ≤ v.c8)
    (hstep : ∀ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9,
      digitCounts1289 p v = ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ →
      let D : CVec := ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
      (botEnd D 0 ≤ topEnd D 9 ∧ topEnd D 9 ≤ botEnd D 1 ∧
        botEnd D 1 ≤ topEnd D 8 ∧ topEnd D 8 ≤ botEnd D 2 ∧
        botEnd D 2 ≤ topEnd D 7 ∧ topEnd D 7 ≤ botEnd D 3 ∧
        botEnd D 3 ≤ topEnd D 6 ∧ topEnd D 6 ≤ botEnd D 4 ∧
        v.sum ≤ topEnd D 5) ∧
      staircaseDiffCVec v.sum D = w) :
    nextCVec p v = w := by
  cases hD : digitCounts1289 p v with
  | mk d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 =>
    obtain ⟨hcond, heq⟩ := hstep d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hD
    rw [nextCVec_eq_staircase_1289 hc2 hc89 hD hcond, heq]
private lemma min_one_one : min 1 1 = 1 := rfl
set_option maxHeartbeats 800000 in
private lemma nextCVec_famVec_0 {c0 p rp step : ℕ} (hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p) (hst : step < 5) :
    nextCVec p (famVec 0 c0 p rp step) = famVec 0 c0 p rp ((step + 1) % 5) := by
  interval_cases step <;>
  · refine nextCVec_fam_step (by simp [famVec]; omega) (by simp [famVec]; try omega) ?_
    intro d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hD
    simp only [famVec, digitCounts1289, Nat.zero_min, min_one_one, CVec.mk.injEq] at hD
    rcases hD with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by simp only [famVec, topEnd, botEnd, botStart, sum]; omega, ?_⟩
    apply CVec.ext <;> simp only [famVec, staircaseDiffCVec, pairCount, topStart, topEnd, botStart, botEnd, sum] <;> omega
set_option maxHeartbeats 800000 in
private lemma nextCVec_famVec_1 {c0 p rp step : ℕ} (hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p) (hst : step < 5) :
    nextCVec p (famVec 1 c0 p rp step) = famVec 1 c0 p rp ((step + 1) % 5) := by
  interval_cases step <;>
  · refine nextCVec_fam_step (by simp [famVec]; omega) (by simp [famVec]; try omega) ?_
    intro d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hD
    simp only [famVec, digitCounts1289, Nat.zero_min, min_one_one, CVec.mk.injEq] at hD
    rcases hD with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by simp only [famVec, topEnd, botEnd, botStart, sum]; omega, ?_⟩
    apply CVec.ext <;> simp only [famVec, staircaseDiffCVec, pairCount, topStart, topEnd, botStart, botEnd, sum] <;> omega
set_option maxHeartbeats 800000 in
private lemma nextCVec_famVec_2 {c0 p rp step : ℕ} (hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p) (hst : step < 5) :
    nextCVec p (famVec 2 c0 p rp step) = famVec 2 c0 p rp ((step + 1) % 5) := by
  interval_cases step <;>
  · refine nextCVec_fam_step (by simp [famVec]; omega) (by simp [famVec]; try omega) ?_
    intro d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hD
    simp only [famVec, digitCounts1289, Nat.zero_min, min_one_one, CVec.mk.injEq] at hD
    rcases hD with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by simp only [famVec, topEnd, botEnd, botStart, sum]; omega, ?_⟩
    apply CVec.ext <;> simp only [famVec, staircaseDiffCVec, pairCount, topStart, topEnd, botStart, botEnd, sum] <;> omega
set_option maxHeartbeats 800000 in
private lemma nextCVec_famVec_3 {c0 p rp step : ℕ} (hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p) (hst : step < 5) :
    nextCVec p (famVec 3 c0 p rp step) = famVec 3 c0 p rp ((step + 1) % 5) := by
  interval_cases step <;>
  · refine nextCVec_fam_step (by simp [famVec]; omega) (by simp [famVec]; try omega) ?_
    intro d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hD
    simp only [famVec, digitCounts1289, Nat.zero_min, min_one_one, CVec.mk.injEq] at hD
    rcases hD with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by simp only [famVec, topEnd, botEnd, botStart, sum]; omega, ?_⟩
    apply CVec.ext <;> simp only [famVec, staircaseDiffCVec, pairCount, topStart, topEnd, botStart, botEnd, sum] <;> omega
set_option maxHeartbeats 800000 in
private lemma nextCVec_famVec_4 {c0 p rp step : ℕ} (hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p) (hst : step < 5) :
    nextCVec p (famVec 4 c0 p rp step) = famVec 4 c0 p rp ((step + 1) % 5) := by
  interval_cases step <;>
  · refine nextCVec_fam_step (by simp [famVec]; omega) (by simp [famVec]; try omega) ?_
    intro d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hD
    simp only [famVec, digitCounts1289, Nat.zero_min, min_one_one, CVec.mk.injEq] at hD
    rcases hD with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by simp only [famVec, topEnd, botEnd, botStart, sum]; omega, ?_⟩
    apply CVec.ext <;> simp only [famVec, staircaseDiffCVec, pairCount, topStart, topEnd, botStart, botEnd, sum] <;> omega
set_option maxHeartbeats 800000 in
private lemma nextCVec_famVec_5 {c0 p rp step : ℕ} (hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p) (hst : step < 5) :
    nextCVec p (famVec 5 c0 p rp step) = famVec 5 c0 p rp ((step + 1) % 5) := by
  interval_cases step <;>
  · refine nextCVec_fam_step (by simp [famVec]; omega) (by simp [famVec]; try omega) ?_
    intro d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hD
    simp only [famVec, digitCounts1289, Nat.zero_min, min_one_one, CVec.mk.injEq] at hD
    rcases hD with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by simp only [famVec, topEnd, botEnd, botStart, sum]; omega, ?_⟩
    apply CVec.ext <;> simp only [famVec, staircaseDiffCVec, pairCount, topStart, topEnd, botStart, botEnd, sum] <;> omega
private lemma nextCVec_famVec {idx c0 p rp step : ℕ} (hp : p < 2) (hk0 : 1 ≤ 2 * c0 + p)
    (hidx : idx < 6) (hst : step < 5) :
    nextCVec p (famVec idx c0 p rp step) = famVec idx c0 p rp ((step + 1) % 5) := by
  interval_cases idx
  · exact nextCVec_famVec_0 hp hk0 hst
  · exact nextCVec_famVec_1 hp hk0 hst
  · exact nextCVec_famVec_2 hp hk0 hst
  · exact nextCVec_famVec_3 hp hk0 hst
  · exact nextCVec_famVec_4 hp hk0 hst
  · exact nextCVec_famVec_5 hp hk0 hst
private def famSig (k0 : ℕ) (v : CVec) : ℕ :=
  v.c1 + 2 * v.c5 + 4 * (v.c6 + 1 - k0) + 16 * v.c7 + 32 * v.c9
private def famSigConst (idx step : ℕ) : ℕ :=
  famSig 2 (famVec idx 1 0 0 step)
private lemma famSig_famVec {idx c0 p rp step : ℕ} (hk0 : 1 ≤ 2 * c0 + p)
    (hidx : idx < 6) (hst : step < 5) :
    famSig (2 * c0 + p) (famVec idx c0 p rp step) = famSigConst idx step := by
  interval_cases idx <;> interval_cases step <;>
  · simp only [famSigConst, famSig, famVec]
    omega
private lemma famSigConst_inj_fin :
    ∀ idx1 : Fin 6, ∀ st1 : Fin 5, ∀ idx2 : Fin 6, ∀ st2 : Fin 5,
      famSigConst idx1.1 st1.1 = famSigConst idx2.1 st2.1 → idx1 = idx2 ∧ st1 = st2 := by
  decide
private lemma famSigConst_inj :
    ∀ idx1 < 6, ∀ st1 < 5, ∀ idx2 < 6, ∀ st2 < 5,
      famSigConst idx1 st1 = famSigConst idx2 st2 → idx1 = idx2 ∧ st1 = st2 := by
  intro idx1 hi1 st1 hs1 idx2 hi2 st2 hs2 heq
  have ⟨h1, h2⟩ := famSigConst_inj_fin ⟨idx1, hi1⟩ ⟨st1, hs1⟩ ⟨idx2, hi2⟩ ⟨st2, hs2⟩ heq
  exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
private def explicitOrbits (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range 6)).filter fun x =>
    let k0 := 2 * x.1 + n % 2
    1 ≤ k0 ∧ 9 * k0 + famOffset x.2 ≤ n
private def explicitPts (n : ℕ) : Finset CVec :=
  (explicitOrbits n).biUnion fun x =>
    let p := n % 2
    let k0 := 2 * x.1 + p
    let rp := (n - (9 * k0 + famOffset x.2)) / 2
    (Finset.range 5).image fun step => famVec x.2 x.1 p rp step
private lemma famOffset_even {idx : ℕ} (hidx : idx < 6) : famOffset idx % 2 = 0 := by
  interval_cases idx <;> decide
private theorem explicitPts_subset_cvecPts (n : ℕ) :
    explicitPts n ⊆ cvecPts n := by
  intro v hv
  simp only [explicitPts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    explicitOrbits, Finset.mem_filter, Finset.mem_product] at hv
  rcases hv with ⟨x, ⟨⟨_, hidx⟩, hk0, hle⟩, step, hst, rfl⟩
  rcases x with ⟨c0, idx⟩
  dsimp only at hidx hk0 hle ⊢
  set p := n % 2
  set k0 := 2 * c0 + p
  set rp := (n - (9 * k0 + famOffset idx)) / 2
  have hp : p < 2 := Nat.mod_lt n (by decide)
  have heven : (n - (9 * k0 + famOffset idx)) % 2 = 0 := by
    have hfo := famOffset_even hidx
    omega
  have hn_eq : 9 * k0 + famOffset idx + 2 * rp = n := by omega
  have hiter : ∀ j : ℕ, (nextCVec p)^[j] (famVec idx c0 p rp step) =
      famVec idx c0 p rp ((step + j) % 5) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt hst]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih,
        nextCVec_famVec hp hk0 hidx (Nat.mod_lt _ (by decide))]
      have hmod : ((step + j) % 5 + 1) % 5 = (step + (j + 1)) % 5 := by omega
      rw [hmod]
  simp only [cvecPts, cvecPtsWith, Finset.mem_filter, mem_cvecSet_iff, isValidOrbit5_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := famVec_sum (rp := rp) hp hk0 hidx hst
    omega
  · intro i _
    rw [hiter i]
    exact famVec_valid hk0 hidx (Nat.mod_lt _ (by decide))
  · rw [hiter 5]
    have hmod5 : (step + 5) % 5 = step := by omega
    rw [hmod5]
  · intro heq
    have h1 : (nextCVec p)^[1] (famVec idx c0 p rp step) = famVec idx c0 p rp step := heq
    rw [hiter 1] at h1
    have hsig := congrArg (famSig k0) h1
    rw [famSig_famVec hk0 hidx (Nat.mod_lt _ (by decide)),
      famSig_famVec hk0 hidx hst] at hsig
    have ⟨_, hst_eq⟩ := famSigConst_inj idx hidx ((step + 1) % 5) (Nat.mod_lt _ (by decide))
      idx hidx step hst hsig
    omega
private lemma card_explicitPts_eq_five_mul_orbits (n : ℕ) :
    (explicitPts n).card = 5 * (explicitOrbits n).card := by
  unfold explicitPts
  set p := n % 2
  rw [Finset.card_biUnion]
  · have h5 : ∀ x ∈ explicitOrbits n,
        ((Finset.range 5).image fun step =>
          famVec x.2 x.1 p ((n - (9 * (2 * x.1 + p) + famOffset x.2)) / 2) step).card = 5 := by
      intro ⟨c0, idx⟩ hx
      simp only [explicitOrbits, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      rcases hx with ⟨⟨_, hidx⟩, hk0, _⟩
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro s1 hs1 s2 hs2 heq
      simp only [Finset.mem_coe, Finset.mem_range] at hs1 hs2
      have hsig := congrArg (famSig (2 * c0 + p)) heq
      rw [famSig_famVec hk0 hidx hs1, famSig_famVec hk0 hidx hs2] at hsig
      exact (famSigConst_inj idx hidx s1 hs1 idx hidx s2 hs2 hsig).2
    rw [Finset.sum_congr rfl h5, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro ⟨c1, idx1⟩ hx1 ⟨c2, idx2⟩ hx2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_image, Finset.mem_range] at hv1 hv2
    rcases hv1 with ⟨s1, hs1, rfl⟩
    rcases hv2 with ⟨s2, hs2, heq⟩
    simp only [Finset.mem_coe, explicitOrbits, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hx1 hx2
    have hc0 : c1 = c2 := by
      have h0 := congrArg CVec.c0 heq
      rw [famVec_c0 hx2.1.2 hs2, famVec_c0 hx1.1.2 hs1] at h0
      exact h0.symm
    subst hc0
    have hsig := congrArg (famSig (2 * c1 + p)) heq
    rw [famSig_famVec hx2.2.1 hx2.1.2 hs2, famSig_famVec hx1.2.1 hx1.1.2 hs1] at hsig
    have ⟨hidx_eq, _⟩ := famSigConst_inj idx2 hx2.1.2 s2 hs2 idx1 hx1.1.2 s1 hs1 hsig
    exact hne (Prod.ext rfl hidx_eq.symm)
private lemma card_explicitOrbits_eq_aFormula (n : ℕ) :
    (explicitOrbits n).card = aFormula n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 10 with hle | hgt
    · interval_cases n <;> decide
    · have hprev := ih (n - 9) (by omega)
      have ha_step := aFormula_add_nine (n - 9)
      rw [show n - 9 + 9 = n by omega] at ha_step
      set high := (explicitOrbits n).filter fun x => 2 ≤ 2 * x.1 + n % 2
      set low := (explicitOrbits n).filter fun x => 2 * x.1 + n % 2 = 1
      have hunion : explicitOrbits n = high ∪ low := by
        ext x
        simp only [high, low, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          have hk0 : 1 ≤ 2 * x.1 + n % 2 := by
            simp only [explicitOrbits, Finset.mem_filter] at hx
            exact hx.2.1
          rcases lt_or_ge (2 * x.1 + n % 2) 2 with h1 | h2
          · right; exact ⟨hx, by omega⟩
          · left; exact ⟨hx, h2⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hdisj : Disjoint high low := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [high, low, Finset.mem_filter] at hx1 hx2
        omega
      have hcard_high : high.card = (explicitOrbits (n - 9)).card := by
        apply Finset.card_bij (fun x _ => ((2 * x.1 + n % 2 - 1) / 2, x.2))
        · intro ⟨c0, idx⟩ hx
          simp only [high, explicitOrbits, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at hx ⊢
          rcases hx with ⟨⟨⟨_, hidx⟩, _, hle⟩, hk2⟩
          refine ⟨⟨?_, hidx⟩, ?_, ?_⟩ <;> omega
        · intro ⟨c1, i1⟩ hx1 ⟨c2, i2⟩ hx2 heq
          simp only [Prod.mk.injEq] at heq
          simp only [high, explicitOrbits, Finset.mem_filter] at hx1 hx2
          ext
          · dsimp; omega
          · exact heq.2
        · intro ⟨c0', idx⟩ hy
          simp only [explicitOrbits, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at hy
          rcases hy with ⟨⟨_, hidx⟩, hk1, hle⟩
          refine ⟨((2 * c0' + (n - 9) % 2 + 1) / 2, idx), ?_, ?_⟩
          · simp only [high, explicitOrbits, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range]
            refine ⟨⟨⟨?_, hidx⟩, ?_, ?_⟩, ?_⟩ <;> omega
          · ext
            · dsimp; omega
            · rfl
      have hcard_low : low.card = bFormula n := by
        rcases Nat.mod_two_eq_zero_or_one n with hp0 | hp1
        · have hempty : low = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro ⟨c0, idx⟩ hx
            simp only [low, Finset.mem_filter] at hx
            omega
          rw [hempty, Finset.card_empty]
          unfold bFormula
          simp [hp0]
        · have hlow_eq : low = ((Finset.range 6).filter fun idx => 9 + famOffset idx ≤ n).biUnion
              fun idx => {(0, idx)} := by
            ext ⟨c0, idx⟩
            simp only [low, explicitOrbits, Finset.mem_filter, Finset.mem_product,
              Finset.mem_range, Finset.mem_biUnion, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨⟨_, hidx⟩, _, hle⟩, hc0_eq⟩
              have hc0 : c0 = 0 := by omega
              subst hc0
              exact ⟨idx, ⟨hidx, by omega⟩, rfl, rfl⟩
            · rintro ⟨idx', ⟨hidx, hle⟩, rfl, rfl⟩
              refine ⟨⟨⟨by omega, hidx⟩, by omega, by omega⟩, by omega⟩
          have hcard_bi : (((Finset.range 6).filter fun idx => 9 + famOffset idx ≤ n).biUnion
              fun idx => ({(0, idx)} : Finset (ℕ × ℕ))).card =
              ((Finset.range 6).filter fun idx => 9 + famOffset idx ≤ n).card := by
            rw [Finset.card_biUnion]
            · simp
            · intro i1 _ i2 _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_singleton] at hx1 hx2
              have heq := hx1.symm.trans hx2
              injection heq with _ hi
              exact hne hi
          rw [hlow_eq, hcard_bi]
          rcases le_or_gt n 17 with hn17 | hn17
          · interval_cases n
            · decide
            · exfalso; omega
            · decide
            · exfalso; omega
            · decide
            · exfalso; omega
            · decide
          · have hall : (Finset.range 6).filter (fun idx => 9 + famOffset idx ≤ n) = Finset.range 6 := by
              rw [Finset.filter_eq_self]
              intro idx hidx
              rw [Finset.mem_range] at hidx
              interval_cases idx <;> (simp [famOffset]; omega)
            rw [hall, Finset.card_range]
            unfold bFormula
            simp [hp1, show ¬(n < 11) by omega, show n ≠ 11 by omega,
              show n ≠ 13 by omega, show n ≠ 15 by omega]
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_high, hcard_low, hprev, ha_step]
private theorem card_explicitPts_eq (n : ℕ) :
    (explicitPts n).card = 5 * aFormula n := by
  rw [card_explicitPts_eq_five_mul_orbits, card_explicitOrbits_eq_aFormula]
end CVec
end A164736
namespace A164736
namespace CVec
private def addDiff (acc : CVec) (d k : ℕ) : CVec :=
  match d with
  | 0 => { acc with c0 := acc.c0 + k }
  | 1 => { acc with c1 := acc.c1 + k }
  | 2 => { acc with c2 := acc.c2 + k }
  | 3 => { acc with c3 := acc.c3 + k }
  | 4 => { acc with c4 := acc.c4 + k }
  | 5 => { acc with c5 := acc.c5 + k }
  | 6 => { acc with c6 := acc.c6 + k }
  | 7 => { acc with c7 := acc.c7 + k }
  | 8 => { acc with c8 := acc.c8 + k }
  | _ => { acc with c9 := acc.c9 + k }
private def mergeBlocks : ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → CVec → CVec
  | 0, _, _, _, acc => acc
  | _ + 1, _, [], _, acc => acc
  | _ + 1, _, _, [], acc => acc
  | fuel + 1, rem, (h, ch) :: hs, (l, cl) :: ls, acc =>
      if rem = 0 then acc
      else if ch = 0 then mergeBlocks fuel rem hs ((l, cl) :: ls) acc
      else if cl = 0 then mergeBlocks fuel rem ((h, ch) :: hs) ls acc
      else if ch ≤ cl then
        if rem ≤ ch then addDiff acc (h - l) rem
        else mergeBlocks fuel (rem - ch) hs ((l, cl - ch) :: ls) (addDiff acc (h - l) ch)
      else
        if rem ≤ cl then addDiff acc (h - l) rem
        else mergeBlocks fuel (rem - cl) ((h, ch - cl) :: hs) ls (addDiff acc (h - l) cl)
private lemma mb_nil_h (fuel rem : ℕ) (L : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks fuel rem [] L acc = acc := by
  cases fuel <;> rfl
private lemma mb_nil_l (fuel rem : ℕ) (H : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks fuel rem H [] acc = acc := by
  cases fuel <;> cases H <;> rfl
private lemma mb_done (fuel : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) 0 H L acc = acc := by
  cases H with
  | nil => rfl
  | cons hd tl =>
    cases hd
    cases L with
    | nil => rfl
    | cons hd2 tl2 =>
      cases hd2
      simp [mergeBlocks]
private lemma mb_skip_h (fuel rem h : ℕ) (hs : List (ℕ × ℕ)) (l cl : ℕ) (ls : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) rem ((h, 0) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel rem hs ((l, cl) :: ls) acc := by
  rcases Nat.eq_zero_or_pos rem with rfl | hpos
  · rw [mb_done]
    cases fuel with
    | zero => rfl
    | succ f => exact (mb_done f hs ((l, cl) :: ls) acc).symm
  · conv_lhs => unfold mergeBlocks
    rw [if_neg (by omega), if_pos rfl]
private lemma mb_skip_l (fuel rem h ch : ℕ) (hs : List (ℕ × ℕ)) (l : ℕ) (ls : List (ℕ × ℕ)) (acc : CVec) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, 0) :: ls) acc =
      mergeBlocks fuel rem ((h, ch) :: hs) ls acc := by
  rcases Nat.eq_zero_or_pos rem with rfl | hpos
  · rw [mb_done]
    cases fuel with
    | zero => rfl
    | succ f => exact (mb_done f ((h, ch) :: hs) ls acc).symm
  · conv_lhs => unfold mergeBlocks
    rw [if_neg (by omega)]
    rcases Nat.eq_zero_or_pos ch with rfl | hch
    · rw [if_pos rfl]
      cases fuel with
      | zero => rfl
      | succ f =>
        cases hs with
        | nil =>
          rw [mb_nil_h]
          cases ls with
          | nil => rw [mb_nil_l]
          | cons q qs =>
            cases q
            rw [mb_skip_h, mb_nil_h]
        | cons p1 ps1 =>
          cases p1
          rw [mb_skip_l]
          cases ls with
          | nil => rw [mb_nil_l, mb_nil_l]
          | cons q qs =>
            cases q
            conv_rhs => unfold mergeBlocks
            rw [if_neg (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_pos rfl]
private lemma mb_end {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hrem : 0 < rem) (hch : rem ≤ ch) (hcl : rem ≤ cl) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      addDiff acc (h - l) rem := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases hle : ch ≤ cl <;> simp [hle, hch, hcl]
private lemma mb_step_h {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hch : 0 < ch) (hle : ch ≤ cl) (hcont : ch < rem) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - ch) hs ((l, cl - ch) :: ls) (addDiff acc (h - l) ch) := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hle, if_neg (by omega)]
private lemma mb_step_eq {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hch : 0 < ch) (heq : ch = cl) (hcont : ch < rem) :
    mergeBlocks (fuel + 2) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - ch) hs ls (addDiff acc (h - l) ch) := by
  subst heq
  rw [mb_step_h hch (Nat.le_refl _) hcont, Nat.sub_self]
  cases hs with
  | nil => rw [mb_nil_h, mb_nil_h]
  | cons p1 ps1 =>
    cases p1
    rw [mb_skip_l]
private lemma mb_step_l {fuel rem h ch l cl : ℕ} {hs ls : List (ℕ × ℕ)} {acc : CVec}
    (hcl : 0 < cl) (hlt : cl < ch) (hcont : cl < rem) :
    mergeBlocks (fuel + 1) rem ((h, ch) :: hs) ((l, cl) :: ls) acc =
      mergeBlocks fuel (rem - cl) ((h, ch - cl) :: hs) ls (addDiff acc (h - l) cl) := by
  conv_lhs => unfold mergeBlocks
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
private def addList (acc : CVec) (xs : List ℕ) : CVec :=
  ⟨acc.c0 + xs.count 0, acc.c1 + xs.count 1, acc.c2 + xs.count 2, acc.c3 + xs.count 3,
   acc.c4 + xs.count 4, acc.c5 + xs.count 5, acc.c6 + xs.count 6, acc.c7 + xs.count 7,
   acc.c8 + xs.count 8, acc.c9 + xs.count 9⟩
private def expandBlocks : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (d, k) :: rest => List.replicate k d ++ expandBlocks rest
private lemma addList_nil (acc : CVec) : addList acc [] = acc := by
  apply CVec.ext <;> simp [addList]
private lemma addList_zero (xs : List ℕ) : addList ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ xs = ofList xs := by
  apply CVec.ext <;> simp [addList, ofList]
private lemma addList_append (acc : CVec) (xs ys : List ℕ) :
    addList acc (xs ++ ys) = addList (addList acc xs) ys := by
  apply CVec.ext <;> simp [addList, List.count_append, Nat.add_assoc]
private lemma addList_replicate (acc : CVec) {d : ℕ} (hd : d < 10) (k : ℕ) :
    addList acc (List.replicate k d) = addDiff acc d k := by
  interval_cases d <;> (apply CVec.ext <;> simp [addList, addDiff, List.count_replicate])
private lemma zipWith_sub_replicate_append (k a b : ℕ) (xs ys : List ℕ) :
    List.zipWith (· - ·) (List.replicate k a ++ xs) (List.replicate k b ++ ys) =
      List.replicate k (a - b) ++ List.zipWith (· - ·) xs ys := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]
private lemma take_replicate_append_of_le {k m : ℕ} (h : m ≤ k) (v : ℕ) (xs : List ℕ) :
    (List.replicate k v ++ xs).take m = List.replicate m v := by
  rw [List.take_append_of_le_length (by simp [h]), List.take_replicate, Nat.min_eq_left h]
private lemma take_replicate_append_of_ge {k m : ℕ} (h : k ≤ m) (v : ℕ) (xs : List ℕ) :
    (List.replicate k v ++ xs).take m = List.replicate k v ++ xs.take (m - k) := by
  rw [List.take_append]
  simp [Nat.min_eq_right h]
private lemma mergeBlocks_eq_addList :
    ∀ (fuel rem : ℕ) (H L : List (ℕ × ℕ)) (acc : CVec),
      H.length + L.length ≤ fuel →
      (∀ x ∈ H, x.1 < 10) →
      rem ≤ (expandBlocks H).length →
      rem ≤ (expandBlocks L).length →
      mergeBlocks fuel rem H L acc =
        addList acc ((List.zipWith (· - ·) (expandBlocks H) (expandBlocks L)).take rem)
  | 0, rem, H, L, acc, hfuel, _, _, _ => by
      cases H with
      | nil =>
        cases L with
        | nil => simp [mergeBlocks, expandBlocks, addList_nil]
        | cons _ _ => simp at hfuel
      | cons _ _ => simp at hfuel
  | fuel + 1, rem, [], L, acc, _, _, hremH, _ => by
      simp [expandBlocks] at hremH
      subst hremH
      simp [mergeBlocks, addList_nil]
  | fuel + 1, rem, (h, ch) :: hs, [], acc, _, _, _, hremL => by
      simp [expandBlocks] at hremL
      subst hremL
      simp [mergeBlocks, addList_nil]
  | fuel + 1, rem, (h, ch) :: hs, (l, cl) :: ls, acc, hfuel, hH10, hremH, hremL => by
      have hh10 : h < 10 := hH10 (h, ch) (by simp)
      have hhs10 : ∀ x ∈ hs, x.1 < 10 := fun x hx => hH10 x (by simp [hx])
      have hhl10 : h - l < 10 := Nat.lt_of_le_of_lt (Nat.sub_le h l) hh10
      simp only [List.length_cons] at hfuel
      rw [mergeBlocks]
      split_ifs with hrem0 hch0 hcl0 hle hrem_ch hrem_cl
      · subst hrem0
        simp [addList_nil]
      · subst hch0
        rw [mergeBlocks_eq_addList fuel rem hs ((l, cl) :: ls) acc (by simp; omega) hhs10]
        · simp [expandBlocks]
        · simpa [expandBlocks] using hremH
        · exact hremL
      · subst hcl0
        rw [mergeBlocks_eq_addList fuel rem ((h, ch) :: hs) ls acc (by simp; omega) hH10 hremH]
        · simp [expandBlocks]
        · simpa [expandBlocks] using hremL
      · have hrep : List.replicate cl l = List.replicate ch l ++ List.replicate (cl - ch) l := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        simp only [expandBlocks]
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_le hrem_ch, addList_replicate acc hhl10]
      · have hch_rem : ch ≤ rem := Nat.le_of_not_ge hrem_ch
        have hrep : List.replicate cl l = List.replicate ch l ++ List.replicate (cl - ch) l := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
        simp only [expandBlocks] at hremH hremL ⊢
        simp only [List.length_append, List.length_replicate] at hremH hremL
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_ge hch_rem, addList_append, addList_replicate acc hhl10]
        rw [mergeBlocks_eq_addList fuel (rem - ch) hs ((l, cl - ch) :: ls)
          (addDiff acc (h - l) ch) (by simp; omega) hhs10 (by omega)
          (by simp [expandBlocks]; omega)]
        simp [expandBlocks]
      · have hcl_ch : cl ≤ ch := Nat.le_of_not_ge hle
        have hrep : List.replicate ch h = List.replicate cl h ++ List.replicate (ch - cl) h := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hcl_ch]
        simp only [expandBlocks]
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_le hrem_cl, addList_replicate acc hhl10]
      · have hcl_ch : cl ≤ ch := Nat.le_of_not_ge hle
        have hcl_rem : cl ≤ rem := Nat.le_of_not_ge hrem_cl
        have hrep : List.replicate ch h = List.replicate cl h ++ List.replicate (ch - cl) h := by
          rw [← List.replicate_add, Nat.add_sub_cancel' hcl_ch]
        simp only [expandBlocks] at hremH hremL ⊢
        simp only [List.length_append, List.length_replicate] at hremH hremL
        rw [hrep, List.append_assoc, zipWith_sub_replicate_append,
          take_replicate_append_of_ge hcl_rem, addList_append, addList_replicate acc hhl10]
        rw [mergeBlocks_eq_addList fuel (rem - cl) ((h, ch - cl) :: hs) ls
          (addDiff acc (h - l) cl) (by simp; omega)
          (fun x hx => by simp at hx; rcases hx with rfl | hx; exact hh10; exact hhs10 x hx)
          (by simp [expandBlocks]; omega) (by omega)]
        simp [expandBlocks]
private lemma diffSeq_eq_take_zipWith (m : ℕ) (S : List ℕ) (hm : m ≤ S.length) :
    diffSeq m S = (List.zipWith (· - ·) S.reverse S).take m := by
  apply List.ext_getElem
  · simp [diffSeq, Nat.min_eq_left hm]
  · intro i hi1 hi2
    simp only [diffSeq, List.length_map, List.length_range] at hi1
    simp only [diffSeq, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_zipWith, List.getElem_reverse]
    have h1 : S.getD (S.length - 1 - i) 0 = S[S.length - 1 - i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : S.getD i 0 = S[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [h1, h2]
private lemma expandBlocks_asc (D : CVec) :
    expandBlocks [(0, D.c0), (1, D.c1), (2, D.c2), (3, D.c3), (4, D.c4),
      (5, D.c5), (6, D.c6), (7, D.c7), (8, D.c8), (9, D.c9)] = D.toAscList := by
  simp [expandBlocks, toAscList, List.append_assoc]
private lemma expandBlocks_desc (D : CVec) :
    expandBlocks [(9, D.c9), (8, D.c8), (7, D.c7), (6, D.c6), (5, D.c5),
      (4, D.c4), (3, D.c3), (2, D.c2), (1, D.c1), (0, D.c0)] = D.toAscList.reverse := by
  simp [expandBlocks, toAscList, List.reverse_append, List.reverse_replicate, List.append_assoc]
private lemma pairDiffCVec_eq_mergeBlocks {m : ℕ} (D : CVec) (hm : 2 * m ≤ D.sum) :
    pairDiffCVec m D =
      mergeBlocks 20 m
        [(9, D.c9), (8, D.c8), (7, D.c7), (6, D.c6), (5, D.c5),
         (4, D.c4), (3, D.c3), (2, D.c2), (1, D.c1), (0, D.c0)]
        [(0, D.c0), (1, D.c1), (2, D.c2), (3, D.c3), (4, D.c4),
         (5, D.c5), (6, D.c6), (7, D.c7), (8, D.c8), (9, D.c9)]
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have hm_len : m ≤ D.toAscList.length := by rw [length_toAscList]; omega
  rw [mergeBlocks_eq_addList 20 m _ _ _ (by simp) (by simp)
    (by rw [expandBlocks_desc, List.length_reverse]; exact hm_len)
    (by rw [expandBlocks_asc]; exact hm_len)]
  rw [expandBlocks_desc, expandBlocks_asc, addList_zero, ← diffSeq_eq_take_zipWith m _ hm_len,
    ofList_diffSeq_toAscList D hm]
private lemma nextCVec_eq_mergeBlocks (p : ℕ) (v : CVec) {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : ℕ}
    (hpos : 0 < v.posSum)
    (hD : digitCounts p v = ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩) :
    nextCVec p v =
      mergeBlocks 20 v.sum
        [(9, d9), (8, d8), (7, d7), (6, d6), (5, d5),
         (4, d4), (3, d3), (2, d2), (1, d1), (0, d0)]
        [(0, d0), (1, d1), (2, d2), (3, d3), (4, d4),
         (5, d5), (6, d6), (7, d7), (8, d8), (9, d9)]
        ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  unfold nextCVec
  rw [hD]
  exact pairDiffCVec_eq_mergeBlocks ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩
    (by rw [← hD, sum_digitCounts hpos]; omega)
private lemma dMin_eq_one_iff (v : CVec) : v.dMin = 1 ↔ 1 ≤ v.c1 := by
  unfold dMin; split_ifs <;> omega
private lemma dMax_eq_nine_iff (v : CVec) : v.dMax = 9 ↔ 1 ≤ v.c9 := by
  unfold dMax; split_ifs <;> omega
private lemma c9_nextCVec_le_d0 (p : ℕ) (v : CVec) :
    (nextCVec p v).c9 ≤ (digitCounts p v).c0 := by
  unfold nextCVec pairDiffCVec
  dsimp only
  simp only [pairCount, botEnd, botStart, topStart, topEnd]
  omega
private lemma c9_nextCVec_le_of_pos {p : ℕ} {v : CVec} (hc9 : 1 ≤ v.c9) :
    (nextCVec p v).c9 ≤ v.c9 ∧ ((nextCVec p v).c9 = v.c9 → 1 ≤ v.c1) := by
  have hdx : v.dMax = 9 := (dMax_eq_nine_iff v).mpr hc9
  have hle := c9_nextCVec_le_d0 p v
  have hd0 : (digitCounts p v).c0 = (v.c9 - 1) + (if v.dMin = 1 then 1 else 0) := by
    unfold digitCounts; simp [hdx]
  rw [hd0] at hle
  constructor
  · split_ifs at hle <;> omega
  · intro heq
    rw [heq] at hle
    have hdm : v.dMin = 1 := by split_ifs at hle with h; exact h; omega
    exact (dMin_eq_one_iff v).mp hdm
private lemma c9_nextCVec_le_one_of_zero (p : ℕ) {v : CVec} (hc9 : v.c9 = 0) :
    (nextCVec p v).c9 ≤ 1 := by
  have hle := c9_nextCVec_le_d0 p v
  have hd0 : (digitCounts p v).c0 ≤ 1 := by
    unfold digitCounts; rw [hc9]; dsimp only; split_ifs <;> omega
  omega
private lemma max_c9_nextCVec_le (p : ℕ) (v : CVec) :
    max (nextCVec p v).c9 1 ≤ max v.c9 1 := by
  rcases Nat.eq_zero_or_pos v.c9 with hz | hp9
  · have h1 := c9_nextCVec_le_one_of_zero p hz
    omega
  · have ⟨h1, _⟩ := c9_nextCVec_le_of_pos (p := p) hp9
    omega
private lemma d9_digitCounts_pos {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) (hk0 : 1 ≤ 2 * v.c0 + p) :
    1 ≤ (digitCounts p v).c9 := by
  have m9 := ite_dMin_le hpos 9
  simp only [get] at m9
  unfold digitCounts
  dsimp only
  generalize v.dMin = dm at *
  generalize v.dMax = dx at *
  omega
private lemma c1_zero_of_c9_zero_step {p : ℕ} {v : CVec} (hpos : 0 < v.posSum)
    (hk0 : 1 ≤ 2 * v.c0 + p) (hc9 : v.c9 = 0) (hnc9 : (nextCVec p v).c9 = 0) :
    v.c1 = 0 := by
  have hd9 := d9_digitCounts_pos hpos hk0
  have hsum : 1 ≤ v.sum := by unfold posSum sum at *; omega
  have hd0_eq : (digitCounts p v).c0 = if v.dMin = 1 then 1 else 0 := by
    unfold digitCounts; rw [hc9]; dsimp only; simp
  have hpc : (nextCVec p v).c9 =
      min (min (digitCounts p v).c9 (digitCounts p v).c0) v.sum := by
    unfold nextCVec pairDiffCVec
    dsimp only
    simp [pairCount, topEnd, botEnd, topStart, botStart]
  rw [hnc9, hd0_eq] at hpc
  have hdm : v.dMin ≠ 1 := by
    intro h1
    rw [if_pos h1] at hpc
    omega
  have hc1 := mt (dMin_eq_one_iff v).mpr hdm
  omega
private lemma sym_step_p0_c0_zero {v : CVec} (hc0 : v.c0 = 0) (hc1 : 1 ≤ v.c1) (hc9 : 1 ≤ v.c9) :
    nextCVec 0 v = ⟨0, v.c4 + v.c5, 0, v.c3 + v.c6, 0, v.c2 + v.c7, 0, v.c1 + v.c8, 0, v.c9⟩ := by
  have hdm : v.dMin = 1 := (dMin_eq_one_iff v).mpr hc1
  have hdx : v.dMax = 9 := (dMax_eq_nine_iff v).mpr hc9
  obtain ⟨c9, s8, s7, s6, s5, hD, hc9_eq, hs8_eq, hs7_eq, hs6_eq, hs5_eq⟩ :
      ∃ c9 s8 s7 s6 s5,
        digitCounts 0 v = ⟨c9, s8, s7, s6, s5, s5, s6, s7, s8, c9⟩ ∧
        c9 = v.c9 ∧ s8 = v.c1 + v.c8 ∧ s7 = v.c2 + v.c7 ∧ s6 = v.c3 + v.c6 ∧ s5 = v.c4 + v.c5 := by
    refine ⟨v.c9, v.c1 + v.c8, v.c2 + v.c7, v.c3 + v.c6, v.c4 + v.c5, ?_, rfl, rfl, rfl, rfl, rfl⟩
    unfold digitCounts
    rw [hdm, hdx, hc0]
    apply CVec.ext <;> (simp; try omega)
  have hm : v.sum = c9 + s8 + s7 + s6 + s5 := by
    unfold sum; omega
  unfold nextCVec
  rw [hD, hm]
  set D : CVec := ⟨c9, s8, s7, s6, s5, s5, s6, s7, s8, c9⟩
  set m := c9 + s8 + s7 + s6 + s5
  rw [pairDiffCVec_eq_reduced
    (by simp only [D, topEnd, botEnd, botStart]; omega)
    (by simp only [D, m, topEnd]; omega)]
  rw [reducedDiffCVec_eq_staircase
    (by simp only [D, topEnd, botEnd, botStart]; omega)
    (by simp only [D, topEnd, botEnd, botStart]; omega)
    (by simp only [D, topEnd, botEnd, botStart]; omega)
    (by simp only [D, topEnd, botEnd, botStart]; omega)
    (by simp only [D, topEnd, botEnd, botStart]; omega)
    (by simp only [D, topEnd, botEnd, botStart]; omega)
    (by simp only [D, topEnd, botEnd, botStart]; omega)]
  subst hc9_eq hs8_eq hs7_eq hs6_eq hs5_eq
  apply CVec.ext <;>
    (simp only [staircaseDiffCVec, pairCount, D, m, topStart, topEnd, botStart, botEnd]; omega)
private lemma no_all_c1_c9_pos_p0_c0_zero {v : CVec}
    (hc0 : v.c0 = 0)
    (hall : ∀ i < 5, 1 ≤ ((nextCVec 0)^[i] v).c1 ∧ 1 ≤ ((nextCVec 0)^[i] v).c9)
    (h5 : (nextCVec 0)^[5] v = v) (h1 : nextCVec 0 v ≠ v) : False := by
  set T := nextCVec 0
  have ⟨hc1_0, hc9_0⟩ := hall 0 (by decide)
  have hv1 : T v = ⟨0, v.c4 + v.c5, 0, v.c3 + v.c6, 0, v.c2 + v.c7, 0, v.c1 + v.c8, 0, v.c9⟩ :=
    sym_step_p0_c0_zero hc0 hc1_0 hc9_0
  have ⟨hc1_1, hc9_1⟩ := hall 1 (by decide)
  change 1 ≤ (T v).c1 at hc1_1; change 1 ≤ (T v).c9 at hc9_1
  have hv2 : T^[2] v = ⟨0, v.c2 + v.c7, 0, v.c3 + v.c6, 0, v.c1 + v.c8, 0, v.c4 + v.c5, 0, v.c9⟩ := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have hstep := sym_step_p0_c0_zero (v := T v) (by rw [hv1]) hc1_1 hc9_1
    rw [hv1] at hstep ⊢
    simpa using hstep
  have ⟨hc1_2, hc9_2⟩ := hall 2 (by decide)
  have hv3 : T^[3] v = ⟨0, v.c1 + v.c8, 0, v.c3 + v.c6, 0, v.c4 + v.c5, 0, v.c2 + v.c7, 0, v.c9⟩ := by
    rw [Function.iterate_succ_apply']
    have hstep := sym_step_p0_c0_zero (v := T^[2] v) (by rw [hv2]) hc1_2 hc9_2
    rw [hv2] at hstep ⊢
    simpa using hstep
  have ⟨hc1_3, hc9_3⟩ := hall 3 (by decide)
  have hv4 : T^[4] v = T v := by
    rw [Function.iterate_succ_apply']
    have hstep := sym_step_p0_c0_zero (v := T^[3] v) (by rw [hv3]) hc1_3 hc9_3
    change nextCVec 0 (T^[3] v) = T v
    rw [hv3, hv1]
    rw [hv3] at hstep
    simpa using hstep
  have hv0_eq_v2 : v = T^[2] v := by
    have h5' : T (T^[4] v) = v := by
      rw [← Function.iterate_succ_apply' T 4 v, h5]
    rw [hv4] at h5'
    exact h5'.symm
  have hv2_eq_v1 : T^[2] v = T v := by
    calc T^[2] v = T^[2] (T^[2] v) := by nth_rw 1 [hv0_eq_v2]
      _ = T^[4] v := by rw [← Function.iterate_add_apply]
      _ = T v := hv4
  exact h1 (hv0_eq_v2.trans hv2_eq_v1).symm
private lemma const_on_five_cycle (f : CVec → ℕ) {T : CVec → CVec} {v : CVec}
    (h5 : T^[5] v = v)
    (hle : ∀ i < 5, f (T (T^[i] v)) ≤ f (T^[i] v)) :
    ∀ i < 5, f (T^[i] v) = f v := by
  have h01 := hle 0 (by decide)
  have h12 := hle 1 (by decide)
  have h23 := hle 2 (by decide)
  have h34 := hle 3 (by decide)
  have h45 := hle 4 (by decide)
  have h5_eq : T (T^[4] v) = v := by rw [← Function.iterate_succ_apply' T 4 v, h5]
  rw [h5_eq] at h45
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] at h01 h12 h23 h34 h45
  intro i hi
  interval_cases i <;> simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply'] <;> omega
private lemma orbit_c9_dichotomy {p : ℕ} {v : CVec}
    (h5 : (nextCVec p)^[5] v = v) :
    (∀ i < 5, 1 ≤ ((nextCVec p)^[i] v).c1 ∧ 1 ≤ ((nextCVec p)^[i] v).c9) ∨
    (∀ i < 5, ((nextCVec p)^[i] v).c9 ≤ 1) := by
  set T := nextCVec p
  have hmax : ∀ i < 5, max (T^[i] v).c9 1 = max v.c9 1 :=
    const_on_five_cycle (fun u => max u.c9 1) h5 (fun i _ => max_c9_nextCVec_le p _)
  rcases le_or_gt (max v.c9 1) 1 with hle1 | hgt1
  · right
    intro i hi
    have hi_m := hmax i hi
    omega
  · left
    have hc9_pos : ∀ i < 5, (T^[i] v).c9 = v.c9 ∧ 2 ≤ v.c9 := by
      intro i hi
      have hi_m := hmax i hi
      omega
    intro i hi
    have ⟨heq_i, hv2⟩ := hc9_pos i hi
    have hip1 : (i + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
    have hnext_eq : T (T^[i] v) = T^[(i + 1) % 5] v := by
      rcases lt_or_ge (i + 1) 5 with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']
      · have hi4 : i = 4 := by omega
        subst hi4
        change T (T^[4] v) = T^[0] v
        rw [← Function.iterate_succ_apply' T 4 v, h5, Function.iterate_zero, id_eq]
    have hnext_c9 : (T (T^[i] v)).c9 = (T^[i] v).c9 := by
      rw [hnext_eq, (hc9_pos _ hip1).1, heq_i]
    have ⟨_, himp⟩ := c9_nextCVec_le_of_pos (p := p) (v := T^[i] v) (by omega)
    exact ⟨himp hnext_c9, by omega⟩
private def fc (v : CVec) : ℕ := v.c0 + if v.dMax = 5 then 1 else 0
private def psi0 (v : CVec) : ℕ := max (fc v) 2
private lemma botEnd_four_digitCounts (p : ℕ) {v : CVec} (hpos : 0 < v.posSum) :
    botEnd (digitCounts p v) 4 + v.c0 + (if v.dMax = 5 then 1 else 0) =
      v.sum + (if v.dMin = 5 then 1 else 0) := by
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have m1 := ite_dMin_le hpos 1; have m2 := ite_dMin_le hpos 2; have m3 := ite_dMin_le hpos 3
  have m4 := ite_dMin_le hpos 4; have m5 := ite_dMin_le hpos 5
  have x5 := ite_dMax_le hpos 5; have x6 := ite_dMax_le hpos 6; have x7 := ite_dMax_le hpos 7
  have x8 := ite_dMax_le hpos 8; have x9 := ite_dMax_le hpos 9
  simp only [get] at m1 m2 m3 m4 m5 x5 x6 x7 x8 x9
  simp only [digitCounts, botEnd, botStart, sum]
  generalize v.dMin = dm at *
  generalize v.dMax = dx at *
  omega
private lemma topEnd_five_digitCounts (p : ℕ) {v : CVec} (hpos : 0 < v.posSum) :
    topEnd (digitCounts p v) 5 + (if v.dMin = 5 then 1 else 0) =
      v.sum + v.c0 + p + (if v.dMax = 5 then 1 else 0) := by
  have hsum := sum_digitCounts (p := p) hpos
  have hbot := botEnd_four_digitCounts p hpos
  have hsplit : topEnd (digitCounts p v) 5 + botEnd (digitCounts p v) 4 = (digitCounts p v).sum := by
    simp only [topEnd, botEnd, botStart, sum]; omega
  omega
private lemma c0_pairDiffCVec_le (m : ℕ) (D : CVec) (hmD : m ≤ D.sum) :
    (pairDiffCVec m D).c0 ≤ (m - topEnd D 5) + (m - botEnd D 4) := by
  have htop : pairCount m D 0 0 + pairCount m D 1 1 + pairCount m D 2 2 +
      pairCount m D 3 3 + pairCount m D 4 4 ≤ m - topEnd D 5 := by
    have p0 : pairCount m D 0 0 ≤ min (topEnd D 0) m - min (topStart D 0) m := by
      simp only [pairCount]; omega
    have p1 : pairCount m D 1 1 ≤ min (topEnd D 1) m - min (topStart D 1) m := by
      simp only [pairCount]; omega
    have p2 : pairCount m D 2 2 ≤ min (topEnd D 2) m - min (topStart D 2) m := by
      simp only [pairCount]; omega
    have p3 : pairCount m D 3 3 ≤ min (topEnd D 3) m - min (topStart D 3) m := by
      simp only [pairCount]; omega
    have p4 : pairCount m D 4 4 ≤ min (topEnd D 4) m - min (topStart D 4) m := by
      simp only [pairCount]; omega
    simp only [topStart, topEnd, sum] at p0 p1 p2 p3 p4 hmD ⊢
    omega
  have hbot : pairCount m D 5 5 + pairCount m D 6 6 + pairCount m D 7 7 +
      pairCount m D 8 8 + pairCount m D 9 9 ≤ m - botEnd D 4 := by
    have p5 : pairCount m D 5 5 ≤ min (botEnd D 5) m - min (botStart D 5) m := by
      simp only [pairCount]; omega
    have p6 : pairCount m D 6 6 ≤ min (botEnd D 6) m - min (botStart D 6) m := by
      simp only [pairCount]; omega
    have p7 : pairCount m D 7 7 ≤ min (botEnd D 7) m - min (botStart D 7) m := by
      simp only [pairCount]; omega
    have p8 : pairCount m D 8 8 ≤ min (botEnd D 8) m - min (botStart D 8) m := by
      simp only [pairCount]; omega
    have p9 : pairCount m D 9 9 ≤ min (botEnd D 9) m - min (botStart D 9) m := by
      simp only [pairCount]; omega
    simp only [botStart, botEnd, sum] at p5 p6 p7 p8 p9 hmD ⊢
    omega
  unfold pairDiffCVec
  dsimp only
  omega
private lemma c0_nextCVec_le {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) (hk0 : 1 ≤ 2 * v.c0 + p) :
    (nextCVec p v).c0 ≤ v.c0 + (if v.dMax = 5 then 1 else 0) - (if v.dMin = 5 then 1 else 0) := by
  have hmD : v.sum ≤ (digitCounts p v).sum := by rw [sum_digitCounts hpos]; omega
  have hc0 := c0_pairDiffCVec_le v.sum (digitCounts p v) hmD
  have htop := topEnd_five_digitCounts p hpos
  have hbot := botEnd_four_digitCounts p hpos
  have hm_top : v.sum ≤ topEnd (digitCounts p v) 5 := by
    split_ifs at htop <;> omega
  unfold nextCVec
  omega
private lemma c0_nextCVec_p0_zero_le {v : CVec} (hpos : 0 < v.posSum) (hc0 : v.c0 = 0) :
    (nextCVec 0 v).c0 ≤ 1 := by
  have hmD : v.sum ≤ (digitCounts 0 v).sum := by rw [sum_digitCounts hpos]; omega
  have hle := c0_pairDiffCVec_le v.sum (digitCounts 0 v) hmD
  have htop := topEnd_five_digitCounts 0 hpos
  have hbot := botEnd_four_digitCounts 0 hpos
  rw [hc0] at htop hbot
  unfold nextCVec
  split_ifs at htop hbot <;> omega
private lemma d012_zero_of_high_zero {p : ℕ} {v : CVec} (hpos : 0 < v.posSum)
    (hk0 : 1 ≤ 2 * v.c0 + p)
    (h7 : (nextCVec p v).c7 = 0) (h8 : (nextCVec p v).c8 = 0) (h9 : (nextCVec p v).c9 = 0) :
    (digitCounts p v).c0 = 0 ∧ (digitCounts p v).c1 = 0 ∧ (digitCounts p v).c2 = 0 ∧
      4 ≤ v.dMin ∧ v.dMax ≤ 7 := by
  have hd9 : 1 ≤ (digitCounts p v).c9 := d9_digitCounts_pos hpos hk0
  have hm1 : 1 ≤ v.sum := by unfold posSum sum at *; omega
  have hp90 : pairCount v.sum (digitCounts p v) 9 0 = 0 := by
    unfold nextCVec pairDiffCVec at h9; dsimp only at h9; exact h9
  have hd0 : (digitCounts p v).c0 = 0 := by
    simp only [pairCount, topStart, topEnd, botStart, botEnd] at hp90
    omega
  have hp91 : pairCount v.sum (digitCounts p v) 9 1 = 0 := by
    unfold nextCVec pairDiffCVec at h8; dsimp only at h8; omega
  have hd1 : (digitCounts p v).c1 = 0 := by
    simp only [pairCount, topStart, topEnd, botStart, botEnd, hd0] at hp91
    omega
  have hp92 : pairCount v.sum (digitCounts p v) 9 2 = 0 := by
    unfold nextCVec pairDiffCVec at h7; dsimp only at h7; omega
  have hd2 : (digitCounts p v).c2 = 0 := by
    simp only [pairCount, topStart, topEnd, botStart, botEnd, hd0, hd1] at hp92
    omega
  have ⟨hdm1, hdm9⟩ := dMin_bounds v
  have ⟨hdx1, hdx9⟩ := dMax_bounds v
  have hne_m1 : v.dMin ≠ 1 := by intro h; have := hd0; unfold digitCounts at this; rw [h] at this; simp at this
  have hne_m2 : v.dMin ≠ 2 := by intro h; have := hd1; unfold digitCounts at this; rw [h] at this; simp at this
  have hne_m3 : v.dMin ≠ 3 := by intro h; have := hd2; unfold digitCounts at this; rw [h] at this; simp at this
  have hne_x9 : v.dMax ≠ 9 := by intro h; have := hd1; unfold digitCounts at this; rw [h] at this; simp at this
  have hne_x8 : v.dMax ≠ 8 := by intro h; have := hd2; unfold digitCounts at this; rw [h] at this; simp at this
  exact ⟨hd0, hd1, hd2, by omega, by omega⟩
private lemma dMax_nextCVec_le_five_imp {p : ℕ} {v : CVec} (hpos : 0 < v.posSum)
    (hk0 : 1 ≤ 2 * v.c0 + p) (hdx5 : (nextCVec p v).dMax ≤ 5) :
    (digitCounts p v).c3 = 0 ∧ 5 ≤ v.dMin ∧ v.dMax ≤ 6 := by
  have h6 : (nextCVec p v).c6 = 0 := get_eq_zero_of_gt_dMax (v := nextCVec p v) (k := 6) (by decide) (by omega)
  have h7 : (nextCVec p v).c7 = 0 := get_eq_zero_of_gt_dMax (v := nextCVec p v) (k := 7) (by decide) (by omega)
  have h8 : (nextCVec p v).c8 = 0 := get_eq_zero_of_gt_dMax (v := nextCVec p v) (k := 8) (by decide) (by omega)
  have h9 : (nextCVec p v).c9 = 0 := get_eq_zero_of_gt_dMax (v := nextCVec p v) (k := 9) (by decide) (by omega)
  obtain ⟨hd0, hd1, hd2, hdm4, hdx7⟩ := d012_zero_of_high_zero hpos hk0 h7 h8 h9
  have hd9 : 1 ≤ (digitCounts p v).c9 := d9_digitCounts_pos hpos hk0
  have hm1 : 1 ≤ v.sum := by unfold posSum sum at *; omega
  have hp93 : pairCount v.sum (digitCounts p v) 9 3 = 0 := by
    unfold nextCVec pairDiffCVec at h6; dsimp only at h6; omega
  have hd3 : (digitCounts p v).c3 = 0 := by
    simp only [pairCount, topStart, topEnd, botStart, botEnd, hd0, hd1, hd2] at hp93
    omega
  have hne_m4 : v.dMin ≠ 4 := by intro h; have := hd3; unfold digitCounts at this; rw [h] at this; simp at this
  have hne_x7 : v.dMax ≠ 7 := by intro h; have := hd3; unfold digitCounts at this; rw [h] at this; simp at this
  exact ⟨hd3, by omega, by omega⟩
private lemma nextCVec_dm6_dx6_c5zero {p c0 : ℕ} (hc0 : 1 ≤ c0) :
    nextCVec p ⟨c0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ = ⟨c0 - 1, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ := by
  have hDu : digitCounts p ⟨c0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ =
      ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 2 * c0 + p⟩ := by
    simp only [digitCounts, dMin, dMax]
    apply CVec.ext <;> simp
  have hpos : 0 < (⟨c0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ : CVec).posSum := by simp [posSum]
  rw [nextCVec_eq_mergeBlocks p _ hpos hDu]
  have hsum : (⟨c0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ : CVec).sum = c0 + 1 := by simp [sum]
  rw [hsum]
  rw [mb_skip_l, mb_skip_l, mb_skip_l, mb_skip_l]
  rw [mb_step_l (by omega) (by omega) (by omega)]
  rcases eq_or_lt_of_le hc0 with rfl | hc0_gt1
  · rw [mb_end (by omega) (by omega) (by omega)]
    rfl
  · rw [mb_step_l (by omega) (by omega) (by omega)]
    rw [mb_skip_l, mb_skip_l, mb_skip_l]
    rw [mb_end (by omega) (by omega) (by omega)]
    apply CVec.ext <;> (simp [addDiff]; try omega)
private lemma fc_nextCVec_le {p : ℕ} {v : CVec} (hp : p < 2) (hpos : 0 < v.posSum)
    (hk0 : 1 ≤ 2 * v.c0 + p) :
    fc (nextCVec p v) ≤ fc v ∨ (p = 1 ∧ v = ⟨0, 0, 0, 0, 0, v.c5, 1, 0, 0, 0⟩) := by
  have hc0_le := c0_nextCVec_le hpos hk0
  by_cases hdx5 : (nextCVec p v).dMax = 5
  · obtain ⟨hd3, hdm_ge5, hdx_le6⟩ := dMax_nextCVec_le_five_imp hpos hk0 (by omega)
    have hle_dm_dx := dMin_le_dMax hpos
    by_cases hdx_eq5 : v.dMax = 5
    · have hdm_eq5 : v.dMin = 5 := by omega
      left
      unfold fc
      simp only [hdx5, hdx_eq5, reduceIte]
      simp only [hdx_eq5, hdm_eq5, reduceIte] at hc0_le
      omega
    · have hdx_eq6 : v.dMax = 6 := by omega
      have z1 : v.c1 = 0 := get_eq_zero_of_lt_dMin (v := v) (k := 1) (by decide) (by omega)
      have z2 : v.c2 = 0 := get_eq_zero_of_lt_dMin (v := v) (k := 2) (by decide) (by omega)
      have z3 : v.c3 = 0 := get_eq_zero_of_lt_dMin (v := v) (k := 3) (by decide) (by omega)
      have z4 : v.c4 = 0 := get_eq_zero_of_lt_dMin (v := v) (k := 4) (by decide) (by omega)
      have z7 : v.c7 = 0 := get_eq_zero_of_gt_dMax (v := v) (k := 7) (by decide) (by omega)
      have z8 : v.c8 = 0 := get_eq_zero_of_gt_dMax (v := v) (k := 8) (by decide) (by omega)
      have z9 : v.c9 = 0 := get_eq_zero_of_gt_dMax (v := v) (k := 9) (by decide) (by omega)
      have hc6_pos : 1 ≤ v.c6 := by
        have := dMax_pos hpos; rw [hdx_eq6] at this; exact this
      have hc6_eq1 : v.c6 = 1 := by
        unfold digitCounts at hd3
        have hne4 : v.dMin ≠ 4 := by omega
        have hne3 : v.dMin ≠ 3 := by omega
        simp only [hdx_eq6, hne4, hne3, z3, reduceIte] at hd3
        omega
      have hv_eq : v = ⟨v.c0, 0, 0, 0, 0, v.c5, 1, 0, 0, 0⟩ := by
        apply CVec.ext <;> simp [z1, z2, z3, z4, z7, z8, z9, hc6_eq1]
      rcases Nat.eq_zero_or_pos v.c0 with hc0_z | hc0_pos
      · right
        have hp1 : p = 1 := by omega
        rw [hc0_z] at hv_eq
        exact ⟨hp1, hv_eq⟩
      · left
        rcases Nat.eq_zero_or_pos v.c5 with hc5_z | hc5_pos
        · rw [hc5_z] at hv_eq
          have hc0_step : (nextCVec p v).c0 = v.c0 - 1 := by
            rw [hv_eq, nextCVec_dm6_dx6_c5zero hc0_pos]
          unfold fc
          simp only [hdx5, hdx_eq6, hc0_step, reduceIte]
          omega
        · have hdm_eq5 : v.dMin = 5 := by
            rw [hv_eq]; simp only [dMin]; split_ifs <;> omega
          unfold fc
          simp only [hdx5, hdx_eq6, reduceIte]
          simp only [hdx_eq6, hdm_eq5, reduceIte] at hc0_le
          omega
  · left
    unfold fc
    rw [if_neg hdx5]
    split_ifs at hc0_le ⊢ <;> omega
private lemma psi0_nextCVec_le {v : CVec} (hpos : 0 < v.posSum) :
    psi0 (nextCVec 0 v) ≤ psi0 v := by
  rcases Nat.eq_zero_or_pos v.c0 with hc0_z | hc0_pos
  · have hc0_1 := c0_nextCVec_p0_zero_le hpos hc0_z
    unfold psi0 fc
    split_ifs <;> omega
  · rcases fc_nextCVec_le (p := 0) (by decide) hpos (by omega) with hle | ⟨hp1, _⟩
    · unfold psi0; omega
    · cases hp1
private lemma iter5_eq (T : CVec → CVec) (v : CVec) :
    T^[5] v = T (T (T (T (T v)))) := rfl
private lemma not_orbit5_exception (c5 : ℕ) :
    (nextCVec 1)^[5] ⟨0, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ ≠ ⟨0, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ := by
  rcases lt_or_ge c5 4 with hlt | hge
  · interval_cases c5
    · have s1 : nextCVec 1 ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ := by decide
      have s2 : nextCVec 1 ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ := by decide
      rw [iter5_eq, s1, s2, s2, s2, s2]; decide
    · have s1 : nextCVec 1 ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 0⟩ = ⟨0, 0, 1, 0, 0, 1, 0, 0, 0, 0⟩ := by decide
      have s2 : nextCVec 1 ⟨0, 0, 1, 0, 0, 1, 0, 0, 0, 0⟩ = ⟨0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩ := by decide
      have s3 : nextCVec 1 ⟨0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩ = ⟨0, 0, 0, 0, 0, 0, 1, 0, 1, 0⟩ := by decide
      have s4 : nextCVec 1 ⟨0, 0, 0, 0, 0, 0, 1, 0, 1, 0⟩ = ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩ := by decide
      have s5 : nextCVec 1 ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩ = ⟨0, 0, 0, 1, 0, 0, 1, 0, 0, 0⟩ := by decide
      rw [iter5_eq, s1, s2, s3, s4, s5]; decide
    · have s1 : nextCVec 1 ⟨0, 0, 0, 0, 0, 2, 1, 0, 0, 0⟩ = ⟨0, 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ := by decide
      have s2 : nextCVec 1 ⟨0, 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ = ⟨0, 0, 1, 0, 0, 0, 1, 0, 0, 1⟩ := by decide
      have s3 : nextCVec 1 ⟨0, 0, 1, 0, 0, 0, 1, 0, 0, 1⟩ = ⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 0⟩ := by decide
      have s4 : nextCVec 1 ⟨0, 0, 0, 0, 1, 0, 0, 0, 2, 0⟩ = ⟨0, 0, 0, 0, 0, 1, 1, 0, 1, 0⟩ := by decide
      have s5 : nextCVec 1 ⟨0, 0, 0, 0, 0, 1, 1, 0, 1, 0⟩ = ⟨0, 0, 1, 0, 0, 1, 0, 1, 0, 0⟩ := by decide
      rw [iter5_eq, s1, s2, s3, s4, s5]; decide
    · have s1 : nextCVec 1 ⟨0, 0, 0, 0, 0, 3, 1, 0, 0, 0⟩ = ⟨0, 2, 1, 0, 0, 1, 0, 0, 0, 0⟩ := by decide
      have s2 : nextCVec 1 ⟨0, 2, 1, 0, 0, 1, 0, 0, 0, 0⟩ = ⟨0, 0, 1, 0, 0, 0, 1, 1, 0, 1⟩ := by decide
      have s3 : nextCVec 1 ⟨0, 0, 1, 0, 0, 0, 1, 1, 0, 1⟩ = ⟨0, 0, 0, 0, 1, 1, 0, 0, 2, 0⟩ := by decide
      have s4 : nextCVec 1 ⟨0, 0, 0, 0, 1, 1, 0, 0, 2, 0⟩ = ⟨0, 1, 0, 0, 0, 1, 1, 0, 1, 0⟩ := by decide
      have s5 : nextCVec 1 ⟨0, 1, 0, 0, 0, 1, 1, 0, 1, 0⟩ = ⟨0, 0, 1, 0, 0, 1, 1, 0, 0, 1⟩ := by decide
      rw [iter5_eq, s1, s2, s3, s4, s5]; decide
  · have hv1 : nextCVec 1 ⟨0, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ = ⟨0, c5 - 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ := by
      have hdm : (⟨0, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ : CVec).dMin = 5 := by simp only [dMin]; split_ifs <;> omega
      have hdx : (⟨0, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ : CVec).dMax = 6 := by simp only [dMax]; split_ifs <;> omega
      have hD : digitCounts 1 ⟨0, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ = ⟨0, 0, 0, 0, c5 + 2, c5 - 1, 1, 0, 0, 1⟩ := by
        unfold digitCounts; rw [hdm, hdx]; apply CVec.ext <;> (simp; try omega)
      rw [nextCVec_eq_mergeBlocks 1 _ (by simp [posSum]) hD]
      have hs : (⟨0, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ : CVec).sum = c5 + 1 := by simp [sum]
      rw [hs]
      rw [mb_skip_l, mb_skip_l, mb_skip_l, mb_skip_l]
      rw [mb_step_h (by omega) (by omega) (by omega)]
      rw [mb_skip_h, mb_skip_h]
      rw [mb_step_h (by omega) (by omega) (by omega)]
      rw [mb_end (by omega) (by omega) (by omega)]
      apply CVec.ext <;> (simp [addDiff]; try omega)
    have hv2 : nextCVec 1 ⟨0, c5 - 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ = ⟨0, 0, 1, 0, 0, 0, 1, c5 - 2, 0, 1⟩ := by
      have hdm : (⟨0, c5 - 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ : CVec).dMin = 1 := by simp only [dMin]; split_ifs <;> omega
      have hdx : (⟨0, c5 - 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ : CVec).dMax = 5 := rfl
      have hD : digitCounts 1 ⟨0, c5 - 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ =
          ⟨1, c5 - 2, 1, 0, 0, 2, 0, 1, c5 - 1, 1⟩ := by
        unfold digitCounts; rw [hdm, hdx]; apply CVec.ext <;> (simp; try omega)
      rw [nextCVec_eq_mergeBlocks 1 _ (by simp [posSum]) hD]
      have hs : (⟨0, c5 - 1, 1, 0, 0, 1, 0, 0, 0, 0⟩ : CVec).sum = c5 + 1 := by simp [sum]; omega
      rw [hs]
      rw [mb_step_eq (by omega) (by omega) (by omega)]
      rw [mb_step_l (by omega) (by omega) (by omega)]
      rw [mb_step_eq (by omega) (by omega) (by omega)]
      rw [mb_skip_l, mb_skip_l]
      rw [mb_end (by omega) (by omega) (by omega)]
      apply CVec.ext <;> (simp [addDiff]; try omega)
    have hv3 : nextCVec 1 ⟨0, 0, 1, 0, 0, 0, 1, c5 - 2, 0, 1⟩ = ⟨0, 0, 0, 0, 1, c5 - 2, 0, 0, 2, 0⟩ := by
      have hdm : (⟨0, 0, 1, 0, 0, 0, 1, c5 - 2, 0, 1⟩ : CVec).dMin = 2 := rfl
      have hdx : (⟨0, 0, 1, 0, 0, 0, 1, c5 - 2, 0, 1⟩ : CVec).dMax = 9 := rfl
      have hD : digitCounts 1 ⟨0, 0, 1, 0, 0, 0, 1, c5 - 2, 0, 1⟩ =
          ⟨0, 2, c5 - 2, 1, 0, 0, 1, c5 - 1, 0, 2⟩ := by
        unfold digitCounts; rw [hdm, hdx]; apply CVec.ext <;> (simp; try omega)
      rw [nextCVec_eq_mergeBlocks 1 _ (by simp [posSum]) hD]
      have hs : (⟨0, 0, 1, 0, 0, 0, 1, c5 - 2, 0, 1⟩ : CVec).sum = c5 + 1 := by simp [sum]; omega
      rw [hs]
      rw [mb_skip_l]
      rw [mb_step_eq (by omega) (by omega) (by omega)]
      rw [mb_skip_h]
      rw [mb_step_l (by omega) (by omega) (by omega)]
      rw [mb_end (by omega) (by omega) (by omega)]
      apply CVec.ext <;> (simp [addDiff]; try omega)
    have hv4 : nextCVec 1 ⟨0, 0, 0, 0, 1, c5 - 2, 0, 0, 2, 0⟩ = ⟨0, c5 - 2, 0, 0, 0, 1, 1, 0, 1, 0⟩ := by
      have hdm : (⟨0, 0, 0, 0, 1, c5 - 2, 0, 0, 2, 0⟩ : CVec).dMin = 4 := rfl
      have hdx : (⟨0, 0, 0, 0, 1, c5 - 2, 0, 0, 2, 0⟩ : CVec).dMax = 8 := rfl
      have hD : digitCounts 1 ⟨0, 0, 0, 0, 1, c5 - 2, 0, 0, 2, 0⟩ =
          ⟨0, 1, 1, 1, c5 - 2, c5 - 1, 0, 0, 2, 1⟩ := by
        unfold digitCounts; rw [hdm, hdx]; apply CVec.ext <;> (simp; try omega)
      rw [nextCVec_eq_mergeBlocks 1 _ (by simp [posSum]) hD]
      have hs : (⟨0, 0, 0, 0, 1, c5 - 2, 0, 0, 2, 0⟩ : CVec).sum = c5 + 1 := by simp [sum]; omega
      rw [hs]
      rw [mb_skip_l]
      rw [mb_step_eq (by omega) (by omega) (by omega)]
      rw [mb_step_l (by omega) (by omega) (by omega)]
      rw [mb_step_eq (by omega) (by omega) (by omega)]
      rw [mb_skip_h, mb_skip_h]
      rw [mb_end (by omega) (by omega) (by omega)]
      apply CVec.ext <;> (simp [addDiff]; try omega)
    have hv5 : (nextCVec 1 ⟨0, c5 - 2, 0, 0, 0, 1, 1, 0, 1, 0⟩).c9 = 1 := by
      have hdm : (⟨0, c5 - 2, 0, 0, 0, 1, 1, 0, 1, 0⟩ : CVec).dMin = 1 := by simp only [dMin]; split_ifs <;> omega
      have hdx : (⟨0, c5 - 2, 0, 0, 0, 1, 1, 0, 1, 0⟩ : CVec).dMax = 8 := rfl
      have hd0 : (digitCounts 1 ⟨0, c5 - 2, 0, 0, 0, 1, 1, 0, 1, 0⟩).c0 = 1 := by
        unfold digitCounts; rw [hdm, hdx]; rfl
      have hd9 : (digitCounts 1 ⟨0, c5 - 2, 0, 0, 0, 1, 1, 0, 1, 0⟩).c9 = 1 := by
        unfold digitCounts; rw [hdm, hdx]; rfl
      have hs : (⟨0, c5 - 2, 0, 0, 0, 1, 1, 0, 1, 0⟩ : CVec).sum = c5 + 1 := by simp [sum]; omega
      unfold nextCVec pairDiffCVec
      dsimp only
      simp only [pairCount, topStart, topEnd, botStart, botEnd]
      rw [hd0, hd9, hs]
      omega
    intro heq
    rw [iter5_eq, hv1, hv2, hv3, hv4] at heq
    have h9 := congrArg CVec.c9 heq
    rw [hv5] at h9
    simp at h9
private lemma no_u_dm5_dx5 {p c0 c5 : ℕ} (_hp : p < 2) (hc5 : 1 ≤ c5) (hk0 : 1 ≤ 2 * c0 + p) :
    let u : CVec := ⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩
    let v := nextCVec p u
    let w := nextCVec p v
    v = u ∨ fc v < c0 + 1 ∨ fc w < c0 + 1 := by
  intro u v w
  have hdm_u : (⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩ : CVec).dMin = 5 := by simp only [dMin]; split_ifs <;> omega
  have hdx_u : (⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩ : CVec).dMax = 5 := by simp only [dMax]; split_ifs <;> omega
  have hDu : digitCounts p ⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩ =
      ⟨0, 0, 0, 0, c5, c5, 0, 0, 0, 2 * c0 + p⟩ := by
    unfold digitCounts; rw [hdm_u, hdx_u]; apply CVec.ext <;> (simp; try omega)
  have hsum_u : (⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩ : CVec).sum = c0 + c5 := by simp [sum]
  have hpos_u : 0 < (⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩ : CVec).posSum := by simp [posSum]; omega
  rcases lt_trichotomy c5 (2 * c0 + p) with hlt | heq | hgt
  · right; left
    have hvc0 : v.c0 < c0 := by
      change (nextCVec p ⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩).c0 < c0
      rw [nextCVec_eq_mergeBlocks p _ hpos_u hDu, hsum_u]
      rw [mb_skip_l, mb_skip_l, mb_skip_l, mb_skip_l]
      rcases le_or_gt (c0 + c5) c5 with h0 | h0
      · rw [mb_end (by omega) (by omega) h0]; simp [addDiff]; omega
      · rw [mb_step_l (by omega) (by omega) h0]
        rcases le_or_gt c0 (2 * c0 + p - c5) with h1 | h1
        · rcases le_or_gt c0 c5 with h2 | h2
          · rw [mb_end (by omega) (by omega) (by omega)]; simp [addDiff]; omega
          · rw [mb_step_l (by omega) (by omega) (by omega)]
            rw [mb_skip_l, mb_skip_l, mb_skip_l]
            rw [mb_end (by omega) (by omega) (by omega)]
            simp [addDiff]; omega
        · rw [mb_step_h (by omega) (by omega) (by omega)]
          rw [mb_skip_h, mb_skip_h, mb_skip_h]
          rw [mb_end (by omega) (by omega) (by omega)]
          simp [addDiff]; omega
    unfold fc; split_ifs <;> omega
  · left
    change nextCVec p ⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩ = ⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩
    rw [nextCVec_eq_mergeBlocks p _ hpos_u hDu, hsum_u, heq]
    rw [mb_skip_l, mb_skip_l, mb_skip_l, mb_skip_l]
    rcases Nat.eq_zero_or_pos c0 with rfl | hc0_pos
    · rw [mb_end (by omega) (by omega) (by omega)]
      apply CVec.ext <;> (simp [addDiff]; try omega)
    · rw [mb_step_eq (by omega) rfl (by omega)]
      rw [mb_skip_h, mb_skip_h, mb_skip_h]
      rw [mb_end (by omega) (by omega) (by omega)]
      apply CVec.ext <;> (simp [addDiff]; try omega)
  · right; right
    have hv_eq : v = ⟨c0, c5 - (2 * c0 + p), 0, 0, 0, 2 * c0 + p, 0, 0, 0, 0⟩ := by
      change nextCVec p ⟨c0, 0, 0, 0, 0, c5, 0, 0, 0, 0⟩ = _
      rw [nextCVec_eq_mergeBlocks p _ hpos_u hDu, hsum_u]
      rw [mb_skip_l, mb_skip_l, mb_skip_l, mb_skip_l]
      rw [mb_step_h (by omega) (by omega) (by omega)]
      rw [mb_skip_h, mb_skip_h, mb_skip_h]
      rcases le_or_gt (c0 + c5 - (2 * c0 + p)) (c5 - (2 * c0 + p)) with h0 | h0
      · rw [mb_end (by omega) (by omega) h0]
        apply CVec.ext <;> (simp [addDiff]; try omega)
      · rw [mb_step_l (by omega) (by omega) h0]
        rw [mb_end (by omega) (by omega) (by omega)]
        apply CVec.ext <;> (simp [addDiff]; try omega)
    have hdm_v : v.dMin = 1 := by rw [hv_eq]; simp only [dMin]; split_ifs <;> omega
    have hdx_v : v.dMax = 5 := by rw [hv_eq]; simp only [dMax]; split_ifs <;> omega
    have hDv : digitCounts p v =
        ⟨1, c5 - (2 * c0 + p) - 1, 0, 0, 2 * c0 + p - 1, 1 + (2 * c0 + p), 0, 0,
         c5 - (2 * c0 + p), 2 * c0 + p⟩ := by
      unfold digitCounts; rw [hdm_v, hdx_v, hv_eq]
      apply CVec.ext <;> (simp; try omega)
    have hsv : v.sum = c0 + c5 := by rw [hv_eq]; simp [sum]; omega
    have hwc9 : 1 ≤ w.c9 := by
      unfold w nextCVec pairDiffCVec; dsimp only
      rw [hDv, hsv]
      simp only [pairCount, topStart, topEnd, botStart, botEnd]
      omega
    have hwdx : w.dMax = 9 := (dMax_eq_nine_iff w).mpr hwc9
    have hwc0_le : w.c0 ≤ c0 := by
      set Dv : CVec := ⟨1, c5 - (2 * c0 + p) - 1, 0, 0, 2 * c0 + p - 1, 1 + (2 * c0 + p), 0, 0,
         c5 - (2 * c0 + p), 2 * c0 + p⟩
      have z04 : ∀ k ≤ 4, pairCount (c0 + c5) Dv k k = 0 := by
        intro k hk; interval_cases k <;> (simp only [Dv, pairCount, topStart, topEnd, botStart, botEnd, sum]; omega)
      have z69 : ∀ k, 6 ≤ k → k ≤ 9 → pairCount (c0 + c5) Dv k k = 0 := by
        intro k hk6 hk9; interval_cases k <;> (simp only [Dv, pairCount, topStart, topEnd, botStart, botEnd, sum]; omega)
      have p5 : pairCount (c0 + c5) Dv 5 5 ≤ c0 := by
        simp only [Dv, pairCount, topStart, topEnd, botStart, botEnd]; omega
      unfold w nextCVec pairDiffCVec; dsimp only
      rw [hDv, hsv]
      change pairCount (c0 + c5) Dv 0 0 + pairCount (c0 + c5) Dv 1 1 + pairCount (c0 + c5) Dv 2 2 +
          pairCount (c0 + c5) Dv 3 3 + pairCount (c0 + c5) Dv 4 4 + pairCount (c0 + c5) Dv 5 5 +
          pairCount (c0 + c5) Dv 6 6 + pairCount (c0 + c5) Dv 7 7 + pairCount (c0 + c5) Dv 8 8 +
          pairCount (c0 + c5) Dv 9 9 ≤ c0
      rw [z04 0 (by decide), z04 1 (by decide), z04 2 (by decide), z04 3 (by decide), z04 4 (by decide),
          z69 6 (by decide) (by decide), z69 7 (by decide) (by decide),
          z69 8 (by decide) (by decide), z69 9 (by decide) (by decide)]
      omega
    unfold fc; rw [hwdx]; simp; omega
private lemma no_u_c5_zero {p M : ℕ} (hp : p < 2) (hM : 1 ≤ M) :
    nextCVec p (nextCVec p ⟨M, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) = ⟨M, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ ∨
    fc (nextCVec p ⟨M, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩) < M ∨
    fc (nextCVec p (nextCVec p ⟨M, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩)) < M ∨
    fc (nextCVec p (nextCVec p (nextCVec p ⟨M, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩))) < M := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · interval_cases p
    · right; right; right
      have s1 : nextCVec 0 ⟨1, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ := by decide
      have s2 : nextCVec 0 ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ = ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := by decide
      have s3 : nextCVec 0 ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ = ⟨0, 1, 0, 0, 0, 0, 0, 0, 1, 0⟩ := by decide
      rw [s1, s2, s3]; decide
    · left
      have s1 : nextCVec 1 ⟨1, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ := by decide
      have s2 : nextCVec 1 ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ = ⟨1, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ := by decide
      rw [s1, s2]
  · right; right; left
    set v := nextCVec p ⟨M, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
    set w := nextCVec p v
    have hv_eq : v = ⟨M - 1, 0, 0, 0, 1, 1, 0, 0, 0, 0⟩ := nextCVec_dm6_dx6_c5zero hM
    have hdm_v : v.dMin = 4 := by rw [hv_eq]; rfl
    have hdx_v : v.dMax = 5 := by rw [hv_eq]; rfl
    have hDv : digitCounts p v = ⟨0, 0, 0, 1, 0, 3, 0, 0, 0, 2 * (M - 1) + p⟩ := by
      unfold digitCounts; rw [hdm_v, hdx_v, hv_eq]; apply CVec.ext <;> (simp; try omega)
    have hsv : v.sum = M + 1 := by rw [hv_eq]; simp [sum]; omega
    have hwc6 : 1 ≤ w.c6 := by
      unfold w nextCVec pairDiffCVec; dsimp only
      rw [hDv, hsv]
      simp only [pairCount, topStart, topEnd, botStart, botEnd]
      omega
    have hwdx_ne5 : w.dMax ≠ 5 := by
      intro h5
      have := get_eq_zero_of_gt_dMax (v := w) (k := 6) (by decide) (by omega)
      simp [get] at this; omega
    have hwc0 : w.c0 < M := by
      set Dv : CVec := ⟨0, 0, 0, 1, 0, 3, 0, 0, 0, 2 * (M - 1) + p⟩
      have z04 : ∀ k ≤ 4, pairCount (M + 1) Dv k k = 0 := by
        intro k hk; interval_cases k <;> (simp only [Dv, pairCount, topStart, topEnd, botStart, botEnd, sum]; omega)
      have z68 : ∀ k, 6 ≤ k → k ≤ 8 → pairCount (M + 1) Dv k k = 0 := by
        intro k hk6 hk8; interval_cases k <;> (simp only [Dv, pairCount, topStart, topEnd, botStart, botEnd]; omega)
      have p59 : pairCount (M + 1) Dv 5 5 + pairCount (M + 1) Dv 9 9 < M := by
        simp only [Dv, pairCount, topStart, topEnd, botStart, botEnd, sum]; omega
      unfold w nextCVec pairDiffCVec; dsimp only
      rw [hDv, hsv]
      change pairCount (M + 1) Dv 0 0 + pairCount (M + 1) Dv 1 1 + pairCount (M + 1) Dv 2 2 +
          pairCount (M + 1) Dv 3 3 + pairCount (M + 1) Dv 4 4 + pairCount (M + 1) Dv 5 5 +
          pairCount (M + 1) Dv 6 6 + pairCount (M + 1) Dv 7 7 + pairCount (M + 1) Dv 8 8 +
          pairCount (M + 1) Dv 9 9 < M
      rw [z04 0 (by decide), z04 1 (by decide), z04 2 (by decide), z04 3 (by decide), z04 4 (by decide),
          z68 6 (by decide) (by decide), z68 7 (by decide) (by decide), z68 8 (by decide) (by decide)]
      omega
    change fc w < M
    unfold fc; rw [if_neg hwdx_ne5, Nat.add_zero]; exact hwc0
private lemma u_c5_pos_bound {p M c5 : ℕ} (hp : p < 2) (hM : 1 ≤ M) (hc5 : 1 ≤ c5)
    (hfcv : fc (nextCVec p ⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩) = M) :
    2 * M + p ≤ c5 + 2 := by
  have hdm : (⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ : CVec).dMin = 5 := by simp only [dMin]; split_ifs <;> omega
  have hdx : (⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ : CVec).dMax = 6 := by simp only [dMax]; split_ifs <;> omega
  have hDu : digitCounts p ⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ =
      ⟨0, 0, 0, 0, c5 + 2, c5 - 1, 1, 0, 0, 2 * M + p⟩ := by
    unfold digitCounts; rw [hdm, hdx]; apply CVec.ext <;> (simp; try omega)
  have hsu : (⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩ : CVec).sum = M + c5 + 1 := by simp [sum]
  by_contra hlt
  have hM2 : 2 ≤ M := by omega
  have hvc0 : (nextCVec p ⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩).c0 ≤ M - 2 := by
    set Du : CVec := ⟨0, 0, 0, 0, c5 + 2, c5 - 1, 1, 0, 0, 2 * M + p⟩
    have z04 : ∀ k ≤ 4, pairCount (M + c5 + 1) Du k k = 0 := by
      intro k hk; interval_cases k <;> (simp only [Du, pairCount, topStart, topEnd, botStart, botEnd, sum]; omega)
    have z78 : ∀ k, 7 ≤ k → k ≤ 8 → pairCount (M + c5 + 1) Du k k = 0 := by
      intro k hk7 hk8; interval_cases k <;> (simp only [Du, pairCount, topStart, topEnd, botStart, botEnd]; omega)
    have p569 : pairCount (M + c5 + 1) Du 5 5 + pairCount (M + c5 + 1) Du 6 6 +
        pairCount (M + c5 + 1) Du 9 9 ≤ M - 2 := by
      simp only [Du, pairCount, topStart, topEnd, botStart, botEnd, sum]; omega
    unfold nextCVec pairDiffCVec; dsimp only
    rw [hDu, hsu]
    change pairCount (M + c5 + 1) Du 0 0 + pairCount (M + c5 + 1) Du 1 1 + pairCount (M + c5 + 1) Du 2 2 +
        pairCount (M + c5 + 1) Du 3 3 + pairCount (M + c5 + 1) Du 4 4 + pairCount (M + c5 + 1) Du 5 5 +
        pairCount (M + c5 + 1) Du 6 6 + pairCount (M + c5 + 1) Du 7 7 + pairCount (M + c5 + 1) Du 8 8 +
        pairCount (M + c5 + 1) Du 9 9 ≤ M - 2
    rw [z04 0 (by decide), z04 1 (by decide), z04 2 (by decide), z04 3 (by decide), z04 4 (by decide),
        z78 7 (by decide) (by decide), z78 8 (by decide) (by decide)]
    omega
  have : fc (nextCVec p ⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩) < M := by
    unfold fc; split_ifs <;> omega
  omega
set_option maxHeartbeats 400000 in
private lemma no_pred_u_family {p M c5 : ℕ} {t : CVec} (hp : p < 2) (hpos : 0 < t.posSum)
    (hk0 : 1 ≤ 2 * t.c0 + p) (hM : 1 ≤ M) (hc5 : 1 ≤ c5) (hbound : 2 * M + p ≤ c5 + 2)
    (hfct : fc t = M) (hu : nextCVec p t = ⟨M, 0, 0, 0, 0, c5, 1, 0, 0, 0⟩) : False := by
  have h7 : (nextCVec p t).c7 = 0 := by rw [hu]
  have h8 : (nextCVec p t).c8 = 0 := by rw [hu]
  have h9 : (nextCVec p t).c9 = 0 := by rw [hu]
  obtain ⟨hd0, hd1, hd2, hdm4, hdx7⟩ := d012_zero_of_high_zero hpos hk0 h7 h8 h9
  have hle_mm := dMin_le_dMax hpos
  have tc1 : t.c1 = 0 := get_eq_zero_of_lt_dMin (v := t) (k := 1) (by decide) (by omega)
  have tc2 : t.c2 = 0 := get_eq_zero_of_lt_dMin (v := t) (k := 2) (by decide) (by omega)
  have tc3 : t.c3 = 0 := get_eq_zero_of_lt_dMin (v := t) (k := 3) (by decide) (by omega)
  have tc8 : t.c8 = 0 := get_eq_zero_of_gt_dMax (v := t) (k := 8) (by decide) (by omega)
  have tc9 : t.c9 = 0 := get_eq_zero_of_gt_dMax (v := t) (k := 9) (by decide) (by omega)
  have hd8 : (digitCounts p t).c8 = 0 := by
    unfold digitCounts
    have hne2 : t.dMax ≠ 2 := by omega
    have hne1 : t.dMax ≠ 1 := by omega
    have hne9 : t.dMin ≠ 9 := by omega
    have hne8 : t.dMin ≠ 8 := by omega
    simp [hne2, hne1, hne9, hne8, tc1, tc8]
  have hd9_eq : (digitCounts p t).c9 = 2 * t.c0 + p := by
    unfold digitCounts
    have hne1 : t.dMax ≠ 1 := by omega
    have hne9 : t.dMin ≠ 9 := by omega
    simp [hne1, hne9, tc9]
  have htsum : t.sum = M + c5 + 1 := by
    have hs := sum_nextCVec (p := p) hpos
    rw [hu] at hs
    exact hs.symm
  have hc56 : 1 + c5 ≤ (digitCounts p t).c9 := by
    have hu6 : (nextCVec p t).c6 = 1 := by rw [hu]
    have hu5 : (nextCVec p t).c5 = c5 := by rw [hu]
    unfold nextCVec pairDiffCVec at hu5 hu6
    dsimp only at hu5 hu6
    simp only [pairCount, topStart, topEnd, botStart, botEnd, hd0, hd1, hd2, hd8] at hu5 hu6
    omega
  have hc56' : 1 + c5 ≤ 2 * t.c0 + p := by rw [← hd9_eq]; exact hc56
  by_cases htdx5 : t.dMax = 5
  · unfold fc at hfct; rw [if_pos htdx5] at hfct; omega
  · unfold fc at hfct
    rw [if_neg htdx5, Nat.add_zero] at hfct
    by_cases htdm5 : t.dMin = 5
    · have hle := c0_nextCVec_le hpos hk0
      rw [hu, if_neg htdx5, if_pos htdm5, hfct] at hle
      dsimp only at hle; omega
    · have hd3_eq : (digitCounts p t).c3 = 1 := by
        have hu6 : (nextCVec p t).c6 = 1 := by rw [hu]
        unfold nextCVec pairDiffCVec at hu6
        dsimp only at hu6
        simp only [pairCount, topStart, topEnd, botStart, botEnd, hd0, hd1, hd2, htsum] at hu6
        omega
      have hd4_eq : (digitCounts p t).c4 = c5 := by
        have hb := botEnd_four_digitCounts p hpos
        rw [if_neg htdx5, if_neg htdm5, htsum, hfct] at hb
        simp only [botEnd, botStart, hd0, hd1, hd2] at hb
        omega
      have hd34 : (digitCounts p t).c3 = 1 ∧ (digitCounts p t).c4 = c5 ∧ 1 + c5 ≤ 2 * t.c0 + p :=
        ⟨hd3_eq, hd4_eq, hc56'⟩
      have hne_x7 : t.dMax ≠ 7 := by
        intro hx7
        have hpos6 : (if t.dMin = 4 then 1 else 0) + t.c6 ≥ 1 := by
          rcases eq_or_lt_of_le hdm4 with h4 | hgt4
          · rw [if_pos h4.symm]; omega
          · by_cases h6 : t.dMin = 6
            · have hm6 := ite_dMin_le hpos 6; simp only [get, h6, reduceIte] at hm6; omega
            · have hm7 : t.dMin = 7 := by omega
              have tc4 : t.c4 = 0 := get_eq_zero_of_lt_dMin (v := t) (k := 4) (by decide) (by omega)
              have tc5 : t.c5 = 0 := get_eq_zero_of_lt_dMin (v := t) (k := 5) (by decide) (by omega)
              have hd4_z : (digitCounts p t).c4 = 0 := by
                unfold digitCounts; rw [hm7, hx7, tc4, tc5]; simp
              omega
        have hd3_ge : (digitCounts p t).c3 ≥ 2 := by
          unfold digitCounts; rw [hx7]
          have hne_m3 : t.dMin ≠ 3 := by omega
          have hne_x6 : (7 : ℕ) ≠ 6 := by decide
          simp only [reduceIte, hne_x6, hne_m3, tc3, Nat.sub_zero, Nat.add_zero]
          omega
        omega
      have tc7 : t.c7 = 0 := get_eq_zero_of_gt_dMax (v := t) (k := 7) (by decide) (by omega)
      have hm4 := ite_dMin_le hpos 4; have hm6 := ite_dMin_le hpos 6
      have hx4 := ite_dMax_le hpos 4; have hx6 := ite_dMax_le hpos 6
      simp only [get] at hm4 hm6 hx4 hx6
      have hDt : digitCounts p t = ⟨0, 0, 0, 1, c5, c5, 1, 0, 0, 2 * M + p⟩ := by
        have hcases : (t.dMin = 4 ∧ t.dMax = 4) ∨ (t.dMin = 4 ∧ t.dMax = 6) ∨
            (t.dMin = 6 ∧ t.dMax = 6) := by omega
        rcases hcases with ⟨hdm, hdx⟩ | ⟨hdm, hdx⟩ | ⟨hdm, hdx⟩
        · have tc6 : t.c6 = 0 := get_eq_zero_of_gt_dMax (v := t) (k := 6) (by decide) (by omega)
          rw [hdm] at hm4
          have hd4_v := hd34.2.1; unfold digitCounts at hd4_v ⊢
          rw [hdm, hdx, hfct, tc1, tc2, tc3, tc6, tc7, tc8, tc9] at hd4_v ⊢
          apply CVec.ext <;> (simp at hm4 hd4_v ⊢; try omega)
        · rw [hdm] at hm4; rw [hdx] at hx6
          have hd3_v := hd34.1; have hd4_v := hd34.2.1; unfold digitCounts at hd3_v hd4_v ⊢
          rw [hdm, hdx, hfct, tc1, tc2, tc3, tc7, tc8, tc9] at hd3_v hd4_v ⊢
          apply CVec.ext <;> (simp at hm4 hx6 hd3_v hd4_v ⊢; try omega)
        · have tc4 : t.c4 = 0 := get_eq_zero_of_lt_dMin (v := t) (k := 4) (by decide) (by omega)
          rw [hdm] at hm6
          have hd3_v := hd34.1; have hd4_v := hd34.2.1; unfold digitCounts at hd3_v hd4_v ⊢
          rw [hdm, hdx, hfct, tc1, tc2, tc3, tc4, tc7, tc8, tc9] at hd3_v hd4_v ⊢
          apply CVec.ext <;> (simp at hm6 hd3_v hd4_v ⊢; try omega)
      have hp65 : pairCount t.sum (digitCounts p t) 6 5 = 0 := by
        have hu1 : (nextCVec p t).c1 = 0 := by rw [hu]
        unfold nextCVec pairDiffCVec at hu1; dsimp only at hu1; omega
      have hp95 : pairCount t.sum (digitCounts p t) 9 5 = 0 := by
        have hu4 : (nextCVec p t).c4 = 0 := by rw [hu]
        unfold nextCVec pairDiffCVec at hu4; dsimp only at hu4; omega
      rw [hDt, htsum] at hp65 hp95
      simp only [pairCount, topStart, topEnd, botStart, botEnd] at hp65 hp95
      have := hd34.2.2
      omega
private lemma no_dMax_five_five_step {p : ℕ} {t u v w z : CVec} (hp : p < 2)
    (hpt : 0 < t.posSum) (hpu : 0 < u.posSum)
    (hkt : 1 ≤ 2 * t.c0 + p) (hku : 1 ≤ 2 * u.c0 + p)
    (htu : nextCVec p t = u) (huv : nextCVec p u = v) (hvw : nextCVec p v = w)
    (hwz : nextCVec p w = z)
    (hvu : v ≠ u) (hwu : w ≠ u)
    (hfc1 : fc t = fc u) (hfc2 : fc u = fc v) (hfc3 : fc v = fc w) (hfc4 : fc w = fc z) :
    v.dMax ≠ 5 := by
  intro hvdx5
  set M := fc v
  have hM_eq : M = v.c0 + 1 := by unfold M fc; rw [if_pos hvdx5]
  have hM1 : 1 ≤ M := by omega
  obtain ⟨hd3_u, hdm_u, hdx_u⟩ := dMax_nextCVec_le_five_imp hpu hku (by rw [huv, hvdx5])
  have hle_u := dMin_le_dMax hpu
  have z1 : u.c1 = 0 := get_eq_zero_of_lt_dMin (v := u) (k := 1) (by decide) (by omega)
  have z2 : u.c2 = 0 := get_eq_zero_of_lt_dMin (v := u) (k := 2) (by decide) (by omega)
  have z3 : u.c3 = 0 := get_eq_zero_of_lt_dMin (v := u) (k := 3) (by decide) (by omega)
  have z4 : u.c4 = 0 := get_eq_zero_of_lt_dMin (v := u) (k := 4) (by decide) (by omega)
  have z7 : u.c7 = 0 := get_eq_zero_of_gt_dMax (v := u) (k := 7) (by decide) (by omega)
  have z8 : u.c8 = 0 := get_eq_zero_of_gt_dMax (v := u) (k := 8) (by decide) (by omega)
  have z9 : u.c9 = 0 := get_eq_zero_of_gt_dMax (v := u) (k := 9) (by decide) (by omega)
  by_cases hudx5 : u.dMax = 5
  · have z6 : u.c6 = 0 := get_eq_zero_of_gt_dMax (v := u) (k := 6) (by decide) (by omega)
    have huc0 : u.c0 = v.c0 := by
      have : fc u = M := hfc2
      unfold fc at this; rw [if_pos hudx5] at this; omega
    have huc5 : 1 ≤ u.c5 := by
      have := dMax_pos hpu; rw [hudx5] at this; exact this
    have hu_eq : u = ⟨v.c0, 0, 0, 0, 0, u.c5, 0, 0, 0, 0⟩ := by
      apply CVec.ext <;> simp [z1, z2, z3, z4, z6, z7, z8, z9, huc0]
    have hres := no_u_dm5_dx5 (p := p) (c0 := v.c0) (c5 := u.c5) hp huc5 (by omega)
    dsimp only at hres
    rw [← hu_eq, huv, hvw] at hres
    rcases hres with rfl | hlt1 | hlt2
    · exact hvu rfl
    · omega
    · omega
  · have hudx6 : u.dMax = 6 := by omega
    have huc6_pos : 1 ≤ u.c6 := by
      have := dMax_pos hpu; rw [hudx6] at this; exact this
    have huc6 : u.c6 = 1 := by
      unfold digitCounts at hd3_u
      have hne4 : u.dMin ≠ 4 := by omega
      have hne3 : u.dMin ≠ 3 := by omega
      simp only [hudx6, hne4, hne3, z3, reduceIte] at hd3_u
      omega
    have huc0 : u.c0 = M := by
      have : fc u = M := hfc2
      unfold fc at this; rw [if_neg hudx5] at this; exact this
    have hu_eq : u = ⟨M, 0, 0, 0, 0, u.c5, 1, 0, 0, 0⟩ := by
      apply CVec.ext <;> simp [z1, z2, z3, z4, z7, z8, z9, huc6, huc0]
    rcases Nat.eq_zero_or_pos u.c5 with hc5_z | hc5_pos
    · rw [hc5_z] at hu_eq
      have hres := no_u_c5_zero (p := p) (M := M) hp hM1
      rw [← hu_eq] at hres
      simp only [huv, hvw, hwz] at hres
      rcases hres with rfl | hlt1 | hlt2 | hlt3
      · exact hwu rfl
      · omega
      · omega
      · omega
    · have hfcv_eq : fc (nextCVec p ⟨M, 0, 0, 0, 0, u.c5, 1, 0, 0, 0⟩) = M := by
        rw [← hu_eq, huv]
      have hbound := u_c5_pos_bound hp hM1 hc5_pos hfcv_eq
      exact no_pred_u_family hp hpt hkt hM1 hc5_pos hbound (hfc1.trans hfc2) (htu.trans hu_eq)
private lemma cvecPts_shift {n : ℕ} {v : CVec} (hv : v ∈ cvecPts n) (k : ℕ) :
    (nextCVec (n % 2))^[k] v ∈ cvecPts n := by
  set T := nextCVec (n % 2)
  simp only [cvecPts, cvecPtsWith, Finset.mem_filter, mem_cvecSet_iff, isValidOrbit5_iff] at hv ⊢
  rcases hv with ⟨hsum, hval, h5, h1⟩
  have hp5 : Function.IsPeriodicPt T 5 v := h5
  have hval_all : ∀ j : ℕ, isValidCVec (T^[j] v) := by
    intro j
    have hdiv : j = j % 5 + 5 * (j / 5) := by omega
    rw [hdiv, Function.iterate_add_apply, hp5.mul_const (j / 5)]
    exact hval (j % 5) (Nat.mod_lt _ (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · induction k with
    | zero => exact hsum
    | succ k ih => rw [Function.iterate_succ_apply', sum_nextCVec (hval_all k).1, ih]
  · intro i _
    rw [← Function.iterate_add_apply]
    exact hval_all (i + k)
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h5]
  · intro heq
    have h_back : T^[5 - k % 5] (T (T^[k] v)) = T^[5 - k % 5] (T^[k] v) := congrArg (T^[5 - k % 5]) heq
    have h_comm : T^[5 - k % 5] (T (T^[k] v)) = T (T^[5 - k % 5 + k] v) := by
      rw [← Function.iterate_succ_apply' T k v, ← Function.iterate_add_apply,
        show 5 - k % 5 + (k + 1) = 1 + (5 - k % 5 + k) by omega,
        Function.iterate_add_apply, Function.iterate_one]
    rw [h_comm, ← Function.iterate_add_apply] at h_back
    have h_mul : 5 - k % 5 + k = 5 * (k / 5 + 1) := by omega
    rw [h_mul, hp5.mul_const (k / 5 + 1)] at h_back
    exact h1 h_back
private lemma explicitPts_shift {n : ℕ} {v : CVec} (hv : v ∈ explicitPts n) (k : ℕ) :
    (nextCVec (n % 2))^[k] v ∈ explicitPts n := by
  simp only [explicitPts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    explicitOrbits, Finset.mem_filter, Finset.mem_product] at hv ⊢
  rcases hv with ⟨⟨c0, idx⟩, hx, step, hst, rfl⟩
  dsimp only at hx ⊢
  have hp : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hiter : ∀ j : ℕ, (nextCVec (n % 2))^[j]
      (famVec idx c0 (n % 2) ((n - (9 * (2 * c0 + n % 2) + famOffset idx)) / 2) step) =
      famVec idx c0 (n % 2) ((n - (9 * (2 * c0 + n % 2) + famOffset idx)) / 2) ((step + j) % 5) := by
    intro j
    induction j with
    | zero => simp [Nat.mod_eq_of_lt hst]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih,
        nextCVec_famVec hp hx.2.1 hx.1.2 (Nat.mod_lt _ (by decide))]
      have hmod : ((step + j) % 5 + 1) % 5 = (step + (j + 1)) % 5 := by omega
      rw [hmod]
  refine ⟨(c0, idx), hx, (step + k) % 5, Nat.mod_lt _ (by decide), (hiter k).symm⟩
private lemma explicitPts_of_shift_mem {n k : ℕ} {v : CVec} (hk : k < 5)
    (h5 : (nextCVec (n % 2))^[5] v = v)
    (hmem : (nextCVec (n % 2))^[k] v ∈ explicitPts n) :
    v ∈ explicitPts n := by
  have hback := explicitPts_shift hmem (5 - k)
  rw [← Function.iterate_add_apply, show 5 - k + k = 5 by omega, h5] at hback
  exact hback
private lemma orbit_structure_cases_aux {p : ℕ} {v : CVec} (T : CVec → CVec)
    (hp : p < 2) (hT : T = nextCVec p)
    (h5_of : ∀ k : ℕ, T^[5] (T^[k] v) = T^[k] v)
    (h1_of : ∀ k : ℕ, T (T^[k] v) ≠ T^[k] v)
    (hpos_of : ∀ k : ℕ, 0 < (T^[k] v).posSum) :
    (p = 0 ∧ ∃ k < 5, (T^[k] v).c0 = 0 ∧
      ∀ i < 5, (T^[i] (T^[k] v)).c0 ≤ 2 ∧ (T^[i] (T^[k] v)).c9 ≤ 1) ∨
    (p = 1 ∧ ∃ k < 5, (T^[k] v).dMin = 5 ∧
      ∀ i < 5, (T^[i] (T^[k] v)).c0 = 0 ∧ (T^[i] (T^[k] v)).dMax ≠ 5 ∧ (T^[i] (T^[k] v)).c9 ≤ 1) ∨
    (1 ≤ 2 * v.c0 + p ∧
      (∀ i < 5, (T^[i] v).c0 = v.c0 ∧ (T^[i] v).dMin ≠ 5 ∧ (T^[i] v).dMax ≠ 5) ∧
      ((∀ i < 5, 1 ≤ (T^[i] v).c1 ∧ 1 ≤ (T^[i] v).c9) ∨
       (∀ i < 5, (T^[i] v).c1 = 0 ∧ (T^[i] v).c9 = 0) ∨
       (∃ k < 5, (T^[k] v).c9 = 1 ∧ (T^[k] v).c1 = 0 ∧
         ∀ i < 5, (T^[i] (T^[k] v)).c9 ≤ 1))) := by
  have hc9_dich : ∀ k : ℕ,
      (∀ i < 5, 1 ≤ (T^[i] (T^[k] v)).c1 ∧ 1 ≤ (T^[i] (T^[k] v)).c9) ∨
      (∀ i < 5, (T^[i] (T^[k] v)).c9 ≤ 1) := by
    intro k
    have hmax : ∀ i < 5, max (T^[i] (T^[k] v)).c9 1 = max (T^[k] v).c9 1 :=
      const_on_five_cycle (fun u => max u.c9 1) (h5_of k) (fun i _ => by rw [hT]; exact max_c9_nextCVec_le p _)
    rcases le_or_gt (max (T^[k] v).c9 1) 1 with hle1 | hgt1
    · right; intro i hi; have := hmax i hi; omega
    · left
      have hc9_pos : ∀ i < 5, (T^[i] (T^[k] v)).c9 = (T^[k] v).c9 ∧ 2 ≤ (T^[k] v).c9 := by
        intro i hi; have := hmax i hi; omega
      intro i hi
      have ⟨heq_i, hv2⟩ := hc9_pos i hi
      have hip1 : (i + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
      have hnext_eq : T (T^[i] (T^[k] v)) = T^[(i + 1) % 5] (T^[k] v) := by
        rcases lt_or_ge (i + 1) 5 with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']
        · have hi4 : i = 4 := by omega
          subst hi4
          change T (T^[4] (T^[k] v)) = T^[0] (T^[k] v)
          rw [← Function.iterate_succ_apply' T 4 _, h5_of k, Function.iterate_zero, id_eq]
      have hnext_c9 : (nextCVec p (T^[i] (T^[k] v))).c9 = (T^[i] (T^[k] v)).c9 := by
        rw [← hT, hnext_eq, (hc9_pos _ hip1).1, heq_i]
      have ⟨_, himp⟩ := c9_nextCVec_le_of_pos (p := p) (v := T^[i] (T^[k] v)) (by omega)
      exact ⟨himp hnext_c9, by omega⟩
  by_cases hall_k0 : ∀ i < 5, 1 ≤ 2 * (T^[i] v).c0 + p
  · have hfc_step : ∀ i < 5, fc (T (T^[i] v)) ≤ fc (T^[i] v) := by
      intro i hi
      rw [congrArg fc (congrFun hT (T^[i] v))]
      rcases fc_nextCVec_le hp (hpos_of i) (hall_k0 i hi) with hle | ⟨hp1, hex⟩
      · exact hle
      · exfalso
        have h5i := h5_of i
        have hT1 : T = nextCVec 1 := hT.trans (congrArg nextCVec hp1)
        have h5_eq : (nextCVec 1)^[5] (T^[i] v) = T^[i] v := hT1 ▸ h5i
        exact not_orbit5_exception (T^[i] v).c5 (hex ▸ h5_eq)
    have hfc_const : ∀ i < 5, fc (T^[i] v) = fc v := const_on_five_cycle fc (h5_of 0) hfc_step
    have hfc_all : ∀ k : ℕ, fc (T^[k] v) = fc v := by
      intro k
      have hp5 : Function.IsPeriodicPt T 5 v := h5_of 0
      have hdiv : k = k % 5 + 5 * (k / 5) := by omega
      rw [hdiv, Function.iterate_add_apply, hp5.mul_const (k / 5)]
      exact hfc_const (k % 5) (Nat.mod_lt _ (by decide))
    have hk0_all : ∀ k : ℕ, 1 ≤ 2 * (T^[k] v).c0 + p := by
      intro k
      have hp5 : Function.IsPeriodicPt T 5 v := h5_of 0
      have hdiv : k = k % 5 + 5 * (k / 5) := by omega
      rw [hdiv, Function.iterate_add_apply, hp5.mul_const (k / 5)]
      exact hall_k0 (k % 5) (Nat.mod_lt _ (by decide))
    have hdx_ne5 : ∀ k : ℕ, (T^[k] v).dMax ≠ 5 := by
      intro k
      have hne_vu' : T^[k + 5] v ≠ T^[k + 4] v := by
        rw [show k + 5 = 1 + (k + 4) by omega, Function.iterate_add_apply, Function.iterate_one]
        exact h1_of (k + 4)
      have hne_wu' : T^[k + 6] v ≠ T^[k + 4] v := by
        intro heq
        have hp5 : Function.IsPeriodicPt T 5 (T^[k + 4] v) := h5_of (k + 4)
        have hper2 : T^[2] (T^[k + 4] v) = T^[k + 4] v := by
          rw [← Function.iterate_add_apply, show 2 + (k + 4) = k + 6 by omega, heq]
        have hper4 : T^[4] (T^[k + 4] v) = T^[k + 4] v := by
          rw [show (4 : ℕ) = 2 + 2 by decide, Function.iterate_add_apply, hper2, hper2]
        have hper1 : T (T^[k + 4] v) = T^[k + 4] v := by
          calc T (T^[k + 4] v) = T (T^[4] (T^[k + 4] v)) := by rw [hper4]
            _ = T^[5] (T^[k + 4] v) := (Function.iterate_succ_apply' T 4 _).symm
            _ = T^[k + 4] v := hp5
        exact h1_of (k + 4) hper1
      have h5_0 : T^[5] v = v := h5_of 0
      have h5' := no_dMax_five_five_step (t := T^[k + 3] v) (u := T^[k + 4] v)
        (v := T^[k + 5] v) (w := T^[k + 6] v) (z := T^[k + 7] v)
        hp (hpos_of (k + 3)) (hpos_of (k + 4))
        (hk0_all (k + 3)) (hk0_all (k + 4))
        (by rw [← congrFun hT _, ← Function.iterate_succ_apply' T (k + 3) v])
        (by rw [← congrFun hT _, ← Function.iterate_succ_apply' T (k + 4) v])
        (by rw [← congrFun hT _, ← Function.iterate_succ_apply' T (k + 5) v])
        (by rw [← congrFun hT _, ← Function.iterate_succ_apply' T (k + 6) v])
        hne_vu' hne_wu'
        ((hfc_all (k + 3)).trans (hfc_all (k + 4)).symm)
        ((hfc_all (k + 4)).trans (hfc_all (k + 5)).symm)
        ((hfc_all (k + 5)).trans (hfc_all (k + 6)).symm)
        ((hfc_all (k + 6)).trans (hfc_all (k + 7)).symm)
      rw [Function.iterate_add_apply, h5_0] at h5'
      exact h5'
    have hc0_all : ∀ k : ℕ, (T^[k] v).c0 = v.c0 := by
      intro k
      have hk := hfc_all k
      have h0 := hdx_ne5 0
      simp only [Function.iterate_zero, id_eq] at h0
      unfold fc at hk
      rw [if_neg (hdx_ne5 k), if_neg h0] at hk
      exact hk
    by_cases hall_dm : ∀ i < 5, (T^[i] v).dMin ≠ 5
    · right; right
      have hk0_0 := hk0_all 0
      simp only [Function.iterate_zero, id_eq] at hk0_0
      refine ⟨hk0_0, fun i hi => ⟨hc0_all i, hall_dm i hi, hdx_ne5 i⟩, ?_⟩
      rcases hc9_dich 0 with hc9_pos | hc9_le1
      · left; simpa using hc9_pos
      · simp only [Function.iterate_zero, id_eq] at hc9_le1
        have hc9_le1_all : ∀ k : ℕ, (T^[k] v).c9 ≤ 1 := by
          intro k
          have hp5 : Function.IsPeriodicPt T 5 v := h5_of 0
          have hdiv : k = k % 5 + 5 * (k / 5) := by omega
          rw [hdiv, Function.iterate_add_apply, hp5.mul_const (k / 5)]
          exact hc9_le1 (k % 5) (Nat.mod_lt _ (by decide))
        by_cases hall_c9_zero : ∀ i < 5, (T^[i] v).c9 = 0
        · right; left
          intro i hi
          have hip1 : (nextCVec p (T^[i] v)).c9 = 0 := by
            rw [← hT, ← Function.iterate_succ_apply' T i v]
            rcases lt_or_ge (i + 1) 5 with hlt | hge
            · exact hall_c9_zero (i + 1) hlt
            · have hi4 : i = 4 := by omega
              subst hi4
              have h5_0 : T^[5] v = v := h5_of 0
              change (T^[5] v).c9 = 0
              rw [h5_0]; exact hall_c9_zero 0 (by decide)
          exact ⟨c1_zero_of_c9_zero_step (hpos_of i) (hk0_all i) (hall_c9_zero i hi) hip1,
            hall_c9_zero i hi⟩
        · push Not at hall_c9_zero
          rcases hall_c9_zero with ⟨j0, hj0, hnz0⟩
          have hj0_1 : (T^[j0] v).c9 = 1 := by have := hc9_le1 j0 hj0; omega
          by_cases hex_trans : ∃ k < 5, (T^[k] v).c9 = 1 ∧ (T^[k] v).c1 = 0
          · right; right
            rcases hex_trans with ⟨k, hk, hkc9, hkc1⟩
            refine ⟨k, hk, hkc9, hkc1, fun i _ => ?_⟩
            rw [← Function.iterate_add_apply]
            exact hc9_le1_all (i + k)
          · left
            push Not at hex_trans
            have hstep_1 : ∀ k : ℕ, (T^[k] v).c9 = 1 → 1 ≤ (T^[k] v).c1 → (T^[k + 1] v).c9 = 1 := by
              intro k hkc9 hkc1
              rw [Function.iterate_succ_apply', congrFun hT (T^[k] v)]
              have hdm1 : (T^[k] v).dMin = 1 := (dMin_eq_one_iff _).mpr hkc1
              have hdx9 : (T^[k] v).dMax = 9 := (dMax_eq_nine_iff _).mpr (by omega)
              have hd0 : (digitCounts p (T^[k] v)).c0 = 1 := by
                unfold digitCounts; rw [hdm1, hdx9, hkc9]; simp
              have hd9 : 1 ≤ (digitCounts p (T^[k] v)).c9 := d9_digitCounts_pos (hpos_of k) (hk0_all k)
              have hm1 : 1 ≤ (T^[k] v).sum := by have := hpos_of k; unfold posSum sum at *; omega
              unfold nextCVec pairDiffCVec; dsimp only
              simp only [pairCount, topStart, topEnd, botStart, botEnd]
              rw [hd0]; omega
            have h_ind : ∀ m : ℕ, (T^[j0 + m] v).c9 = 1 ∧ 1 ≤ (T^[j0 + m] v).c1 := by
              intro m
              induction m with
              | zero =>
                simp only [Nat.add_zero]
                have hc1 : 1 ≤ (T^[j0] v).c1 := by
                  have := hex_trans j0 hj0 hj0_1; omega
                exact ⟨hj0_1, hc1⟩
              | succ m ih =>
                have hnext := hstep_1 (j0 + m) ih.1 ih.2
                rw [show j0 + (m + 1) = j0 + m + 1 by omega]
                have hmod : (T^[(j0 + m + 1) % 5] v).c9 = 1 := by
                  have hp5 : Function.IsPeriodicPt T 5 v := h5_of 0
                  have hdiv : j0 + m + 1 = (j0 + m + 1) % 5 + 5 * ((j0 + m + 1) / 5) := by omega
                  rw [hdiv, Function.iterate_add_apply, hp5.mul_const] at hnext
                  exact hnext
                have hc1_mod := hex_trans ((j0 + m + 1) % 5) (Nat.mod_lt _ (by decide)) hmod
                have hc1_full : (T^[j0 + m + 1] v).c1 = (T^[(j0 + m + 1) % 5] v).c1 := by
                  have hp5 : Function.IsPeriodicPt T 5 v := h5_of 0
                  have hdiv : j0 + m + 1 = (j0 + m + 1) % 5 + 5 * ((j0 + m + 1) / 5) := by omega
                  conv_lhs => rw [hdiv, Function.iterate_add_apply, hp5.mul_const]
                exact ⟨hnext, by omega⟩
            intro i hi
            have ⟨hc9_f, hc1_f⟩ := h_ind (5 - j0 + i)
            have hp5 : Function.IsPeriodicPt T 5 v := h5_of 0
            rw [show j0 + (5 - j0 + i) = i + 5 by omega, Function.iterate_add_apply, hp5] at hc9_f hc1_f
            exact ⟨hc1_f, by omega⟩
    · right; left
      push Not at hall_dm
      rcases hall_dm with ⟨k, hk, hdm5⟩
      have hvc0_z : v.c0 = 0 := by
        by_contra hnz
        have hle := c0_nextCVec_le (hpos_of k) (hk0_all k)
        rw [← hT, ← Function.iterate_succ_apply' T k v, hc0_all (k + 1), hc0_all k,
          if_neg (hdx_ne5 k), if_pos hdm5] at hle
        omega
      have hp1 : p = 1 := by
        have hk0_0 := hk0_all 0
        simp only [Function.iterate_zero, id_eq] at hk0_0
        omega
      have hc9_le1 : ∀ i < 5, (T^[i] (T^[k] v)).c9 ≤ 1 := by
        rcases hc9_dich k with hall_pos | hle1
        · exfalso
          have ⟨hc1_0, _⟩ := hall_pos 0 (by decide)
          simp only [Function.iterate_zero, id_eq] at hc1_0
          have hc1_z : (T^[k] v).c1 = 0 :=
            get_eq_zero_of_lt_dMin (v := T^[k] v) (k := 1) (by decide) (by omega)
          omega
        · exact hle1
      refine ⟨hp1, k, hk, hdm5, fun i hi => ?_⟩
      rw [← Function.iterate_add_apply]
      exact ⟨(hc0_all (i + k)).trans hvc0_z, hdx_ne5 (i + k), by
        rw [Function.iterate_add_apply]; exact hc9_le1 i hi⟩
  · left
    push Not at hall_k0
    rcases hall_k0 with ⟨k, hk, hk0_lt⟩
    have hp0 : p = 0 := by omega
    have hkc0 : (T^[k] v).c0 = 0 := by omega
    have hpsi_step : ∀ i < 5, psi0 (T (T^[i] (T^[k] v))) ≤ psi0 (T^[i] (T^[k] v)) := by
      intro i _
      have hpos_ik : 0 < (T^[i] (T^[k] v)).posSum := by
        rw [← Function.iterate_add_apply]; exact hpos_of (i + k)
      have hTo : T (T^[i] (T^[k] v)) = nextCVec 0 (T^[i] (T^[k] v)) := by
        rw [congrFun hT, hp0]
      rw [hTo]
      exact psi0_nextCVec_le hpos_ik
    have hpsi_const : ∀ i < 5, psi0 (T^[i] (T^[k] v)) = psi0 (T^[k] v) :=
      const_on_five_cycle psi0 (h5_of k) hpsi_step
    have hpsi_k : psi0 (T^[k] v) = 2 := by
      unfold psi0 fc; rw [hkc0]; split_ifs <;> omega
    have hc9_le1 : ∀ i < 5, (T^[i] (T^[k] v)).c9 ≤ 1 := by
      rcases hc9_dich k with hall_pos | hle1
      · exfalso
        set w := T^[k] v
        have ⟨hc1_0, hc9_0⟩ := hall_pos 0 (by decide)
        simp only [Function.iterate_zero, id_eq] at hc1_0 hc9_0
        have hT0 : ∀ u : CVec, T u = nextCVec 0 u := fun u => by rw [congrFun hT u, hp0]
        have hw1 : T w = ⟨0, w.c4 + w.c5, 0, w.c3 + w.c6, 0, w.c2 + w.c7, 0, w.c1 + w.c8, 0, w.c9⟩ := by
          rw [hT0 w]; exact sym_step_p0_c0_zero hkc0 hc1_0 hc9_0
        have ⟨hc1_1, hc9_1⟩ := hall_pos 1 (by decide)
        simp only [Function.iterate_one] at hc1_1 hc9_1
        have hw2 : T^[2] w = ⟨0, w.c2 + w.c7, 0, w.c3 + w.c6, 0, w.c1 + w.c8, 0, w.c4 + w.c5, 0, w.c9⟩ := by
          rw [Function.iterate_succ_apply', Function.iterate_one, hT0 (T w)]
          have hst := sym_step_p0_c0_zero (v := T w) (by rw [hw1]) hc1_1 hc9_1
          rw [hw1] at hst ⊢; simpa using hst
        have ⟨hc1_2, hc9_2⟩ := hall_pos 2 (by decide)
        have hw3 : T^[3] w = ⟨0, w.c1 + w.c8, 0, w.c3 + w.c6, 0, w.c4 + w.c5, 0, w.c2 + w.c7, 0, w.c9⟩ := by
          rw [Function.iterate_succ_apply', hT0 (T^[2] w)]
          have hst := sym_step_p0_c0_zero (v := T^[2] w) (by rw [hw2]) hc1_2 hc9_2
          rw [hw2] at hst ⊢; simpa using hst
        have ⟨hc1_3, hc9_3⟩ := hall_pos 3 (by decide)
        have hw4 : T^[4] w = T w := by
          rw [Function.iterate_succ_apply', hT0 (T^[3] w)]
          have hst := sym_step_p0_c0_zero (v := T^[3] w) (by rw [hw3]) hc1_3 hc9_3
          rw [hw3, hw1]; rw [hw3] at hst; simpa using hst
        have hw0_eq_w2 : w = T^[2] w := by
          have h5' : T (T^[4] w) = w := by rw [← Function.iterate_succ_apply' T 4 w, h5_of k]
          rw [hw4] at h5'; exact h5'.symm
        have hw2_eq_w1 : T^[2] w = T w := by
          calc T^[2] w = T^[2] (T^[2] w) := by nth_rw 1 [hw0_eq_w2]
            _ = T^[4] w := by rw [← Function.iterate_add_apply]
            _ = T w := hw4
        exact h1_of k (hw0_eq_w2.trans hw2_eq_w1).symm
      · exact hle1
    refine ⟨hp0, k, hk, hkc0, fun i hi => ⟨?_, hc9_le1 i hi⟩⟩
    have hpi := (hpsi_const i hi).trans hpsi_k
    unfold psi0 fc at hpi
    omega
private theorem orbit_structure_cases {n : ℕ} {v : CVec} (hv : v ∈ cvecPts n) :
    let p := n % 2
    let T := nextCVec p
    (p = 0 ∧ ∃ k < 5, (T^[k] v).c0 = 0 ∧
      ∀ i < 5, (T^[i] (T^[k] v)).c0 ≤ 2 ∧ (T^[i] (T^[k] v)).c9 ≤ 1) ∨
    (p = 1 ∧ ∃ k < 5, (T^[k] v).dMin = 5 ∧
      ∀ i < 5, (T^[i] (T^[k] v)).c0 = 0 ∧ (T^[i] (T^[k] v)).dMax ≠ 5 ∧ (T^[i] (T^[k] v)).c9 ≤ 1) ∨
    (1 ≤ 2 * v.c0 + p ∧
      (∀ i < 5, (T^[i] v).c0 = v.c0 ∧ (T^[i] v).dMin ≠ 5 ∧ (T^[i] v).dMax ≠ 5) ∧
      ((∀ i < 5, 1 ≤ (T^[i] v).c1 ∧ 1 ≤ (T^[i] v).c9) ∨
       (∀ i < 5, (T^[i] v).c1 = 0 ∧ (T^[i] v).c9 = 0) ∨
       (∃ k < 5, (T^[k] v).c9 = 1 ∧ (T^[k] v).c1 = 0 ∧
         ∀ i < 5, (T^[i] (T^[k] v)).c9 ≤ 1))) := by
  have hv_all : ∀ k : ℕ, (nextCVec (n % 2))^[k] v ∈ cvecPts n := fun k => cvecPts_shift hv k
  exact orbit_structure_cases_aux (nextCVec (n % 2)) (Nat.mod_lt n (by decide)) rfl
    (fun k => by
      have hk := hv_all k
      simp only [cvecPts, cvecPtsWith, Finset.mem_filter, isValidOrbit5_iff] at hk
      exact hk.2.2.1)
    (fun k => by
      have hk := hv_all k
      simp only [cvecPts, cvecPtsWith, Finset.mem_filter, isValidOrbit5_iff] at hk
      exact hk.2.2.2)
    (fun k => by
      have hk := hv_all k
      simp only [cvecPts, cvecPtsWith, Finset.mem_filter, isValidOrbit5_iff] at hk
      exact (hk.2.1 0 (by decide)).1)
end CVec
end A164736

namespace A164736
namespace CVec
private def fnM (v : ℕ → ℕ) : ℕ := v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
private def fnPos (v : ℕ → ℕ) : ℕ := v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9
private def fnDMin (v : ℕ → ℕ) : ℕ := if v 1 > 0 then 1 else if v 2 > 0 then 2 else if v 3 > 0 then 3 else
  if v 4 > 0 then 4 else if v 5 > 0 then 5 else if v 6 > 0 then 6 else if v 7 > 0 then 7 else if v 8 > 0 then 8 else 9
private def fnDMax (v : ℕ → ℕ) : ℕ := if v 9 > 0 then 9 else if v 8 > 0 then 8 else if v 7 > 0 then 7 else
  if v 6 > 0 then 6 else if v 5 > 0 then 5 else if v 4 > 0 then 4 else if v 3 > 0 then 3 else if v 2 > 0 then 2 else 1
private def fnValid (v : ℕ → ℕ) : Prop := 0 < fnPos v ∧ ¬(fnPos v = 1 ∧ fnDMax v = 1)
private def fnDc (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let dm := fnDMin v; let dx := fnDMax v; let e (q r : ℕ) := if q = r then 1 else 0
  if d = 0 then (v 9 - e dx 9) + e dm 1
  else if d ≤ 8 then e dx (10 - d) + (v (9 - d) - e dx (9 - d)) + e dm (d + 1) + (v d - e dm d)
  else if d = 9 then e dx 1 + (2 * v 0 + p) + (v 9 - e dm 9) else 0
private def fnNext (p : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  let S := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (fnDc p v k) k
  if d < 10 then ((List.range (fnM v)).map fun i => S.getD (S.length - 1 - i) 0 - S.getD i 0).count d else 0
private lemma get_ge_ten (v : CVec) : ∀ d ≥ 10, v.get d = 0 := by
  intro d hd; match d, hd with | _ + 10, _ => rfl
private lemma get_inj {a b : CVec} (h : a.get = b.get) : a = b := by
  apply CVec.ext
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5
  · exact congrFun h 6
  · exact congrFun h 7
  · exact congrFun h 8
  · exact congrFun h 9
private lemma fnDc_get (p : ℕ) (v : CVec) : fnDc p v.get = (digitCounts p v).get := by
  funext d
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl
private lemma flatMap_dc_eq_toAscList (D : CVec) :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].flatMap fun k => List.replicate (D.get k) k) = D.toAscList := by
  simp [toAscList, get, List.append_assoc]
private lemma ofList_get (L : List ℕ) (d : ℕ) :
    (ofList L).get d = if d < 10 then L.count d else 0 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | d + 10 => rfl
private lemma fnNext_get {p : ℕ} {v : CVec} (hpos : 0 < v.posSum) :
    fnNext p v.get = (nextCVec p v).get := by
  have hm : 2 * v.sum ≤ (digitCounts p v).sum := by rw [sum_digitCounts hpos]; omega
  have hof := ofList_diffSeq_toAscList (digitCounts p v) hm
  unfold fnNext nextCVec
  rw [fnDc_get, flatMap_dc_eq_toAscList, ← hof]
  funext d
  rw [ofList_get]
  rfl
private lemma iter_five_mod {α : Type*} {T : α → α} {x : α} (h5 : T^[5] x = x) (k : ℕ) :
    T^[k] x = T^[k % 5] x := by
  have hqr : ∀ q r : ℕ, T^[5 * q + r] x = T^[r] x := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show 5 * (q + 1) + r = (5 * q + r) + 5 by omega, Function.iterate_add_apply, h5, ih]
  have h := hqr (k / 5) (k % 5)
  rwa [Nat.div_add_mod] at h
private lemma fnNext_iter_get {p : ℕ} {w : CVec} (h5 : (nextCVec p)^[5] w = w)
    (hpos : ∀ i < 5, 0 < ((nextCVec p)^[i] w).posSum) (i : ℕ) :
    (fnNext p)^[i] w.get = ((nextCVec p)^[i] w).get := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : 0 < ((nextCVec p)^[i] w).posSum := by
      rw [iter_five_mod h5 i]; exact hpos (i % 5) (Nat.mod_lt _ (by decide))
    rw [Function.iterate_succ_apply', ih, fnNext_get hp, ← Function.iterate_succ_apply' (nextCVec p) i w]
private lemma unpack_cvecPts {n : ℕ} {w : CVec} (hw : w ∈ cvecPts n) :
    w.sum = n / 2 ∧ (∀ i < 5, isValidCVec ((nextCVec (n % 2))^[i] w)) ∧
      (nextCVec (n % 2))^[5] w = w ∧ nextCVec (n % 2) w ≠ w := by
  simp only [cvecPts, cvecPtsWith, Finset.mem_filter, mem_cvecSet_iff, isValidOrbit5_iff] at hw
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
private lemma kill_by_H1 (hH1 : OMA.R_oeis_a164736_R1.H1) {n : ℕ} {w : CVec} (hw : w ∈ cvecPts n) (hp0 : n % 2 = 0)
    (hc0 : ∀ i < 5, ((nextCVec 0)^[i] w).c0 = 0)
    (hc9 : ∀ i < 5, ((nextCVec 0)^[i] w).c9 ≤ 1) : False := by
  obtain ⟨_, hval, h5, hne⟩ := unpack_cvecPts hw
  rw [hp0] at hval h5 hne
  have hpos : ∀ i < 5, 0 < ((nextCVec 0)^[i] w).posSum := fun i hi => (hval i hi).1
  have hit := fnNext_iter_get h5 hpos
  change ∀ u : ℕ → ℕ, (∀ d ≥ 10, u d = 0) → (fnNext 0)^[5] u = u →
    (∀ i < 5, fnValid ((fnNext 0)^[i] u) ∧ (fnNext 0)^[i] u 0 = 0 ∧ (fnNext 0)^[i] u 9 ≤ 1) →
    fnNext 0 u = u at hH1
  have heq : fnNext 0 w.get = w.get := hH1 w.get (get_ge_ten w)
    (by rw [hit 5, h5])
    (fun i hi => by
      rw [hit i]
      exact ⟨hval i hi, hc0 i hi, hc9 i hi⟩)
  rw [fnNext_get (p := 0) (v := w) (hpos 0 (by decide))] at heq
  exact hne (get_inj heq)
private lemma kill_by_H2 (hH2 : OMA.R_oeis_a164736_R1.H2) {n : ℕ} {w : CVec} (hw : w ∈ cvecPts n) (hp0 : n % 2 = 0)
    (hw0 : w.c0 = 0) (hw1 : 1 ≤ (nextCVec 0 w).c0)
    (hfc : ∀ i < 5, ((nextCVec 0)^[i] w).c0 + (if ((nextCVec 0)^[i] w).dMax = 5 then 1 else 0) ≤ 2)
    (hc9 : ∀ i < 5, ((nextCVec 0)^[i] w).c9 ≤ 1) : False := by
  obtain ⟨_, hval, h5, hne⟩ := unpack_cvecPts hw
  rw [hp0] at hval h5 hne
  have hpos : ∀ i < 5, 0 < ((nextCVec 0)^[i] w).posSum := fun i hi => (hval i hi).1
  have hit := fnNext_iter_get h5 hpos
  change ∀ u : ℕ → ℕ, (∀ d ≥ 10, u d = 0) → (fnNext 0)^[5] u = u → u 0 = 0 → 1 ≤ fnNext 0 u 0 →
    (∀ i < 5, fnValid ((fnNext 0)^[i] u) ∧ ((fnNext 0)^[i] u 0 + (if fnDMax ((fnNext 0)^[i] u) = 5 then 1 else 0) ≤ 2) ∧
      (fnNext 0)^[i] u 9 ≤ 1) → fnNext 0 u = u at hH2
  have heq : fnNext 0 w.get = w.get := hH2 w.get (get_ge_ten w)
    (by rw [hit 5, h5]) hw0
    (by rw [fnNext_get (p := 0) (v := w) (hpos 0 (by decide))]; exact hw1)
    (fun i hi => by
      rw [hit i]
      exact ⟨hval i hi, hfc i hi, hc9 i hi⟩)
  rw [fnNext_get (p := 0) (v := w) (hpos 0 (by decide))] at heq
  exact hne (get_inj heq)
private lemma kill_case_A (hH1 : OMA.R_oeis_a164736_R1.H1) (hH2 : OMA.R_oeis_a164736_R1.H2) {n : ℕ} {w : CVec}
    (hw : w ∈ cvecPts n) (hp0 : n % 2 = 0) (hw0 : w.c0 = 0)
    (hc9 : ∀ i < 5, ((nextCVec 0)^[i] w).c9 ≤ 1) : False := by
  have hw_sh : ∀ j : ℕ, (nextCVec 0)^[j] w ∈ cvecPts n := fun j => by
    have := cvecPts_shift hw j; rwa [hp0] at this
  obtain ⟨_, hval0, h5_0, _⟩ := unpack_cvecPts hw
  rw [hp0] at hval0 h5_0
  have hps_step : ∀ i < 5, psi0 (nextCVec 0 ((nextCVec 0)^[i] w)) ≤ psi0 ((nextCVec 0)^[i] w) :=
    fun i hi => psi0_nextCVec_le (hval0 i hi).1
  have hps_const : ∀ i < 5, psi0 ((nextCVec 0)^[i] w) = psi0 w :=
    const_on_five_cycle psi0 h5_0 hps_step
  have hps_w : psi0 w = 2 := by unfold psi0 fc; rw [hw0]; split_ifs <;> omega
  have hfc_all : ∀ k : ℕ, ((nextCVec 0)^[k] w).c0 + (if ((nextCVec 0)^[k] w).dMax = 5 then 1 else 0) ≤ 2 := by
    intro k
    rw [iter_five_mod h5_0 k]
    have h := (hps_const (k % 5) (Nat.mod_lt _ (by decide))).trans hps_w
    unfold psi0 fc at h; omega
  have hc9_all : ∀ k : ℕ, ((nextCVec 0)^[k] w).c9 ≤ 1 := by
    intro k; rw [iter_five_mod h5_0 k]; exact hc9 (k % 5) (Nat.mod_lt _ (by decide))
  have step_h2 : ∀ j : ℕ, ((nextCVec 0)^[j] w).c0 = 0 → 1 ≤ ((nextCVec 0)^[j + 1] w).c0 → False := by
    intro j hj0 hj1
    rw [Function.iterate_succ_apply'] at hj1
    exact kill_by_H2 hH2 (hw_sh j) hp0 hj0 hj1
      (fun i _ => by rw [← Function.iterate_add_apply]; exact hfc_all (i + j))
      (fun i _ => by rw [← Function.iterate_add_apply]; exact hc9_all (i + j))
  rcases Nat.eq_zero_or_pos ((nextCVec 0)^[1] w).c0 with z1 | p1
  · rcases Nat.eq_zero_or_pos ((nextCVec 0)^[2] w).c0 with z2 | p2
    · rcases Nat.eq_zero_or_pos ((nextCVec 0)^[3] w).c0 with z3 | p3
      · rcases Nat.eq_zero_or_pos ((nextCVec 0)^[4] w).c0 with z4 | p4
        · exact kill_by_H1 hH1 hw hp0 (fun i hi => by
            match i with
            | 0 => exact hw0 | 1 => exact z1 | 2 => exact z2 | 3 => exact z3 | 4 => exact z4
            | _ + 5 => omega) hc9
        · exact step_h2 3 z3 p4
      · exact step_h2 2 z2 p3
    · exact step_h2 1 z1 p2
  · exact step_h2 0 hw0 p1
private lemma kill_by_H3 (hH3 : OMA.R_oeis_a164736_R1.H3) {n : ℕ} {w : CVec} (hw : w ∈ cvecPts n) (hp1 : n % 2 = 1)
    (hdm5 : w.dMin = 5)
    (hbnd : ∀ i < 5, ((nextCVec 1)^[i] w).c0 = 0 ∧ ((nextCVec 1)^[i] w).dMax ≠ 5 ∧ ((nextCVec 1)^[i] w).c9 ≤ 1) :
    False := by
  obtain ⟨_, hval, h5, hne⟩ := unpack_cvecPts hw
  rw [hp1] at hval h5 hne
  have hpos : ∀ i < 5, 0 < ((nextCVec 1)^[i] w).posSum := fun i hi => (hval i hi).1
  have hit := fnNext_iter_get h5 hpos
  change ∀ u : ℕ → ℕ, (∀ d ≥ 10, u d = 0) → (fnNext 1)^[5] u = u → fnDMin u = 5 →
    (∀ i < 5, fnValid ((fnNext 1)^[i] u) ∧ (fnNext 1)^[i] u 0 = 0 ∧ fnDMax ((fnNext 1)^[i] u) ≠ 5 ∧
      (fnNext 1)^[i] u 9 ≤ 1) → fnNext 1 u = u at hH3
  have heq : fnNext 1 w.get = w.get := hH3 w.get (get_ge_ten w)
    (by rw [hit 5, h5]) hdm5
    (fun i hi => by
      rw [hit i]
      exact ⟨hval i hi, (hbnd i hi).1, (hbnd i hi).2.1, (hbnd i hi).2.2⟩)
  rw [fnNext_get (p := 1) (v := w) (hpos 0 (by decide))] at heq
  exact hne (get_inj heq)
private lemma mem_explicitPts_of_famVec {n : ℕ} {w : CVec} (hw : w ∈ cvecPts n)
    {idx rp step : ℕ} (hidx : idx < 6) (hst : step < 5) (hk0 : 1 ≤ 2 * w.c0 + n % 2)
    (heq : w = famVec idx w.c0 (n % 2) rp step) : w ∈ explicitPts n := by
  obtain ⟨hsum, _, _, _⟩ := unpack_cvecPts hw
  have hp : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hn_eq : 2 * w.sum + n % 2 = n := by omega
  have hfsum := famVec_sum (rp := rp) hp hk0 hidx hst
  rw [← heq, hn_eq] at hfsum
  simp only [explicitPts, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    explicitOrbits, Finset.mem_filter, Finset.mem_product]
  refine ⟨(w.c0, idx), by dsimp only; exact ⟨⟨by omega, hidx⟩, hk0, by omega⟩, step, hst, ?_⟩
  dsimp only
  have hrp : (n - (9 * (2 * w.c0 + n % 2) + famOffset idx)) / 2 = rp := by omega
  rw [hrp]
  exact heq.symm
private lemma classify_by_H4 (hH4 : OMA.R_oeis_a164736_R1.H4) {n : ℕ} {w : CVec} (hw : w ∈ cvecPts n)
    (hk0 : 1 ≤ 2 * w.c0 + n % 2)
    (hinv : ∀ i < 5, ((nextCVec (n % 2))^[i] w).c0 = w.c0 ∧
      ((nextCVec (n % 2))^[i] w).dMin ≠ 5 ∧ ((nextCVec (n % 2))^[i] w).dMax ≠ 5)
    (hsub : (∀ i < 5, 1 ≤ ((nextCVec (n % 2))^[i] w).c1 ∧ 1 ≤ ((nextCVec (n % 2))^[i] w).c9) ∨
      (∀ i < 5, ((nextCVec (n % 2))^[i] w).c1 = 0 ∧ ((nextCVec (n % 2))^[i] w).c9 = 0) ∨
      (w.c9 = 1 ∧ w.c1 = 0 ∧ ∀ i < 5, ((nextCVec (n % 2))^[i] w).c9 ≤ 1)) :
    w ∈ explicitPts n := by
  set p := n % 2
  obtain ⟨_, hval, h5, hne⟩ := unpack_cvecPts hw
  have hpos : ∀ i < 5, 0 < ((nextCVec p)^[i] w).posSum := fun i hi => (hval i hi).1
  have hit := fnNext_iter_get h5 hpos
  have hp : p < 2 := Nat.mod_lt n (by decide)
  change ∀ p < 2, ∀ u : ℕ → ℕ, let T := fnNext p; let k0 := 2 * u 0 + p
    (∀ d ≥ 10, u d = 0) → T^[5] u = u → T u ≠ u → 1 ≤ k0 →
    (∀ i < 5, fnValid (T^[i] u) ∧ T^[i] u 0 = u 0 ∧ fnDMin (T^[i] u) ≠ 5 ∧ fnDMax (T^[i] u) ≠ 5) →
    ((∀ i < 5, 1 ≤ T^[i] u 1 ∧ 1 ≤ T^[i] u 9) ∨ (∀ i < 5, T^[i] u 1 = 0 ∧ T^[i] u 9 = 0) ∨
     (u 9 = 1 ∧ u 1 = 0 ∧ ∀ i < 5, T^[i] u 9 ≤ 1)) →
    u 1 = 0 ∧ u 2 = k0 ∧ u 4 = k0 ∧ u 5 ≤ 1 ∧ u 7 ≤ 1 ∧ u 9 = 1 ∧
      ((u 6 = k0 + 1 ∧ u 8 = k0 - 1) ∨ (1 ≤ u 3 ∧ u 6 = k0 ∧ u 8 = k0)) at hH4
  have hres := hH4 p hp w.get (get_ge_ten w)
    (by rw [hit 5, h5])
    (fun heq => by rw [fnNext_get (p := p) (v := w) (hpos 0 (by decide))] at heq; exact hne (get_inj heq))
    hk0
    (fun i hi => by
      rw [hit i]
      exact ⟨hval i hi, (hinv i hi).1, (hinv i hi).2.1, (hinv i hi).2.2⟩)
    (by
      rcases hsub with h1 | h2 | h3
      · left; intro i hi; rw [hit i]; exact h1 i hi
      · right; left; intro i hi; rw [hit i]; exact h2 i hi
      · right; right; exact ⟨h3.1, h3.2.1, fun i hi => by rw [hit i]; exact h3.2.2 i hi⟩)
  simp only [get] at hres
  rcases hres with ⟨hc1, hc2, hc4, hc5, hc7, hc9, h68⟩
  rcases h68 with ⟨hc6, hc8⟩ | ⟨hc3, hc6, hc8⟩
  · rcases le_or_gt w.c5 0 with z5 | p5 <;> rcases le_or_gt w.c7 0 with z7 | p7
    · exact mem_explicitPts_of_famVec hw (idx := 0) (rp := w.c3) (step := 3) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
    · exact mem_explicitPts_of_famVec hw (idx := 1) (rp := w.c3) (step := 0) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
    · exact mem_explicitPts_of_famVec hw (idx := 1) (rp := w.c3) (step := 3) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
    · exact mem_explicitPts_of_famVec hw (idx := 4) (rp := w.c3) (step := 0) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
  · rcases le_or_gt w.c5 0 with z5 | p5 <;> rcases le_or_gt w.c7 0 with z7 | p7
    · exact mem_explicitPts_of_famVec hw (idx := 2) (rp := w.c3 - 1) (step := 3) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
    · exact mem_explicitPts_of_famVec hw (idx := 3) (rp := w.c3 - 1) (step := 0) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
    · exact mem_explicitPts_of_famVec hw (idx := 4) (rp := w.c3 - 1) (step := 3) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
    · exact mem_explicitPts_of_famVec hw (idx := 5) (rp := w.c3 - 1) (step := 0) (by decide) (by decide) hk0
        (by apply CVec.ext <;> simp only [famVec] <;> omega)
private theorem cvecPts_subset_explicitPts_from_H (h1 : OMA.R_oeis_a164736_R1.H1) (h2 : OMA.R_oeis_a164736_R1.H2) (h3 : OMA.R_oeis_a164736_R1.H3) (h4 : OMA.R_oeis_a164736_R1.H4)
    (n : ℕ) : cvecPts n ⊆ explicitPts n := by
  intro v hv
  rcases orbit_structure_cases hv with ⟨hp0, k, _, hkc0, hbnd⟩ | ⟨hp1, k, _, hdm5, hbnd⟩ | ⟨hk0, hinv, hsub⟩
  · exfalso
    have hvk : (nextCVec (n % 2))^[k] v ∈ cvecPts n := cvecPts_shift hv k
    rw [hp0] at hvk hkc0 hbnd
    exact kill_case_A h1 h2 hvk hp0 hkc0 (fun i hi => (hbnd i hi).2)
  · exfalso
    have hvk : (nextCVec (n % 2))^[k] v ∈ cvecPts n := cvecPts_shift hv k
    rw [hp1] at hvk hdm5 hbnd
    exact kill_by_H3 h3 hvk hp1 hdm5 hbnd
  · rcases hsub with hsub1 | hsub2 | ⟨k, hk, hkc9, hkc1, hkle1⟩
    · exact classify_by_H4 h4 hv hk0 hinv (Or.inl hsub1)
    · exact classify_by_H4 h4 hv hk0 hinv (Or.inr (Or.inl hsub2))
    · set w := (nextCVec (n % 2))^[k] v
      have hw : w ∈ cvecPts n := cvecPts_shift hv k
      obtain ⟨_, _, h5v, _⟩ := unpack_cvecPts hv
      have hinv_all : ∀ j : ℕ, ((nextCVec (n % 2))^[j] v).c0 = v.c0 ∧
          ((nextCVec (n % 2))^[j] v).dMin ≠ 5 ∧ ((nextCVec (n % 2))^[j] v).dMax ≠ 5 := by
        intro j; rw [iter_five_mod h5v j]; exact hinv (j % 5) (Nat.mod_lt _ (by decide))
      have hwc0 : w.c0 = v.c0 := (hinv_all k).1
      have hw_mem : w ∈ explicitPts n := classify_by_H4 h4 hw (by rw [hwc0]; exact hk0)
        (fun i _ => by
          unfold w; rw [← Function.iterate_add_apply, hwc0]; exact hinv_all (i + k))
        (Or.inr (Or.inr ⟨hkc9, hkc1, hkle1⟩))
      exact explicitPts_of_shift_mem hk h5v hw_mem
end CVec
private theorem a_eq_aFormula_from_H (h1 : OMA.R_oeis_a164736_R1.H1) (h2 : OMA.R_oeis_a164736_R1.H2) (h3 : OMA.R_oeis_a164736_R1.H3) (h4 : OMA.R_oeis_a164736_R1.H4)
    (n : ℕ) (hn : 1 ≤ n) : (pts n).card / 5 = aFormula n := by
  have heq : CVec.cvecPts n = CVec.explicitPts n :=
    Finset.Subset.antisymm (CVec.cvecPts_subset_explicitPts_from_H h1 h2 h3 h4 n) (CVec.explicitPts_subset_cvecPts n)
  rw [card_pts_eq_card_cvecPts hn, heq, CVec.card_explicitPts_eq, Nat.mul_div_right _ (by decide)]
end A164736

namespace OMA.R_oeis_a164736_R1

private lemma oma_pts_eq (n : ℕ) : OMA.S_oeis_a164736.pts n = A164736.pts n := by
  ext x
  simp only [OMA.S_oeis_a164736.pts, A164736.pts, Finset.mem_filter,
    show OMA.S_oeis_a164736.K = A164736.K from rfl]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a164736.main := by
  intro h1 h2 h3 h4
  refine A164736.main_from_aFormula (a := OMA.S_oeis_a164736.a) ?_
  intro n hn
  unfold OMA.S_oeis_a164736.a
  rw [oma_pts_eq n]
  exact A164736.a_eq_aFormula_from_H h1 h2 h3 h4 n hn

end OMA.R_oeis_a164736_R1
