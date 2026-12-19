import OMAStatements.S_oeis_a324275
import Mathlib

/-!
Reuses the A324274 board and the verified descent and boundary proof by
@bdolan02, open-math-agents PR 169358, under the repository Apache 2.0
license. Coordinate conventions are (column,row) in PawnBoard and
(row,column) in A324275. The subsequent rank classification and formula
proofs extend that result to the conjectures of OEIS A324275, including
Colin Barker’s three formulas. The A324275 statement is by @julianibarz.
Credit for this proof extension: @sunidhiashtekar.
-/
namespace PawnBoard

abbrev Square := ℕ × ℕ

def label (p : Square) : ℕ :=
  let diagonal := p.1 + p.2
  diagonal * (diagonal + 1) / 2 + p.2 + 1

/-- Directions in increasing order of the destination label. -/
def destinations (p : Square) : List Square :=
  let step := 1 + label p % 2
  (if step ≤ p.2 then [(p.1, p.2 - step)] else []) ++
  (if step ≤ p.1 then [(p.1 - step, p.2)] else []) ++
  [(p.1 + step, p.2), (p.1, p.2 + step)]

abbrev State := Square × Finset Square

def advance (state : State) : Option State :=
  ((destinations state.1).find? fun q =>
    decide (label q % 2 ≠ label state.1 % 2 ∧ q ∉ state.2)).map
      fun q => (q, insert q state.2)

def run (p : Square) : ℕ → Option State
  | 0 => some (p, {p})
  | n + 1 => (run p n).bind advance

def squareAt (p : Square) (n : ℕ) : Option Square := (run p n).map Prod.fst

def Infinite (p : Square) : Prop := ∀ n, (squareAt p n).isSome

end PawnBoard
namespace A324274

open PawnBoard

private def triangular (n : ℕ) : ℕ := n * (n + 1) / 2

private theorem triangular_succ (n : ℕ) :
    triangular (n + 1) = triangular n + (n + 1) := by
  unfold triangular
  have he : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [he]
  omega

private theorem triangular_mono : Monotone triangular :=
  monotone_nat_of_le_succ fun n => by rw [triangular_succ]; omega

private theorem triangular_four (n : ℕ) :
    triangular (n + 4) = triangular n + 4 * n + 10 := by
  rw [show n + 4 = n + 1 + 1 + 1 + 1 by omega]
  simp only [triangular_succ]
  omega

theorem triangular_parity (n : ℕ) :
    triangular n % 2 = if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    · have hsub := ih (n - 4) (by omega)
      have he : triangular n = triangular (n - 4) + 4 * (n - 4) + 10 := by
        conv_lhs => rw [show n = n - 4 + 4 by omega, triangular_four]
      rw [he]
      have hmod : (n - 4) % 4 = n % 4 := by omega
      rw [hmod] at hsub
      omega

theorem label_parity (x y : ℕ) :
    label (x, y) % 2 =
      ((if (x + y) % 4 = 1 ∨ (x + y) % 4 = 2 then 1 else 0) + y + 1) % 2 := by
  change (triangular (x + y) + y + 1) % 2 = _
  rw [← triangular_parity]
  omega

theorem label_lt_of_diagonal_lt (p q : Square) (h : p.1 + p.2 < q.1 + q.2) :
    label p < label q := by
  change triangular (p.1 + p.2) + p.2 + 1 < triangular (q.1 + q.2) + q.2 + 1
  have hmono := triangular_mono (show p.1 + p.2 + 1 ≤ q.1 + q.2 by omega)
  rw [triangular_succ] at hmono
  omega

theorem label_lt_of_row_lt (p q : Square)
    (hdiag : p.1 + p.2 = q.1 + q.2) (hrow : p.2 < q.2) :
    label p < label q := by
  change triangular (p.1 + p.2) + p.2 + 1 < triangular (q.1 + q.2) + q.2 + 1
  rw [hdiag]
  omega

theorem parity_right (x y : ℕ) :
    label (x + 1, y) % 2 = (label (x, y) + x + y + 1) % 2 := by
  change (triangular (x + 1 + y) + y + 1) % 2 = _
  rw [show x + 1 + y = x + y + 1 by omega, triangular_succ]
  change _ = (triangular (x + y) + y + 1 + x + y + 1) % 2
  omega

theorem parity_down (x y : ℕ) :
    label (x, y + 1) % 2 = (label (x, y) + x + y) % 2 := by
  change (triangular (x + (y + 1)) + (y + 1) + 1) % 2 = _
  rw [show x + (y + 1) = x + y + 1 by omega, triangular_succ]
  change _ = (triangular (x + y) + y + 1 + x + y) % 2
  omega

theorem parity_right_two (x y : ℕ) :
    label (x + 2, y) % 2 ≠ label (x, y) % 2 := by
  rw [show x + 2 = x + 1 + 1 by omega, parity_right]
  have h := parity_right x y
  omega

theorem parity_down_two (x y : ℕ) :
    label (x, y + 2) % 2 ≠ label (x, y) % 2 := by
  rw [show y + 2 = y + 1 + 1 by omega, parity_down]
  have h := parity_down x y
  omega

end A324274

namespace A324274

open PawnBoard

/-- The first backward move, without consulting the visit history. -/
def retreat (p : Square) : Option Square :=
  let (x, y) := p
  if label p % 2 = 0 then
    if (x + y) % 2 = 0 then
      if 1 ≤ y then some (x, y - 1) else none
    else
      if 1 ≤ x then some (x - 1, y) else none
  else
    if 2 ≤ y then some (x, y - 2)
    else if 2 ≤ x then some (x - 2, y) else none

/-- Every earlier square lies weakly below and to the right of the current one. -/
def DescendingHistory (s : State) : Prop :=
  ∀ q ∈ s.2, s.1.1 ≤ q.1 ∧ s.1.2 ≤ q.2

theorem retreat_decreases {p q : Square} (hq : retreat p = some q) :
    q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧ q.1 + q.2 < p.1 + p.2 := by
  rcases p with ⟨x, y⟩
  simp only [retreat] at hq
  split_ifs at hq <;> cases hq <;> omega

private theorem unseen_up {x y d : ℕ} {v : Finset Square}
    (hv : DescendingHistory ((x, y), v)) (hd : 0 < d) (hy : d ≤ y) :
    (x, y - d) ∉ v := by
  intro h
  have hh := (hv _ h).2
  dsimp at hh
  omega

private theorem unseen_left {x y d : ℕ} {v : Finset Square}
    (hv : DescendingHistory ((x, y), v)) (hd : 0 < d) (hx : d ≤ x) :
    (x - d, y) ∉ v := by
  intro h
  have hh := (hv _ h).1
  dsimp at hh
  omega

theorem retreat_advance {p q : Square} {v : Finset Square}
    (hv : DescendingHistory (p, v)) (hq : retreat p = some q) :
    advance (p, v) = some (q, insert q v) := by
  rcases p with ⟨x, y⟩
  by_cases hp : label (x, y) % 2 = 0
  · by_cases hs : (x + y) % 2 = 0
    · by_cases hy : 1 ≤ y
      · simp only [retreat, hp, hs, hy, if_true, Option.some.injEq] at hq
        subst q
        have he := parity_down x (y - 1)
        rw [show y - 1 + 1 = y by omega, hp] at he
        have hopp : label (x, y - 1) % 2 = 1 := by omega
        simp [advance, destinations, hp, hy, hopp, unseen_up hv (by decide : 0 < 1) hy]
      · simp [retreat, hp, hs, hy] at hq
    · by_cases hx : 1 ≤ x
      · simp only [retreat, hp, hs, hx, if_true, if_false, Option.some.injEq] at hq
        subst q
        have he := parity_right (x - 1) y
        rw [show x - 1 + 1 = x by omega, hp] at he
        have hopp : label (x - 1, y) % 2 = 1 := by omega
        have hleft := unseen_left hv (by decide : 0 < 1) hx
        by_cases hy : 1 ≤ y
        · have hu := parity_down x (y - 1)
          rw [show y - 1 + 1 = y by omega, hp] at hu
          have hsame : label (x, y - 1) % 2 = 0 := by omega
          simp [advance, destinations, hp, hx, hy, hopp, hleft, hsame]
        · simp [advance, destinations, hp, hx, hy, hopp, hleft]
      · simp [retreat, hp, hs, hx] at hq
  · have hp1 : label (x, y) % 2 = 1 := by omega
    by_cases hy : 2 ≤ y
    · simp only [retreat, hp, hy, if_true, if_false, Option.some.injEq] at hq
      subst q
      have he := parity_down_two x (y - 2)
      rw [show y - 2 + 2 = y by omega] at he
      have hopp : label (x, y - 2) % 2 = 0 := by omega
      simp [advance, destinations, hp1, hy, hopp, unseen_up hv (by decide : 0 < 2) hy]
    · by_cases hx : 2 ≤ x
      · simp only [retreat, hp, hx, hy, if_true, if_false, Option.some.injEq] at hq
        subst q
        have he := parity_right_two (x - 2) y
        rw [show x - 2 + 2 = x by omega] at he
        have hopp : label (x - 2, y) % 2 = 0 := by omega
        simp [advance, destinations, hp1, hx, hy, hopp, unseen_left hv (by decide : 0 < 2) hx]
      · simp [retreat, hp, hx, hy] at hq

theorem retreat_preserves {p q : Square} {v : Finset Square}
    (hv : DescendingHistory (p, v)) (hq : retreat p = some q) :
    DescendingHistory (q, insert q v) := by
  obtain ⟨hx, hy, _⟩ := retreat_decreases hq
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨hx.trans (hv r hr).1, hy.trans (hv r hr).2⟩

/-- The strictly descending part of a walk, including its exact visit history. -/
inductive DescentFrom (p : Square) : State → Prop where
  | initial : DescentFrom p (p, {p})
  | step {q r : Square} {v : Finset Square} :
      DescentFrom p (q, v) → retreat q = some r →
      DescentFrom p (r, insert r v)

theorem DescentFrom.history {p : Square} {s : State} (h : DescentFrom p s) :
    DescendingHistory s := by
  induction h with
  | initial =>
    intro q hq
    have he : q = p := Finset.mem_singleton.mp hq
    subst q
    exact ⟨le_rfl, le_rfl⟩
  | step _ hq ih => exact retreat_preserves ih hq

private theorem reaches_turn_from (p : Square) (m : ℕ) :
    ∀ (t : ℕ) (s : State), run p t = some s → DescentFrom p s →
      s.1.1 + s.1.2 = m →
      ∃ u : ℕ, ∃ r : State, run p u = some r ∧ DescentFrom p r ∧ retreat r.1 = none := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rintro t ⟨q, v⟩ ht hd hm
    cases he : retreat q with
    | none => exact ⟨t, (q, v), ht, hd, he⟩
    | some r =>
      have hnext : run p (t + 1) = some (r, insert r v) := by
        rw [run, ht]
        exact retreat_advance hd.history he
      have hlt : r.1 + r.2 < m := (retreat_decreases he).2.2.trans_eq hm
      exact ih _ hlt (t + 1) (r, insert r v) hnext (hd.step he) rfl

theorem reaches_turn (p : Square) :
    ∃ t : ℕ, ∃ s : State, run p t = some s ∧ DescentFrom p s ∧ retreat s.1 = none :=
  reaches_turn_from p (p.1 + p.2) 0 (p, {p}) rfl .initial rfl

theorem turn_forms {p : Square} (h : retreat p = none) :
    (∃ k : ℕ, p = (4 * k + 2, 0)) ∨
    (∃ k : ℕ, p = (0, 4 * k + 3)) ∨
    p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
  rcases p with ⟨x, y⟩
  simp only [retreat] at h
  by_cases hp : label (x, y) % 2 = 0
  · by_cases hd : (x + y) % 2 = 0
    · have hy : y = 0 := by
        by_contra! hy
        simp [hp, hd, show 1 ≤ y by omega] at h
      subst y
      refine Or.inl ⟨x / 4, ?_⟩
      have he := label_parity x 0
      rw [hp] at he
      simp only [Nat.add_zero, Prod.mk.injEq, and_true] at he ⊢
      split_ifs at he <;> omega
    · have hx : x = 0 := by
        by_contra! hx
        simp [hp, hd, show 1 ≤ x by omega] at h
      subst x
      refine Or.inr (Or.inl ⟨y / 4, ?_⟩)
      have he := label_parity 0 y
      rw [hp] at he
      simp only [Nat.zero_add, Prod.mk.injEq, true_and] at he ⊢
      split_ifs at he <;> omega
  · have hy : y < 2 := by
      by_contra! hy
      simp [hp, hy] at h
    have hx : x < 2 := by
      by_contra! hx
      simp [hp, show ¬2 ≤ y by omega, hx] at h
    interval_cases x
    · interval_cases y
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · interval_cases y
      · exact False.elim (hp (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

end A324274

namespace A324274

open PawnBoard

/-- Start of a block of four top-row moves. -/
def TopBlock (k : ℕ) (s : State) : Prop :=
  s.1 = (4 * k + 1, 0) ∧
    ∀ x : ℕ, (x, 0) ∈ s.2 ↔ x < 4 * k ∨ x = 4 * k + 1

private theorem top_0 (k : ℕ) : label (4 * k, 0) % 2 = 1 := by
  rw [label_parity]; simp

private theorem top_1 (k : ℕ) : label (4 * k + 1, 0) % 2 = 0 := by
  rw [label_parity]; simp [Nat.add_mod]

private theorem top_2 (k : ℕ) : label (4 * k + 2, 0) % 2 = 0 := by
  rw [label_parity]; simp [Nat.add_mod]

private theorem top_3 (k : ℕ) : label (4 * k + 3, 0) % 2 = 1 := by
  rw [label_parity]; simp [Nat.add_mod]

theorem top_steps {k : ℕ} {s : State} (hs : TopBlock k s) :
    ∃ s₁ s₂ s₃ s₄ : State,
      advance s = some s₁ ∧ advance s₁ = some s₂ ∧
      advance s₂ = some s₃ ∧ advance s₃ = some s₄ ∧
      s₁.1 = (4 * k, 0) ∧ s₂.1 = (4 * k + 2, 0) ∧
      s₃.1 = (4 * k + 3, 0) ∧ TopBlock (k + 1) s₄ := by
  rcases s with ⟨p, v⟩
  rcases hs with ⟨rfl, hv⟩
  let s₁ : State := ((4 * k, 0), insert (4 * k, 0) v)
  let s₂ : State := ((4 * k + 2, 0), insert (4 * k + 2, 0) s₁.2)
  let s₃ : State := ((4 * k + 3, 0), insert (4 * k + 3, 0) s₂.2)
  let s₄ : State := ((4 * (k + 1) + 1, 0), insert (4 * (k + 1) + 1, 0) s₃.2)
  have hf₀ : (4 * k, 0) ∉ v := by rw [hv]; omega
  have he₁ : advance ((4 * k + 1, 0), v) = some s₁ := by
    simp [advance, destinations, top_1, top_0, hf₀, s₁]
  have he₂ : advance s₁ = some s₂ := by
    by_cases hk : 2 ≤ 4 * k
    · have hh : (4 * k - 2, 0) ∈ v := by rw [hv]; omega
      simp [s₁, s₂, advance, destinations, top_0, top_2, hk, hh, hv]
    · simp [s₁, s₂, advance, destinations, top_0, top_2, hk, hv]
  have he₃ : advance s₂ = some s₃ := by
    have hk : 1 ≤ 4 * k + 2 := by omega
    simp [s₁, s₂, s₃, advance, destinations, top_2, top_1, top_3, hk, hv]; omega
  have he₄ : advance s₃ = some s₄ := by
    have hk : 2 ≤ 4 * k + 3 := by omega
    have hseen : (4 * k + 1, 0) ∈ v := (hv _).mpr (Or.inr rfl)
    have hx : 4 * k + 3 + 2 = 4 * (k + 1) + 1 := by omega
    simp [s₁, s₂, s₃, s₄, advance, destinations, top_3, top_1, hk, hseen, hx, hv]; omega
  refine ⟨s₁, s₂, s₃, s₄, he₁, he₂, he₃, he₄, rfl, rfl, rfl, rfl, ?_⟩
  intro x
  simp only [s₄, s₃, s₂, s₁, Finset.mem_insert, Prod.mk.injEq, and_true, hv]
  omega

private theorem run_four {p : Square} {t : ℕ} {s : State}
    (ht : run p t = some s) {k : ℕ} (hs : TopBlock k s) :
    ∃ s' : State, run p (t + 4) = some s' ∧ TopBlock (k + 1) s' := by
  obtain ⟨s₁, s₂, s₃, s₄, h₁, h₂, h₃, h₄, _, _, _, hnext⟩ := top_steps hs
  exact ⟨s₄, by simp [run, ht, h₁, h₂, h₃, h₄],
    hnext⟩

private theorem run_blocks {p : Square} {t : ℕ} {s : State}
    (ht : run p t = some s) (hs : TopBlock 0 s) (k : ℕ) :
    ∃ s' : State, run p (t + 4 * k) = some s' ∧ TopBlock k s' := by
  induction k with
  | zero => exact ⟨s, by simpa using ht, hs⟩
  | succ k ih =>
    obtain ⟨s', ht', hs'⟩ := ih
    simpa only [show t + 4 * (k + 1) = (t + 4 * k) + 4 by omega] using run_four ht' hs'

/-- The column of the square visited at a given offset on the infinite top-row walk. -/
def topColumn (n : ℕ) : ℕ :=
  4 * (n / 4) + if n % 4 = 0 then 1
    else if n % 4 = 1 then 0 else n % 4

theorem top_squareAt {p : Square} {t : ℕ} {s : State}
    (ht : run p t = some s) (hs : TopBlock 0 s) (n : ℕ) :
    squareAt p (t + n) = some (topColumn n, 0) := by
  obtain ⟨s', ht', hs'⟩ := run_blocks ht hs (n / 4)
  obtain ⟨s₁, s₂, s₃, _, h₁, h₂, h₃, _, hp₁, hp₂, hp₃, _⟩ := top_steps hs'
  have hmod : n % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [show t + n = (t + 4 * (n / 4)) + n % 4 by omega]
  unfold topColumn
  interval_cases n % 4
  · simpa [squareAt, ht'] using hs'.1
  · simp [squareAt, run, ht', h₁, hp₁]
  · simp [squareAt, run, ht', h₁, h₂, hp₂]
  · simp [squareAt, run, ht', h₁, h₂, h₃, hp₃]

theorem advance_spec {s r : State} (h : advance s = some r) :
    r.2 = insert r.1 s.2 ∧
      (label r.1 % 2 ≠ label s.1 % 2 ∧ r.1 ∉ s.2) := by
  unfold advance at h
  cases he : (destinations s.1).find? (fun q =>
      decide (label q % 2 ≠ label s.1 % 2 ∧ q ∉ s.2)) with
  | none => rw [he] at h; contradiction
  | some q =>
    have hb := List.find?_some he
    have hf : label q % 2 ≠ label s.1 % 2 ∧ q ∉ s.2 := of_decide_eq_true hb
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst r
    exact ⟨rfl, hf⟩

theorem run_visited {p q : Square} {s : State} {i t : ℕ}
    (ht : run p t = some s) (hi : squareAt p i = some q) (hit : i ≤ t) :
    q ∈ s.2 := by
  induction t generalizing s with
  | zero =>
    have he : i = 0 := by omega
    subst i
    simp [run] at ht
    simp [squareAt, run] at hi
    subst s
    subst q
    simp
  | succ t ih =>
    rw [run] at ht
    cases he : run p t with
    | none => simp [he] at ht
    | some v =>
      have ha : advance v = some s := by simpa [he] using ht
      rw [(advance_spec ha).1]
      by_cases h : i = t + 1
      · subst i
        have hq : s.1 = q := by
          simpa [squareAt, run, he, ha] using hi
        exact Finset.mem_insert.mpr (Or.inl hq.symm)
      · exact Finset.mem_insert.mpr (Or.inr (ih he (by omega)))

theorem earlier_square_ne {p q : Square} {s : State} {i t : ℕ}
    (ht : run p t = some s) (hi : squareAt p i = some q) (hit : i < t) :
    q ≠ s.1 := by
  cases t with
  | zero => omega
  | succ t =>
    rw [run] at ht
    cases he : run p t with
    | none => simp [he] at ht
    | some v =>
      have ha : advance v = some s := by simpa [he] using ht
      have hmem := run_visited he hi (by omega : i ≤ t)
      intro hq
      exact (advance_spec ha).2.2 (hq ▸ hmem)

end A324274

namespace A324274

open PawnBoard

/-- A state from which the move rule eventually has no eligible destination. -/
inductive Stops : State → Prop where
  | final {s : State} : advance s = none → Stops s
  | step {s r : State} : advance s = some r → Stops r → Stops s

theorem Stops.not_infinite {s : State} (hs : Stops s) {p : Square} {t : ℕ}
    (ht : run p t = some s) : ¬ Infinite p := by
  induction hs generalizing t with
  | final h =>
    intro hinf
    have hn : run p (t + 1) = none := by simp [run, ht, h]
    have hh := hinf (t + 1)
    simp [squareAt, hn] at hh
  | step h _ ih =>
    apply ih (t := t + 1)
    simp [run, ht, h]

private theorem three_one_stops (v : Finset Square)
    (hv : ∀ x : ℕ, (x, 0) ∉ v) : Stops ((3, 1), v) := by
  apply Stops.step (r := ((3, 0), insert (3, 0) v))
  · simp [advance, destinations, label, hv]
  apply Stops.step (r := ((1, 0), insert (1, 0) (insert (3, 0) v)))
  · simp [advance, destinations, label, hv]
  apply Stops.step (r := ((0, 0), insert (0, 0) (insert (1, 0) (insert (3, 0) v))))
  · simp [advance, destinations, label, hv]
  apply Stops.step (r := ((2, 0), insert (2, 0) (insert (0, 0) (insert (1, 0) (insert (3, 0) v)))))
  · simp [advance, destinations, label, hv]
  apply Stops.final
  simp [advance, destinations, label]

/-- The short common tail for descents that arrive at the upper-left edge. -/
theorem row_one_stops (v : Finset Square)
    (hv : ∀ q ∈ v, q = (0, 1) ∨ 2 ≤ q.2) :
    Stops ((0, 1), v) := by
  have fresh (q : Square) (hne : q ≠ (0, 1)) (hrow : q.2 < 2) : q ∉ v := by
    intro h
    rcases hv q h with he | he
    · exact hne he
    · omega
  have h21 := fresh (2, 1) (by decide) (by decide)
  have h11 := fresh (1, 1) (by decide) (by decide)
  have h31 := fresh (3, 1) (by decide) (by decide)
  apply Stops.step (r := ((2, 1), insert (2, 1) v))
  · simp [advance, destinations, label, h21]
  apply Stops.step (r := ((1, 1), insert (1, 1) (insert (2, 1) v)))
  · simp [advance, destinations, label, h11]
  apply Stops.step (r := ((3, 1), insert (3, 1) (insert (1, 1) (insert (2, 1) v))))
  · simp [advance, destinations, label, h31]
  apply three_one_stops
  intro x
  simp only [Finset.mem_insert, Prod.mk.injEq, Nat.zero_ne_one, and_false,
    false_or]
  exact fresh (x, 0) (by simp) (by change 0 < 2; decide)

private theorem left_1 (k : ℕ) : label (0, 4 * k + 1) % 2 = 1 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

private theorem left_2 (k : ℕ) : label (0, 4 * k + 2) % 2 = 0 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

private theorem left_3 (k : ℕ) : label (0, 4 * k + 3) % 2 = 0 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

private theorem left_4 (k : ℕ) : label (0, 4 * k + 4) % 2 = 1 := by
  rw [label_parity]
  simp [Nat.add_mod, Nat.mul_mod]

/-- At a left-edge turn, all predecessor rows are at least two higher. -/
def LeftHistory (k : ℕ) (v : Finset Square) : Prop :=
  ∀ q ∈ v, q = (0, 4 * k + 3) ∨ 4 * k + 5 ≤ q.2

theorem left_edge_stops (k : ℕ) (v : Finset Square) (hv : LeftHistory k v) :
    Stops ((0, 4 * k + 3), v) := by
  induction k generalizing v with
  | zero =>
    have h4 : (0, 4) ∉ v := by
      intro h
      rcases hv _ h with he | he <;> contradiction
    have h2 : (0, 2) ∉ v := by
      intro h
      rcases hv _ h with he | he <;> contradiction
    have h1 : (0, 1) ∉ v := by
      intro h
      rcases hv _ h with he | he <;> contradiction
    apply Stops.step (r := ((0, 4), insert (0, 4) v))
    · simp [advance, destinations, label, h4]
    apply Stops.step (r := ((0, 2), insert (0, 2) (insert (0, 4) v)))
    · simp [advance, destinations, label, h2]
    apply Stops.step (r := ((0, 1), insert (0, 1) (insert (0, 2) (insert (0, 4) v))))
    · simp [advance, destinations, label, h1]
    apply row_one_stops
    intro q hq
    simp only [Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · rcases hv q hq with rfl | hq
      · exact Or.inr (by decide)
      · exact Or.inr (by omega)
  | succ k ih =>
    let j := k + 1
    change LeftHistory j v at hv
    change Stops ((0, 4 * j + 3), v)
    have fresh (y : ℕ) (hy : y < 4 * j + 5) (hne : y ≠ 4 * j + 3) :
        (0, y) ∉ v := by
      intro h
      rcases hv _ h with he | he
      · exact hne (congrArg Prod.snd he)
      · exact (Nat.not_le_of_lt hy) he
    have hright : label (1, 4 * j + 3) % 2 = 0 := by
      rw [show (1, 4 * j + 3) = (0 + 1, 4 * j + 3) by rfl, parity_right]
      have h := left_3 j
      omega
    let v₄ := insert (0, 4 * j + 4) v
    let v₂ := insert (0, 4 * j + 2) v₄
    let v₁ := insert (0, 4 * j + 1) v₂
    let vnext := insert (0, 4 * k + 3) v₁
    apply Stops.step (r := ((0, 4 * j + 4), v₄))
    · simp [advance, destinations, left_3, left_2, hright, left_4, v₄,
        fresh (4 * j + 4) (by omega) (by omega)]
    apply Stops.step (r := ((0, 4 * j + 2), v₂))
    · simp [advance, destinations, left_4, left_2, v₂, v₄,
        fresh (4 * j + 2) (by omega) (by omega)]
    apply Stops.step (r := ((0, 4 * j + 1), v₁))
    · simp [advance, destinations, left_2, left_1, v₁, v₂, v₄,
        fresh (4 * j + 1) (by omega) (by omega)]
    apply Stops.step (r := ((0, 4 * k + 3), vnext))
    · have hj : 2 ≤ 4 * j + 1 := by dsimp [j]; omega
      have hstep : 4 * j + 1 - 2 = 4 * k + 3 := by dsimp [j]; omega
      simp [advance, destinations, left_1, left_3, hj, hstep, vnext, v₁, v₂, v₄,
        fresh (4 * k + 3) (by dsimp [j]; omega) (by dsimp [j]; omega)]
      dsimp [j]
      omega
    apply ih
    intro q hq
    simp only [vnext, v₁, v₂, v₄, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | rfl | rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (by dsimp [j]; omega)
    · exact Or.inr (by dsimp [j]; omega)
    · exact Or.inr (by dsimp [j]; omega)
    · rcases hv q hq with rfl | h
      · exact Or.inr (by dsimp [j]; omega)
      · exact Or.inr (by dsimp [j] at h; omega)

theorem retreat_changes_parity {p q : Square} (h : retreat p = some q) :
    label q % 2 ≠ label p % 2 := by
  have hv : DescendingHistory (p, {p}) := DescentFrom.initial.history
  exact (advance_spec (retreat_advance hv h)).2.1

private theorem left_turn_predecessor {p : Square} {k : ℕ}
    (h : retreat p = some (0, 4 * k + 3)) : p = (0, 4 * k + 5) := by
  rcases p with ⟨x, y⟩
  have he := retreat_changes_parity h
  rw [left_3] at he
  have hodd : label (x, y) % 2 ≠ 0 := Ne.symm he
  simp only [retreat, if_neg hodd] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    congr 1 <;> omega
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · contradiction

theorem left_descent_stops {p : Square} {k : ℕ} {v : Finset Square}
    (hd : DescentFrom p ((0, 4 * k + 3), v)) :
    Stops ((0, 4 * k + 3), v) := by
  apply left_edge_stops
  cases hd with
  | initial =>
    intro q hq
    exact Or.inl (Finset.mem_singleton.mp hq)
  | step prior hr =>
    have hpre := left_turn_predecessor hr
    intro q hq
    rcases Finset.mem_insert.mp hq with he | he
    · exact Or.inl he
    · have hrow := (prior.history q he).2
      rw [hpre] at hrow
      exact Or.inr hrow

theorem retreat_even_inverse {p q : Square} (hp : label p % 2 = 0)
    (h : retreat p = some q) :
    (p = (q.1, q.2 + 1) ∧ (p.1 + p.2) % 2 = 0) ∨
      (p = (q.1 + 1, q.2) ∧ (p.1 + p.2) % 2 ≠ 0) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [retreat, hp, if_true] at h
  split at h
  · rename_i hpar
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨Prod.ext (by omega) (by omega), hpar⟩
    · contradiction
  · rename_i hpar
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨Prod.ext (by omega) (by omega), hpar⟩
    · contradiction

theorem retreat_odd_inverse {p q : Square} (hp : label p % 2 ≠ 0)
    (h : retreat p = some q) :
    p = (q.1, q.2 + 2) ∨ (p = (q.1 + 2, q.2) ∧ p.2 < 2) := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [retreat, if_neg hp] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl (Prod.ext (by omega) (by omega))
  · rename_i hy
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨Prod.ext (by omega) (by omega), by omega⟩
    · contradiction

private theorem corner_predecessor {p : Square} {y : ℕ} (hy : y = 0 ∨ y = 1)
    (h : retreat p = some (y, y)) : p = (y + 1, y) := by
  have hp := retreat_changes_parity h
  have hodd : label (y, y) % 2 = 1 := by rcases hy with rfl | rfl <;> decide
  rw [hodd] at hp
  have hp' : label p % 2 = 0 := by omega
  rcases retreat_even_inverse hp' h with ⟨he, hpar⟩ | ⟨he, _⟩
  · rw [he] at hpar
    omega
  · exact he

theorem corner_row_one_stops {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((0, 1), v)) : Stops ((0, 1), v) := by
  apply row_one_stops
  cases hd with
  | initial =>
    intro q hq
    exact Or.inl (Finset.mem_singleton.mp hq)
  | step prior hr =>
    rename_i prev past
    have hp := retreat_changes_parity hr
    have hone : label (0, 1) % 2 = 1 := by decide
    rw [hone] at hp
    have he : label prev % 2 = 0 := by omega
    have hinv := retreat_even_inverse he hr
    have hpre : prev = (0, 2) := by
      rcases hinv with ⟨h, _⟩ | ⟨h, hn⟩
      · exact h
      · rw [h] at hn
        exact False.elim (hn (by decide))
    intro q hq
    rcases Finset.mem_insert.mp hq with h | h
    · exact Or.inl h
    · have hrow := (prior.history q h).2
      rw [hpre] at hrow
      exact Or.inr hrow

private theorem corner_diagonal_stops (v : Finset Square)
    (hv : ∀ x : ℕ, (x, 0) ∉ v) (hf : (3, 1) ∉ v) :
    Stops ((1, 1), v) := by
  apply Stops.step (r := ((3, 1), insert (3, 1) v))
  · simp [advance, destinations, label, hf]
  apply three_one_stops
  intro x
  simp [hv]

private theorem prior_two_one {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((2, 1), v)) : (3, 1) ∉ v := by
  cases hd with
  | initial => decide
  | step prior hr =>
    have hpar := retreat_changes_parity hr
    have hzero : label (2, 1) % 2 = 0 := by decide
    rw [hzero] at hpar
    rcases retreat_odd_inverse (Ne.symm hpar) hr with hp | ⟨hp, _⟩
    · intro hh
      rcases Finset.mem_insert.mp hh with he | hh
      · contradiction
      · have hrow := (prior.history _ hh).2
        rw [hp] at hrow
        exact (by decide : ¬3 ≤ 1) hrow
    · intro hh
      rcases Finset.mem_insert.mp hh with he | hh
      · contradiction
      · have hcol := (prior.history _ hh).1
        rw [hp] at hcol
        exact (by decide : ¬4 ≤ 3) hcol

theorem corner_diagonal_descent_stops {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((1, 1), v)) : Stops ((1, 1), v) := by
  apply corner_diagonal_stops
  · intro x hx
    have hh := (hd.history _ hx).2
    exact (by decide : ¬1 ≤ 0) hh
  · cases hd with
    | initial => decide
    | step prior hr =>
      have hpre := corner_predecessor (Or.inr rfl) hr
      rw [hpre] at prior
      intro hh
      rcases Finset.mem_insert.mp hh with he | hh
      · contradiction
      · exact prior_two_one prior hh

theorem DescentFrom.reached {p : Square} {s : State} (hd : DescentFrom p s) :
    ∃ t, run p t = some s := by
  induction hd with
  | initial => exact ⟨0, rfl⟩
  | step hd hr ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 1, ?_⟩
    rw [run, ht]
    exact retreat_advance hd.history hr

private def remaining (s : State) : ℕ → Option State
  | 0 => some s
  | n + 1 => (advance s).bind (fun t => remaining t n)

private theorem stops_of_remaining_none (n : ℕ) (s : State)
    (h : remaining s n = none) : Stops s := by
  induction n generalizing s with
  | zero => simp [remaining] at h
  | succ n ih =>
    cases he : advance s with
    | none => exact Stops.final he
    | some r =>
      exact Stops.step he (ih r (by simpa [remaining, he] using h))

private theorem origin_stops : Stops ((0, 0), {(0, 0)}) :=
  stops_of_remaining_none 20 _ (by decide +kernel)

theorem origin_turn {p : Square} {v : Finset Square}
    (hd : DescentFrom p ((0, 0), v)) :
    Stops ((0, 0), v) ∨ ∃ s, DescentFrom p s ∧ TopBlock 0 s := by
  cases hd with
  | initial => exact Or.inl origin_stops
  | step prior hr =>
    rename_i prev past
    have hpre := corner_predecessor (Or.inl rfl) hr
    rw [hpre] at prior
    have classify {w : Finset Square} (hprior : DescentFrom p ((1, 0), w)) :
        TopBlock 0 ((1, 0), w) ∨ ((3, 0) ∈ w ∧ (2, 0) ∉ w) := by
      cases hprior with
      | initial =>
        left
        exact ⟨rfl, by intro x; simp⟩
      | step before hstep =>
        have hpar := retreat_changes_parity hstep
        have hzero : label (1, 0) % 2 = 0 := by decide
        rw [hzero] at hpar
        rcases retreat_odd_inverse (Ne.symm hpar) hstep with hpos | ⟨hpos, _⟩
        · left
          refine ⟨rfl, ?_⟩
          intro x
          simp only [Nat.mul_zero, Nat.zero_add, Nat.not_lt_zero, false_or, Finset.mem_insert,
            Prod.mk.injEq, and_true]
          constructor
          · rintro (hx | hx)
            · exact hx
            · have hrow := (before.history _ hx).2
              rw [hpos] at hrow
              change 2 ≤ 0 at hrow
              omega
          · exact Or.inl
        · right
          constructor
          · apply Finset.mem_insert.mpr
            right
            have hex := before.reached
            obtain ⟨t, ht⟩ := hex
            have hx : squareAt p t = some (3, 0) := by simp [squareAt, ht, hpos]
            exact run_visited ht hx (Nat.le_refl _)
          · intro hx
            rcases Finset.mem_insert.mp hx with hx | hx
            · contradiction
            · have hcol := (before.history _ hx).1
              rw [hpos] at hcol
              exact (by decide : ¬3 ≤ 2) hcol
    rcases classify prior with h | ⟨h3, h2⟩
    · exact Or.inr ⟨_, prior, h⟩
    · left
      apply Stops.step (r := ((2, 0), insert (2, 0) (insert (0, 0) past)))
      · simp [advance, destinations, label, h2]
      apply Stops.final
      simp [advance, destinations, label, h3]

end A324274

namespace A324274

open PawnBoard

/-- An earlier part of the descent confined to a northeast coordinate bound. -/
def BeforeTop (x y : ℕ) (v : Finset Square) : Prop :=
  ∀ q ∈ v, x ≤ q.1 ∧ y ≤ q.2

private theorem before_empty (x y : ℕ) : BeforeTop x y ∅ := by
  intro q hq
  simp at hq

/-- All possible visit histories at a top-edge turning square. -/
inductive TopTurnHistory (a : ℕ) : Finset Square → Prop where
  | first {v : Finset Square} :
      BeforeTop a 2 v → TopTurnHistory a (insert (a, 0) v)
  | second : TopTurnHistory a {(a, 0), (a + 2, 0)}
  | third {v : Finset Square} :
      BeforeTop (a + 3) 2 v →
      TopTurnHistory a (insert (a, 0) (insert (a + 2, 0) (insert (a + 3, 0) v)))
  | fourth : TopTurnHistory a {(a, 0), (a + 2, 0), (a + 3, 0), (a + 5, 0)}
  | detour {v : Finset Square} :
      BeforeTop (a + 5) 1 v → (a + 5, 1) ∈ v →
      TopTurnHistory a (insert (a, 0)
        (insert (a + 2, 0) (insert (a + 3, 0) (insert (a + 5, 0) v))))

private theorem position_mem {p : Square} {s : State} (hd : DescentFrom p s) :
    s.1 ∈ s.2 := by
  cases hd <;> simp

theorem top_turn_history {p : Square} {k : ℕ} {v : Finset Square}
    (hd : DescentFrom p ((4 * k + 2, 0), v)) :
    TopTurnHistory (4 * k + 2) v := by
  let a := 4 * k + 2
  change DescentFrom p ((a, 0), v) at hd
  change TopTurnHistory a v
  have ha : a % 4 = 2 := by dsimp [a]; omega
  have h0 : label (a, 0) % 2 = 0 := by simp [label_parity, ha]
  have h2 : label (a + 2, 0) % 2 = 1 := by
    simp [label_parity, show (a + 2) % 4 = 0 by omega]
  have h3 : label (a + 3, 0) % 2 = 0 := by
    simp [label_parity, show (a + 3) % 4 = 1 by omega]
  have h5 : label (a + 5, 0) % 2 = 1 := by
    simp [label_parity, show (a + 5) % 4 = 3 by omega]
  cases hd with
  | initial =>
    change TopTurnHistory a (insert (a, 0) ∅)
    exact .first (before_empty _ _)
  | step hprev hr =>
    have hp := retreat_changes_parity hr
    rw [h0] at hp
    rcases retreat_odd_inverse (Ne.symm hp) hr with hx | ⟨hx, _⟩
    · rw [hx] at hprev
      exact .first hprev.history
    · rw [hx] at hprev
      cases hprev with
      | initial => exact .second
      | step hprev hr =>
        have hp := retreat_changes_parity hr
        rw [h2] at hp
        rename_i prev past
        have hz : label prev % 2 = 0 := by omega
        rcases retreat_even_inverse hz hr with ⟨hx, hm⟩ | ⟨hx, _⟩
        · rw [hx] at hm
          change (a + 2 + 1) % 2 = 0 at hm
          omega
        · have hx' : prev = (a + 3, 0) := by simpa [Nat.add_assoc] using hx
          rw [hx'] at hprev
          cases hprev with
          | initial =>
            change TopTurnHistory a (insert (a, 0) (insert (a + 2, 0) (insert (a + 3, 0) ∅)))
            exact .third (before_empty _ _)
          | step hprev hr =>
            have hp := retreat_changes_parity hr
            rw [h3] at hp
            rcases retreat_odd_inverse (Ne.symm hp) hr with hx | ⟨hx, _⟩
            · rw [hx] at hprev
              exact .third hprev.history
            · rw [hx] at hprev
              cases hprev with
              | initial => exact .fourth
              | step hprev hr =>
                have hp := retreat_changes_parity hr
                rw [h5] at hp
                rename_i prev past
                have hz : label prev % 2 = 0 := by omega
                rcases retreat_even_inverse hz hr with ⟨hx, _⟩ | ⟨hx, hn⟩
                · rw [hx] at hprev
                  exact .detour hprev.history (position_mem hprev)
                · rw [hx] at hn
                  change (a + 5 + 1) % 2 ≠ 0 at hn
                  omega

end A324274

namespace A324274

open PawnBoard

/-- The top-row portion of the visit set accumulated by the downward sweep. -/
def roof (n : ℕ) : Finset Square := (Finset.range n).image fun x => (x, 0)

theorem mem_roof (p : Square) (n : ℕ) : p ∈ roof n ↔ p.1 < n ∧ p.2 = 0 := by
  rcases p with ⟨x, y⟩
  simp only [roof, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hz, rfl, hy⟩
    exact ⟨hz, hy.symm⟩
  · exact fun ⟨hx, hy⟩ => ⟨x, hx, rfl, hy.symm⟩

private theorem top_par (k r : ℕ) :
    label (4 * k + r, 0) % 2 = (if r % 4 = 1 ∨ r % 4 = 2 then 0 else 1) := by
  have h : (4 * k + r) % 4 = r % 4 := by omega
  rw [label_parity]
  simp only [Nat.add_zero, h]
  split <;> decide

/-- Each block below a turning square is visited before leaving the top row. -/
theorem top_down_stops (k : ℕ) (v : Finset Square)
    (hrow : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (htail : Stops ((0, 2), insert (0, 2) (v ∪ roof (4 * k + 4)))) :
    Stops ((4 * k + 2, 0), v) := by
  induction k generalizing v with
  | zero =>
    have h2 : (2, 0) ∈ v := (hrow 2 (by decide)).mpr rfl
    have h3 : (3, 0) ∉ v := by rw [hrow _ (by decide)]; decide
    have h1 : (1, 0) ∉ v := by rw [hrow _ (by decide)]; decide
    have h0 : (0, 0) ∉ v := by rw [hrow _ (by decide)]; decide
    let v₃ := insert (3, 0) v
    let v₁ := insert (1, 0) v₃
    let v₀ := insert (0, 0) v₁
    have he : v₀ = v ∪ roof 4 := by
      ext ⟨x, y⟩
      simp only [v₀, v₁, v₃, Finset.mem_insert, Finset.mem_union, mem_roof, Prod.mk.injEq]
      by_cases hy : y = 0
      · subst y
        by_cases hx : x < 4
        · rw [hrow x hx]
          omega
        · simp [show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 3 by omega, hx]
      · simp [hy]
    apply Stops.step (r := ((3, 0), v₃))
    · simp [advance, destinations, label, v₃, h3]
    apply Stops.step (r := ((1, 0), v₁))
    · simp [advance, destinations, label, v₁, v₃, h1]
    apply Stops.step (r := ((0, 0), v₀))
    · simp [advance, destinations, label, v₀, v₁, v₃, h0]
    apply Stops.step (r := ((0, 2), insert (0, 2) v₀))
    · simp [advance, destinations, label, v₀, v₁, v₃, h2, h02]
    rw [he]
    exact htail
  | succ k ih =>
    have hbound : 4 * (k + 1) + 4 = 4 * k + 8 := by omega
    have hcol : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    simp only [hbound, hcol] at hrow htail ⊢
    let v₇ := insert (4 * k + 7, 0) v
    let v₅ := insert (4 * k + 5, 0) v₇
    let v₄ := insert (4 * k + 4, 0) v₅
    let v₂ := insert (4 * k + 2, 0) v₄
    have fresh (x : ℕ) (h₁ : x < 4 * k + 8) (h₂ : x ≠ 4 * k + 6) :
        (x, 0) ∉ v := by rw [hrow x h₁]; exact h₂
    apply Stops.step (r := ((4 * k + 7, 0), v₇))
    · have h1 : 1 ≤ 4 * k + 6 := by omega
      have hsub : 4 * k + 6 - 1 = 4 * k + 5 := by omega
      simp [advance, destinations, top_par, show 4 * k + 6 + 1 = 4 * k + 7 by omega, h1, hsub, v₇,
        fresh (4 * k + 7) (by omega) (by omega)]
    apply Stops.step (r := ((4 * k + 5, 0), v₅))
    · have h1 : 2 ≤ 4 * k + 7 := by omega
      have hsub : 4 * k + 7 - 2 = 4 * k + 5 := by omega
      simp [advance, destinations, top_par, h1, hsub, v₅, v₇,
        fresh (4 * k + 5) (by omega) (by omega)]
    apply Stops.step (r := ((4 * k + 4, 0), v₄))
    · have h1 : 1 ≤ 4 * k + 5 := by omega
      have hsub : 4 * k + 5 - 1 = 4 * k + 4 := by omega
      simp [advance, destinations, top_par, h1, hsub, v₄, v₅, v₇,
        fresh (4 * k + 4) (by omega) (by omega)]
    apply Stops.step (r := ((4 * k + 2, 0), v₂))
    · have h1 : 2 ≤ 4 * k + 4 := by omega
      have hsub : 4 * k + 4 - 2 = 4 * k + 2 := by omega
      simp [advance, destinations, top_par, h1, hsub, v₂, v₄, v₅, v₇,
        fresh (4 * k + 2) (by omega) (by omega)]
    apply ih v₂
    · intro x hx
      simp only [v₂, v₄, v₅, v₇, Finset.mem_insert, Prod.mk.injEq, and_true,
        hrow x (by omega : x < 4 * k + 8)]
      omega
    · simp [v₂, v₄, v₅, v₇, h02]
    · have he : v₂ ∪ roof (4 * k + 4) = v ∪ roof (4 * k + 8) := by
        ext ⟨x, y⟩
        simp only [v₂, v₄, v₅, v₇, Finset.mem_insert, Finset.mem_union, mem_roof, Prod.mk.injEq]
        by_cases hy : y = 0
        · subst y
          by_cases hx : x < 4 * k + 8
          · rw [hrow x hx]
            omega
          · simp [show x ≠ 4 * k + 2 by omega, show x ≠ 4 * k + 4 by omega,
              show x ≠ 4 * k + 5 by omega, show x ≠ 4 * k + 7 by omega,
              show ¬ x < 4 * k + 4 by omega, hx]
        · simp [hy]
      rwa [he]

/-- The pawn leaves the completed roof by entering the first column of row one. -/
theorem enter_row_one (v : Finset Square) (h : (0, 1) ∉ v)
    (htail : Stops ((0, 1), insert (0, 1) v)) : Stops ((0, 2), v) := by
  apply Stops.step (r := ((0, 1), insert (0, 1) v))
  · simp [advance, destinations, label, h]
  · exact htail

end A324274

namespace A324274

open PawnBoard

private theorem row_one_par (j r : ℕ) :
    label (4 * j + r, 1) % 2 = (if r % 4 ≤ 1 then 1 else 0) := by
  rw [label_parity]
  have h : (4 * j + r + 1) % 4 = (r + 1) % 4 := by omega
  rw [h]
  split <;> split <;> omega

/-- The first three visits within a row-one block. -/
theorem row_one_prefix (j : ℕ) (v : Finset Square)
    (hleft : ∀ x < 4 * j + 3, (x, 1) ∈ v ↔ x ≤ 4 * j)
    (htail : Stops ((4 * j + 1, 1),
      insert (4 * j + 1, 1) (insert (4 * j + 2, 1) v))) :
    Stops ((4 * j, 1), v) := by
  let v₂ := insert (4 * j + 2, 1) v
  let v₁ := insert (4 * j + 1, 1) v₂
  have h₂ : (4 * j + 2, 1) ∉ v := by rw [hleft _ (by omega)]; omega
  have h₁ : (4 * j + 1, 1) ∉ v := by rw [hleft _ (by omega)]; omega
  have hl₀ : (4 * j - 2, 1) ∈ v := (hleft _ (by omega)).2 (by omega)
  have hp₀ : label (4 * j, 1) % 2 = 1 := by simpa using row_one_par j 0
  apply Stops.step (r := ((4 * j + 2, 1), v₂))
  · by_cases h : 2 ≤ 4 * j <;>
      simp [advance, destinations, hp₀, row_one_par, h, hl₀, h₂, v₂]
  apply Stops.step (r := ((4 * j + 1, 1), v₁))
  · have hu : label (4 * j + 2, 0) % 2 = 0 := by
      rw [label_parity]
      have : (4 * j + 2 + 0) % 4 = 2 := by omega
      simp [this]
    have h : 1 ≤ 4 * j + 2 := by omega
    have hs : 4 * j + 2 - 1 = 4 * j + 1 := by omega
    simp [advance, destinations, row_one_par, hu, h, hs, h₁, v₁, v₂]
  exact htail

/-- Four visits within a row-one block, starting at its leftmost square. -/
theorem row_one_block (j : ℕ) (v : Finset Square)
    (hleft : ∀ x < 4 * j + 4, (x, 1) ∈ v ↔ x ≤ 4 * j)
    (htail : Stops ((4 * j + 3, 1),
      insert (4 * j + 3, 1) (insert (4 * j + 1, 1) (insert (4 * j + 2, 1) v)))) :
    Stops ((4 * j, 1), v) := by
  let v₂ := insert (4 * j + 2, 1) v
  let v₁ := insert (4 * j + 1, 1) v₂
  let v₃ := insert (4 * j + 3, 1) v₁
  have h₃ : (4 * j + 3, 1) ∉ v := by rw [hleft _ (by omega)]; omega
  have hl₁ : (4 * j - 1, 1) ∈ v := (hleft _ (by omega)).2 (by omega)
  apply row_one_prefix j v (fun x hx => hleft x (by omega))
  apply Stops.step (r := ((4 * j + 3, 1), v₃))
  · have hs : 4 * j + 1 + 2 = 4 * j + 3 := by omega
    by_cases h : 2 ≤ 4 * j + 1 <;>
      simp [advance, destinations, row_one_par, h, hl₁, hs, h₃, v₃, v₁, v₂]
  exact htail

/-- A visited top square makes the pawn continue into the next row-one block. -/
theorem row_one_next (j : ℕ) (v : Finset Square)
    (hup : (4 * j + 3, 0) ∈ v)
    (hleft : (4 * j + 2, 1) ∈ v)
    (hfresh : (4 * (j + 1), 1) ∉ v)
    (htail : Stops ((4 * (j + 1), 1), insert (4 * (j + 1), 1) v)) :
    Stops ((4 * j + 3, 1), v) := by
  have hp : label (4 * (j + 1), 1) % 2 = 1 := by simpa using row_one_par (j + 1) 0
  have hr : 4 * j + 3 + 1 = 4 * (j + 1) := by omega
  have hl : 4 * j + 3 - 1 = 4 * j + 2 := by omega
  have h : 1 ≤ 4 * j + 3 := by omega
  apply Stops.step (r := ((4 * (j + 1), 1), insert (4 * (j + 1), 1) v))
  · simp [advance, destinations, row_one_par, hup, hleft, hfresh, hp, hr, hl, h]
  · exact htail

/-- The visit set at the start of the next block. -/
def nextRowOne (j : ℕ) (v : Finset Square) : Finset Square :=
  insert (4 * (j + 1), 1)
    (insert (4 * j + 3, 1) (insert (4 * j + 1, 1) (insert (4 * j + 2, 1) v)))

theorem mem_nextRowOne_top (j x : ℕ) (v : Finset Square) :
    (x, 0) ∈ nextRowOne j v ↔ (x, 0) ∈ v := by
  simp [nextRowOne]

theorem mem_nextRowOne_row (j x : ℕ) (v : Finset Square) :
    (x, 1) ∈ nextRowOne j v ↔ (4 * j < x ∧ x ≤ 4 * (j + 1)) ∨ (x, 1) ∈ v := by
  simp only [nextRowOne, Finset.mem_insert, Prod.mk.injEq, and_true]
  by_cases h : (x, 1) ∈ v <;> simp [h]
  all_goals omega

theorem row_one_continue (j : ℕ) (v : Finset Square)
    (hleft : ∀ x < 4 * j + 4, (x, 1) ∈ v ↔ x ≤ 4 * j)
    (hup : (4 * j + 3, 0) ∈ v)
    (hfresh : (4 * (j + 1), 1) ∉ v)
    (htail : Stops ((4 * (j + 1), 1), nextRowOne j v)) :
    Stops ((4 * j, 1), v) := by
  apply row_one_block j v hleft
  apply row_one_next j
  · simpa using hup
  · simp
  · simp [hfresh]; omega
  · exact htail

/-- Iterate across all blocks whose exits are covered by the top-row visit set. -/
theorem row_one_sweep (n j : ℕ) (v : Finset Square)
    (hrow : ∀ x ≤ 4 * (j + n), (x, 1) ∈ v ↔ x ≤ 4 * j)
    (htop : ∀ i, j ≤ i → i < j + n → (4 * i + 3, 0) ∈ v)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 1) ∈ w ↔ (4 * j < x ∧ x ≤ 4 * (j + n)) ∨ (x, 1) ∈ v) →
      (∀ p : Square, p.2 ≠ 1 → (p ∈ w ↔ p ∈ v)) →
      Stops ((4 * (j + n), 1), w)) :
    Stops ((4 * j, 1), v) := by
  induction n generalizing j v with
  | zero =>
    apply finish v
    · simp
    · simp
  | succ n ih =>
    apply row_one_continue j v
    · exact fun x hx => hrow x (by omega)
    · exact htop j (by omega) (by omega)
    · rw [hrow _ (by omega)]
      omega
    apply ih (j + 1) (nextRowOne j v)
    · intro x hx
      rw [mem_nextRowOne_row, hrow x (by omega)]
      omega
    · intro i h₁ h₂
      rw [mem_nextRowOne_top]
      exact htop i (by omega) (by omega)
    · intro w hw hoff
      have he : j + 1 + n = j + (n + 1) := by omega
      rw [he]
      apply finish w
      · intro x
        rw [hw, mem_nextRowOne_row]
        by_cases h : (x, 1) ∈ v <;> simp [h]
        all_goals omega
      · rintro ⟨x, y⟩ hy
        rw [hoff _ hy]
        simp [nextRowOne, show y ≠ 1 from hy]

/-- A fresh top square takes priority over any horizontal move at the end of a block. -/
theorem row_one_exit (j : ℕ) (v : Finset Square)
    (hfresh : (4 * j + 3, 0) ∉ v)
    (htail : Stops ((4 * j + 3, 0), insert (4 * j + 3, 0) v)) :
    Stops ((4 * j + 3, 1), v) := by
  have hp : label (4 * j + 3, 0) % 2 = 1 := by
    rw [label_parity]
    have : (4 * j + 3 + 0) % 4 = 3 := by omega
    simp [this]
  apply Stops.step (r := ((4 * j + 3, 0), insert (4 * j + 3, 0) v))
  · simp [advance, destinations, row_one_par, hp, hfresh]
  · exact htail

end A324274

namespace A324274

open PawnBoard

theorem offset_label_parity (k r y : ℕ) :
    label (4 * k + r, y) % 2 =
      ((if (r + y) % 4 = 1 ∨ (r + y) % 4 = 2 then 1 else 0) + y + 1) % 2 := by
  rw [label_parity]
  have h : (4 * k + r + y) % 4 = (r + y) % 4 := by omega
  rw [h]

theorem top_tail_first (k : ℕ) (v : Finset Square)
    (h7_0 : (4 * k + 7, 0) ∈ v)
    (h5_0 : (4 * k + 5, 0) ∉ v)
    (h4_0 : (4 * k + 4, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v)
    (h2_0 : (4 * k + 2, 0) ∈ v) :
    Stops ((4 * k + 7, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 7 := by omega
  have hs0 : 4 * k + 7 - 2 = 4 * k + 5 := by omega
  have hr0 : 4 * k + 7 + 2 = 4 * k + 9 := by omega
  let v1 := insert (4 * k + 5, 0) v
  apply Stops.step (r := ((4 * k + 5, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h5_0]
  have hl1 : 1 ≤ 4 * k + 5 := by omega
  have hs1 : 4 * k + 5 - 1 = 4 * k + 4 := by omega
  have hr1 : 4 * k + 5 + 1 = 4 * k + 6 := by omega
  let v2 := insert (4 * k + 4, 0) v1
  apply Stops.step (r := ((4 * k + 4, 0), v2))
  · simp [advance, destinations, offset_label_parity, hl1, hs1, hr1, v2, v1, h4_0]
  have hl2 : 2 ≤ 4 * k + 4 := by omega
  have hs2 : 4 * k + 4 - 2 = 4 * k + 2 := by omega
  have hr2 : 4 * k + 4 + 2 = 4 * k + 6 := by omega
  let v3 := insert (4 * k + 6, 0) v2
  apply Stops.step (r := ((4 * k + 6, 0), v3))
  · simp [advance, destinations, offset_label_parity, hl2, hs2, hr2, v3, v2, v1, h6_0, h2_0]
  have hl3 : 1 ≤ 4 * k + 6 := by omega
  have hs3 : 4 * k + 6 - 1 = 4 * k + 5 := by omega
  have hr3 : 4 * k + 6 + 1 = 4 * k + 7 := by omega
  apply Stops.final
  simp [advance, destinations, offset_label_parity, h7_0, hl3, hs3, hr3, v3, v2, v1, h5_0]

theorem top_tail_second (k : ℕ) (v : Finset Square)
    (h5_0 : (4 * k + 5, 0) ∉ v)
    (h4_0 : (4 * k + 4, 0) ∈ v)
    (h5_1 : (4 * k + 5, 1) ∈ v) :
    Stops ((4 * k + 7, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 7 := by omega
  have hs0 : 4 * k + 7 - 2 = 4 * k + 5 := by omega
  have hr0 : 4 * k + 7 + 2 = 4 * k + 9 := by omega
  let v1 := insert (4 * k + 5, 0) v
  apply Stops.step (r := ((4 * k + 5, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h5_0]
  have hl1 : 1 ≤ 4 * k + 5 := by omega
  have hs1 : 4 * k + 5 - 1 = 4 * k + 4 := by omega
  have hr1 : 4 * k + 5 + 1 = 4 * k + 6 := by omega
  apply Stops.final
  simp [advance, destinations, offset_label_parity, hl1, hs1, hr1, v1, h4_0, h5_1]

private theorem top_tail_from_nine (k : ℕ) (v : Finset Square)
    (h8_0 : (4 * k + 8, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v)
    (h7_0 : (4 * k + 7, 0) ∈ v) :
    Stops ((4 * k + 9, 0), v) := by
  have hl1 : 1 ≤ 4 * k + 9 := by omega
  have hs1 : 4 * k + 9 - 1 = 4 * k + 8 := by omega
  have hr1 : 4 * k + 9 + 1 = 4 * k + 10 := by omega
  let v2 := insert (4 * k + 8, 0) v
  apply Stops.step (r := ((4 * k + 8, 0), v2))
  · simp [advance, destinations, offset_label_parity, hl1, hs1, hr1, v2, h8_0]
  have hl2 : 2 ≤ 4 * k + 8 := by omega
  have hs2 : 4 * k + 8 - 2 = 4 * k + 6 := by omega
  have hr2 : 4 * k + 8 + 2 = 4 * k + 10 := by omega
  let v3 := insert (4 * k + 6, 0) v2
  apply Stops.step (r := ((4 * k + 6, 0), v3))
  · simp [advance, destinations, offset_label_parity, hl2, hs2, hr2, v3, v2, h6_0]
  have hl3 : 1 ≤ 4 * k + 6 := by omega
  have hs3 : 4 * k + 6 - 1 = 4 * k + 5 := by omega
  have hr3 : 4 * k + 6 + 1 = 4 * k + 7 := by omega
  apply Stops.final
  simp [advance, destinations, offset_label_parity, hl3, hs3, hr3, v3, v2, h7_0]

theorem top_tail_third (k : ℕ) (v : Finset Square)
    (h7_0 : (4 * k + 7, 0) ∈ v)
    (h5_0 : (4 * k + 5, 0) ∈ v)
    (h9_0 : (4 * k + 9, 0) ∉ v)
    (h8_0 : (4 * k + 8, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v) :
    Stops ((4 * k + 7, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 7 := by omega
  have hs0 : 4 * k + 7 - 2 = 4 * k + 5 := by omega
  have hr0 : 4 * k + 7 + 2 = 4 * k + 9 := by omega
  let v1 := insert (4 * k + 9, 0) v
  apply Stops.step (r := ((4 * k + 9, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h5_0, h9_0]
  apply top_tail_from_nine k v1
  · simp [v1, h8_0]
  · simp [v1, h6_0]
  · simp [v1, h7_0]

theorem top_tail_fourth (k : ℕ) (v : Finset Square)
    (h9_0 : (4 * k + 9, 0) ∉ v)
    (h8_0 : (4 * k + 8, 0) ∉ v)
    (h6_0 : (4 * k + 6, 0) ∉ v)
    (h7_0 : (4 * k + 7, 0) ∈ v) :
    Stops ((4 * k + 11, 0), v) := by
  have hl0 : 2 ≤ 4 * k + 11 := by omega
  have hs0 : 4 * k + 11 - 2 = 4 * k + 9 := by omega
  have hr0 : 4 * k + 11 + 2 = 4 * k + 13 := by omega
  let v1 := insert (4 * k + 9, 0) v
  apply Stops.step (r := ((4 * k + 9, 0), v1))
  · simp [advance, destinations, offset_label_parity, hl0, hs0, hr0, v1, h9_0]
  apply top_tail_from_nine k v1
  · simp [v1, h8_0]
  · simp [v1, h6_0]
  · simp [v1, h7_0]

end A324274

namespace A324274

open PawnBoard

/-- At the blocked row-one exit, the pawn turns down and then left along row two. -/
theorem detour_entry (k : ℕ) (v : Finset Square)
    (hleft : (4 * k + 3, 1) ∈ v)
    (hright : (4 * k + 7, 1) ∈ v)
    (htop : (4 * k + 5, 0) ∈ v)
    (hu : (4 * k + 5, 3) ∉ v)
    (hf : (4 * k + 5, 2) ∉ v)
    (hm : (4 * k + 3, 2) ∉ v)
    (he : (4 * k + 2, 2) ∉ v)
    (htail : Stops ((4 * k + 2, 2), insert (4 * k + 2, 2)
      (insert (4 * k + 3, 2) (insert (4 * k + 5, 2) (insert (4 * k + 5, 3) v))))) :
    Stops ((4 * k + 5, 1), v) := by
  let v₁ := insert (4 * k + 5, 3) v
  let v₂ := insert (4 * k + 5, 2) v₁
  let v₃ := insert (4 * k + 3, 2) v₂
  let v₄ := insert (4 * k + 2, 2) v₃
  have h5 : 2 ≤ 4 * k + 5 := by omega
  have hl : 4 * k + 5 - 2 = 4 * k + 3 := by omega
  have hr : 4 * k + 5 + 2 = 4 * k + 7 := by omega
  apply Stops.step (r := ((4 * k + 5, 3), v₁))
  · simp [advance, destinations, offset_label_parity, h5, hl, hr, hleft, hright, hu, v₁]
  apply Stops.step (r := ((4 * k + 5, 2), v₂))
  · have h : 1 ≤ 4 * k + 5 := by omega
    have hs : 4 * k + 5 - 1 = 4 * k + 4 := by omega
    have ha : 4 * k + 5 + 1 = 4 * k + 6 := by omega
    simp [advance, destinations, offset_label_parity, h, hs, ha, hf, v₂, v₁]
  apply Stops.step (r := ((4 * k + 3, 2), v₃))
  · simp [advance, destinations, offset_label_parity, h5, hl, hr, htop, hm, v₃, v₂, v₁]
  apply Stops.step (r := ((4 * k + 2, 2), v₄))
  · have h : 1 ≤ 4 * k + 3 := by omega
    have hs : 4 * k + 3 - 1 = 4 * k + 2 := by omega
    have ha : 4 * k + 3 + 1 = 4 * k + 4 := by omega
    simp [advance, destinations, offset_label_parity, h, hs, ha, he, v₄, v₃, v₂, v₁]
  exact htail

/-- One westward block in row two, with the eligible upward moves already visited. -/
theorem detour_block (k : ℕ) (v : Finset Square)
    (hu₆ : (4 * k + 6, 0) ∈ v)
    (hu₄ : (4 * k + 4, 1) ∈ v)
    (hu₅ : (4 * k + 5, 0) ∈ v)
    (hf₄ : (4 * k + 4, 2) ∉ v)
    (hf₅ : (4 * k + 5, 2) ∉ v)
    (hf₃ : (4 * k + 3, 2) ∉ v)
    (hf₂ : (4 * k + 2, 2) ∉ v)
    (htail : Stops ((4 * k + 2, 2), insert (4 * k + 2, 2)
      (insert (4 * k + 3, 2) (insert (4 * k + 5, 2) (insert (4 * k + 4, 2) v))))) :
    Stops ((4 * k + 6, 2), v) := by
  let v₄ := insert (4 * k + 4, 2) v
  let v₅ := insert (4 * k + 5, 2) v₄
  let v₃ := insert (4 * k + 3, 2) v₅
  let v₂ := insert (4 * k + 2, 2) v₃
  apply Stops.step (r := ((4 * k + 4, 2), v₄))
  · have h : 2 ≤ 4 * k + 6 := by omega
    have hl : 4 * k + 6 - 2 = 4 * k + 4 := by omega
    have hr : 4 * k + 6 + 2 = 4 * k + 8 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hu₆, hf₄, v₄]
  apply Stops.step (r := ((4 * k + 5, 2), v₅))
  · have h : 1 ≤ 4 * k + 4 := by omega
    have hl : 4 * k + 4 - 1 = 4 * k + 3 := by omega
    have hr : 4 * k + 4 + 1 = 4 * k + 5 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hu₄, hf₅, v₅, v₄]
  apply Stops.step (r := ((4 * k + 3, 2), v₃))
  · have h : 2 ≤ 4 * k + 5 := by omega
    have hl : 4 * k + 5 - 2 = 4 * k + 3 := by omega
    have hr : 4 * k + 5 + 2 = 4 * k + 7 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hu₅, hf₃, v₃, v₅, v₄]
  apply Stops.step (r := ((4 * k + 2, 2), v₂))
  · have h : 1 ≤ 4 * k + 3 := by omega
    have hl : 4 * k + 3 - 1 = 4 * k + 2 := by omega
    have hr : 4 * k + 3 + 1 = 4 * k + 4 := by omega
    simp [advance, destinations, offset_label_parity, h, hl, hr, hf₂, v₂, v₃, v₅, v₄]
  exact htail

theorem detour_tail_zero (v : Finset Square)
    (h0_2 : (0, 2) ∈ v)
    (h2_0 : (2, 0) ∈ v)
    (h4_1 : (4, 1) ∈ v)
    (h4_2 : (4, 2) ∉ v)
    (h5_2 : (5, 2) ∈ v) :
    Stops ((2, 2), v) := by
  let v1 := insert (4, 2) v
  apply Stops.step (r := ((4, 2), v1))
  · simp [advance, destinations, label, v1, h2_0, h0_2, h4_2]
  apply Stops.final
  simp [advance, destinations, label, v1, h4_1, h5_2]

theorem detour_tail_positive (v : Finset Square)
    (h0_2 : (0, 2) ∈ v)
    (h0_3 : (0, 3) ∉ v)
    (h0_4 : (0, 4) ∉ v)
    (h0_5 : (0, 5) ∉ v)
    (h0_6 : (0, 6) ∉ v)
    (h1_0 : (1, 0) ∈ v)
    (h1_2 : (1, 2) ∉ v)
    (h1_3 : (1, 3) ∉ v)
    (h1_4 : (1, 4) ∉ v)
    (h1_5 : (1, 5) ∉ v)
    (h2_0 : (2, 0) ∈ v)
    (h2_1 : (2, 1) ∈ v)
    (h2_3 : (2, 3) ∉ v)
    (h2_4 : (2, 4) ∉ v)
    (h2_5 : (2, 5) ∉ v)
    (h3_2 : (3, 2) ∈ v)
    (h4_2 : (4, 2) ∈ v) :
    Stops ((2, 2), v) := by
  let v1 := insert (2, 4) v
  apply Stops.step (r := ((2, 4), v1))
  · simp [advance, destinations, label, v1, h2_0, h0_2, h4_2, h2_4]
  let v2 := insert (2, 3) v1
  apply Stops.step (r := ((2, 3), v2))
  · simp [advance, destinations, label, v2, v1, h2_3]
  let v3 := insert (0, 3) v2
  apply Stops.step (r := ((0, 3), v3))
  · simp [advance, destinations, label, v3, v2, v1, h2_1, h0_3]
  let v4 := insert (0, 4) v3
  apply Stops.step (r := ((0, 4), v4))
  · simp [advance, destinations, label, v4, v3, v2, v1, h0_4]
  let v5 := insert (0, 6) v4
  apply Stops.step (r := ((0, 6), v5))
  · simp [advance, destinations, label, v5, v4, v3, v2, v1, h0_2, h0_6]
  let v6 := insert (0, 5) v5
  apply Stops.step (r := ((0, 5), v6))
  · simp [advance, destinations, label, v6, v5, v4, v3, v2, v1, h0_5]
  let v7 := insert (2, 5) v6
  apply Stops.step (r := ((2, 5), v7))
  · simp [advance, destinations, label, v7, v6, v5, v4, v3, v2, v1, h2_5]
  let v8 := insert (1, 5) v7
  apply Stops.step (r := ((1, 5), v8))
  · simp [advance, destinations, label, v8, v7, v6, v5, v4, v3, v2, v1, h1_5]
  let v9 := insert (1, 3) v8
  apply Stops.step (r := ((1, 3), v9))
  · simp [advance, destinations, label, v9, v8, v7, v6, v5, v4, v3, v2, v1, h1_3]
  let v10 := insert (1, 2) v9
  apply Stops.step (r := ((1, 2), v10))
  · simp [advance, destinations, label, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, h1_2]
  let v11 := insert (1, 4) v10
  apply Stops.step (r := ((1, 4), v11))
  · simp [advance, destinations, label, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, h1_0, h3_2, h1_4]
  apply Stops.final
  simp [advance, destinations, label, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1]

end A324274

namespace A324274

open PawnBoard

private def westVisits (k : ℕ) (v : Finset Square) : Finset Square :=
  insert (4 * k + 2, 2)
    (insert (4 * k + 3, 2) (insert (4 * k + 5, 2) (insert (4 * k + 4, 2) v)))

private theorem mem_westVisits (k x : ℕ) (v : Finset Square) :
    (x, 2) ∈ westVisits k v ↔
      (4 * k + 2 ≤ x ∧ x ≤ 4 * k + 5) ∨ (x, 2) ∈ v := by
  simp only [westVisits, Finset.mem_insert, Prod.mk.injEq, and_true]
  by_cases h : (x, 2) ∈ v <;> simp [h]
  all_goals omega

private theorem westVisits_other (k : ℕ) (v : Finset Square) (x y : ℕ) (hy : y ≠ 2) :
    (x, y) ∈ westVisits k v ↔ (x, y) ∈ v := by
  simp [westVisits, hy]

/-- A detour starting east of column two sweeps west and takes the long ending. -/
theorem row_two_positive (k : ℕ) (v : Finset Square)
    (htop : ∀ x ≤ 4 * k + 6, (x, 0) ∈ v)
    (hmiddle : ∀ x ≤ 4 * k + 6, (x, 1) ∈ v)
    (hrow : ∀ x ≤ 4 * k + 6, (x, 2) ∈ v ↔ x = 0 ∨ x = 4 * k + 6)
    (hlower : ∀ x ≤ 2, ∀ y : ℕ, 3 ≤ y → (x, y) ∉ v) :
    Stops ((4 * k + 6, 2), v) := by
  induction k generalizing v with
  | zero =>
    have hf (x : ℕ) (hx : x ≤ 4 * 0 + 5) (hp : 0 < x) : (x, 2) ∉ v := by
      rw [hrow x (by omega)]
      omega
    apply detour_block 0 v (htop _ (by omega)) (hmiddle _ (by omega)) (htop _ (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
    change Stops ((4 * 0 + 2, 2), westVisits 0 v)
    apply detour_tail_positive
    all_goals first
      | exact (mem_westVisits 0 0 v).2 (Or.inr ((hrow 0 (by decide)).2 (Or.inl rfl)))
      | exact (mem_westVisits 0 _ v).2 (Or.inl (by decide))
      | solve
        | rw [mem_westVisits, hrow 1 (by decide)]
          decide
      | exact (westVisits_other _ _ _ _ (by decide)).2 (htop _ (by decide))
      | exact (westVisits_other _ _ _ _ (by decide)).2 (hmiddle _ (by decide))
      | exact fun h => hlower _ (by decide) _ (by decide)
          ((westVisits_other _ _ _ _ (by decide)).1 h)
  | succ k ih =>
    have hf (x : ℕ) (hx : x ≤ 4 * (k + 1) + 5) (hp : 0 < x) : (x, 2) ∉ v := by
      rw [hrow x (by omega)]
      omega
    apply detour_block (k + 1) v (htop _ (by omega)) (hmiddle _ (by omega)) (htop _ (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
      (hf _ (by omega) (by omega)) (hf _ (by omega) (by omega))
    change Stops ((4 * (k + 1) + 2, 2), westVisits (k + 1) v)
    have hcol : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    rw [hcol]
    exact ih _ (fun x hx => (westVisits_other _ _ _ _ (by decide)).2 (htop x (by omega)))
      (fun x hx => (westVisits_other _ _ _ _ (by decide)).2 (hmiddle x (by omega)))
      (fun x hx => by rw [mem_westVisits, hrow x (by omega)]; omega)
      (fun x hx y hy => by rw [westVisits_other _ _ _ _ (by omega)]; exact hlower x hx y hy)

/-- A blocked row-one exit terminates when the completed rows cover its upward moves. -/
theorem detour_stops (k : ℕ) (v : Finset Square)
    (htop : ∀ x ≤ 4 * k + 2, (x, 0) ∈ v)
    (hmiddle : ∀ x ≤ 4 * k + 5, (x, 1) ∈ v)
    (hblock : (4 * k + 7, 1) ∈ v)
    (hup : (4 * k + 5, 0) ∈ v)
    (hrow : ∀ x ≤ 4 * k + 5, (x, 2) ∈ v ↔ x = 0)
    (hdeep : ∀ x ≤ 4 * k + 5, ∀ y : ℕ, 3 ≤ y → (x, y) ∉ v) :
    Stops ((4 * k + 5, 1), v) := by
  have fresh (x : ℕ) (hx : x ≤ 4 * k + 5) (hp : 0 < x) : (x, 2) ∉ v := by
    rw [hrow x hx]
    omega
  apply detour_entry k v (hmiddle _ (by omega)) hblock hup (hdeep _ (by omega) 3 (by omega))
    (fresh _ (by omega) (by omega)) (fresh _ (by omega) (by omega))
    (fresh _ (by omega) (by omega))
  cases k with
  | zero =>
    apply detour_tail_zero
    · simp [(hrow 0 (by decide)).2 rfl]
    · simp [htop 2 (by decide)]
    · simp [hmiddle 4 (by decide)]
    · simp [fresh 4 (by decide) (by decide)]
    · simp
  | succ k =>
    have hc : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    rw [hc]
    apply row_two_positive
    · intro x hx
      simp [htop x (by omega)]
    · intro x hx
      simp [hmiddle x (by omega)]
    · intro x hx
      simp only [Finset.mem_insert, Prod.mk.injEq, and_true, hrow x (by omega)]
      omega
    · intro x hx y hy
      have h₁ : x ≠ 4 * (k + 1) + 5 := by omega
      have h₂ : x ≠ 4 * k + 6 := by omega
      have h₃ : x ≠ 4 * (k + 1) + 3 := by omega
      simp [h₁, h₂, h₃, hdeep x (by omega) y hy]

end A324274

namespace A324274

open PawnBoard

/-- The common sweeps, up to the start of the last horizontal block. -/
private theorem reach_block (k n : ℕ) (v : Finset Square)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x ≤ 4 * n, (x, 1) ∉ v)
    (htop : ∀ i < n, (4 * i + 3, 0) ∈ v ∨ 4 * i + 3 < 4 * k + 4)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n) →
      (∀ x y : ℕ, 2 ≤ y → ((x, y) ∈ w ↔ (x, y) ∈ v ∨ (x = 0 ∧ y = 2))) →
      Stops ((4 * n, 1), w)) :
    Stops ((4 * k + 2, 0), v) := by
  apply top_down_stops k v hroof h02
  let b := insert (0, 2) (v ∪ roof (4 * k + 4))
  change Stops ((0, 2), b)
  have hb (x : ℕ) : (x, 1) ∈ b ↔ (x, 1) ∈ v := by simp [b, mem_roof]
  apply enter_row_one b (fun h => hrow 0 (by omega) ((hb 0).1 h))
  let c := insert (0, 1) b
  change Stops ((4 * 0, 1), c)
  have hc (x : ℕ) : (x, 1) ∈ c ↔ x = 0 ∨ (x, 1) ∈ v := by simp [c, hb]
  have hc0 (x : ℕ) : (x, 0) ∈ c ↔ (x, 0) ∈ v ∨ x < 4 * k + 4 := by
    simp [c, b, mem_roof]
  apply row_one_sweep n 0 c
  · intro x hx
    rw [hc]
    simp [hrow x (by omega : x ≤ 4 * n)]
  · intro i _ hi
    exact (hc0 _).2 (htop i (by omega))
  · intro w hw hoff
    simp only [Nat.zero_add, Nat.mul_zero] at hw ⊢
    have hw' (x : ℕ) : (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n := by
      rw [hw, hc]
      by_cases h : (x, 1) ∈ v <;> simp [h]
      all_goals omega
    apply finish w
    · intro x
      exact (hoff (x, 0) (by simp)).trans (hc0 x)
    · exact hw'
    · intro x y hy
      have hy₁ : y ≠ 1 := by omega
      have hy₀ : y ≠ 0 := by omega
      simp [hoff (x, y) hy₁, c, b, mem_roof, hy₁, hy₀, or_comm]

/-- The common sweeps, up to and including the last horizontal block before a tail. -/
private theorem reach_tail (k n : ℕ) (v : Finset Square)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x ≤ 4 * n + 3, (x, 1) ∉ v)
    (htop : ∀ i < n, (4 * i + 3, 0) ∈ v ∨ 4 * i + 3 < 4 * k + 4)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n + 3) →
      (∀ x y : ℕ, 2 ≤ y → ((x, y) ∈ w ↔ (x, y) ∈ v ∨ (x = 0 ∧ y = 2))) →
      Stops ((4 * n + 3, 1), w)) :
    Stops ((4 * k + 2, 0), v) := by
  apply reach_block k n v hroof h02 (fun x hx => hrow x (by omega)) htop
  intro w hw₀ hw' hoff
  apply row_one_block n w
  · intro x hx
    simp [hw', hrow x (by omega : x ≤ 4 * n + 3)]
  apply finish
  · intro x
    simp [hw₀]
  · intro x
    simp only [Finset.mem_insert, Prod.mk.injEq, and_true, hw']
    by_cases h : (x, 1) ∈ v <;> simp [h]
    all_goals omega
  · intro x y hy
    have hy₁ : y ≠ 1 := by omega
    simp [hoff x y hy, hy₁]

private theorem before_exclusion {v : Finset Square} {a b x y : ℕ}
    (h : BeforeTop a b v) (hxy : x < a ∨ y < b) : (x, y) ∉ v := by
  intro hm
  obtain ⟨hx, hy⟩ := h _ hm
  omega

private theorem finish_up (k n : ℕ) (v : Finset Square)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x ≤ 4 * n + 3, (x, 1) ∉ v)
    (htop : ∀ i < n, (4 * i + 3, 0) ∈ v ∨ 4 * i + 3 < 4 * k + 4)
    (hfresh : (4 * n + 3, 0) ∉ v)
    (hfar : 4 * k + 4 ≤ 4 * n + 3)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ x = 4 * n + 3 ∨ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ (x, 1) ∈ v ∨ x ≤ 4 * n + 3) →
      Stops ((4 * n + 3, 0), w)) :
    Stops ((4 * k + 2, 0), v) := by
  apply reach_tail k n v hroof h02 hrow htop
  intro w hw₀ hw₁ _
  apply row_one_exit n w
  · rw [hw₀]
    exact fun h => h.elim hfresh (Nat.not_lt_of_ge hfar)
  apply finish
  · intro x
    simp [hw₀]
  · intro x
    simp [hw₁]

private theorem regular_turn_stops (k n : ℕ) (v : Finset Square)
    (hn : n = k + 1 ∨ n = k + 2)
    (hroof : ∀ x < 4 * k + 4, (x, 0) ∈ v ↔ x = 4 * k + 2)
    (h02 : (0, 2) ∉ v)
    (hrow : ∀ x, (x, 1) ∉ v)
    (hcover : n = k + 2 → (4 * k + 7, 0) ∈ v)
    (hfresh : (4 * n + 3, 0) ∉ v)
    (finish : ∀ w : Finset Square,
      (∀ x, (x, 0) ∈ w ↔ x = 4 * n + 3 ∨ (x, 0) ∈ v ∨ x < 4 * k + 4) →
      (∀ x, (x, 1) ∈ w ↔ x ≤ 4 * n + 3) →
      Stops ((4 * n + 3, 0), w)) :
    Stops ((4 * k + 2, 0), v) := by
  refine finish_up k n v hroof h02 (fun x _ => hrow x) ?_ hfresh (by omega) ?_
  · intro i hi
    by_cases h : i ≤ k
    · exact Or.inr (by omega)
    · have he : 4 * i + 3 = 4 * k + 7 := by omega
      exact Or.inl (he.symm ▸ hcover (by omega))
  · intro w hw₀ hw₁
    exact finish w hw₀ (fun x => by simp [hw₁, hrow])

private theorem regular_first (k : ℕ) (old : Finset Square) (h : BeforeTop (4 * k + 2) 2 old) :
    Stops ((4 * k + 2, 0), insert (4 * k + 2, 0) old) := by
  have h₀ (x : ℕ) : (x, 0) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₁ (x : ℕ) : (x, 1) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₂ : (0, 2) ∉ old := before_exclusion h (Or.inl (by omega))
  apply regular_turn_stops k (k + 1) _ (Or.inl rfl)
  · intro x _
    simp [h₀]
  · simp [h₂]
  · intro x
    simp [h₁]
  · omega
  · simp [h₀]
    omega
  · intro w hw₀ _
    rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
    apply top_tail_first
    all_goals rw [hw₀]
    all_goals simp [h₀]
    all_goals omega

private theorem regular_second (k : ℕ) :
    Stops ((4 * k + 2, 0), ({(4 * k + 2, 0), (4 * k + 4, 0)} : Finset Square)) := by
  apply regular_turn_stops k (k + 1) _ (Or.inl rfl)
  · intro x hx
    simp
    omega
  · simp
  · intro x
    simp
  · omega
  · simp
    omega
  · intro w hw₀ hw₁
    rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
    apply top_tail_second
    all_goals first | rw [hw₀] | rw [hw₁]
    all_goals simp
    all_goals omega

private theorem regular_third (k : ℕ) (old : Finset Square) (h : BeforeTop (4 * k + 5) 2 old) :
    Stops ((4 * k + 2, 0), (insert (4 * k + 2, 0) (insert (4 * k + 4, 0) (insert (4 * k + 5, 0) old)))) := by
  have h₀ (x : ℕ) : (x, 0) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₁ (x : ℕ) : (x, 1) ∉ old := before_exclusion h (Or.inr (by decide))
  have h₂ : (0, 2) ∉ old := before_exclusion h (Or.inl (by omega))
  apply regular_turn_stops k (k + 1) _ (Or.inl rfl)
  · intro x hx
    simp [h₀]
    omega
  · simp [h₂]
  · intro x
    simp [h₁]
  · omega
  · simp [h₀]
    omega
  · intro w hw₀ _
    rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
    apply top_tail_third
    all_goals rw [hw₀]
    all_goals simp [h₀]
    all_goals omega

private theorem regular_fourth (k : ℕ) :
    Stops ((4 * k + 2, 0), ({(4 * k + 2, 0), (4 * k + 4, 0), (4 * k + 5, 0), (4 * k + 7, 0)} : Finset Square)) := by
  apply regular_turn_stops k (k + 2) _ (Or.inr rfl)
  · intro x hx
    simp
    omega
  · simp
  · intro x
    simp
  · intro _; simp
  · simp
    omega
  · intro w hw₀ _
    rw [show 4 * (k + 2) + 3 = 4 * k + 11 by omega]
    apply top_tail_fourth
    all_goals rw [hw₀]
    all_goals simp
    all_goals omega

private theorem blocked_turn (k : ℕ) (old : Finset Square)
    (h : BeforeTop (4 * k + 7) 1 old) (hblock : (4 * k + 7, 1) ∈ old) :
    Stops ((4 * k + 2, 0), insert (4 * k + 2, 0)
      (insert (4 * k + 4, 0) (insert (4 * k + 5, 0) (insert (4 * k + 7, 0) old)))) := by
  have h₀ (x : ℕ) : (x, 0) ∉ old := before_exclusion h (Or.inr (by decide))
  have hoff (x y : ℕ) (hx : x < 4 * k + 7) : (x, y) ∉ old :=
    before_exclusion h (Or.inl hx)
  apply reach_block k (k + 1)
  · intro x hx
    simp [h₀]
    omega
  · simp [hoff 0 2 (by omega)]
  · intro x hx
    simp [hoff x 1 (by omega)]
  · intro j hj
    exact Or.inr (by omega)
  · intro w hw₀ hw₁ hw₂
    apply row_one_prefix (k + 1) w
    · intro x hx
      simp [hw₁, hoff x 1 (by omega : x < 4 * k + 7)]
    have h₄ : 4 * (k + 1) = 4 * k + 4 := by omega
    have h₅ : 4 * (k + 1) + 1 = 4 * k + 5 := by omega
    have h₆ : 4 * (k + 1) + 2 = 4 * k + 6 := by omega
    simp only [h₅, h₆]
    apply detour_stops k
    · intro x hx
      simp [hw₀, show x < 4 * k + 4 by omega]
    · intro x hx
      simp [hw₁, h₄]
      omega
    · simp [hw₁, hblock]
    · simp [hw₀]
    · intro x hx
      simp [hw₂ x 2 (by decide), hoff x 2 (by omega : x < 4 * k + 7)]
    · intro x hx y hy
      have hy₁ : y ≠ 1 := by omega
      have hy₂ : y ≠ 2 := by omega
      simp [show y ≠ 0 by omega, hy₁, hy₂, hw₂ x y (by omega), hoff x y (by omega : x < 4 * k + 7)]

theorem top_turn_stops (p : Square) (k : ℕ) (v : Finset Square)
    (hd : DescentFrom p ((4 * k + 2, 0), v)) : Stops ((4 * k + 2, 0), v) := by
  cases top_turn_history hd with
  | first h => exact regular_first k _ h
  | second => exact regular_second k
  | third h => exact regular_third k _ h
  | fourth => exact regular_fourth k
  | detour h hb => exact blocked_turn k _ h hb

end A324274



namespace PawnChain
open PawnBoard A324274

/-- Starting at square two, four reversed steps increase the column by one
and the row by five. The indices here are zero-based. -/
def ray (n : ℕ) : Square :=
  (n/4+1, 5*(n/4) + if n%4 = 0 then 0 else if n%4 = 1 then 2 else if n%4 = 2 then 3 else 5)

private theorem split_four (n : ℕ) : ∃ k r : ℕ, n = 4*k+r ∧ r < 4 :=
  ⟨n/4,n%4,by omega,by omega⟩

private theorem ray_at (k r : ℕ) (hr : r < 4) :
    ray (4*k+r) = (k+1,5*k + if r=0 then 0 else if r=1 then 2 else if r=2 then 3 else 5) := by
  simp [ray,show (4*k+r)/4=k by omega, show (4*k+r)%4=r by omega]

private theorem ray_parity (n : ℕ) : label (ray n) % 2 = n%2 := by
  obtain ⟨k,r,rfl,hr⟩ := split_four n
  rw [ray_at k r hr,A324274.label_parity]
  interval_cases r <;> simp only [reduceCtorEq, if_true,if_false] <;> split_ifs <;> omega

private theorem ray_shape (n : ℕ) :
    ray (n+1) = if n%2=0 then ((ray n).1,(ray n).2+2)
      else if ((ray n).1+(ray n).2)%2=1 then ((ray n).1,(ray n).2+1)
      else ((ray n).1+1,(ray n).2) := by
  obtain ⟨k,r,rfl,hr⟩ := split_four n
  interval_cases r <;> simp [ray,Prod.ext_iff] <;> split_ifs <;> omega

private theorem ray_retreat (n : ℕ) : retreat (ray (n+1)) = some (ray n) := by
  have hp := ray_parity (n+1)
  by_cases he : n%2=0
  · simp only [ray_shape,if_pos he] at hp ⊢
    simp only [retreat,hp,show (n+1)%2 ≠ 0 by omega,if_false]
    simp
  · have hn : (n+1)%2=0 := by omega
    by_cases ho : ((ray n).1+(ray n).2)%2=1
    · simp only [ray_shape,if_neg he,if_pos ho,hn] at hp ⊢
      simp only [retreat,hp,if_true,show ((ray n).1+((ray n).2+1))%2=0 by omega]
      simp
    · simp only [ray_shape,if_neg he,if_neg ho,hn] at hp ⊢
      simp only [retreat,hp,if_true,show ¬((ray n).1+1+(ray n).2)%2=0 by omega,if_false]
      simp

private theorem inverse (q : Square) (n : ℕ) (h : retreat q = some (ray n))
    (ht : q.2 = 0 → q.1 = 1) : q = ray (n+1) := by
  have hd := retreat_changes_parity h
  rw [ray_parity] at hd
  rw [ray_shape]
  split_ifs with he ho
  · rcases retreat_odd_inverse (by omega) h with hx|⟨hx,hy⟩
    · exact hx
    · rw [hx] at ht hy
      have : (ray n).2 = 0 := by
        simp only [ray] at hy ⊢
        split_ifs at hy ⊢ <;> omega
      have bad := ht this
      simp [ray] at bad
  · rcases retreat_even_inverse (by omega) h with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact hx
    · simp [hx] at hy; omega
  · rcases retreat_even_inverse (by omega) h with ⟨hx,hy⟩|⟨hx,hy⟩
    · simp [hx] at hy; omega
    · exact hx

private theorem ray_mono : StrictMono (fun n => label (ray n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply label_lt_of_diagonal_lt
  rw [ray_shape]
  split_ifs <;> simp <;> omega

private theorem ray_top {n : ℕ} (h : (ray n).2 = 0) : (ray n).1 = 1 := by
  simp only [ray] at h ⊢
  omega

private theorem pos_mem {p : Square} {s : State} (h : DescentFrom p s) : s.1 ∈ s.2 := by
  cases h <;> simp

private theorem ancestors {p : Square} {s : State} (h : DescentFrom p s) :
    ∀ n, s.1 = ray n → (∀ x, (x,0) ∈ s.2 → x=1) → ∃ i, p=ray i := by
  induction h with
  | initial => intro n hn _; exact ⟨n,hn⟩
  | @step q r v prior hr ih =>
    intro n hn ht
    change r = ray n at hn
    subst r
    have hq := inverse q n hr (fun hz => ht q.1 (by
      have hm := pos_mem prior
      rw [← hz,Prod.mk.eta]
      exact Finset.mem_insert_of_mem hm))
    exact ih (n+1) hq (fun x hx => ht x (Finset.mem_insert_of_mem hx))

theorem level_of_infinite (p : Square) (hi : Infinite p) : ∃ i, p=ray i := by
  obtain ⟨t,⟨q,v⟩,ht,hd,hturn⟩ := reaches_turn p
  change retreat q = none at hturn
  rcases turn_forms hturn with ⟨k,rfl⟩|⟨k,rfl⟩|rfl|rfl|rfl
  · exact False.elim ((top_turn_stops _ _ _ hd).not_infinite ht hi)
  · exact False.elim ((left_descent_stops hd).not_infinite ht hi)
  · rcases origin_turn hd with hs|⟨s,hd',hb⟩
    · exact False.elim (hs.not_infinite ht hi)
    · exact ancestors hd' 0 hb.1 (fun x hx => by simpa using (hb.2 x).mp hx)
  · exact False.elim ((corner_row_one_stops hd).not_infinite ht hi)
  · exact False.elim ((corner_diagonal_descent_stops hd).not_infinite ht hi)

private theorem run_prefix (m j : ℕ) (hj : j ≤ m) :
    ∃ v, run (ray m) j = some (ray (m-j), v) ∧ DescentFrom (ray m) (ray (m-j),v) ∧
      ∀ x, (x,0) ∈ v → x=1 := by
  induction j with
  | zero =>
    refine ⟨{ray m},rfl,.initial,?_⟩
    intro x hx
    have hh : (x,0) = ray m := Finset.mem_singleton.mp hx
    have h := ray_top (n:=m) (by rw [← hh])
    simpa [← hh] using h
  | succ j ih =>
    obtain ⟨v,hv,hh,hclean⟩ := ih (by omega)
    have he : retreat (ray (m-j)) = some (ray (m-(j+1))) := by
      simpa only [show m-(j+1)+1=m-j by omega] using ray_retreat (m-(j+1))
    refine ⟨_,?_,hh.step he,?_⟩
    · rw [run,hv]; exact retreat_advance hh.history he
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx|hx
      · have h := ray_top (n:=m-(j+1)) (by rw [← hx])
        simpa [← hx] using h
      · exact hclean x hx

theorem ray_prefix {m j : ℕ} (hj : j ≤ m) : squareAt (ray m) j = some (ray (m-j)) := by
  obtain ⟨v,hv,_⟩ := run_prefix m j hj
  simp [squareAt,hv]

theorem ray_infinite (m : ℕ) : Infinite (ray m) := by
  intro j
  by_cases hj : j ≤ m
  · rw [ray_prefix hj]; rfl
  · obtain ⟨v,hv,hdesc,hclean⟩ := run_prefix m m (le_refl _)
    simp only [Nat.sub_self] at hv hdesc
    have hb : TopBlock 0 (ray 0,v) := by
      refine ⟨rfl,fun x => ⟨fun hx => Or.inr (hclean x hx),?_⟩⟩
      rintro (hlt|rfl)
      · omega
      · exact pos_mem hdesc
    rw [show j=m+(j-m) by omega,top_squareAt hv hb]
    rfl

theorem increasing : StrictMono (fun n => label (ray n)) := ray_mono
end PawnChain

namespace PawnBridge
open OMA.S_oeis_a324275

theorem transpose_label (p : Square) : PawnBoard.label p.swap = label p := by
  rcases p with ⟨x,y⟩
  simp [label,PawnBoard.label,Nat.add_comm]

private theorem dest_map (p : Square) :
    PawnBoard.destinations p.swap = (destinations p (1 + label p % 2)).map Prod.swap := by
  rcases p with ⟨x,y⟩
  simp only [PawnBoard.destinations,destinations,Prod.swap]
  rw [show PawnBoard.label (y,x) = label (x,y) from transpose_label (x,y)]
  split_ifs <;> simp

private def seen (l : List Square) : Finset Square := (l.map Prod.swap).toFinset

private theorem mem_seen (q : Square) (l : List Square) : q.swap ∈ seen l ↔ q ∈ l := by
  simp [seen,Prod.swap_inj]

private theorem advance_agrees (p : Square) (v : List Square) :
    PawnBoard.advance (p.swap, seen (p::v)) =
    ((advance (p::v)).bind fun l => l.head?.map fun q => (q.swap,seen l)) := by
  let pred := fun t : Square => label t % 2 != label p % 2 && !(p::v).contains t
  have hs (l : List Square) :
      (l.map Prod.swap).find? (fun q =>
        decide (PawnBoard.label q % 2 ≠ PawnBoard.label p.swap % 2 ∧ q ∉ seen (p::v))) =
      (l.find? pred).map Prod.swap := by
    rw [List.find?_map]
    congr 2
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,transpose_label,mem_seen,decide_eq_true_eq,pred,
      Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff]
    simp
  unfold PawnBoard.advance
  rw [dest_map,hs]
  change _ = ((List.find? pred (destinations p (1+label p%2))).bind
    (fun q => some (q::p::v))).bind _
  cases hh : (destinations p (1+label p%2)).find? pred <;> simp [seen]

private theorem nonempty (k j : ℕ) : walk k j ≠ some [] := by
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    rw [walk]
    cases hw : walk k j with
    | none => simp
    | some l =>
      cases l with
      | nil => exact (ih hw).elim
      | cons p v =>
        simp only [Option.bind_some]
        change (Option.bind _ (fun q => some (q::p::v))) ≠ some []
        intro he
        obtain ⟨q,_,hh⟩ := Option.bind_eq_some_iff.mp he
        simp at hh

private theorem state_agrees (k j : ℕ) :
    PawnBoard.run (square k).swap j =
      (walk k j).bind fun l => l.head?.map fun q => (q.swap,seen l) := by
  induction j with
  | zero => simp [walk,PawnBoard.run,seen]
  | succ j ih =>
    rw [walk,PawnBoard.run,ih]
    cases hw : walk k j with
    | none => rfl
    | some l =>
      cases l with
      | nil => exact (nonempty k j hw).elim
      | cons p v => exact advance_agrees p v

theorem square_agrees (k j : ℕ) :
    squareAt k j = (PawnBoard.squareAt (square k).swap j).map PawnBoard.label := by
  rw [PawnBoard.squareAt,state_agrees]
  unfold squareAt
  cases hw : walk k j with
  | none => rfl
  | some l =>
    cases l with
    | nil => rfl
    | cons p v => simp [transpose_label]

theorem infinite_iff (k : ℕ) : ¬stops k ↔ PawnBoard.Infinite (square k).swap := by
  change (¬ ∃ j, walk k j = none) ↔ ∀ j, _
  push Not
  apply forall_congr'
  intro j
  rw [PawnBoard.squareAt,state_agrees]
  cases hw : walk k j with
  | none => simp
  | some l =>
    cases l with
    | nil => exact (nonempty k j hw).elim
    | cons p v => simp

private def tri (d : ℕ) := d*(d+1)/2
private theorem tri_step (d : ℕ) : tri (d+1) = tri d+d+1 := by
  unfold tri
  rw [show (d+1)*(d+1+1)=d*(d+1)+2*(d+1) by ring]
  omega

private theorem tri_mono : Monotone tri := monotone_nat_of_le_succ (fun d => by rw [tri_step]; omega)
private theorem le_tri (d : ℕ) : d ≤ tri d := by
  induction d with
  | zero => decide
  | succ d ih => rw [tri_step]; omega

theorem label_square (k : ℕ) (hk : 0 < k) : label (square k) = k := by
  let d := Nat.findGreatest (fun d => tri d < k) k
  have hh := (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest (fun d => tri d < k) k=d from rfl))
  have hlo : tri d < k := by
    by_cases h : d=0
    · simpa [h,tri] using hk
    · exact hh.2.1 h
  have hhi : k ≤ tri (d+1) := by
    by_cases h : d+1 ≤ k
    · exact Nat.le_of_not_gt (hh.2.2 (by omega) h)
    · exact le_trans (by omega) (le_tri (d+1))
  rw [tri_step] at hhi
  change tri ((k-1-tri d)+(d-(k-1-tri d)))+(k-1-tri d)+1=k
  rw [show (k-1-tri d)+(d-(k-1-tri d))=d by omega]
  omega

theorem square_label (p : Square) : square (label p) = p := by
  rcases p with ⟨x,y⟩
  let d := x+y
  let k := tri d+x+1
  have hh : Nat.findGreatest (fun t => tri t < k) k = d := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨(le_tri d).trans (by dsimp [k]; omega),fun _ => by dsimp [k]; omega,?_⟩
    intro t ht _ hb
    have h := tri_mono (show d+1 ≤ t by omega)
    rw [tri_step] at h
    dsimp [k,d] at hb h
    omega
  change (k-1-tri (Nat.findGreatest (fun t => tri t < k) k),_) = (x,y)
  have he : k-1-tri d=x := by dsimp [k]; omega
  change (k-1-tri (Nat.findGreatest (fun t => tri t < k) k),
    (Nat.findGreatest (fun t => tri t < k) k)-(k-1-tri (Nat.findGreatest (fun t => tri t < k) k))) = _
  rw [hh,he]
  exact Prod.ext rfl (by dsimp [d]; omega)
end PawnBridge


namespace PawnRanks
open OMA.S_oeis_a324275 PawnChain PawnBridge

def value (n : ℕ) := PawnBoard.label (ray n)

private theorem value_pos (n : ℕ) : 0 < value n := by simp [value,PawnBoard.label]

private theorem decode_value (n : ℕ) : square (value n) = (ray n).swap := by
  have he := transpose_label (ray n).swap
  rw [Prod.swap_swap] at he
  rw [value,he,square_label]

private theorem values : Set.range value = {k | 0 < k ∧ ¬stops k} := by
  ext k
  constructor
  · rintro ⟨n,rfl⟩
    refine ⟨value_pos n,(infinite_iff _).mpr ?_⟩
    simpa [decode_value] using ray_infinite n
  · rintro ⟨hk,h⟩
    obtain ⟨n,he⟩ := level_of_infinite _ ((infinite_iff _).mp h)
    refine ⟨n,?_⟩
    rw [value,← he,transpose_label,label_square k hk]

theorem rank (n : ℕ) : a (n+1) = value n := by
  let P := fun k => 0<k ∧ ¬stops k
  have hset : Set.range value = Set.ofPred P := values
  have hinf : (Set.ofPred P).Infinite := hset ▸ Set.infinite_range_of_injective increasing.injective
  have ok (i : ℕ) : ∀ hf : (Set.ofPred P).Finite, i < hf.toFinset.card := fun hf => (hinf hf).elim
  have hn := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=P) value
    (fun y hy => by obtain ⟨t,ht⟩ := hset.symm ▸ hy; exact ⟨t,ok t,ht⟩)
    (fun t _ => hset ▸ Set.mem_range_self t)
    (increasing.strictMonoOn _) (ok n)
  simpa [a,P] using hn.symm

theorem chain_statement (k : ℕ) (hk : 1 ≤ k) : stops k ∨
    ∃ n, 1 ≤ n ∧ a n = k ∧ squareAt k (n-1) = some 2 ∧
      ∀ j < n, squareAt k j = some (a (n-j)) := by
  by_cases h : stops k
  · exact Or.inl h
  · have hm : k ∈ Set.range value := by rw [values]; exact ⟨hk,h⟩
    obtain ⟨m,rfl⟩ := hm
    have hp (j : ℕ) (hj : j ≤ m) : squareAt (value m) j = some (value (m-j)) := by
      rw [square_agrees,decode_value,Prod.swap_swap,ray_prefix hj]
      rfl
    refine Or.inr ⟨m+1,by omega,rank m,?_,?_⟩
    · simpa [value,ray,PawnBoard.label] using hp m (le_refl _)
    · intro j hj
      rw [show m+1-j=(m-j)+1 by omega,rank]
      exact hp j (by omega)

def offset (r : ℕ) : ℕ := if r=0 then 0 else if r=1 then 2 else if r=2 then 3 else 5

/-- Explicit quadratic on each residue class of the zero-based index. -/
theorem block (k r : ℕ) (hr : r < 4) : a (4*k+r+1) =
    18*k^2 + (6*offset r+14)*k + ((offset r+1)*(offset r+2)/2 + offset r + 1) := by
  rw [rank]
  have hdiv : (4*k+r)/4=k := by omega
  have hmod : (4*k+r)%4=r := by omega
  simp only [value,ray,hdiv,hmod,PawnBoard.label]
  change ((k+1+(5*k+offset r))*(k+1+(5*k+offset r)+1))/2 + (5*k+offset r)+1=_
  interval_cases r <;> norm_num [offset] <;> ring_nf <;> omega

end PawnRanks

namespace PawnFormula
open OMA.S_oeis_a324275 PawnRanks PowerSeries

private def poly (k r : ℕ) : ℕ :=
  18*k^2 + (6*offset r+14)*k + ((offset r+1)*(offset r+2)/2 + offset r + 1)

private theorem shifted (k t : ℕ) : a (4*k+t+1) = poly (k+t/4) (t%4) := by
  rw [show 4*k+t+1=4*(k+t/4)+t%4+1 by omega]
  exact block _ _ (by omega)

private theorem closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℂ) = closedForm n := by
  let k := (n-1)/4
  let r := (n-1)%4
  have eq : n=4*k+r+1 := by dsimp [k,r]; omega
  have hr : r<4 := by dsimp [r]; omega
  rw [eq,block k r hr]
  unfold closedForm
  have hi : Complex.I ^ 4 = 1 := by norm_num
  have hni : (-Complex.I)^4 = 1 := by norm_num
  have hi5 : Complex.I^5=Complex.I := by rw [pow_succ,hi,one_mul]
  interval_cases r <;>
    norm_num [offset,pow_add,pow_mul,hi,hni,Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq,hi5] <;> ring

private theorem recur (n : ℕ) (hn : 7<n) : (a n : ℤ) =
    (a (n-1):ℤ)+(a (n-2):ℤ)-(a (n-3):ℤ)+(a (n-4):ℤ)-
      (a (n-5):ℤ)-(a (n-6):ℤ)+(a (n-7):ℤ) := by
  let k := (n-8)/4
  let r := (n-8)%4
  have hr : r<4 := by dsimp [r]; omega
  have hh : n=4*k+r+8 := by dsimp [k,r]; omega
  have hz (i : ℕ) (hi : i ≤ 7) : a (n-i) = poly (k+(r+7-i)/4) ((r+7-i)%4) := by
    rw [show n-i=4*k+(r+7-i)+1 by omega]
    exact shifted _ _
  have hzero := hz 0 (by decide)
  rw [Nat.sub_zero] at hzero
  rw [hzero,hz 1 (by decide),hz 2 (by decide),hz 3 (by decide),hz 4 (by decide),
    hz 5 (by decide),hz 6 (by decide),hz 7 (by decide)]
  interval_cases r <;> norm_num [poly,offset] <;> ring

private theorem gf :
    generatingFunction * ((1-X)^3*(1+X)^2*(1+X^2)) =
      X*(2+7*X+3*X^2+6*X^3-X^5+X^6) := by
  let f := generatingFunction
  change f * _ = _
  rw [show f*((1-X)^3*(1+X)^2*(1+X^2)) =
      f - f*X^1 - f*X^2 + f*X^3 - f*X^4 + f*X^5 + f*X^6 - f*X^7 by ring]
  rw [show (X : PowerSeries ℚ)*(2+7*X+3*X^2+6*X^3-X^5+X^6) =
      (2:ℕ) • (X^1 : PowerSeries ℚ) + (7:ℕ) • X^2 + (3:ℕ) • X^3 + (6:ℕ) • X^4 - X^6 + X^7 by
    simp only [nsmul_eq_mul]; ring]
  ext n
  simp only [map_sub,map_add,map_nsmul,coeff_mul_X_pow',coeff_X_pow,
    f,generatingFunction,coeff_mk]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  by_cases hn : 7 < n
  · have hh : (a n : ℚ) = (a (n-1):ℚ)+(a (n-2):ℚ)-(a (n-3):ℚ)+(a (n-4):ℚ)-
        (a (n-5):ℚ)-(a (n-6):ℚ)+(a (n-7):ℚ) := by exact_mod_cast recur n hn
    simp_all only [if_pos (show 1 ≤ n by omega),if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),if_pos (show 4 ≤ n by omega),if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega),if_pos (show 7 ≤ n by omega)]
    split_ifs <;> first | omega | linarith
  · have ha0 : a 0=0 := by simp [a]
    have init (j : ℕ) : a (j+1) = poly (j/4) (j%4) := by simpa using shifted 0 j
    have h₁ := init 0
    have h₂ := init 1
    have h₃ := init 2
    have h₄ := init 3
    have h₅ := init 4
    have h₆ := init 5
    have h₇ := init 6
    norm_num [poly,offset] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
    interval_cases n <;> norm_num [ha0,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end PawnFormula

theorem OMA.solution : type_of% @OMA.S_oeis_a324275.main :=
  ⟨PawnRanks.chain_statement,PawnFormula.gf,PawnFormula.closed,PawnFormula.recur⟩
