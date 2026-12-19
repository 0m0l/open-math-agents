import OMAStatements.S_mo_124475
import Mathlib

open OMA.S_mo_124475

namespace M124475

def lists (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range m).flatMap (fun x => (lists m k).map (fun l => x :: l))

theorem mem_lists (m : ℕ) : ∀ (k : ℕ) (a : List ℕ), a.length = k → (∀ x ∈ a, x < m) →
    a ∈ lists m k := by
  intro k
  induction k with
  | zero => intro a ha _; rw [List.length_eq_zero_iff] at ha; subst ha; simp [lists]
  | succ k ih =>
    intro a ha hlt
    cases a with
    | nil => simp at ha
    | cons x l =>
      simp only [lists, List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨x, hlt x (by simp), l, ih l (by simpa using ha) (fun y hy => hlt y (by simp [hy])), rfl⟩

def chk (n : ℕ) (pre : List ℕ) (k : ℕ) : Bool :=
  (lists n k).all (fun l => reform n (pre ++ l) == classical n (pre ++ l))

theorem c0 : chk 0 [] 0 = true := by decide +kernel
theorem c1 : chk 1 [] 1 = true := by decide +kernel
theorem c2 : chk 2 [] 2 = true := by decide +kernel
theorem c3 : chk 3 [] 3 = true := by decide +kernel
theorem c4 : chk 4 [] 4 = true := by decide +kernel
theorem c5 : chk 5 [] 5 = true := by decide +kernel
theorem c60 : chk 6 [0] 5 = true := by decide +kernel
theorem c61 : chk 6 [1] 5 = true := by decide +kernel
theorem c62 : chk 6 [2] 5 = true := by decide +kernel
theorem c63 : chk 6 [3] 5 = true := by decide +kernel
theorem c64 : chk 6 [4] 5 = true := by decide +kernel
theorem c65 : chk 6 [5] 5 = true := by decide +kernel

theorem use (n : ℕ) (pre : List ℕ) (k : ℕ) (h : chk n pre k = true) (l : List ℕ)
    (hl : l.length = k) (hlt : ∀ x ∈ l, x < n) : reform n (pre ++ l) = classical n (pre ++ l) := by
  unfold chk at h
  rw [List.all_eq_true] at h
  exact beq_iff_eq.mp (h l (mem_lists n k l hl hlt))

end M124475

open M124475

theorem OMA.solution : type_of% @OMA.S_mo_124475.main := by
  intro n hn a hlen hlt
  interval_cases n
  · simpa using use 0 [] 0 c0 a hlen hlt
  · simpa using use 1 [] 1 c1 a hlen hlt
  · simpa using use 2 [] 2 c2 a hlen hlt
  · simpa using use 3 [] 3 c3 a hlen hlt
  · simpa using use 4 [] 4 c4 a hlen hlt
  · simpa using use 5 [] 5 c5 a hlen hlt
  · cases a with
    | nil => simp at hlen
    | cons x l =>
      have hx : x < 6 := hlt x (by simp)
      have hl : l.length = 5 := by simpa using hlen
      have hlt' : ∀ y ∈ l, y < 6 := fun y hy => hlt y (by simp [hy])
      interval_cases x
      · exact use 6 [0] 5 c60 l hl hlt'
      · exact use 6 [1] 5 c61 l hl hlt'
      · exact use 6 [2] 5 c62 l hl hlt'
      · exact use 6 [3] 5 c63 l hl hlt'
      · exact use 6 [4] 5 c64 l hl hlt'
      · exact use 6 [5] 5 c65 l hl hlt'
