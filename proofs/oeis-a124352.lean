import OMAStatements.S_oeis_a124352
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
Credit: @yuanli19960805
Adapted from @futurum-dev's finite-state certificate:
https://github.com/lefttosolve2/open-math-agents/blob/239f3e932483ec673469451585b60d33df0201f6/proofs/oeis-a124352.lean
The key is to propagate just the kernel of a linear functional. A list
of solutions remains a solution under summation, so the same argument
handles both the transition and the initial distribution.
-/

namespace OMA.S_oeis_a124352

def bfs : ℕ → List State → List State → List State
  | n+1, d, s :: t => if s ∈ d then bfs n d t else bfs n (s :: d) (t ++ next2 s)
  | _, d, _ => d

def L := bfs 3000 [] initial

def A := L.map fun s => (next2 s).map L.idxOf

def V : ℕ → List ℤ
  | 0 => L.map closing
  | k+1 => A.map fun js => (js.map fun j => (V k).getD j 0).sum

theorem cl : ∀ s ∈ L, ∀ t ∈ next2 s, t ∈ L := by decide +kernel

theorem iL : ∀ s ∈ initial, s ∈ L := by decide +kernel

theorem gm {β} (f : State → β) (d : β) {s} (h : s ∈ L) : (L.map f).getD (L.idxOf s) d = f s := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf h]

theorem ss (xs : List State) (f) : sumStates xs f = (xs.map f).sum := by
  induction xs <;> simp [sumStates, *]

theorem cV (k) : ∀ s ∈ L, countFrom k s = (V k).getD (L.idxOf s) 0 := by
  induction k with
  | zero => exact fun s h => (gm closing 0 h).symm
  | succ k ih =>
    intro s h
    rw [V, A, List.map_map, gm _ _ h, countFrom, ss]
    simp only [Function.comp_apply, List.map_map]
    exact congrArg _ (List.map_congr_left fun t ht => ih t (cl s h t ht))

def R (f : ℕ → ℤ) :=
  f 0 - 5*f 1 + 6*f 2 + 4*f 3 - 7*f 4 - 5*f 5 + 5*f 6 + 3*f 7 - f 8 - f 9

theorem add (k) (xs : List State)
    (h : ∀ s ∈ xs, R (fun i => countFrom (k+(9-i)) s) = 0) :
    R (fun i => sumStates xs (countFrom (k+(9-i)))) = 0 := by
  induction xs with
  | nil => simp [R, sumStates]
  | cons s xs ih =>
    rw [List.forall_mem_cons] at h
    have p := h.1
    have q := ih h.2
    simp only [R, sumStates] at p q ⊢
    omega

theorem zero (k : ℕ) : ∀ s ∈ L, R (fun i => countFrom (k+1+(9-i)) s) = 0 := by
  induction k with
  | zero =>
    have b : ∀ s ∈ L, R (fun i => (V (1+(9-i))).getD (L.idxOf s) 0) = 0 := by decide +kernel
    intro s h
    simpa only [R, cV _ s h] using b s h
  | succ k ih =>
    intro s h
    exact add (k+1) (next2 s) fun t ht => ih t (cl s h t ht)

def start : List ℤ := [0,0,0,240,816,2400,6480,16660,41440,100836,241520,571692]

theorem av (n) (h : n < 12) : a n = start.getD n 0 := by
  have b : ∀ i < 12, 3 ≤ i → (initial.map fun s => (V (i-2)).getD (L.idxOf s) 0).sum =
      start.getD i 0 := by decide +kernel
  by_cases hn : n < 3
  · interval_cases n <;> rfl
  rw [← b n h (by omega), a, if_neg hn, ss]
  exact congrArg _ (List.map_congr_left fun s hs => cV _ s (iL s hs))

end OMA.S_oeis_a124352

open OMA.S_oeis_a124352 in
theorem OMA.solution : type_of% @OMA.S_oeis_a124352.main := by
  have H (n : ℕ) (h : 11 < n) : R (fun i => a (n-i)) = 0 := by
    obtain ⟨m,rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
    simpa (disch := omega) [R,a,if_neg,add_assoc] using
      OMA.S_oeis_a124352.add (m+1) initial (fun s hs => zero m s (iL s hs))
  refine ⟨?_, ?_, ?_⟩
  · intro n h
    have := H n h
    simp [R] at this
    omega
  · intro n
    by_cases h : n < 12
    · interval_cases n <;> simp [av, start, numerator]
    obtain ⟨m,rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
    simpa [numerator,R] using H (m+12) (by omega)
  · intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : n < 12
      · interval_cases n <;> simp [av, start]
      have := H n (by omega)
      have := ih (n-1) (by omega) (by omega)
      have := ih (n-2) (by omega) (by omega)
      have := ih (n-3) (by omega) (by omega)
      obtain ⟨m,rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
      simp [R] at *
      linarith
