import OMAStatements.S_mo_221314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221314.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro A _ B f p hp hj
    have key : ∀ q : A × A, ∃ n, f n q.1 = f n q.2 → q.1 = q.2 := by
      intro q
      by_contra h
      push_neg at h
      exact (h 0).2 (hj _ _ fun n => (h n).1)
    choose g hg using key
    have down : ∀ x y m n, m ≤ n → f n x = f n y → f m x = f m y := by
      intro x y m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact id
      | succ n _ ih =>
        intro h
        apply ih
        rw [← hp n x, ← hp n y, h]
    refine ⟨Finset.univ.sup g, fun n hn x y hxy => ?_⟩
    exact hg (x, y) (down x y _ n (le_trans (Finset.le_sup (Finset.mem_univ (x, y))) hn) hxy)
  · intro A _ _ _ N
    obtain ⟨c, hc⟩ := exists_ne (0 : A)
    refine ⟨fun n x => if N ≤ n then (x.1, 0) else 0,
      fun n a => if N ≤ n then (a, 0) else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n x y
      by_cases h : N ≤ n <;> simp [h]
    · intro n x y
      by_cases h : N ≤ n <;> simp [h]
    · intro a n
      by_cases h : N ≤ n
      · have h' : N ≤ n + 1 := by omega
        simp [h, h']
      · simp [h]
    · intro x hx
      have hx' : ∀ n, (if N ≤ n then ((x (n+1)).1, (0 : A)) else 0) = x n := hx
      have h1 : ∀ n, N ≤ n → (x n).1 = (x N).1 := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => rfl
        | succ n hn ih =>
          have := hx' n
          rw [if_pos hn] at this
          rw [← ih, ← this]
      refine ⟨(x N).1, ?_, ?_⟩
      · intro n
        have := hx' n
        by_cases h : N ≤ n
        · rw [if_pos h] at this
          simp only [if_pos h]
          rw [← this, h1 (n+1) (by omega)]
        · rw [if_neg h] at this
          simp only [if_neg h]
          exact this
      · intro b hb
        have := hb N
        simp only [le_refl, if_true] at this
        rw [← this]
    · intro n
      constructor
      · intro hi
        by_contra h
        exact hc (hi (by simp [h]))
      · intro h a b hab
        simpa [h] using hab
    · intro n hs
      obtain ⟨a, ha⟩ := hs (0, c)
      by_cases h : N ≤ n
      · simp only [if_pos h] at ha
        exact hc (congrArg Prod.snd ha).symm
      · simp only [if_neg h] at ha
        exact hc (congrArg Prod.snd ha).symm
