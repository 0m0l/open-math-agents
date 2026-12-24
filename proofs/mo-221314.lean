import OMAStatements.S_mo_221314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221314.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro A _ B f p hc hdet
    have mono : ∀ x y n m, n ≤ m → f n x ≠ f n y → f m x ≠ f m y := by
      intro x y n m h hne
      induction h with
      | refl => exact hne
      | step _ ih =>
        intro e
        apply ih
        rw [← hc _ x, ← hc _ y, e]
    have h : ∀ z : A × A, ∃ n, z.1 ≠ z.2 → f n z.1 ≠ f n z.2 := by
      intro z
      by_cases hz : z.1 = z.2
      · exact ⟨0, fun h => absurd hz h⟩
      · by_contra hh
        apply hz
        apply hdet
        intro n
        by_contra hn
        exact hh ⟨n, fun _ => hn⟩
    choose g hg using h
    refine ⟨Finset.univ.sup g, fun n hn x y e => ?_⟩
    by_contra hxy
    exact mono x y (g (x, y)) n (le_trans (Finset.le_sup (Finset.mem_univ (x, y))) hn) (hg (x, y) hxy) e
  · intro A _ _ _ N
    refine ⟨fun n z => (if N ≤ n then z.1 else 0, 0), fun n a => (if N ≤ n then a else 0, 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      have step : ∀ n, N ≤ n → x n = ((x (n+1)).1, 0) := by
        intro n h
        have := hx n
        simp only [h, if_true] at this
        exact this.symm
      have h2 : ∀ n, N ≤ n → (x n).2 = 0 := fun n h => by rw [step n h]
      have const : ∀ n, N ≤ n → (x n).1 = (x N).1 := by
        intro n h
        induction h with
        | refl => rfl
        | step h ih =>
          rw [← ih]
          exact (congrArg Prod.fst (step _ h)).symm
      have key : ∀ n, x n = (if N ≤ n then (x N).1 else 0, 0) := by
        intro n
        by_cases h : N ≤ n
        · rw [if_pos h]
          exact Prod.ext (const n h) (h2 n h)
        · have := hx n
          simp only [h, if_false] at this
          rw [if_neg h]
          exact this.symm
      refine ⟨(x N).1, fun n => (key n).symm, ?_⟩
      intro b hb
      have := congrArg Prod.fst (hb N)
      simpa using this
    · intro n
      constructor
      · intro hi
        by_contra h
        obtain ⟨a, b, hab⟩ := exists_pair_ne A
        exact hab (hi (by simp [h]))
      · intro h a b e
        simpa [h] using congrArg Prod.fst e
    · intro n hs
      obtain ⟨a, b, hab⟩ := exists_pair_ne A
      obtain ⟨u, hu⟩ := hs (0, a)
      obtain ⟨v, hv⟩ := hs (0, b)
      have h1 := congrArg Prod.snd hu
      have h2 := congrArg Prod.snd hv
      simp at h1 h2
      exact hab (h1.symm.trans h2)
