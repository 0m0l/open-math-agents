import OMAStatements.S_mo_187525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, hc, hd, H⟩ := h 1 one_pos
  obtain ⟨A, k, hk, hA, hB⟩ := H 1 one_pos
  have hn : ⌊Real.rpow 2 (Real.rpow (Real.logb 2 ((1:ℕ) : ℝ)) c)⌋₊ = 1 := by
    have h0 : Real.rpow (Real.logb 2 ((1:ℕ) : ℝ)) c = 0 := by
      rw [Nat.cast_one, Real.logb_one]
      exact Real.zero_rpow hc.ne'
    rw [h0]
    have h1 : Real.rpow 2 0 = 1 := Real.rpow_zero 2
    rw [h1]
    exact Nat.floor_one
  have key : ∀ b : Bool, OMA.S_mo_187525.HasMonochromaticPartition (fun _ _ : Fin 1 => b) 1 := by
    intro b
    refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => b, ?_, ?_, ?_⟩
    · intro r; exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
    · intro i j
      exact ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun r _ => Subsingleton.elim _ _⟩
    · intro r i j _ _; rfl
  obtain ⟨r1, c1, -, -, h1⟩ := hB _ (key true)
  obtain ⟨r2, c2, -, -, h2⟩ := hB _ (key false)
  have e1 : r1 0 = r2 0 := by
    apply Fin.ext
    have a1 := (r1 0).2
    have a2 := (r2 0).2
    simp only [hn] at a1 a2
    omega
  have e2 : c1 0 = c2 0 := by
    apply Fin.ext
    have a1 := (c1 0).2
    have a2 := (c2 0).2
    simp only [hn] at a1 a2
    omega
  have x1 := h1 0 0
  have x2 := h2 0 0
  rw [e1, e2] at x1
  rw [x1] at x2
  exact Bool.noConfusion x2
