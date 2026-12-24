import OMAStatements.S_mo_187525

open OMA.S_mo_187525 in
theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro H
  obtain ⟨c, d, hc, hd, h⟩ := H 1 one_pos
  obtain ⟨A, k, hk, hpart, hocc⟩ := h 1 one_pos
  have h1 : Real.rpow ((1:ℕ):ℝ) d = 1 := by
    rw [Nat.cast_one]; exact Real.one_rpow d
  have hk1 : k = 1 := by
    rw [h1] at hk; exact_mod_cast hk
  subst hk1
  have const : ∀ b : Bool, HasMonochromaticPartition (fun (_ : Fin 1) (_ : Fin 1) => b) 1 := by
    intro b
    refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => b, ?_, ?_, ?_⟩
    · intro r; simp
    · intro i j
      exact ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun r _ => Subsingleton.elim _ _⟩
    · intros; rfl
  obtain ⟨rows, cols, color, hne, huniq, hcol⟩ := hpart
  have key : ∀ i j, A i j = color 0 := by
    intro i j
    obtain ⟨r, ⟨hi, hj⟩, _⟩ := huniq i j
    have : r = 0 := Subsingleton.elim _ _
    subst this
    exact hcol _ _ _ hi hj
  obtain ⟨r1, c1, -, -, e1⟩ := hocc _ (const true)
  obtain ⟨r2, c2, -, -, e2⟩ := hocc _ (const false)
  have a : color 0 = true := (key _ _).symm.trans (e1 0 0)
  have b : color 0 = false := (key _ _).symm.trans (e2 0 0)
  rw [a] at b
  exact Bool.noConfusion b
