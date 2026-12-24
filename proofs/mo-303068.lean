import OMAStatements.S_mo_303068

private lemma pderiv_rename_of_notMem {k : Type} [CommRing k] {σ τ : Type}
    (emb : σ → τ) (i : τ) (hi : ∀ j : σ, emb j ≠ i) (f : MvPolynomial σ k) :
    MvPolynomial.pderiv i (MvPolynomial.rename emb f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp,
      MvPolynomial.pderiv_X_of_ne (hi j)]

theorem OMA.solution : type_of% @OMA.S_mo_303068.main := by
  intro k _ f p
  dsimp only
  set emb : Fin 2 → Fin 4 := Fin.natAdd 2
  set F : MvPolynomial (Fin 4) k :=
    MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.rename emb f
  have hemb_inj : Function.Injective emb := fun a b h => by
    ext
    have hval := congrArg Fin.val h
    simp [emb] at hval
    exact hval
  have hp0 : MvPolynomial.pderiv (0 : Fin 4) F = MvPolynomial.X 1 := by
    have h0 : ∀ j : Fin 2, emb j ≠ 0 := fun j h => by
      have := congrArg Fin.val h; simp [emb] at this
    simp [F, map_add, Derivation.leibniz, pderiv_rename_of_notMem emb 0 h0]
  have hp1 : MvPolynomial.pderiv (1 : Fin 4) F = MvPolynomial.X 0 := by
    have h1 : ∀ j : Fin 2, emb j ≠ 1 := fun j h => by
      have := congrArg Fin.val h; simp [emb] at this
    simp [F, map_add, Derivation.leibniz, pderiv_rename_of_notMem emb 1 h1]
  have hp_emb : ∀ j : Fin 2,
      MvPolynomial.pderiv (emb j) F = MvPolynomial.rename emb (MvPolynomial.pderiv j f) := by
    intro j
    have hj0 : (0 : Fin 4) ≠ emb j := fun h => by
      have := congrArg Fin.val h; simp [emb] at this
    have hj1 : (1 : Fin 4) ≠ emb j := fun h => by
      have := congrArg Fin.val h; simp [emb] at this
    simp only [F, map_add, Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hj0,
      MvPolynomial.pderiv_X_of_ne hj1, smul_zero, add_zero, zero_add]
    exact MvPolynomial.pderiv_rename hemb_inj j f
  constructor
  · rintro ⟨hF, hderiv⟩
    have hy : p 1 = 0 := by
      have h := hderiv 0
      rw [hp0, MvPolynomial.eval_X] at h
      exact h
    have hx : p 0 = 0 := by
      have h := hderiv 1
      rw [hp1, MvPolynomial.eval_X] at h
      exact h
    refine ⟨hx, hy, ?_, ?_⟩
    · simp only [F, map_add, map_mul, MvPolynomial.eval_X, hx, hy, mul_zero, zero_add,
        MvPolynomial.eval_rename] at hF
      exact hF
    · intro j
      have h := hderiv (emb j)
      rw [hp_emb j, MvPolynomial.eval_rename] at h
      exact h
  · rintro ⟨hx, hy, hf, hfd⟩
    constructor
    · simp only [F, map_add, map_mul, MvPolynomial.eval_X, hx, hy, mul_zero, zero_add,
        MvPolynomial.eval_rename]
      exact hf
    · intro i
      fin_cases i
      · change MvPolynomial.eval p (MvPolynomial.pderiv (0 : Fin 4) F) = 0
        rw [hp0, MvPolynomial.eval_X]; exact hy
      · change MvPolynomial.eval p (MvPolynomial.pderiv (1 : Fin 4) F) = 0
        rw [hp1, MvPolynomial.eval_X]; exact hx
      · change MvPolynomial.eval p (MvPolynomial.pderiv (emb 0) F) = 0
        rw [hp_emb 0, MvPolynomial.eval_rename]; exact hfd 0
      · change MvPolynomial.eval p (MvPolynomial.pderiv (emb 1) F) = 0
        rw [hp_emb 1, MvPolynomial.eval_rename]; exact hfd 1
