import OMAStatements.S_mo_151069

theorem OMA.solution : type_of% @OMA.S_mo_151069.main := by
  intro G _ _ _ m hm s _ _ hs_cont hs_one
  have hs_const : ∀ g : G, s g = 1 := by
    have hclopen : IsClopen (s ⁻¹' {(1 : ℤˣ)}) :=
      (isClopen_discrete ({(1 : ℤˣ)} : Set ℤˣ)).preimage hs_cont
    have hne : (s ⁻¹' {(1 : ℤˣ)}).Nonempty := ⟨1, hs_one⟩
    have huniv : s ⁻¹' {(1 : ℤˣ)} = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    intro g
    have hg : g ∈ s ⁻¹' {(1 : ℤˣ)} := by
      rw [huniv]
      trivial
    exact hg
  have hex : ∃ A : Matrix.GeneralLinearGroup (Fin m) ℝ,
      Matrix.det (A : Matrix (Fin m) (Fin m) ℝ) = -1 := by
    let i0 : Fin m := ⟨0, hm⟩
    let d : Fin m → ℝ := fun i => if i = i0 then (-1 : ℝ) else 1
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d
    have hMM : M * M = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have hd : (fun i => d i * d i) = fun _ => (1 : ℝ) := by
        funext i
        dsimp [d]
        split_ifs <;> norm_num
      rw [hd, Matrix.diagonal_one]
    refine ⟨⟨M, M, hMM, hMM⟩, ?_⟩
    show Matrix.det M = -1
    rw [Matrix.det_diagonal]
    have hprod : (∏ i : Fin m, d i) = -1 := by
      dsimp [d]
      rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (-1 : ℝ))]
      simp
    exact hprod
  refine ⟨hs_const, hex, ?_⟩
  rintro ⟨ι, hι⟩
  rcases hex with ⟨A, hA⟩
  have hneg : Matrix.det (A : Matrix (Fin m) (Fin m) ℝ) < 0 := by
    rw [hA]
    norm_num
  have h1 : s (ι A) = 1 := hs_const (ι A)
  have h2 : s (ι A) = -1 := hι A hneg
  rw [h1] at h2
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  exact hne h2
