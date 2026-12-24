import OMAStatements.S_mo_284479

open OMA.S_mo_284479
open scoped MatrixGroups

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284479.main) := by
  classical
  intro H
  let d : Fin 2 → ℕ := fun _ => 2
  obtain ⟨S, hS, hbij⟩ := H 2 d (by omega) (by intro b; change 0 < 2; omega)
    ⟨0, by change 2 ≤ 2; omega⟩
  let N : BlockMatrix d := chainRepresentative d
  let f : BlockIndex d → ℂ := fun i => if i.2.val = 0 then 1 else -1
  have hf : ∀ i, f i * f i = 1 := by
    intro i
    dsimp [f]
    split_ifs <;> norm_num
  have hsq : Matrix.diagonal f * Matrix.diagonal f = (1 : BlockMatrix d) := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [hf, Matrix.diagonal_one]
  let t : GL (BlockIndex d) ℂ := ⟨Matrix.diagonal f, Matrix.diagonal f, hsq, hsq⟩
  have hcomm : t.val * N = N * t.val := by
    ext i j
    change (Matrix.diagonal f * N) i j = (N * Matrix.diagonal f) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    change f i * (if j.1.val + 1 = i.1.val ∧ i.2.val = j.2.val then 1 else 0) =
      (if j.1.val + 1 = i.1.val ∧ i.2.val = j.2.val then 1 else 0) * f j
    split_ifs with h
    · simp only [mul_one, one_mul]
      dsimp only [f]
      rw [h.2]
    · simp
  have hfix : t.val * N * t⁻¹.val = N := by
    rw [hcomm, mul_assoc, Units.mul_inv, mul_one]
  have hne : Matrix.ProjGenLinGroup.mk t ≠ 1 := by
    intro h
    have he : Matrix.ProjGenLinGroup.mk (1 : GL (BlockIndex d) ℂ) =
        Matrix.ProjGenLinGroup.mk t := by rw [map_one, h]
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
    rw [one_mul] at hu
    let i : BlockIndex d := ⟨0, 0⟩
    let j : BlockIndex d := ⟨0, 1⟩
    have hi := congrArg (fun a : GL (BlockIndex d) ℂ => a.val i i) hu
    have hj := congrArg (fun a : GL (BlockIndex d) ℂ => a.val j j) hu
    change (Matrix.scalar (BlockIndex d) (u : ℂ)) i i = Matrix.diagonal f i i at hi
    change (Matrix.scalar (BlockIndex d) (u : ℂ)) j j = Matrix.diagonal f j j at hj
    simp [Matrix.scalar, f, i, d] at hi
    simp [Matrix.scalar, f, j, d] at hj
    rw [hi] at hj
    norm_num at hj
  have hN : N ∈ Domain d := by
    refine ⟨0, by simp, ?_, 1, ?_, ?_⟩
    · intro i j hij
      rfl
    · intro i j hij
      exact Matrix.one_apply_ne (fun h => hij (congrArg Sigma.fst h))
    · simp [N, matrixConjugation]
  obtain ⟨⟨g, x⟩, hg, hx⟩ := hbij.surjOn hN
  have hgP : g ∈ ParabolicPoints d := hg.1
  have hxS : x ∈ (S : Set (BlockMatrix d)) := hg.2
  obtain ⟨a, ha, hau⟩ := hgP
  subst g
  change matrixConjugation a x = N at hx
  have hta : UpperBlocks (t * a).val := by
    intro i j hij
    change (Matrix.diagonal f * a.val) i j = 0
    rw [Matrix.diagonal_mul, hau i j hij, mul_zero]
  have htP : Matrix.ProjGenLinGroup.mk (t * a) ∈ ParabolicPoints d :=
    ⟨t * a, rfl, hta⟩
  have htx : adjoint (Matrix.ProjGenLinGroup.mk (t * a)) x = N := by
    change matrixConjugation (t * a) x = N
    simp only [matrixConjugation, mul_inv_rev, Units.val_mul]
    calc
      t.val * a.val * x * (a⁻¹.val * t⁻¹.val) =
          t.val * (a.val * x * a⁻¹.val) * t⁻¹.val := by simp only [mul_assoc]
      _ = N := by
        change t.val * matrixConjugation a x * t⁻¹.val = N
        rw [hx, hfix]
  have heq : (Matrix.ProjGenLinGroup.mk (t * a), x) =
      (Matrix.ProjGenLinGroup.mk a, x) :=
    hbij.injOn (Set.mem_prod.mpr ⟨htP, hxS⟩)
      (Set.mem_prod.mpr ⟨⟨a, rfl, hau⟩, hxS⟩) (htx.trans hx.symm)
  have heq' := congrArg Prod.fst heq
  change Matrix.ProjGenLinGroup.mk (t * a) = Matrix.ProjGenLinGroup.mk a at heq'
  rw [map_mul] at heq'
  exact hne (mul_right_cancel (heq'.trans (one_mul _).symm))
