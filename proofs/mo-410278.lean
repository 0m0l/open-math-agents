import OMAStatements.S_mo_410278

/-!
# A four-index counterexample to Conjecture A

Question by Malkoun at https://mathoverflow.net/questions/410278.
Lean statement credited to Sudharsan Rajendiran.

Use only finite points on the real line. The first two rows of off-diagonal
roots are permutations of the same triple (0, 1, 2). Their polynomials
therefore coincide, forcing two identical columns in the determinant.
Every opposite pair is distinct. Since all points are real, the cross-ratio
signs are determined by integer products of numerators and denominators.

This refutes the proposed bound on the enlarged set of families. It does
not settle the bound for directions obtained from spatial configurations.
-/

open OMA.S_mo_410278

private def a : Fin 4 → Fin 4 → ℤ :=
  !![0, 0, 1, 2; 1, 0, 2, 0; 0, 0, 0, 0; 1, 1, 1, 0]

private def z (i j : Fin 4) : ℂ × ℂ := (a i j, 1)

private def d (i j k l : Fin 4) : ℤ := a i j - a k l

private lemma bracket (i j k l : Fin 4) :
    br (z i j) (z k l) = (d i j k l : ℂ) := by simp [br, z, d]

private lemma signs (x y : ℤ) :
    ((x : ℂ) / y).im = 0 ∧
    (0 ≤ x * y → 0 ≤ ((x : ℂ) / y).re) ∧
    (x * y ≤ 0 → ((x : ℂ) / y).re ≤ 0) := by
  simp only [Complex.div_re, Complex.div_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, mul_zero, zero_div, zero_sub, neg_zero, add_zero]
  refine ⟨True.intro, fun h => ?_, fun h => ?_⟩
  · exact div_nonneg (by exact_mod_cast h) (Complex.normSq_nonneg _)
  · exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (Complex.normSq_nonneg _)

private lemma csign : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    0 ≤ (d k i i j * d j i i k) * (d j i i j * d k i i k) := by decide +kernel

private lemma hsign : ∀ i j k : Fin 4, i < j → j < k →
    (d i k j k * d j i k i * d k j i j) *
      (d k j j k * d i k k i * d j i i j) ≤ 0 := by decide +kernel

private lemma admissible : InZ z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j _ h
    have := congrArg Prod.snd h
    simp [z] at this
  · intro i j h
    rw [bracket]
    have hd : ∀ i j : Fin 4, i ≠ j → d i j j i ≠ 0 := by decide +kernel
    exact_mod_cast hd i j h
  · intro i j k ij ik jk
    simp only [crossC, bracket, ← Int.cast_mul]
    refine ⟨(signs _ _).1, (signs _ _).2.1 ?_⟩
    exact csign i j k ij ik jk
  · intro i j k ij jk
    simp only [crossH, bracket, ← Int.cast_mul]
    refine ⟨(signs _ _).1, (signs _ _).2.2 ?_⟩
    exact hsign i j k ij jk

private lemma rows : pPoly z 0 = pPoly z 1 := by
  have e0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have e1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  simp [pPoly, e0, e1, z, a, mul_comm, mul_left_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410278.main) := by
  intro h
  have hz : InZ z := admissible
  have hd : Dval z = 0 := by
    unfold Dval
    rw [Matrix.det_zero_of_column_eq (by decide : (0 : Fin 4) ≠ 1)
      (fun k => by simp [rows]), zero_div]
  have := h 4 (by decide) z hz
  norm_num [hd] at this
