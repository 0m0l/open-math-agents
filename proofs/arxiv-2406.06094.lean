import OMAStatements.S_arxiv_2406_06094
import Mathlib

open Matrix in
theorem OMA.part1_2406 {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (U V : (Matrix ι ι ℤ)ˣ) (d : ι → ℤ) (last : ι)
    (h : U.val * A * V.val = diagonal d)
    (B' : Matrix ι ι ℤ) (n : ℤ) (hB : A * B' = n • (1 : Matrix ι ι ℤ)) : d last ∣ n := by
  have key : diagonal d * ((V⁻¹).val * B' * (U⁻¹).val) = n • (1 : Matrix ι ι ℤ) := by
    rw [← h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val (V⁻¹).val, V.mul_inv, Matrix.one_mul]
    rw [← Matrix.mul_assoc A B', hB, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, U.mul_inv]
  have e := congrFun (congrFun key last) last
  simp [Matrix.diagonal_mul] at e
  exact ⟨_, e.symm⟩

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06094.main := by
  intro ι _ _ A B U V d last hd hdiv h hAB
  refine ⟨fun B' n hB => OMA.part1_2406 A U V d last h B' n hB, ?_⟩
  intro p hp
  by_contra hcon
  push Not at hcon
  choose k v hv using hcon
  have hBe : ∀ i j, B i j = (p:ℤ) * v j (some i) := by
    intro i j
    have := congrFun (hv j) (some i)
    simpa [OMA.S_arxiv_2406_06094.dualColumn, OMA.S_arxiv_2406_06094.omittedDirection] using this
  set B' : Matrix ι ι ℤ := Matrix.of fun i j => v j (some i) with hB'
  have hBB : B = (p:ℤ) • B' := by
    ext i j; simp [hB', hBe]
  rw [hBB, Matrix.mul_smul] at hAB
  set m := (A * B') last last with hm
  have ent : ∀ i j, (p:ℤ) * (A * B') i j = d last * (1 : Matrix ι ι ℤ) i j := by
    intro i j
    have := congrFun (congrFun hAB i) j
    simpa using this
  have htm : d last = (p:ℤ) * m := by
    have := ent last last; simp at this; rw [hm]; linarith
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hAB' : A * B' = m • (1 : Matrix ι ι ℤ) := by
    ext i j
    have e := ent i j
    rw [htm, mul_assoc] at e
    have := mul_left_cancel₀ (ne_of_gt hp0) e
    rw [this]; simp
  have hdv := OMA.part1_2406 A U V d last h B' m hAB'
  have ht := hd last
  rw [htm] at hdv ht
  have hm0 : 0 < m := pos_of_mul_pos_right ht hp0.le
  have := Int.le_of_dvd hm0 hdv
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith
