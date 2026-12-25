import OMAStatements.S_mo_478194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_478194.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ detH
    have hsurj : Function.Surjective detH := fun u ↦ by
      let M : Matrix (Fin 2) (Fin 2) K := !![(u : K), 0; 0, 1]
      let Mi : Matrix (Fin 2) (Fin 2) K := !![(↑u⁻¹ : K), 0; 0, 1]
      have h1 : M * Mi = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : Mi * M = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_two]
      refine ⟨⟨M, Mi, h1, h2⟩, Units.ext ?_⟩
      change M.det = (u : K)
      rw [Matrix.det_fin_two]; simp [M]
    exact ⟨hsurj, ⟨QuotientGroup.quotientKerEquivOfSurjective detH hsurj⟩⟩
  · intro K _ c
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact sq_eq_one_iff
  · intro G _ c h1l h1r hcoc mul
    have hcinv : ∀ g : G, c g g⁻¹ = c g⁻¹ g := fun g ↦ by
      have h := hcoc g g⁻¹ g
      rw [mul_inv_cancel, inv_mul_cancel, h1l, h1r, add_zero, add_zero] at h
      exact h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨g, ε⟩ ⟨h, δ⟩ ⟨k, ζ⟩
      dsimp only [mul]
      refine Prod.ext (mul_assoc g h k) ?_
      have hc := hcoc g h k
      calc ε + δ + c g h + ζ + c (g * h) k
          = ε + δ + ζ + (c g h + c (g * h) k) := by abel
        _ = ε + δ + ζ + (c h k + c g (h * k)) := by rw [hc]
        _ = ε + (δ + ζ + c h k) + c g (h * k) := by abel
    · rintro ⟨g, ε⟩; dsimp only [mul]
      exact ⟨Prod.ext (one_mul g) (by rw [h1l]; abel), Prod.ext (mul_one g) (by rw [h1r]; abel)⟩
    · rintro ⟨g, ε⟩
      refine ⟨(g⁻¹, -ε - c g g⁻¹), ?_, ?_⟩
      · dsimp only [mul]; exact Prod.ext (mul_inv_cancel g) (by abel)
      · dsimp only [mul]; exact Prod.ext (inv_mul_cancel g) (by rw [← hcinv g]; abel)
    · rintro ε ⟨g, δ⟩; dsimp only [mul]
      exact Prod.ext (by rw [one_mul, mul_one]) (by rw [h1l, h1r]; abel)
  · intro K _ M
    constructor
    · intro h
      have hd := h !![1, 0; 0, 0]
      have h01 : M 0 1 = 0 := by
        have := congrFun (congrFun hd 0) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this.symm
      have h10 : M 1 0 = 0 := by
        have := congrFun (congrFun hd 1) 0
        simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
      have hs := h !![0, 1; 1, 0]
      have h00 : M 0 0 = M 1 1 := by
        have := congrFun (congrFun hs 0) 1
        simpa [Matrix.mul_apply, Fin.sum_univ_two, h01] using this
      refine ⟨M 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
    · rintro ⟨c, rfl⟩ A; simp
