import OMAStatements.S_mo_209979
import Mathlib

open OMA.S_mo_209979

theorem OMA.solution : type_of% @OMA.S_mo_209979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Hodge-Tate weights of Sym^r, self-duality under V^*(w) ≅ V
    intro k r m w
    refine ⟨by ring, ?_, ?_, ?_, fun t ↦ by ring⟩
    · rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        have hw : (0 : ℤ) < w := by dsimp only [w]; omega
        have : (a : ℤ) = (b : ℤ) := mul_right_cancel₀ hw.ne' h
        exact_mod_cast this), Finset.card_range]
    · have htri : 2 * ∑ i ∈ Finset.range (r + 1), i = r * (r + 1) := by
        induction r with
        | zero => simp
        | succ r ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have htriZ : (2 : ℤ) * ∑ i ∈ Finset.range (r + 1), (i : ℤ) = ((r * (r + 1) : ℕ) : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast htri
      rw [← Finset.sum_mul]
      exact (Int.eq_ediv_of_mul_eq_left (by norm_num) (by linear_combination w * htriZ))
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
      rcases ht with rfl | rfl
      · right; ring
      · left; ring
  · -- 2. Upper-triangular homomorphism <=> multiplicative diag + 1-cocycle law
    intro R _ G _ α β c
    constructor
    · intro h g h'
      have hgh := h g h'
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hgh
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) hgh
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) hgh
      simp only [upper2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11 h01
      exact ⟨by linear_combination -h00, by linear_combination -h11, by linear_combination -h01⟩
    · intro h g h'
      obtain ⟨ha, hb, hc⟩ := h g h'
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [upper2, ha, hb, hc]
  · -- 3. Coboundary splitting criterion
    intro R _ α β c b
    constructor
    · intro h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) h
      simp only [upper2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      linear_combination h01
    · intro hc
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [upper2, Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring
  · -- 4. Newton vs Hodge polygon admissibility
    intro k va vb hva hvb hsum
    constructor
    · intro hmin
      rcases min_cases va vb with ⟨heq, _⟩ | ⟨heq, _⟩
      · left; rw [heq] at hmin; exact ⟨hmin, by linarith⟩
      · right; rw [heq] at hmin; exact ⟨hmin, by linarith⟩
    · intro hpos
      refine ⟨hpos, ?_⟩
      have h1 : min va vb ≤ va := min_le_left va vb
      have h2 : min va vb ≤ vb := min_le_right va vb
      linarith
