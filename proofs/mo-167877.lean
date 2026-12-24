import OMAStatements.S_mo_167877
import Mathlib

open OMA.S_mo_167877

theorem OMA.solution : type_of% @OMA.S_mo_167877.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ a b ⟨t₁, x₁, y₁, z₁⟩ ⟨t₂, x₂, y₂, z₂⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [nrd, qmul]; ring
    · dsimp only [nrd, qmul, qconj]; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
    · dsimp only [nrd, qmul, qconj]; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> ring
  · intro K _ a b ⟨t, x, y, z⟩ hne
    set N := nrd a b (t, x, y, z)
    refine ⟨(N⁻¹ * t, -(N⁻¹ * x), -(N⁻¹ * y), -(N⁻¹ * z)), ?_, ?_⟩
    · dsimp only [qmul, nrd, N] at hne ⊢
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (try field_simp [hne]; ring)
    · dsimp only [qmul, nrd, N] at hne ⊢
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (try field_simp [hne]; ring)
  · intro K _ h2 φ
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro ⟨t₁, x₁, y₁, z₁⟩ ⟨t₂, x₂, y₂, z₂⟩ heq
      have h00 := congrFun (congrFun heq 0) 0
      have h01 := congrFun (congrFun heq 0) 1
      have h10 := congrFun (congrFun heq 1) 0
      have h11 := congrFun (congrFun heq 1) 1
      simp [φ] at h00 h01 h10 h11
      have ht : t₁ = t₂ := mul_left_cancel₀ h2 (by linear_combination h00 + h11)
      have hx : x₁ = x₂ := mul_left_cancel₀ h2 (by linear_combination h00 - h11)
      have hy : y₁ = y₂ := mul_left_cancel₀ h2 (by linear_combination h01 + h10)
      have hz : z₁ = z₂ := mul_left_cancel₀ h2 (by linear_combination h01 - h10)
      rw [ht, hx, hy, hz]
    · intro M
      refine ⟨((M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, (M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> (dsimp only [φ]; simp; field_simp [h2]; ring)
    · rintro ⟨t₁, x₁, y₁, z₁⟩ ⟨t₂, x₂, y₂, z₂⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (dsimp only [φ, qmul]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    · rintro ⟨t, x, y, z⟩
      dsimp only [φ, nrd]; rw [Matrix.det_fin_two]; simp; ring
    · refine ⟨fun h ↦ ?_, by dsimp only [nrd]; ring⟩
      have := congrArg Prod.fst h
      exact one_ne_zero this
  · rintro ⟨t, x, y, z⟩
    constructor
    · intro h
      dsimp only [nrd] at h
      have hsum : t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 0 := by linarith
      have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hx : x = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hy : y = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      have hz : z = 0 := by nlinarith [sq_nonneg t, sq_nonneg x, sq_nonneg y, sq_nonneg z]
      rw [ht, hx, hy, hz]
    · intro h; rw [h]; dsimp only [nrd]; ring
