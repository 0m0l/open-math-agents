import OMAStatements.S_arxiv_2606_16980
import Mathlib

namespace OMA.P260616980
open OMA.S_arxiv_2606_16980

def eu {n : ℕ} (i : Fin n) (σ : ℝ) (hσ : σ ^ 2 = 1) : UnitSphere n :=
  ⟨fun k => if k = i then σ else 0, by simp [hσ]⟩

end OMA.P260616980

open OMA.S_arxiv_2606_16980 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16980.main := by
  intro n hn r θ α s hr₀ hθ₀ hα₀ hθs hrs hαs a b c d hE
  have p1 : (1:ℝ) ^ 2 = 1 := by norm_num
  have m1 : (-1:ℝ) ^ 2 = 1 := by norm_num
  have key : ∀ (t : ℝ) (i j : Fin n) (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1),
      normalY (r t) (θ t) (α t) * (σ * a i) + normalZ (r t) (θ t) (α t) * (τ * b j) +
      c * normalT (r t) (α t) + mixedWeight n (r t) (θ t) * (σ * τ * d i j) = 0 := by
    intro t i j σ τ hσ hτ
    have := hE t (OMA.P260616980.eu i σ hσ) (OMA.P260616980.eu j τ hτ)
    simp only [OMA.P260616980.eu, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ite_mul, zero_mul, Finset.sum_ite_eq] at this
    convert this using 3 <;> ring
  -- values at time s
  have hθs1 := hθs.1
  have hθs2 : θ s < Real.pi / 2 := by linarith [hθs.2, Real.pi_pos]
  have hS : 0 < Real.sin (θ s) := Real.sin_pos_of_pos_of_lt_pi hθs1 (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos (θ s) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθs2⟩
  have hYs : normalY (r s) (θ s) (α s) = Real.sin (θ s) := by
    simp [normalY, hrs, hαs]
  have hZs : normalZ (r s) (θ s) (α s) = -Real.cos (θ s) := by
    simp [normalZ, hrs, hαs]
  have hTs : normalT (r s) (α s) = 0 := by simp [normalT, hαs]
  have hWs : 0 < mixedWeight n (r s) (θ s) := by
    unfold mixedWeight; rw [hrs, Real.sin_pi_div_two]; positivity
  have hab : ∀ i j, a i = 0 ∧ b j = 0 ∧ d i j = 0 := by
    intro i j
    have e1 := key s i j 1 1 p1 p1
    have e2 := key s i j (-1) 1 m1 p1
    have e3 := key s i j 1 (-1) p1 m1
    rw [hYs, hZs, hTs] at e1 e2 e3
    have ha : Real.sin (θ s) * a i = 0 := by linarith
    have hb : Real.cos (θ s) * b j = 0 := by linarith
    refine ⟨(mul_eq_zero.mp ha).resolve_left hS.ne', (mul_eq_zero.mp hb).resolve_left hC.ne', ?_⟩
    have hd : mixedWeight n (r s) (θ s) * d i j = 0 := by
      rw [(mul_eq_zero.mp ha).resolve_left hS.ne', (mul_eq_zero.mp hb).resolve_left hC.ne'] at e1
      linarith
    exact (mul_eq_zero.mp hd).resolve_left hWs.ne'
  have i0 : Fin n := ⟨0, by omega⟩
  refine ⟨funext fun i => (hab i i).1, funext fun j => (hab j j).2.1,
    ?_, funext fun i => funext fun j => (hab i j).2.2⟩
  have e0 := key 0 i0 i0 1 1 p1 p1
  rw [(hab i0 i0).1, (hab i0 i0).2.1, (hab i0 i0).2.2] at e0
  have hT0 : normalT (r 0) (α 0) = Real.sin (r 0) := by
    simp [normalT, hα₀]
  rw [hT0] at e0
  have hsr : 0 < Real.sin (r 0) := Real.sin_pos_of_pos_of_lt_pi hr₀.1 hr₀.2
  have : c * Real.sin (r 0) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_right hsr.ne'
