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
      if_true, ite_mul, zero_mul] at this
    convert this using 3 <;> ring
  -- values at time s
  have hS : 0 < Real.sin (θ s) := Real.sin_pos_of_pos_of_lt_pi hθs.1 (by linarith [hθs.2, Real.pi_pos])
  have hC : 0 < Real.cos (θ s) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθs.1, Real.pi_pos], by linarith [hθs.2, Real.pi_pos]⟩
  have hYs : normalY (r s) (θ s) (α s) = Real.sin (θ s) := by simp [normalY, hrs, hαs]
  have hZs : normalZ (r s) (θ s) (α s) = -Real.cos (θ s) := by simp [normalZ, hrs, hαs]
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
    have ha0 := (mul_eq_zero.mp ha).resolve_left hS.ne'
    have hb0 := (mul_eq_zero.mp hb).resolve_left hC.ne'
    refine ⟨ha0, hb0, ?_⟩
    exact (mul_eq_zero.mp (by
      rw [ha0, hb0] at e1
      linarith : mixedWeight n (r s) (θ s) * d i j = 0)).resolve_left hWs.ne'
  have i0 : Fin n := ⟨0, by omega⟩
  refine ⟨funext fun i => (hab i i).1, funext fun j => (hab j j).2.1,
    ?_, funext fun i => funext fun j => (hab i j).2.2⟩
  have e0 := key 0 i0 i0 1 1 p1 p1
  rw [(hab i0 i0).1, (hab i0 i0).2.1, (hab i0 i0).2.2] at e0
  rw [show normalT (r 0) (α 0) = Real.sin (r 0) by simp [normalT, hα₀]] at e0
  exact (mul_eq_zero.mp (by linarith : c * Real.sin (r 0) = 0)).resolve_right
    (Real.sin_pos_of_pos_of_lt_pi hr₀.1 hr₀.2).ne'
