import OMAStatements.S_arxiv_2606_16980
import Mathlib

namespace EndpointProof
open OMA.S_arxiv_2606_16980

def basis {n : ℕ} (i : Fin n) (u : ℝ) (hu : u^2 = 1) : UnitSphere n :=
  ⟨fun k => if k = i then u else 0, by simp [hu]⟩

 theorem sample {n : ℕ} (a b : Fin n → ℝ) (d : Fin n → Fin n → ℝ)
    (A B C W : ℝ)
    (h : ∀ y z : UnitSphere n,
      A * (∑ k, a k * y.1 k) + B * (∑ k, b k * z.1 k) + C +
      W * (∑ k, ∑ l, d k l * y.1 k * z.1 l) = 0)
    (i j : Fin n) : A * a i = 0 ∧ B * b j = 0 ∧ W * d i j = 0 := by
  have hpp := h (basis i 1 (by norm_num)) (basis j 1 (by norm_num))
  have hpm := h (basis i 1 (by norm_num)) (basis j (-1) (by norm_num))
  have hmp := h (basis i (-1) (by norm_num)) (basis j 1 (by norm_num))
  have hmm := h (basis i (-1) (by norm_num)) (basis j (-1) (by norm_num))
  simp [basis, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq] at hpp hpm hmp hmm
  constructor
  · linarith
  constructor <;> linarith
end EndpointProof

open OMA.S_arxiv_2606_16980 EndpointProof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_16980.main := by
  classical
  intro n hn r θ α s hr₀ hθ₀ hα₀ hθs hrs hαs a b c d h
  have hs : 0 < Real.sin (θ s) := Real.sin_pos_of_pos_of_lt_pi hθs.1 (by linarith [hθs.2, Real.pi_pos])
  have hc : 0 < Real.cos (θ s) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθs.1, Real.pi_pos], by linarith [hθs.2, Real.pi_pos]⟩
  have hw : mixedWeight n (r s) (θ s) ≠ 0 := by
    simp only [mixedWeight, hrs, Real.sin_pi_div_two, inv_one, one_pow, one_mul]
    exact pow_ne_zero _ (mul_ne_zero (inv_ne_zero (ne_of_gt hc)) (inv_ne_zero (ne_of_gt hs)))
  have he (i j : Fin n) := sample a b d _ _ _ _ (h s) i j
  have ha : a = 0 := by
    funext i
    have hh := (he i i).1
    simpa [normalY, hαs, ne_of_gt hs] using hh
  have hb : b = 0 := by
    funext i
    have hh := (he i i).2.1
    simpa [normalZ, hαs, ne_of_gt hc] using hh
  have hd : d = 0 := by
    funext i j
    exact (mul_eq_zero.mp (he i j).2.2).resolve_left hw
  have hcz : c = 0 := by
    let i : Fin n := ⟨0, by omega⟩
    have hh := h 0 (basis i 1 (by norm_num)) (basis i 1 (by norm_num))
    have hr : Real.sin (r 0) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hr₀.1 hr₀.2)
    simpa [ha, hb, hd, normalT, hα₀, hr] using hh
  exact ⟨ha, hb, hcz, hd⟩
