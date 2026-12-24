import OMAStatements.S_arxiv_2209_05389
import Mathlib

open OMA.S_arxiv_2209_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs _ hq hc _ hB _ _ e p
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : 0 < q := lt_trans (by positivity) hq
  have hd := sub_pos.mpr hc
  have ht : 4*s / N < q-2 := by linarith
  have hk : 0 < kexp N s q := div_pos (sub_pos.mpr ((div_lt_iff₀ hn).mp ht)) hd
  have p' := p
  field_simp [ne_of_gt hq'] at p'
  have h1 : s*A = B + (q-2)/(2*q)*(N:ℝ)*D := by
    field_simp [ne_of_gt hq']
    linear_combination (N:ℝ)*q*e - p'
  have h2 : 2*(1+s)*B-2*s*lam*C = (2*(N:ℝ)/q-((N:ℝ)-2*s))*D := by
    field_simp [ne_of_gt hq']
    linear_combination p' - ((N:ℝ)-2*s)*q*e
  have he : Φ lam q A B C D = (1+s)/(2*s)*(1+kexp N s q)*B - (1+kexp N s q)*lam/2*C := by
    calc
      _ = ((q-2)/(2*q))*D := by
        unfold Φ
        rw [e]
        field_simp [ne_of_gt hq']
        <;> ring
      _ = (1+kexp N s q)/(4*s)*((2*(N:ℝ)/q-((N:ℝ)-2*s))*D) := by
        unfold kexp
        field_simp [ne_of_gt hd, ne_of_gt hs, ne_of_gt hq']
        <;> ring
        simp [kexp, h2, h1, p', p, e] at *; field_simp
        grind
      _ = _ := by rw [← h2]; ring_nf <;> field_simp [ne_of_gt hs] <;> ring
  refine ⟨h1,h2,hk,he,?_⟩
  rw [he]
  have hh : 0 ≤ (1+s)/(2*s)*(1+kexp N s q)*B := by positivity
  linarith
