import OMAStatements.S_arxiv_2310_02603
import Mathlib

/-!
Proof of arxiv-2310.02603 (the limiting degree distribution `p_k`). With `c = 2 + δ/m > 1`,
`Γ(x + 1) = x Γ(x)` gives `p_m = c / (m + δ + c)` and
`(k + 2 + δ + δ/m) p_k = (k - 1 + δ) p_{k-1}`, which is the stated recursion. With
`q_k = (k + δ) p_k` this reads `c p_k = q_{k-1} - q_k` and `c p_m = c - q_m`, so
`c ∑_{j ≤ J} p_{m+j} = c - q_{m+J}`. The `q_k` are positive and decreasing; their limit is `0`,
since otherwise `p_{m+j} ≥ const / (j + 1)` would not be summable while the partial sums are
bounded by `1`. Hence the partial sums tend to `1`.
-/

namespace OMA.P_arxiv_2310_02603

open Filter Topology OMA.S_arxiv_2310_02603

section
variable (m : ℕ) (δ : ℝ) (hm : 1 ≤ m) (hδ : -(m : ℝ) < δ)
include hm hδ

theorem c_gt : 1 < 2 + δ / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : -1 < δ / m := by rw [lt_div_iff₀ hm']; linarith
  linarith

theorem p_pos (k : ℕ) (hk : m ≤ k) : 0 < p m δ k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := c_gt m δ hm hδ
  have hk' : (m : ℝ) ≤ k := by exact_mod_cast hk
  unfold p
  apply div_pos
  · apply mul_pos (by linarith)
    apply mul_pos <;> apply Real.Gamma_pos_of_pos <;> linarith
  · apply mul_pos <;> apply Real.Gamma_pos_of_pos <;> linarith

theorem p_m : p m δ m = (2 + δ / m) / (m + δ + 2 + δ / m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := c_gt m δ hm hδ
  have hx : (0 : ℝ) < m + 2 + δ + δ / m := by linarith
  have h1 : Real.Gamma ((m : ℝ) + 3 + δ + δ / m) = (m + 2 + δ + δ / m) * Real.Gamma (m + 2 + δ + δ / m) := by
    rw [show (m : ℝ) + 3 + δ + δ / m = (m + 2 + δ + δ / m) + 1 by ring, Real.Gamma_add_one hx.ne']
  have g1 : 0 < Real.Gamma ((m : ℝ) + δ) := Real.Gamma_pos_of_pos (by linarith)
  have g2 : 0 < Real.Gamma ((m : ℝ) + 2 + δ + δ / m) := Real.Gamma_pos_of_pos hx
  unfold p
  rw [h1]
  generalize Real.Gamma ((m : ℝ) + δ) = B at *
  generalize Real.Gamma ((m : ℝ) + 2 + δ + δ / m) = A at *
  have hx2 : (m : ℝ) + δ + 2 + δ / m ≠ 0 := by linarith
  rw [div_eq_div_iff (mul_pos g1 (mul_pos hx g2)).ne' hx2]
  ring

theorem p_rec (k : ℕ) (hk : m < k) :
    (k + 2 + δ + δ / m) * p m δ k = (k - 1 + δ) * p m δ (k - 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := c_gt m δ hm hδ
  have hk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hx : (0 : ℝ) < k + 2 + δ + δ / m := by linarith
  have hy : (0 : ℝ) < k - 1 + δ := by linarith
  have h1 : Real.Gamma ((k : ℝ) + 3 + δ + δ / m) = (k + 2 + δ + δ / m) * Real.Gamma (k + 2 + δ + δ / m) := by
    rw [show (k : ℝ) + 3 + δ + δ / m = (k + 2 + δ + δ / m) + 1 by ring, Real.Gamma_add_one hx.ne']
  have h2 : Real.Gamma ((k : ℝ) + δ) = (k - 1 + δ) * Real.Gamma (k - 1 + δ) := by
    rw [show (k : ℝ) + δ = (k - 1 + δ) + 1 by ring, Real.Gamma_add_one hy.ne']
  have g1 : 0 < Real.Gamma ((m : ℝ) + δ) := Real.Gamma_pos_of_pos (by linarith)
  have g3 : 0 < Real.Gamma ((k : ℝ) + 2 + δ + δ / m) := Real.Gamma_pos_of_pos hx
  unfold p
  rw [hcast, h1, h2, show (k : ℝ) - 1 + 3 + δ + δ / m = k + 2 + δ + δ / m by ring]
  generalize Real.Gamma ((m : ℝ) + δ) = B at *
  generalize Real.Gamma ((m : ℝ) + 2 + δ + δ / m) = A at *
  generalize Real.Gamma ((k : ℝ) + 2 + δ + δ / m) = C at *
  generalize Real.Gamma ((k : ℝ) - 1 + δ) = D at *
  have hxm : ((k : ℝ) + 2 + δ) * m + δ ≠ 0 := by
    have e : ((k : ℝ) + 2 + δ) * m + δ = m * (k + 2 + δ + δ / m) := by field_simp
    rw [e]; exact (mul_pos hm' hx).ne'
  field_simp

theorem part3 : HasSum (fun j : ℕ => p m δ (m + j)) 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := c_gt m δ hm hδ
  set c : ℝ := 2 + δ / m with hcdef
  set q : ℕ → ℝ := fun k => ((k : ℝ) + δ) * p m δ k with hqdef
  have hpos : ∀ j, 0 < p m δ (m + j) := fun j => p_pos m δ hm hδ _ (by omega)
  have hq0 : ∀ j, 0 ≤ q (m + j) := fun j => by
    simp only [hqdef]
    have hj : (0 : ℝ) ≤ j := by positivity
    have : (0 : ℝ) < ((m + j : ℕ) : ℝ) + δ := by push_cast; linarith
    exact (mul_pos this (hpos j)).le
  have hstep : ∀ j, c * p m δ (m + (j + 1)) = q (m + j) - q (m + (j + 1)) := by
    intro j
    have h := p_rec m δ hm hδ (m + (j + 1)) (by omega)
    rw [show m + (j + 1) - 1 = m + j by omega] at h
    simp only [hqdef, hcdef]
    push_cast at h ⊢
    linarith
  have h0 : c * p m δ (m + 0) = c - q (m + 0) := by
    have h := p_m m δ hm hδ
    rw [← hcdef, show (m : ℝ) + δ + 2 + δ / m = (m + δ) + c by rw [hcdef]; ring] at h
    simp only [hqdef, add_zero]
    rw [h]
    have hx : (m : ℝ) + δ + c ≠ 0 := by linarith
    field_simp
    ring
  have hS : ∀ J, c * ∑ j ∈ Finset.range (J + 1), p m δ (m + j) = c - q (m + J) := by
    intro J
    induction J with
    | zero => simpa using h0
    | succ J ih => rw [Finset.sum_range_succ, mul_add, ih, hstep]; ring
  have hbound : ∀ J, ∑ j ∈ Finset.range J, p m δ (m + j) ≤ 1 := by
    intro J
    rcases J with _ | J
    · simp
    · have := hS J
      have hq := hq0 J
      have hcpos : (0 : ℝ) < c := by linarith
      by_contra hlt
      push Not at hlt
      nlinarith
  have hsum : Summable (fun j => p m δ (m + j)) :=
    summable_of_sum_range_le (fun j => (hpos j).le) hbound
  have hanti : Antitone (fun J => q (m + J)) := by
    apply antitone_nat_of_succ_le
    intro J
    have := hstep J
    have := hpos (J + 1)
    have hcpos : (0 : ℝ) < c := by linarith
    nlinarith
  have hlim : Tendsto (fun J => q (m + J)) atTop (𝓝 0) := by
    have hbdd : BddBelow (Set.range fun J => q (m + J)) := ⟨0, by rintro _ ⟨J, rfl⟩; exact hq0 J⟩
    have ht := tendsto_atTop_ciInf hanti hbdd
    set L := ⨅ J, q (m + J) with hL
    have hL0 : 0 ≤ L := le_ciInf hq0
    rcases hL0.lt_or_eq with hLpos | hLeq
    · exfalso
      set A : ℝ := m + |δ| + 1 with hA
      have hApos : 0 < A := by positivity
      have hge : ∀ j : ℕ, L / A * (1 / ((j : ℝ) + 1)) ≤ p m δ (m + j) := by
        intro j
        have hqj : L ≤ q (m + j) := ciInf_le hbdd j
        have hden : (0 : ℝ) < (m + j : ℕ) + δ := by
          push_cast; have : (0:ℝ) ≤ j := by positivity
          linarith
        have hle : ((m + j : ℕ) : ℝ) + δ ≤ A * ((j : ℝ) + 1) := by
          push_cast
          have : (0:ℝ) ≤ j := by positivity
          have : δ ≤ |δ| := le_abs_self δ
          nlinarith [abs_nonneg δ]
        have hpj : p m δ (m + j) = q (m + j) / (((m + j : ℕ) : ℝ) + δ) := by
          simp only [hqdef]; field_simp
        rw [hpj, div_mul_div_comm, mul_one]
        rw [div_le_div_iff₀ (by positivity) hden]
        nlinarith
      have hs2 : Summable (fun j : ℕ => L / A * (1 / ((j : ℝ) + 1))) :=
        Summable.of_nonneg_of_le (fun j => by positivity) hge hsum
      have hs3 : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)) := by
        have := hs2.mul_left (A / L)
        have e : (fun j : ℕ => 1 / ((j : ℝ) + 1)) =
            fun j : ℕ => A / L * (L / A * (1 / ((j : ℝ) + 1))) := by
          funext j; field_simp
        rw [e]; exact this
      have hs4 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
        rw [← summable_nat_add_iff 1]
        simpa using hs3
      exact Real.not_summable_one_div_natCast hs4
    · rw [← hLeq] at ht; exact ht
  have hpart : Tendsto (fun J => ∑ j ∈ Finset.range (J + 1), p m δ (m + j)) atTop (𝓝 1) := by
    have hcpos : (0 : ℝ) < c := by linarith
    have : (fun J => ∑ j ∈ Finset.range (J + 1), p m δ (m + j)) = fun J => 1 - q (m + J) / c := by
      funext J
      have := hS J
      field_simp
      linarith
    rw [this]
    have := (hlim.div_const c).const_sub 1
    simpa using this
  have h1 := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have heq := tendsto_nhds_unique h1 hpart
  rw [← heq]
  exact hsum.hasSum
end

end OMA.P_arxiv_2310_02603

open OMA.S_arxiv_2310_02603 OMA.P_arxiv_2310_02603 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02603.main := by
  intro m hm δ hδ
  refine ⟨p_m m δ hm hδ, ?_, part3 m δ hm hδ⟩
  intro k hk
  have h := p_rec m δ hm hδ k hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc := c_gt m δ hm hδ
  have hc0 : (2 + δ / m : ℝ) ≠ 0 := by linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hc0]
  linear_combination h
