import OMAStatements.S_mo_353737
import Mathlib

-- Credit: @pankajarm

noncomputable def OMA.X207w1.P (n : ℕ) (i : Fin 2) : Fin 3 → ℝ :=
  if i = 0 then ![0, 0, 0] else ![0, 0, 1 / ((n : ℝ) + 1)]

def OMA.X207w1.V (i : Fin 2) : Fin 3 → ℝ :=
  if i = 0 then ![1, 0, 0] else ![0, 1, 0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353737.main) := by
  intro h
  let f : ℕ → (Fin 2 × ℝ) → (Fin 3 → ℝ) := fun n p k => OMA.X207w1.P n p.1 k + p.2 * OMA.X207w1.V p.1 k
  let g : (Fin 2 × ℝ) → (Fin 3 → ℝ) := fun p k => p.2 * OMA.X207w1.V p.1 k
  have hinj : ∀ n, Function.Injective (f n) := by
    intro n ⟨i, t⟩ ⟨j, s⟩ hts
    have h0 := congrFun hts 0
    have h1 := congrFun hts 1
    have h2 := congrFun hts 2
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    fin_cases i <;> fin_cases j <;>
      simp [f, OMA.X207w1.P, OMA.X207w1.V] at h0 h1 h2 ⊢ <;>
      first | assumption | linarith
  have hline : ∀ n i, ∃ (p v : Fin 3 → ℝ),
      (∑ k : Fin 3, (v k) ^ 2 = 1) ∧ ∀ t : ℝ, f n (i, t) = fun k => p k + t * v k := by
    intro n i
    refine ⟨OMA.X207w1.P n i, OMA.X207w1.V i, ?_, fun t => rfl⟩
    fin_cases i <;> simp [OMA.X207w1.V, Fin.sum_univ_three]
  have hunif : TendstoUniformly f g Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    intro p
    rw [dist_pi_lt_iff hε]
    intro k
    have hb : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    obtain ⟨i, t⟩ := p
    simp only [f, g, Real.dist_eq]
    fin_cases i <;> fin_cases k <;> simp [OMA.X207w1.P, OMA.X207w1.V] <;>
      first | exact hε | (rw [abs_of_pos (by positivity)]; simpa using hb)
  have := h f g hinj hline hunif
  have e := @this (0, 0) (1, 0) (by funext k; simp [g])
  simp at e
