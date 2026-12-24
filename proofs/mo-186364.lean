import OMAStatements.S_mo_186364

open Filter OMA.S_mo_186364
open scoped Topology Asymptotics

namespace QuantumHelper

lemma first : prefactor 1 1 (1 / 2) ^ 2 = 2 := by
  norm_num [prefactor, Finset.prod_range_succ, mul_pow, ← Complex.cpow_mul_nat,
    Complex.cpow_neg, Complex.cpow_two]

lemma second : prefactor 2 1 (1 / 2) ^ 2 = 6 := by
  norm_num [prefactor, Finset.prod_range_succ, mul_pow, ← Complex.cpow_mul_nat,
    Complex.cpow_neg, Complex.cpow_two]

lemma recover (f e : ℝ → ℂ) (A P : ℂ) (hp : P ≠ 0)
    (he : e =O[𝓝[<] (0 : ℝ)] (fun h : ℝ => h))
    (hf : ∀ᶠ h in 𝓝[<] (0 : ℝ), f h = Complex.exp (A / h) * P * (1 + e h)) :
    Tendsto (fun h : ℝ => f h ^ 2 / f (h / 2)) (𝓝[<] 0) (𝓝 P) := by
  have ht : Tendsto (fun h : ℝ => h / 2) (𝓝[<] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hi : Tendsto (fun h : ℝ => h) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.div_const (2 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change h / 2 < 0
      exact div_neg_of_neg_of_pos hh (by norm_num)
  have he' : Tendsto (fun h => 1 + e h) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    simpa using (he.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)).const_add (1 : ℂ)
  have lim := ((he'.pow 2).div (he'.comp ht) one_ne_zero).const_mul P
  simp only [one_pow, div_one, mul_one] at lim
  apply lim.congr'
  filter_upwards [hf, ht.eventually hf] with h h1 h2
  dsimp [Function.comp_def] at *
  rw [h1, h2, Complex.ofReal_div, Complex.ofReal_ofNat,
    show A / ((h : ℂ) / 2) = A / h + A / h by ring,
    Complex.exp_add]
  field_simp [Complex.exp_ne_zero]

end QuantumHelper

open QuantumHelper

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186364.main) := by
  intro claim
  let f := fun h : ℝ => quantumProduct (1 / 2) (1 * (Real.exp h : ℂ))
  have limit (n : ℕ) (hn : 0 < n) (hp : prefactor n 1 (1 / 2) ≠ 0) :
      Tendsto (fun h : ℝ => f h ^ 2 / f (h / 2)) (𝓝[<] 0)
        (𝓝 (prefactor n 1 (1 / 2))) := by
    obtain ⟨e, he, hf⟩ := claim n 1 (1 / 2) hn (one_pow n) (by norm_num)
    exact recover f e (dilog ((1 / 2 : ℂ) ^ n) / (n : ℂ) ^ 2) _ hp he hf
  have h1 := limit 1 (by decide) (by
    intro h
    have := QuantumHelper.first
    rw [h] at this
    norm_num at this)
  have h2 := limit 2 (by decide) (by
    intro h
    have := second
    rw [h] at this
    norm_num at this)
  have eq := tendsto_nhds_unique h1 h2
  have bad := QuantumHelper.first
  rw [eq, second] at bad
  norm_num at bad
