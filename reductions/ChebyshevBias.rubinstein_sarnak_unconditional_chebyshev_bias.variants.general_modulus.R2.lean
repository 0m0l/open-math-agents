import FormalConjectures.Wikipedia.ChebyshevBias
import Mathlib

-- Reduction ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.variants.general_modulus.R2 of Chebyshev's bias — general modulus
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# General-modulus Chebyshev bias: existence, bias and non-degeneracy

Fix `q ≥ 3`, a quadratic residue `a` and a non-residue `b`, both coprime to `q`, and write
`S = {n | π(n; q, a) < π(n; q, b)}` and
`L_A(n) = (∑_{k ≤ n, k ∈ A} 1 / k) / log n` for the logarithmic averages.
The target asks for a logarithmic density `δ` of `S` with `1 / 2 < δ < 1`. It is split into three
statements that can be attacked separately:

* `H1` (existence): `L_S(n)` converges, with no information on the limit.
* `H2` (bias): `L_S(n)` is eventually at least some constant `c > 1 / 2`. This is a statement
  about the lower logarithmic density of `S` and does not presuppose that the density exists.
* `H3` (non-degeneracy): the complementary set, where `b` does not lead, has positive lower
  logarithmic density: `L_{Sᶜ}(n)` is eventually at least some `c > 0`.

`main` combines them: `H2` gives `δ ≥ c > 1 / 2` by comparison of limits, and `H3` together with
`L_S(n) + L_{Sᶜ}(n) = (∑_{k ≤ n} 1 / k) / log n ≤ 1 + 1 / log n` gives `δ ≤ 1 - c < 1`.
Conversely the target implies all three (for `H3` through the complement law for logarithmic
densities), so nothing is strengthened. All three hypotheses are open unconditionally.
-/

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2

open Filter Topology

/-- Existence: the set where the non-residue class leads has a logarithmic density. -/
def H1 : Prop :=
  ∀ q a b : ℕ, 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ δ : ℝ, Set.HasLogDensity {n : ℕ | n.primeCountingMod q a < n.primeCountingMod q b} δ

/-- Bias: the logarithmic averages of the set where the non-residue class leads are eventually
bounded below by a constant larger than `1 / 2`. -/
def H2 : Prop :=
  ∀ q a b : ℕ, 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ c : ℝ, 1 / 2 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (∑ k ∈ (Finset.Iic n).filter
        (fun k : ℕ => k.primeCountingMod q a < k.primeCountingMod q b), (k : ℝ)⁻¹) / Real.log n

/-- Non-degeneracy: the logarithmic averages of the set where the non-residue class does not
lead are eventually bounded below by a positive constant. -/
def H3 : Prop :=
  ∀ q a b : ℕ, 3 ≤ q → a.Coprime q → b.Coprime q →
    IsSquare (a : ZMod q) → ¬ IsSquare (b : ZMod q) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c ≤ (∑ k ∈ (Finset.Iic n).filter
        (fun k : ℕ => k.primeCountingMod q b ≤ k.primeCountingMod q a), (k : ℝ)⁻¹) / Real.log n

/-- The harmonic sum up to `n` is at most `1 + log n`. -/
lemma sum_Iic_inv_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Iic n, (k : ℝ)⁻¹ ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Finset.Iic 1 = {0, 1} := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h]
    simp
  | succ m hm ih =>
    have h : Finset.Iic (m + 1) = insert (m + 1) (Finset.Iic m) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp)]
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
    rw [Real.log_div hm0.ne' hm1.ne'] at hlog
    have h1 : (m : ℝ) / ((m : ℝ) + 1) - 1 = -((m : ℝ) + 1)⁻¹ := by
      field_simp; ring
    push_cast
    linarith

/-- The logarithmic averages of a set are its harmonic sum divided by `log n`. -/
lemma logAvg_eq (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    (∑ k ∈ (Finset.Iic n).filter p, (k : ℝ)⁻¹ / Real.log n) =
      (∑ k ∈ (Finset.Iic n).filter p, (k : ℝ)⁻¹) / Real.log n := by
  rw [Finset.sum_div]

theorem main : H1 → H2 → H3 → type_of% @ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.variants.general_modulus := by
  intro h1 h2 h3 q a b hq ha hb hres hnonres
  obtain ⟨δ, hδ⟩ := h1 q a b hq ha hb hres hnonres
  obtain ⟨c, hc, hcev⟩ := h2 q a b hq ha hb hres hnonres
  obtain ⟨c', hc', hcev'⟩ := h3 q a b hq ha hb hres hnonres
  refine ⟨δ, ?_, ?_, hδ⟩
  all_goals
    have hf : Tendsto (fun n : ℕ => (∑ k ∈ (Finset.Iic n).filter
        (fun k : ℕ => k.primeCountingMod q a < k.primeCountingMod q b), (k : ℝ)⁻¹) / Real.log n)
        atTop (𝓝 δ) := by
      unfold Set.HasLogDensity at hδ
      refine hδ.congr fun n => ?_
      rw [← logAvg_eq]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  · exact lt_of_lt_of_le hc (ge_of_tendsto hf hcev)
  · have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hup : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ) + 1 - c') atTop (𝓝 (0 + 1 - c')) :=
      ((tendsto_const_nhds.div_atTop hlog_top).add tendsto_const_nhds).sub tendsto_const_nhds
    have hle : δ ≤ 0 + 1 - c' := by
      refine le_of_tendsto_of_tendsto hf hup ?_
      filter_upwards [hcev', eventually_ge_atTop 2] with n hn hn2
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hsplit : (∑ k ∈ (Finset.Iic n).filter
            (fun k : ℕ => k.primeCountingMod q a < k.primeCountingMod q b), (k : ℝ)⁻¹) +
          (∑ k ∈ (Finset.Iic n).filter
            (fun k : ℕ => k.primeCountingMod q b ≤ k.primeCountingMod q a), (k : ℝ)⁻¹) =
          ∑ k ∈ Finset.Iic n, (k : ℝ)⁻¹ := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic n)
          (fun k : ℕ => k.primeCountingMod q a < k.primeCountingMod q b)]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_filter, not_lt]
      have hharm := sum_Iic_inv_le n (by omega)
      have hdiv : (∑ k ∈ Finset.Iic n, (k : ℝ)⁻¹) / Real.log n ≤ 1 / Real.log n + 1 := by
        rw [div_le_iff₀ hlog_pos, add_mul, one_div, inv_mul_cancel₀ hlog_pos.ne']
        linarith
      rw [← hsplit, add_div] at hdiv
      show _ ≤ 1 / Real.log (n : ℝ) + 1 - c'
      linarith
    linarith

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_variants_general_modulus_R2
