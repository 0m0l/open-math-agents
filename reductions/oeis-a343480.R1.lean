import OMAStatements.S_oeis_a343480

namespace OMA.R_oeis_a343480_R1

open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    OMA.S_oeis_a343480.normalizedCount OMA.S_oeis_a343480.GoodDistinct x ≤
      OMA.S_oeis_a343480.singularSeries / 2 + 1 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    OMA.S_oeis_a343480.singularSeries / 2 - 1 / ((k + 1 : ℕ) : ℝ) ≤
      OMA.S_oeis_a343480.normalizedCount OMA.S_oeis_a343480.GoodWithMultiplicity x

section Helpers

private theorem primeFactors_filter_card_eq_one {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : (n.primeFactorsList.filter fun q => decide (P q)).length = 1) :
    (n.primeFactors.filter P).card = 1 := by
  rcases List.length_eq_one_iff.mp h with ⟨a, ha⟩
  have hset : n.primeFactors.filter P = {a} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨⟨hq_prime, hq_dvd, hn0⟩, hPq⟩
      have hmem_list : q ∈ n.primeFactorsList :=
        Nat.mem_primeFactorsList'.mpr ⟨hq_prime, hq_dvd, hn0⟩
      have hmem_filt : q ∈ n.primeFactorsList.filter (fun r => decide (P r)) :=
        List.mem_filter.mpr ⟨hmem_list, decide_eq_true hPq⟩
      rw [ha] at hmem_filt
      simpa using hmem_filt
    · intro hqa
      subst hqa
      have hmem_filt : q ∈ n.primeFactorsList.filter (fun r => decide (P r)) := by
        rw [ha]
        simp
      have ⟨hmem_list, hPq_b⟩ := List.mem_filter.mp hmem_filt
      have ⟨hq_prime, hq_dvd, hn0⟩ := Nat.mem_primeFactorsList'.mp hmem_list
      exact ⟨⟨hq_prime, hq_dvd, hn0⟩, of_decide_eq_true hPq_b⟩
  rw [hset, Finset.card_singleton]

private theorem goodWithMultiplicity_imp_goodDistinct (p : ℕ) :
    OMA.S_oeis_a343480.GoodWithMultiplicity p → OMA.S_oeis_a343480.GoodDistinct p := by
  rintro ⟨hp, hmod, h1, h2⟩
  exact ⟨hp, hmod,
    primeFactors_filter_card_eq_one h1,
    primeFactors_filter_card_eq_one h2⟩

private theorem normalizedCount_le {x : ℕ} (hx : 1 ≤ x) :
    OMA.S_oeis_a343480.normalizedCount OMA.S_oeis_a343480.GoodWithMultiplicity x ≤
      OMA.S_oeis_a343480.normalizedCount OMA.S_oeis_a343480.GoodDistinct x := by
  unfold OMA.S_oeis_a343480.normalizedCount
  classical
  have hcard :
      ((Finset.range (x + 1)).filter OMA.S_oeis_a343480.GoodWithMultiplicity).card ≤
      ((Finset.range (x + 1)).filter OMA.S_oeis_a343480.GoodDistinct).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, goodWithMultiplicity_imp_goodDistinct p hp.2⟩
  have hcardR :
      (((Finset.range (x + 1)).filter OMA.S_oeis_a343480.GoodWithMultiplicity).card : ℝ) ≤
      (((Finset.range (x + 1)).filter OMA.S_oeis_a343480.GoodDistinct).card : ℝ) := by
    exact_mod_cast hcard
  have hlog : 0 ≤ Real.log (x : ℝ) ^ 3 :=
    pow_nonneg (Real.log_nonneg (by exact_mod_cast hx)) 3
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR hlog) hx0

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343480.main := by
  intro h1 h2
  have htol : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨k, ?_⟩
    have hk1 : 1 / ε < ((k + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).mp hk1
    linarith
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := htol ε hε
    rcases h1 k with ⟨X1, hX1⟩
    rcases h2 k with ⟨X2, hX2⟩
    refine ⟨max (max X1 X2) 1, fun x hx => ?_⟩
    have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left X1 X2) (le_max_left _ 1)) hx
    have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right X1 X2) (le_max_left _ 1)) hx
    have hxge1 : 1 ≤ x := le_trans (le_max_right _ 1) hx
    have hub := hX1 x hx1
    have hlb := le_trans (hX2 x hx2) (normalizedCount_le hxge1)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := htol ε hε
    rcases h1 k with ⟨X1, hX1⟩
    rcases h2 k with ⟨X2, hX2⟩
    refine ⟨max (max X1 X2) 1, fun x hx => ?_⟩
    have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left X1 X2) (le_max_left _ 1)) hx
    have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right X1 X2) (le_max_left _ 1)) hx
    have hxge1 : 1 ≤ x := le_trans (le_max_right _ 1) hx
    have hub := le_trans (normalizedCount_le hxge1) (hX1 x hx1)
    have hlb := hX2 x hx2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end OMA.R_oeis_a343480_R1
