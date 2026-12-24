import OMAStatements.S_mo_426188

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_426188_R1

open OMA.S_mo_426188 (goldbachPrimes quadraticSum)
open Filter
open scoped Topology

/-- The ordered pairs with both primes congruent to 3 modulo 4 cancel exactly. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (∑ p ∈ (goldbachPrimes n).filter (fun p => p % 4 = 3 ∧ (n - p) % 4 = 3),
      if h : (n - p).Prime then
        letI : Fact (n - p).Prime := ⟨h⟩
        legendreSym (n - p) (p : ℤ)
      else 0) = 0

/-- For n ≡ 2 modulo 4, only the (1,1) slice needs an asymptotic estimate. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    n % 4 = 2 → (goldbachPrimes n).Nonempty →
    |((∑ p ∈ (goldbachPrimes n).filter (fun p => p % 4 = 1),
        if h : (n - p).Prime then
          letI : Fact (n - p).Prime := ⟨h⟩
          legendreSym (n - p) (p : ℤ)
        else 0 : ℤ) : ℝ) / ((goldbachPrimes n).card : ℝ)| < ε

/-- For n ≡ 0 modulo 4, the whole sum remains, written with numerator n.
Represented even squares above 4 give normalized value 1, so this hypothesis
would in particular rule out unboundedly many such squares. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    n % 4 = 0 → (goldbachPrimes n).Nonempty →
    |((∑ p ∈ goldbachPrimes n,
        if h : (n - p).Prime then
          letI : Fact (n - p).Prime := ⟨h⟩
          legendreSym (n - p) (n : ℤ)
        else 0 : ℤ) : ℝ) / ((goldbachPrimes n).card : ℝ)| < ε

private lemma mem_goldbach {n p : ℕ} :
    p ∈ goldbachPrimes n ↔ p ≤ n ∧ p.Prime ∧ (n - p).Prime := by
  simp [goldbachPrimes, Nat.lt_succ_iff]

lemma h1_proved : H1 := by
  intro n
  let s := (goldbachPrimes n).filter (fun p => p % 4 = 3 ∧ (n - p) % 4 = 3)
  let f (p : ℕ) : ℤ := if h : (n - p).Prime then
    letI : Fact (n - p).Prime := ⟨h⟩
    legendreSym (n - p) (p : ℤ)
    else 0
  change ∑ p ∈ s, f p = 0
  have hswap : ∀ p ∈ s, n - p ∈ s := by
    intro p hp
    obtain ⟨hg, hp3, hq3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hle, hpP, hqP⟩ := mem_goldbach.mp hg
    have hs : n - (n - p) = p := by omega
    exact Finset.mem_filter.mpr
      ⟨mem_goldbach.mpr ⟨by omega, hqP, hs.symm ▸ hpP⟩, hq3, hs.symm ▸ hp3⟩
  have hcancel : ∀ p ∈ s, f p + f (n - p) = 0 := by
    intro p hp
    obtain ⟨hg, hp3, hq3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hle, hpP, hqP⟩ := mem_goldbach.mp hg
    have hs : n - (n - p) = p := by omega
    letI : Fact p.Prime := ⟨hpP⟩
    letI : Fact (n - p).Prime := ⟨hqP⟩
    have hr := legendreSym.quadratic_reciprocity_three_mod_four hp3 hq3
    simpa only [f, hs, dif_pos hqP, dif_pos hpP, hr, neg_add_cancel] using
      (show f p + f (n - p) = f p + f (n - p) by rfl)
  refine Finset.sum_involution (fun p _ => n - p) hcancel ?_ hswap ?_
  · intro p hp hf hfix
    have hh := hcancel p hp
    rw [hfix] at hh
    exact hf (by omega)
  · intro p hp
    have hle := (mem_goldbach.mp (Finset.mem_filter.mp hp).1).1
    omega

private lemma sum_mod_two (h1 : H1) {n : ℕ} (hn : 4 < n) (hn2 : n % 4 = 2) :
    quadraticSum n =
    ∑ p ∈ (goldbachPrimes n).filter (fun p => p % 4 = 1),
      if h : (n - p).Prime then
        letI : Fact (n - p).Prime := ⟨h⟩
        legendreSym (n - p) (p : ℤ)
      else 0 := by
  let f (p : ℕ) : ℤ := if h : (n - p).Prime then
    letI : Fact (n - p).Prime := ⟨h⟩
    legendreSym (n - p) (p : ℤ)
    else 0
  have heq : (goldbachPrimes n).filter (fun p => ¬ p % 4 = 1) =
      (goldbachPrimes n).filter (fun p => p % 4 = 3 ∧ (n - p) % 4 = 3) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hp1⟩
      refine ⟨hp, ?_⟩
      obtain ⟨hle, hpP, hqP⟩ := mem_goldbach.mp hp
      rcases hpP.eq_two_or_odd with hp2 | hpo <;>
        rcases hqP.eq_two_or_odd with hq2 | hqo <;> omega
    · rintro ⟨hp, hp3, _⟩
      exact ⟨hp, by omega⟩
  change ∑ p ∈ goldbachPrimes n, f p =
    ∑ p ∈ (goldbachPrimes n).filter (fun p => p % 4 = 1), f p
  rw [← Finset.sum_filter_add_sum_filter_not (goldbachPrimes n) (fun p => p % 4 = 1) f,
    heq, show (∑ p ∈ (goldbachPrimes n).filter
      (fun p => p % 4 = 3 ∧ (n - p) % 4 = 3), f p) = 0 from h1 n, add_zero]

private lemma sum_with_numerator (n : ℕ) :
    quadraticSum n = ∑ p ∈ goldbachPrimes n,
      if h : (n - p).Prime then
        letI : Fact (n - p).Prime := ⟨h⟩
        legendreSym (n - p) (n : ℤ)
      else 0 := by
  unfold quadraticSum
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hle, _, hq⟩ := mem_goldbach.mp hp
  simp only [dif_pos hq]
  letI : Fact (n - p).Prime := ⟨hq⟩
  have hn' : (n : ℤ) = (p : ℤ) + ((n - p : ℕ) : ℤ) := by omega
  rw [legendreSym.mod (n - p) (p : ℤ), legendreSym.mod (n - p) (n : ℤ)]
  congr 1
  conv_rhs => rw [hn', Int.add_emod, Int.emod_self, add_zero, Int.emod_emod]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_426188.main := by
  intro h1 h2 h3
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N₂, h₂⟩ := h2 ε hε
  obtain ⟨N₀, h₀⟩ := h3 ε hε
  apply Filter.eventually_inf_principal.mpr
  apply Filter.eventually_atTop.mpr
  refine ⟨max 5 (max N₂ N₀), ?_⟩
  intro n hn hmem
  obtain ⟨he, hrep⟩ : Even n ∧ (goldbachPrimes n).Nonempty := hmem
  obtain ⟨k, hk⟩ := he
  have hn4 : 4 < n := by omega
  have hcases : n % 4 = 0 ∨ n % 4 = 2 := by omega
  change dist ((quadraticSum n : ℝ) / ((goldbachPrimes n).card : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero]
  rcases hcases with h | h
  · rw [sum_with_numerator]
    exact h₀ n (by omega) h hrep
  · rw [sum_mod_two h1 hn4 h]
    exact h₂ n (by omega) h hrep

end OMA.R_mo_426188_R1
