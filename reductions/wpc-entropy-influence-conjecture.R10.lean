import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Coordinate-Adaptive Low-Degree Reduction (`R10`)

We reduce the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture directly to the
complementary coordinate-dense Fourier spectrum by splitting all nonempty subsets `S ⊆ Fin n` at
the coordinate-adaptive degree threshold
`k_f(j) = ⌊(1 / 6) · ln(e⁴ + 1 / I_j(f))⌋`, where `I_j(f) = ∑_{T ∋ j} f̂(T)²`:

* `H1` (**Coordinate-Adaptive Low-Degree FEI**, proved unconditionally in `R10.H1`):
  there exists a universal constant `C₁` such that for every `n` and every Boolean function `f`,
  the Fourier entropy over all nonempty subsets `S` touching at least one coordinate `j ∈ S` with
  `|S| ≤ k_f(j)` is bounded by `C₁ · I(f)`.
  This strictly strengthens both fixed-coordinate low-degree bounds (`R2.H1`) and super-quadratic
  tail bounds (`R4.H1`), closing every character touching a low-influence coordinate
  `I_j(f) ≤ e^{-6 |S|}` and restricting all remaining degree-`d` characters to the active
  coordinate set `V_d = {j : I_j(f) > e^{-6 d}}`.
* `H2` (**Coordinate-Dense High-Degree FEI**):
  there exists a universal constant `C₂` such that for every `n` and every Boolean function `f`,
  the complementary sum over all nonempty `S` with `|S| > k_f(j)` for every `j ∈ S` is bounded
  by `C₂ · I(f)`.

## Proof outline
1. **Empty-set entropy bound (`empty_entropy_le_two_totalInfluence`)**: Using `ln(1/p) ≤ 1/p - 1`,
   `ln 2 > 1/2`, and Parseval (`1 - f̂(∅)² = ∑_{S ≠ ∅} f̂(S)² ≤ I(f)`), we have
   `f̂(∅)² log₂(1 / f̂(∅)²) ≤ 2 · I(f)`.
2. **Exact Partition**: Every nonempty `S` satisfies either `∃ j ∈ S, |S| ≤ k_f(j)` or
   `∀ j ∈ S, k_f(j) < |S|`, partitioning `Finset.univ.erase ∅` disjointly into the sums of
   `H1` and `H2`. Summing the three bounds gives `spectralEntropy f ≤ (2 + C₁ + C₂) · I(f)`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R10

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Coordinate-Adaptive Low-Degree FEI, proved unconditionally in `R10.H1`)**:
there exists a universal constant `C₁` such that for every `n` and every Boolean function `f`,
the Fourier entropy over all subsets `S` containing a coordinate `j ∈ S` with
`|S| ≤ ⌊(1 / 6) · ln(e⁴ + 1 / I_j(f))⌋` is at most `C₁ · totalInfluence f`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
        ∃ j ∈ S, S.card ≤ Nat.floor ((1 / 6 : ℝ) * Real.log (Real.exp 4 +
          1 / (∑ T : Finset (Fin n), if j ∈ T then fourier f T ^ 2 else 0)))),
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)
    ≤ C₁ * totalInfluence f

/-- **Hypothesis 2 (Coordinate-Dense High-Degree FEI)**:
there exists a universal constant `C₂` such that for every `n` and every Boolean function `f`,
the Fourier entropy over all nonempty subsets `S` with `|S| > ⌊(1 / 6) · ln(e⁴ + 1 / I_j(f))⌋`
for every `j ∈ S` is at most `C₂ · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) =>
        S ≠ ∅ ∧ ∀ j ∈ S, Nat.floor ((1 / 6 : ℝ) * Real.log (Real.exp 4 +
          1 / (∑ T : Finset (Fin n), if j ∈ T then fourier f T ^ 2 else 0))) < S.card),
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)
    ≤ C₂ * totalInfluence f

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

private lemma fourier_eq_div {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = (∑ x : Fin n → Bool, sgn (f x) * ∏ i ∈ S, sgn (x i)) / (2 : ℝ) ^ n := by
  unfold OMA.S_wpc_entropy_influence_conjecture.fourier
  rw [one_div_mul_eq_div]

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have hS : ∀ x y : Fin n → Bool,
      ∑ S : Finset (Fin n), (∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i) =
        if x = y then (2 : ℝ) ^ n else 0 := by
    intro x y
    simp_rw [← Finset.prod_mul_distrib]
    have hsub : ∑ S : Finset (Fin n), ∏ i ∈ S, sgn (x i) * sgn (y i) =
        ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
      simpa [Finset.prod_const_one, mul_one] using
        (Fintype.prod_add (fun i : Fin n => sgn (x i) * sgn (y i)) (fun _ => (1 : ℝ))).symm
    rw [hsub]
    split_ifs with hxy
    · subst hxy
      have hterm : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by
        rw [sgn_sq]; norm_num
      simp [hterm]
    · have hne : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hzero : sgn (x i) * sgn (y i) + 1 = 0 := by
        cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  have h1 : ∀ S : Finset (Fin n),
      fourier f S ^ 2 =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i))) / ((2 : ℝ) ^ n) ^ 2 := by
    intro S
    rw [fourier_eq_div, div_pow, sq, Finset.sum_mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin n → Bool, ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
      sgn (f x) * sgn (f y) * ((∏ i ∈ S, sgn (x i)) * ∏ i ∈ S, sgn (y i)) = (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hS]
    simp [sgn_sq]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]

private lemma empty_entropy_le_two_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) ≤ 2 * totalInfluence f := by
  set p := fourier f ∅ ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hpar := parseval f
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hpar
  have hvar_eq : 1 - p = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 := by
    linarith
  have hvar_nn : 0 ≤ 1 - p := by
    rw [hvar_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvar_le : 1 - p ≤ totalInfluence f := by
    rw [hvar_eq]
    unfold totalInfluence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : 1 ≤ S.card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS))
    have hcard_r : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    nlinarith [sq_nonneg (fourier f S)]
  have hent_le : p * Real.logb 2 (1 / p) ≤ 2 * (1 - p) := by
    by_cases hp : p = 0
    · simp [hp]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      have hlog : Real.log (1 / p) ≤ 1 / p - 1 :=
        Real.log_le_sub_one_of_pos (one_div_pos.mpr hp_pos)
      have hmul : p * Real.log (1 / p) ≤ 1 - p := by
        have h1 := mul_le_mul_of_nonneg_left hlog hp0
        have h2 : p * (1 / p - 1) = 1 - p := by field_simp [ne_of_gt hp_pos]
        linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2_pos]
      nlinarith
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨2 + C₁ + C₂, fun n f => ?_⟩
  let thr : Fin n → ℕ := fun j =>
    Nat.floor ((1 / 6 : ℝ) * Real.log (Real.exp 4 +
      1 / (∑ T : Finset (Fin n), if j ∈ T then fourier f T ^ 2 else 0)))
  let sLow : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => ∃ j ∈ S, S.card ≤ thr j)
  let sHigh : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S : Finset (Fin n) => S ≠ ∅ ∧ ∀ j ∈ S, thr j < S.card)
  have hdisj : Disjoint sLow sHigh := by
    rw [Finset.disjoint_left]
    intro S hSL hSH
    obtain ⟨j, hjS, hle⟩ := (Finset.mem_filter.mp hSL).2
    have hlt := (Finset.mem_filter.mp hSH).2.2 j hjS
    omega
  have hunion : Finset.univ.erase (∅ : Finset (Fin n)) = sLow ∪ sHigh := by
    ext S
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, sLow, sHigh]
    constructor
    · intro hne
      by_cases hex : ∃ j ∈ S, S.card ≤ thr j
      · exact Or.inl hex
      · push Not at hex
        exact Or.inr ⟨hne, hex⟩
    · rintro (⟨j, hjS, _⟩ | ⟨hne, _⟩)
      · exact Finset.nonempty_iff_ne_empty.mp ⟨j, hjS⟩
      · exact hne
  have hH0 := empty_entropy_le_two_totalInfluence f
  have hH1 := hC₁ n f
  have hH2 := hC₂ n f
  have hsplit : spectralEntropy f =
      fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) +
      (∑ S ∈ sLow, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)) +
      (∑ S ∈ sHigh, fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2)) := by
    unfold spectralEntropy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))),
      hunion, Finset.sum_union hdisj, add_assoc]
  rw [hsplit]
  dsimp only [sLow, sHigh, thr] at hH1 hH2 ⊢
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R10
