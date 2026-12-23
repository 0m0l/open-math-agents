import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution
-- Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Non-equidistributed transcendental multiples of `(3/2)^n`

We prove `¬ ∀ x : ℝ, Transcendental ℚ x → IsEquidistributedModuloOne (fun n ↦ x * (3 / 2) ^ n)`
using an elementary Cantor-set construction of nested closed intervals:
1. Setting `q0 = (3 / 2) ^ 8 > 25`, for each binary sequence `w : ℕ → Bool` we inductively build
   nested closed intervals `I_w j = [a_w j / q0 ^ j, (a_w j + 1 / 10) / q0 ^ j]` with `a_w j : ℤ`,
   branching into two disjoint subintervals at each step according to `w j`.
2. The limit point `x_w = ⨆ j, a_w j / q0 ^ j` satisfies `Int.fract (x_w * (3 / 2) ^ (8 * j)) ∈ [0, 1 / 10]`
   for every `j : ℕ`, and `w ↦ x_w` is injective.
3. Since `ℕ → Bool` is uncountable while the set of real numbers algebraic over `ℚ` is countable,
   there exists `w` with `Transcendental ℚ x_w`.
4. For `x_w`, at every `n = 8 * N` (`N ≥ 1`), at least `N` of the first `8 * N` fractional parts
   lie in `[0, 1 / 10]`, giving density `≥ 1 / 8 > 1 / 10`, which rules out equidistribution mod `1`.
-/

open Filter Finset Set
open scoped Topology

namespace OMAEquidist

noncomputable abbrev q0 : ℝ := (3 / 2 : ℝ) ^ 8

lemma q1 : (0 : ℝ) < q0 := by unfold q0; positivity

/-- Integer left-endpoint sequence defining the nested intervals for a binary sequence `w`. -/
noncomputable def q2 (w : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | j + 1 => ⌈q0 * (q2 w j : ℝ)⌉ + if w j then 1 else 0

lemma q3 {w₁ w₂ : ℕ → Bool} {j : ℕ}
    (h : ∀ i < j, w₁ i = w₂ i) : q2 w₁ j = q2 w₂ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [q2]
    rw [ih (fun i q5 => h i (Nat.lt_succ_of_lt q5)), h j (Nat.lt_succ_self j)]

noncomputable def q4 (w : ℕ → Bool) (j : ℕ) : ℝ :=
  (q2 w j : ℝ) / q0 ^ j

noncomputable def q5 (w : ℕ → Bool) (j : ℕ) : ℝ :=
  ((q2 w j : ℝ) + 1 / 10) / q0 ^ j

lemma q6 (w : ℕ → Bool) (j : ℕ) : q4 w j ≤ q5 w j := by
  unfold q4 q5
  have hBp : (0 : ℝ) < q0 ^ j := pow_pos q1 j
  exact div_le_div_of_nonneg_right (by linarith) hBp.le

lemma q7 (w : ℕ → Bool) (j : ℕ) : q4 w j ≤ q4 w (j + 1) := by
  unfold q4
  have hBp : (0 : ℝ) < q0 ^ j := pow_pos q1 j
  have hBp1 : (0 : ℝ) < q0 ^ (j + 1) := pow_pos q1 (j + 1)
  rw [div_le_div_iff₀ hBp hBp1, pow_succ]
  have hceil : q0 * (q2 w j : ℝ) ≤ (⌈q0 * (q2 w j : ℝ)⌉ : ℝ) := Int.le_ceil _
  have hstep : q0 * (q2 w j : ℝ) ≤ (q2 w (j + 1) : ℝ) := by
    simp only [q2, Int.cast_add]
    split_ifs <;> push_cast <;> linarith
  have : (q2 w j : ℝ) * (q0 ^ j * q0) = q0 ^ j * (q0 * (q2 w j : ℝ)) := by ring
  rw [this]
  nlinarith

lemma q8 (w : ℕ → Bool) (j : ℕ) : q5 w (j + 1) ≤ q5 w j := by
  unfold q5
  have hBp : (0 : ℝ) < q0 ^ j := pow_pos q1 j
  have hBp1 : (0 : ℝ) < q0 ^ (j + 1) := pow_pos q1 (j + 1)
  rw [div_le_div_iff₀ hBp1 hBp, pow_succ]
  have hceil : (⌈q0 * (q2 w j : ℝ)⌉ : ℝ) < q0 * (q2 w j : ℝ) + 1 := Int.ceil_lt_add_one _
  have hB10 : (5 / 2 : ℝ) < q0 * (1 / 10) := by unfold q0; norm_num
  have hstep : (q2 w (j + 1) : ℝ) + 1 / 10 ≤ q0 * ((q2 w j : ℝ) + 1 / 10) := by
    simp only [q2, Int.cast_add]
    rw [mul_add]
    split_ifs <;> push_cast
    · grind
    · grind
  have : ((q2 w j : ℝ) + 1 / 10) * (q0 ^ j * q0) =
      (q0 * ((q2 w j : ℝ) + 1 / 10)) * q0 ^ j := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hstep hBp.le

lemma q9 (w : ℕ → Bool) : Monotone (q4 w) :=
  monotone_nat_of_le_succ (q7 w)

lemma q10 (w : ℕ → Bool) : Antitone (q5 w) :=
  antitone_nat_of_succ_le (q8 w)

lemma q11 (w : ℕ → Bool) (j k : ℕ) : q4 w j ≤ q5 w k := by
  rcases le_total j k with hjk | hkj
  · exact (q9 w hjk).trans (q6 w k)
  · exact (q6 w j).trans (q10 w hkj)

/-- The Cantor-set real number associated with `w : ℕ → Bool`. -/
noncomputable def q12 (w : ℕ → Bool) : ℝ :=
  ⨆ j : ℕ, q4 w j

lemma q13 (w : ℕ → Bool) (k : ℕ) :
    q4 w k ≤ q12 w ∧ q12 w ≤ q5 w k := by
  have hbdd : BddAbove (Set.range (q4 w)) := ⟨q5 w 0, by rintro _ ⟨j, rfl⟩; exact q11 w j 0⟩
  exact ⟨le_ciSup hbdd k, ciSup_le fun j => q11 w j k⟩

lemma q14 : Function.Injective q12 := by
  intro w₁ w₂ heq
  by_contra hne
  have hex : ∃ j : ℕ, w₁ j ≠ w₂ j := by grind
  classical
  let j := Nat.find hex
  have hj_ne : w₁ j ≠ w₂ j := Nat.find_spec hex
  have hj_eq : ∀ i < j, w₁ i = w₂ i := fun i q5 => by aesop
  have hprev : q2 w₁ j = q2 w₂ j := q3 hj_eq
  have h1 := q13 w₁ (j + 1)
  have h2 := q13 w₂ (j + 1)
  rw [heq] at h1
  have hBp1 : (0 : ℝ) < q0 ^ (j + 1) := pow_pos q1 (j + 1)
  cases hw1 : w₁ j <;> cases hw2 : w₂ j
  · grind
  · -- w₁ j = false, w₂ j = true: q5 w₁ (j+1) < q4 w₂ (j+1)
    have hlt : q5 w₁ (j + 1) < q4 w₂ (j + 1) := by
      unfold q5 q4
      apply div_lt_div_of_pos_right _ hBp1
      simp only [q2, hw1, hw2, hprev, Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_add,
        Int.cast_one]
      linarith
    linarith [h1.2, h2.1]
  · -- w₁ j = true, w₂ j = false: q5 w₂ (j+1) < q4 w₁ (j+1)
    have hlt : q5 w₂ (j + 1) < q4 w₁ (j + 1) := by
      unfold q5 q4
      apply div_lt_div_of_pos_right _ hBp1
      simp only [q2, hw1, hw2, hprev, Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_add,
        Int.cast_one]
      linarith
    linarith [h2.2, h1.1]
  · grind

lemma q15 (w : ℕ → Bool) (j : ℕ) :
    Int.fract (q12 w * (3 / 2 : ℝ) ^ (8 * j)) ∈ Set.Icc (0 : ℝ) (1 / 10) := by
  have hpow : (3 / 2 : ℝ) ^ (8 * j) = q0 ^ j := by
    unfold q0
    rw [pow_mul]
  rw [hpow]
  have hmem := q13 w j
  have hBp : (0 : ℝ) < q0 ^ j := pow_pos q1 j
  have hlo : (q2 w j : ℝ) ≤ q12 w * q0 ^ j := by
    have := hmem.1
    unfold q4 at this
    exact (div_le_iff₀ hBp).mp this
  have hhi : q12 w * q0 ^ j ≤ (q2 w j : ℝ) + 1 / 10 := by
    have := hmem.2
    unfold q5 at this
    exact (le_div_iff₀ hBp).mp this
  have hfloor : ⌊q12 w * q0 ^ j⌋ = q2 w j := by
    rw [Int.floor_eq_iff]
    refine ⟨hlo, lt_of_le_of_lt hhi ?_⟩
    exact add_lt_add_right (by norm_num : (1 / 10 : ℝ) < 1) (q2 w j : ℝ) |> fun h => by omega
  rw [Int.fract, hfloor]
  exact ⟨by linarith, by linarith⟩

lemma q16 (w : ℕ → Bool) :
    ¬ IsEquidistributedModuloOne (fun n => q12 w * (3 / 2 : ℝ) ^ n) := by
  intro heq
  have hlim := heq 0 (1 / 10) (by norm_num) (Set.Icc_subset_Icc (by norm_num) (by norm_num))
  have htarget : ((1 / 10 : ℝ) - 0) / (1 - 0) = 1 / 10 := by norm_num
  rw [htarget] at hlim
  have hev : ∀ᶠ n : ℕ in atTop,
      (((Finset.range n).filter
        (fun m => Int.fract (q12 w * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10))).card : ℝ) /
        (n : ℝ) < 1 / 8 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (1 / 10 : ℝ) < 1 / 8))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let N := max N₀ 1
  have h8N : N₀ ≤ 8 * N := by omega
  have hlt := hN₀ (8 * N) h8N
  have hcard_ge : N ≤ ((Finset.range (8 * N)).filter
      (fun m => Int.fract (q12 w * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10))).card := by
    have hsub : (Finset.range N).image (fun j => 8 * j) ⊆
        (Finset.range (8 * N)).filter
          (fun m => Int.fract (q12 w * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10)) := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨j, hj, rfl⟩ := hm
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, q15 w j⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range] at h1
    exact h1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hcard_real : (N : ℝ) ≤ (((Finset.range (8 * N)).filter
      (fun m => Int.fract (q12 w * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10))).card : ℝ) := by
    exact_mod_cast hcard_ge
  have hge : (1 / 8 : ℝ) ≤
      (((Finset.range (8 * N)).filter
        (fun m => Int.fract (q12 w * (3 / 2 : ℝ) ^ m) ∈ Set.Icc (0 : ℝ) (1 / 10))).card : ℝ) /
        ((8 * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    linarith
  linarith

lemma q17 : Set.Countable {x : ℝ | IsAlgebraic ℚ x} := by simp

lemma q18 :
    ∃ w : ℕ → Bool, Transcendental ℚ (q12 w) := by
  by_contra hall
  push Not at hall
  have hrange : Set.range q12 ⊆ {x : ℝ | IsAlgebraic ℚ x} := by
    rintro _ ⟨w, rfl⟩
    exact not_not.mp (hall w)
  have hcount_range : (Set.range q12).Countable := q17.mono hrange
  have hcount_fn : Countable (ℕ → Bool) := by
    have : Countable (Set.range q12) := hcount_range.to_subtype
    exact Function.Injective.countable (f := fun w => (⟨q12 w, ⟨w, rfl⟩⟩ : Set.range q12))
      fun w₁ w₂ h => q14 (congr_arg Subtype.val h)
  -- Cantor diagonalization: `ℕ → Bool` is not countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n => !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hdiag := congr_fun hn n
  simp only [g] at hdiag
  cases h : f n n <;> simp [h] at hdiag

end OMAEquidist

theorem OMA.solution :
    type_of% @Equidistribution.isEquidistributedModuloOne_transcendental_three_halves_pow := by
  intro hall
  obtain ⟨w, hw_trans⟩ := OMAEquidist.q18
  exact OMAEquidist.q16 w (hall (OMAEquidist.q12 w) hw_trans)
