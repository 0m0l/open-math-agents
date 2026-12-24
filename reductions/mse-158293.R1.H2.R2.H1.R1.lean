import OMAReductions.R_mse_158293_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
The entropy bound for parity words is split into a first moment part and an entropy part.

`H1` : most windows of length `L` contain at least `(2/3-η)L` odd terms.
`H2` : a parity word is rarely heavier than `2^(-c)`, where `c` is the smaller of `2L/3` and twice
the excess of odd terms over even terms, up to `ηL`. This asks for nothing when the odd and even
terms are equal in number, and it asks for the full rate only when two thirds of the terms are odd.

`main` combines the two. `steps_of_target` proves the converse, so the split loses nothing: the two
steps together are equivalent to the target. The converse for `H1` uses the weighted count
of the distinct parity words, each with weight `2^(-n)` for `n` odd terms. It is at most `2`, which holds since an even term is always followed
by an odd term. Both steps are statements about the single orbit of `2` and remain open here.
-/

namespace OMA.R_mse_158293_R1_H2_R2_H1_R1

open OMA.S_mse_158293 Filter Topology Finset

/-- Most windows contain at least `(2/3-η)L` odd terms. -/
def H1 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  (((range K).filter fun k =>
    ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < (2 / 3 - η) * (L : ℝ)).card : ℝ) ≤ η * K

open scoped Classical in
/-- Parity words are rarely heavier than the rate given by the excess of odd terms. -/
def H2 : Prop := ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
  (((range K).filter fun k =>
    (K : ℝ) < (2 : ℝ) ^ (min (2 / 3 * (L : ℝ))
        (2 * (2 * ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) - L)) - η * L) *
      (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)).card : ℝ)
    ≤ η * K

open scoped Classical in
theorem main : H1 → H2 → OMA.R_mse_158293_R1_H2_R2.H1 := by
  intro h1 h2 η hη
  have hδ : 0 < η / 8 := by positivity
  filter_upwards [h1 _ hδ, h2 _ hδ] with L a b
  filter_upwards [a, b] with K a b
  have sub : ((range K).filter fun k =>
      (K : ℝ) < (2 : ℝ) ^ ((2 / 3 - η) * (L : ℝ)) *
        (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)) ⊆
      ((range K).filter fun k =>
        ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < (2 / 3 - η / 8) * (L : ℝ)) ∪
      ((range K).filter fun k =>
        (K : ℝ) < (2 : ℝ) ^ (min (2 / 3 * (L : ℝ))
            (2 * (2 * ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) - L)) - η / 8 * L) *
          (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)) := by
    intro k hk
    rw [mem_filter] at hk
    rw [mem_union, mem_filter, mem_filter]
    by_cases hc : ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < (2 / 3 - η / 8) * (L : ℝ)
    · exact Or.inl ⟨hk.1, hc⟩
    · right
      refine ⟨hk.1, hk.2.trans_le ?_⟩
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hL : 0 ≤ η * (L : ℝ) := by positivity
      have hm : 2 / 3 * (L : ℝ) - η / 2 * L ≤ min (2 / 3 * (L : ℝ))
          (2 * (2 * ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) - L)) := by
        apply le_min
        · nlinarith
        · have := not_lt.mp hc
          nlinarith
      nlinarith
  have c := (card_le_card sub).trans (card_union_le _ _)
  have c' := (Nat.cast_le (α := ℝ)).mpr c
  rw [Nat.cast_add] at c'
  have hK : 0 ≤ η * (K : ℝ) := by positivity
  refine c'.trans ((add_le_add a b).trans ?_)
  linarith

/-! ### The converse -/

lemma next_odd {k : ℕ} (h : u k % 2 = 0) : u (k + 1) % 2 = 1 := by
  have hs : u (k + 1) = f (u k) := Function.iterate_succ_apply' _ _ _
  rw [hs]
  unfold f
  split_ifs <;> omega

lemma ones_succ (k L : ℕ) :
    ∑ i ∈ range (L + 1), u (k + i) % 2 = (∑ i ∈ range L, u (k + 1 + i) % 2) + u k % 2 := by
  rw [sum_range_succ']
  simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- Weighted count of distinct parity words with a common first letter. -/
lemma weight_le_one (L : ℕ) : ∀ (m c : ℕ) (S : Finset ℕ),
    (∀ j ∈ S, ∀ k ∈ S, (∀ i < L, u (j + m + i) % 2 = u (k + m + i) % 2) → j = k) →
    (∀ k ∈ S, u (k + m) % 2 = c) →
    ∑ k ∈ S, (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + m + i) % 2) ≤ 1 := by
  induction L with
  | zero =>
    intro m c S inj _
    have hS : S.card ≤ 1 := card_le_one.mpr fun j hj k hk =>
      inj j hj k hk fun i hi => absurd hi (Nat.not_lt_zero i)
    simp only [range_zero, sum_empty, pow_zero, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hS
  | succ L ih =>
    intro m c S inj hc
    have step : ∀ d : ℕ, ∑ k ∈ S.filter (fun k => u (k + (m + 1)) % 2 = d),
        (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + (m + 1) + i) % 2) ≤ 1 := by
      intro d
      apply ih (m + 1) d
      · intro j hj k hk h
        rw [mem_filter] at hj hk
        apply inj j hj.1 k hk.1
        intro i hi
        rcases i with _ | i
        · simp only [Nat.add_zero]
          rw [hc j hj.1, hc k hk.1]
        · have := h i (by omega)
          rw [show j + m + (i + 1) = j + (m + 1) + i by omega,
            show k + m + (i + 1) = k + (m + 1) + i by omega]
          exact this
      · intro k hk
        exact (mem_filter.mp hk).2
    have total : ∑ k ∈ S, (1 / 2 : ℝ) ^ (∑ i ∈ range (L + 1), u (k + m + i) % 2) =
        (∑ k ∈ S, (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + (m + 1) + i) % 2)) * (1 / 2) ^ c := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [ones_succ, hc k hk, pow_add, show k + m + 1 = k + (m + 1) by omega]
    rw [total]
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0
      have all : S.filter (fun k => u (k + (m + 1)) % 2 = 1) = S := by
        apply filter_true_of_mem
        intro k hk
        exact next_odd (hc k hk)
      have := step 1
      rw [all] at this
      simpa using this
    · have split := sum_filter_add_sum_filter_not S (fun k => u (k + (m + 1)) % 2 = 1)
        (fun k => (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + (m + 1) + i) % 2))
      have other : S.filter (fun k => ¬ u (k + (m + 1)) % 2 = 1) =
          S.filter (fun k => u (k + (m + 1)) % 2 = 0) := by
        apply filter_congr
        intro k _
        omega
      rw [other] at split
      have h2 : ∑ k ∈ S, (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + (m + 1) + i) % 2) ≤ 2 := by
        have := step 1
        have := step 0
        linarith
      have hp : (1 / 2 : ℝ) ^ c ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ c ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hpos
          _ = _ := pow_one _
      calc _ ≤ (2 : ℝ) * (1 / 2) := mul_le_mul h2 hp (by positivity) (by norm_num)
        _ = 1 := by norm_num

lemma weight_le_two (L : ℕ) (S : Finset ℕ)
    (inj : ∀ j ∈ S, ∀ k ∈ S, (∀ i < L, u (j + i) % 2 = u (k + i) % 2) → j = k) :
    ∑ k ∈ S, (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + i) % 2) ≤ 2 := by
  have part : ∀ d : ℕ, ∑ k ∈ S.filter (fun k => u k % 2 = d),
      (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + i) % 2) ≤ 1 := by
    intro d
    exact weight_le_one L 0 d _
      (fun j hj k hk h => inj j (mem_filter.mp hj).1 k (mem_filter.mp hk).1 h)
      (fun k hk => (mem_filter.mp hk).2)
  have split := sum_filter_add_sum_filter_not S (fun k => u k % 2 = 1)
    (fun k => (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + i) % 2))
  have other : S.filter (fun k => ¬ u k % 2 = 1) = S.filter (fun k => u k % 2 = 0) := by
    apply filter_congr
    intro k _
    omega
  rw [other] at split
  have := part 1
  have := part 0
  linarith

open scoped Classical in
/-- Light words with few odd terms cover few times. -/
lemma few_light (L K : ℕ) (A B : ℝ) :
    (((range K).filter fun k => ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < A ∧
      (2 : ℝ) ^ B * (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)
        ≤ K).card : ℝ) ≤ 2 * (2 : ℝ) ^ (A - B) * K := by
  set S := (range K).filter fun k => ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < A ∧
      (2 : ℝ) ^ B * (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)
        ≤ K with hS
  let w : ℕ → Fin L → ℕ := fun k i => u (k + i) % 2
  obtain ⟨T, hTS, hTi, hTj⟩ : ∃ T ⊆ S, T.image w = S.image w ∧ Set.InjOn w T := by
    obtain ⟨T, h1, h2, h3⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := w) (S : Set ℕ)
      (S.image w) (by rw [Finset.coe_image]; exact Set.surjOn_image w S)
    exact ⟨T, by exact_mod_cast h1, h3, h2⟩
  have inj : ∀ j ∈ T, ∀ k ∈ T, (∀ i < L, u (j + i) % 2 = u (k + i) % 2) → j = k :=
    fun j hj k hk h => hTj hj hk (funext fun i => h i i.isLt)
  have cover : S ⊆ T.biUnion fun k =>
      (range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2 := by
    intro j hj
    have : w j ∈ T.image w := by rw [hTi]; exact mem_image_of_mem w hj
    obtain ⟨k, hk, e⟩ := mem_image.mp this
    rw [mem_biUnion]
    refine ⟨k, hk, mem_filter.mpr ⟨(mem_filter.mp hj).1, fun i hi => ?_⟩⟩
    exact (congrFun e ⟨i, hi⟩).symm
  have c := (Nat.cast_le (α := ℝ)).mpr ((card_le_card cover).trans card_biUnion_le)
  rw [Nat.cast_sum] at c
  have each : ∀ k ∈ T,
      (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ) ≤
        (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + i) % 2) * ((2 : ℝ) ^ (A - B) * K) := by
    intro k hk
    obtain ⟨_, ho, hn⟩ := mem_filter.mp (hTS hk)
    have hB : (0 : ℝ) < 2 ^ B := Real.rpow_pos_of_pos two_pos _
    have e1 : (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ) ≤
        K / 2 ^ B := by
      rw [le_div_iff₀ hB, mul_comm]
      exact hn
    refine e1.trans ?_
    have e2 : (1 / 2 : ℝ) ^ (∑ i ∈ range L, u (k + i) % 2) * (2 : ℝ) ^ (A - B) =
        (2 : ℝ) ^ (A - ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ)) / 2 ^ B := by
      rw [Real.rpow_sub two_pos, Real.rpow_sub two_pos, Real.rpow_natCast, one_div, inv_pow]
      field_simp
    rw [← mul_assoc, e2, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hB.le
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (A - ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ)) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) this
  refine c.trans ((sum_le_sum each).trans ?_)
  rw [← sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_le_two L T inj) (by positivity)

open scoped Classical in
/-- Both steps follow from the target, so the split is an equivalence. -/
theorem steps_of_target (h : OMA.R_mse_158293_R1_H2_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro η hη
    have hδ : 0 < η / 2 := by positivity
    have lim : Tendsto (fun L : ℕ => 2 * ((2 : ℝ) ^ (-(η / 2))) ^ L) atTop (𝓝 (2 * 0)) := by
      apply Tendsto.const_mul
      apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [mul_zero] at lim
    filter_upwards [h _ hδ, lim.eventually (gt_mem_nhds hδ)] with L a hL
    filter_upwards [a] with K a
    have light := few_light L K ((2 / 3 - η) * L) ((2 / 3 - η / 2) * L)
    have e : (2 : ℝ) ^ ((2 / 3 - η) * (L : ℝ) - (2 / 3 - η / 2) * L) =
        ((2 : ℝ) ^ (-(η / 2))) ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [e] at light
    have sub : ((range K).filter fun k =>
        ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < (2 / 3 - η) * (L : ℝ)) ⊆
        ((range K).filter fun k =>
          (K : ℝ) < (2 : ℝ) ^ ((2 / 3 - η / 2) * (L : ℝ)) *
            (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)) ∪
        ((range K).filter fun k =>
          ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) < (2 / 3 - η) * (L : ℝ) ∧
          (2 : ℝ) ^ ((2 / 3 - η / 2) * (L : ℝ)) *
            (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)
              ≤ K) := by
      intro k hk
      rw [mem_filter] at hk
      rw [mem_union, mem_filter, mem_filter]
      rcases lt_or_ge (K : ℝ) ((2 : ℝ) ^ ((2 / 3 - η / 2) * (L : ℝ)) *
        (((range K).filter fun j => ∀ i < L, u (j + i) % 2 = u (k + i) % 2).card : ℝ)) with q | q
      · exact Or.inl ⟨hk.1, q⟩
      · exact Or.inr ⟨hk.1, hk.2, q⟩
    have c := (Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at c
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hL.le hK
    refine c.trans ((add_le_add a light).trans ?_)
    linarith
  · intro η hη
    filter_upwards [h η hη] with L a
    filter_upwards [a] with K a
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) a
    apply monotone_filter_right
    intro k _ hk
    refine lt_of_lt_of_le hk ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := min_le_left (2 / 3 * (L : ℝ))
      (2 * (2 * ((∑ i ∈ range L, u (k + i) % 2 : ℕ) : ℝ) - L))
    linarith

end OMA.R_mse_158293_R1_H2_R2_H1_R1
