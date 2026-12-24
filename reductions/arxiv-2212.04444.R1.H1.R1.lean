import OMAReductions.R_arxiv_2212_04444_R1

-- Reduction arxiv-2212.04444.R1.H1.R1 of step arxiv-2212.04444.R1.H1
-- Credit: @ytako6706-max
-- For k >= 3 numerics indicate that the minimizer which overtakes the two-axis configuration
-- has k points on each of two axes and one point on their bisector.  H1 is the global
-- optimality of that one-parameter family; monotonicity of transition on k >= 3 follows.
-- H2 and H3 are the two remaining small cases.

namespace OMA.R_arxiv_2212_04444_R1_H1_R1

open OMA.S_arxiv_2212_04444
open scoped BigOperators

/-- Global optimality of the (k,1,k) family: if no member of the family beats the repeated
axes, then no unit configuration of 2k+1 points does. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ p : ℝ, 0 < p →
    (∀ α : ℝ, 1 ≤ (k : ℝ) * |Real.cos α| ^ p + 2 * |Real.cos (α / 2)| ^ p) →
    ∀ X : Configuration (2 * k + 1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X

def H2 : Prop := transition 1 ≤ transition 2

def H3 : Prop := transition 2 ≤ transition 3

lemma ang_unit (θ : ℕ → ℝ) (N : ℕ) :
    UnitConfiguration (fun i : Fin N => ![Real.cos (θ i.val), Real.sin (θ i.val)]) := by
  intro i
  simp [ Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma pot_ang (θ : ℕ → ℝ) (N : ℕ) (p : ℝ) :
    framePotential p (fun i : Fin N => ![Real.cos (θ i.val), Real.sin (θ i.val)])
      = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |Real.cos (θ i - θ j)| ^ p) - N := by
  have h : ∀ i j : Fin N,
      (∑ c : Fin 2, ![Real.cos (θ i.val), Real.sin (θ i.val)] c
        * ![Real.cos (θ j.val), Real.sin (θ j.val)] c)
      = Real.cos (θ i.val - θ j.val) := by
    intro i j
    simp [Fin.sum_univ_two, Real.cos_sub]
  unfold framePotential
  have h1 : ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i,
        Real.rpow |∑ c : Fin 2, ![Real.cos (θ i.val), Real.sin (θ i.val)] c
          * ![Real.cos (θ j.val), Real.sin (θ j.val)] c| p)
      = (∑ j : Fin N, |Real.cos (θ i.val - θ j.val)| ^ p) - 1 := by
    intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    simp only [h, Real.rpow_eq_pow, sub_self, Real.cos_zero, abs_one, Real.one_rpow]
  simp only [h1]
  rw [Finset.sum_sub_distrib]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range N, |Real.cos (θ i - θ j)| ^ p) N]
  simp only [← Fin.sum_univ_eq_sum_range (fun j => |Real.cos (θ _ - θ j)| ^ p) N]
  simp

lemma repeated_eq (k : ℕ) : repeatedAxes k = fun i : Fin (2 * k + 1) =>
    ![Real.cos ((fun n : ℕ => if n < k + 1 then (0:ℝ) else Real.pi / 2) i.val), Real.sin ((fun n : ℕ => if n < k + 1 then (0:ℝ) else Real.pi / 2) i.val)] := by
  funext i c
  unfold repeatedAxes
  by_cases h : i.val ≤ k
  · have h' : i.val < k + 1 := by omega
    fin_cases c <;> simp [h, h']
  · have h' : ¬ i.val < k + 1 := by omega
    fin_cases c <;> simp [h, h']

lemma pot_two (θ : ℕ → ℝ) (k : ℕ) (p : ℝ) (hp : 0 < p)
    (a : ∀ n ∈ Finset.range (k + 1), θ n = 0)
    (b : ∀ n ∈ Finset.range k, θ (k + 1 + n) = Real.pi / 2) :
    framePotential p (fun i : Fin (2 * k + 1) => ![Real.cos (θ i.val), Real.sin (θ i.val)])
      = 2 * (k : ℝ) ^ 2 := by
  rw [pot_ang θ]
  have e : 2 * k + 1 = (k + 1) + k := by omega
  rw [e]
  have a' : ∀ n ∈ Finset.range k, θ n = 0 := fun n hn =>
    a n (Finset.range_subset_range.mpr (Nat.le_succ k) hn)
  have a'' : θ k = 0 := a k (Finset.self_mem_range_succ k)
  simp only [Finset.sum_range_add _ (k + 1) k, Finset.sum_range_succ]
  simp +contextual only [a', a'', b, Finset.sum_add_distrib]
  simp [Real.zero_rpow hp.ne']
  ring

lemma pot_repeated (k : ℕ) (p : ℝ) (hp : 0 < p) :
    framePotential p (repeatedAxes k) = 2 * (k : ℝ) ^ 2 := by
  rw [repeated_eq]
  refine pot_two (fun n : ℕ => if n < k + 1 then (0:ℝ) else Real.pi / 2) k p hp ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    exact if_pos hn
  · intro n _
    exact if_neg (by omega)

lemma pot_three (θ : ℕ → ℝ) (k : ℕ) (α p : ℝ)
    (a : ∀ n ∈ Finset.range k, θ n = 0)
    (b : ∀ n ∈ Finset.range k, θ (k + n) = α)
    (c : θ (k + k) = α / 2) :
    framePotential p (fun i : Fin (2 * k + 1) => ![Real.cos (θ i.val), Real.sin (θ i.val)])
      = 2 * (k : ℝ) ^ 2
        + 2 * k * ((k : ℝ) * |Real.cos α| ^ p + 2 * |Real.cos (α / 2)| ^ p - 1) := by
  rw [pot_ang θ]
  have e : 2 * k + 1 = (k + k) + 1 := by omega
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_add]
  have d : α - α / 2 = α / 2 := by ring
  have d' : α / 2 - α = -(α / 2) := by ring
  simp +contextual only [a, b, c, Finset.sum_add_distrib]
  simp only [sub_self, sub_zero, zero_sub, d, d', Real.cos_neg, Real.cos_zero, abs_one,
    Real.one_rpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

lemma pot_family (k : ℕ) (α p : ℝ) :
    framePotential p (fun i : Fin (2 * k + 1) =>
        ![Real.cos ((fun n : ℕ => if n < k then (0:ℝ) else if n < k + k then α else α / 2) i.val),
          Real.sin ((fun n : ℕ => if n < k then (0:ℝ) else if n < k + k then α else α / 2) i.val)])
      = 2 * (k : ℝ) ^ 2
        + 2 * k * ((k : ℝ) * |Real.cos α| ^ p + 2 * |Real.cos (α / 2)| ^ p - 1) := by
  refine pot_three (fun n : ℕ => if n < k then (0:ℝ) else if n < k + k then α else α / 2)
    k α p ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    exact if_pos hn
  · intro n hn
    rw [Finset.mem_range] at hn
    show (if k + n < k then (0:ℝ) else if k + n < k + k then α else α / 2) = α
    rw [if_neg (by omega), if_pos (by omega)]
  · show (if k + k < k then (0:ℝ) else if k + k < k + k then α else α / 2) = α / 2
    rw [if_neg (by omega), if_neg (by omega)]

lemma family_necessary (k : ℕ) (hk : 1 ≤ k) (α p : ℝ) (hp : 0 < p)
    (h : ∀ X : Configuration (2 * k + 1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X) :
    1 ≤ (k : ℝ) * |Real.cos α| ^ p + 2 * |Real.cos (α / 2)| ^ p := by
  have := h _ (ang_unit (fun n : ℕ => if n < k then (0:ℝ) else if n < k + k then α else α / 2)
    (2 * k + 1))
  rw [pot_repeated k p hp, pot_family] at this
  have hk' : (0 : ℝ) < 2 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) * |Real.cos α| ^ p + 2 * |Real.cos (α / 2)| ^ p - 1) := by
    linarith
  have := nonneg_of_mul_nonneg_right this hk'
  linarith

lemma bdd (k : ℕ) (hk : 1 ≤ k) : BddAbove {p₀ : ℝ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2 * k + 1),
      UnitConfiguration X → framePotential p (repeatedAxes k) ≤ framePotential p X} := by
  refine ⟨2, fun p₀ hp₀ => ?_⟩
  by_contra hc
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set c : ℝ := -(1 / (2 * k)) with hc'
  have hc1 : -1 ≤ c := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hc2 : c ≤ 1 := by
    have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    linarith
  have key := family_necessary k hk (Real.arccos c) 2 (by norm_num)
    (hp₀ 2 (by norm_num) (not_le.mp hc))
  have h1 : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1 hc2
  have h2 : Real.cos (Real.arccos c / 2) ^ 2 = (1 + c) / 2 := by
    rw [Real.cos_sq, show 2 * (Real.arccos c / 2) = Real.arccos c by ring, h1]
    ring
  rw [Real.rpow_two, Real.rpow_two, sq_abs, sq_abs, h1, h2] at key
  have h3 : (k : ℝ) * c ^ 2 + 2 * ((1 + c) / 2) = 1 - 1 / (4 * k) := by
    rw [hc']
    field_simp
    ring
  have h4 : 0 < 1 / (4 * (k : ℝ)) := by positivity
  linarith

lemma mono_tail (h1 : H1) (k l : ℕ) (hk : 3 ≤ k) (hkl : k ≤ l) :
    transition k ≤ transition l := by
  unfold transition
  refine csSup_le_csSup (bdd l (by omega)) ⟨0, fun p hp hp0 => absurd hp0 (not_lt.mpr hp.le)⟩ ?_
  intro p₀ hp₀ p hp hpp X hX
  refine h1 l (by omega) p hp (fun α => ?_) X hX
  have := family_necessary k (by omega) α p hp (hp₀ p hp hpp)
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have h0 : 0 ≤ |Real.cos α| ^ p := Real.rpow_nonneg (abs_nonneg _) _
  have := mul_le_mul_of_nonneg_right hkl' h0
  linarith

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2212_04444_R1.H1 := by
  intro h1 h2 h3
  show MonotoneOn transition (Set.Ici 1)
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  have h23 : transition 2 ≤ transition 3 := h3
  have h12 : transition 1 ≤ transition 2 := h2
  rcases lt_or_ge a 3 with ha3 | ha3
  · rcases lt_or_ge b 3 with hb3 | hb3
    · interval_cases a <;> interval_cases b <;> linarith
    · have h3b := mono_tail h1 3 b le_rfl hb3
      interval_cases a <;> linarith
  · exact mono_tail h1 a b ha3 hab

end OMA.R_arxiv_2212_04444_R1_H1_R1
