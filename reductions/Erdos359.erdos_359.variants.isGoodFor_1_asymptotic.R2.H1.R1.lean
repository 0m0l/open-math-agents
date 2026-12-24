import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2
import Mathlib

/-!
# Proper consecutive sums and reciprocal windows
Credit: @connoranderson
-/

open Filter Asymptotics Finset
namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1

theorem block_lower {A : ℕ → ℕ} (ha : Monotone A) {i j : ℕ} :
    (j+1-i) * A i ≤ ∑ t ∈ Icc i j, A t := by
  have h : (∑ _ ∈ Icc i j, A i) ≤ ∑ t ∈ Icc i j, A t :=
    sum_le_sum fun _ h => ha (mem_Icc.mp h).1
  simpa [Nat.card_Icc] using h

theorem block_upper {A : ℕ → ℕ} (ha : Monotone A) {i j : ℕ} :
    (∑ t ∈ Icc i j, A t) ≤ (j+1-i) * A j := by
  have h : (∑ t ∈ Icc i j, A t) ≤ ∑ _ ∈ Icc i j, A j :=
    sum_le_sum fun _ h => ha (mem_Icc.mp h).2
  simpa [Nat.card_Icc] using h

/-- A block starting before the square root must end before its double. -/
theorem early_row {A : ℕ → ℕ} (ha : Monotone A) (hp : ∀ i, i+1 ≤ A i)
    {N i : ℕ} (hi : i < N.sqrt) :
    ((range (N+1)).filter fun j => i < j ∧ ∑ t ∈ Icc i j, A t ≤ N).card ≤
      2*N.sqrt := by
  apply le_trans (b := (range (2*N.sqrt)).card) _ (card_range _).le
  apply card_le_card
  intro j hj
  obtain ⟨_, _, hb⟩ := mem_filter.mp hj
  apply mem_range.mpr
  by_contra! h
  have hsub : Icc N.sqrt (2*N.sqrt) ⊆ Icc i j :=
    Icc_subset_Icc hi.le h
  have hle := (sum_le_sum_of_subset hsub (f := A)).trans hb
  have h1 := block_lower (i := N.sqrt) (j := 2*N.sqrt) ha
  rw [show 2*N.sqrt+1-N.sqrt = N.sqrt+1 by omega] at h1
  exact (Nat.lt_succ_sqrt N).not_ge
    ((Nat.mul_le_mul_left _ (hp N.sqrt)).trans (h1.trans hle))

theorem late_row {A : ℕ → ℕ} (ha : Monotone A) (hp : ∀ i, i+1 ≤ A i)
    (N i : ℕ) :
    ((range (N+1)).filter fun j => i < j ∧ ∑ t ∈ Icc i j, A t ≤ N).card ≤
      N / A i := by
  have hpos : 0 < A i := by have := hp i; omega
  apply le_trans (b := (Ico i (i + N / A i)).card) _ (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])
  apply card_le_card
  intro j hj
  obtain ⟨_, hij, hb⟩ := mem_filter.mp hj
  have h := (Nat.le_div_iff_mul_le hpos).mpr ((block_lower ha).trans hb)
  exact mem_Ico.mpr ⟨hij.le, by omega⟩

/-- With the endpoint fixed, all lengths from two through N / A j work
once j is past the square-root cutoff. -/
theorem late_column {A : ℕ → ℕ} (ha : Monotone A) (hp : ∀ i, i+1 ≤ A i)
    {N j : ℕ} (hj : N.sqrt ≤ j) (hj' : j ≤ N) :
    N / A j ≤ ((range (N+1)).filter fun i => i < j ∧ ∑ t ∈ Icc i j, A t ≤ N).card + 1 := by
  let q := N / A j
  have hdiv : q * A j ≤ N := Nat.div_mul_le_self _ _
  have hq : q ≤ j := by
    by_contra! h
    have h1 : N.sqrt + 1 ≤ q := by omega
    have h2 : N.sqrt + 1 ≤ A j := by have := hp j; omega
    exact (Nat.lt_succ_sqrt N).not_ge ((Nat.mul_le_mul h1 h2).trans hdiv)
  change q ≤ _
  have hle : Ico (j+1-q) j ⊆ ((range (N+1)).filter fun i =>
      i < j ∧ ∑ t ∈ Icc i j, A t ≤ N) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), h₂, (block_upper ha).trans ?_⟩
    exact le_trans (Nat.mul_le_mul_right _ (show j+1-i ≤ q by omega)) hdiv
  have h := card_le_card hle
  rw [Nat.card_Ico] at h
  omega

/-- A two-sided estimate using a single reciprocal sum, for arbitrary
increasing positive inputs. The error in the number of blocks is at most 2(N+1). -/
theorem reciprocal_window {A : ℕ → ℕ} (ha : Monotone A) (hp : ∀ i, i+1 ≤ A i)
    (N : ℕ) :
    |(((range (N+1) ×ˢ range (N+1)).filter fun ij =>
      ij.1 < ij.2 ∧ ∑ t ∈ Icc ij.1 ij.2, A t ≤ N).card : ℝ) -
      (N : ℝ) * (∑ i ∈ range (N+1), if N.sqrt ≤ i then (A i : ℝ)⁻¹ else 0)| ≤
        2 * ((N : ℝ)+1) := by
  let r := range (N+1)
  let b := fun i j : ℕ => i < j ∧ ∑ t ∈ Icc i j, A t ≤ N
  let _ : DecidableRel b := fun i j => by unfold b; infer_instance
  let w := fun i => if N.sqrt ≤ i then (A i : ℝ)⁻¹ else 0
  let count := fun i j => if b i j then (1 : ℝ) else 0
  have hn (i : ℕ) : (0 : ℝ) < A i := by
    exact_mod_cast (show 0 < A i by have := hp i; omega)
  have heq : (((range (N+1) ×ˢ range (N+1)).filter fun ij =>
        ij.1 < ij.2 ∧ ∑ t ∈ Icc ij.1 ij.2, A t ≤ N).card : ℝ) =
      ∑ i ∈ r, ∑ j ∈ r, count i j := by
    unfold count
    rw [← sum_product r r (fun ij => if b ij.1 ij.2 then (1 : ℝ) else 0), sum_boole]
  rw [heq]
  change |(∑ i ∈ r, ∑ j ∈ r, count i j) - (N : ℝ) * ∑ i ∈ r, w i| ≤ _
  rw [mul_sum, abs_sub_le_iff]
  constructor
  · let cap := fun i => if i < N.sqrt then 2*(N.sqrt : ℝ) else 0
    have hcap : (∑ i ∈ r, cap i) ≤ 2*((N : ℝ)+1) := by
      have hsub : (r.filter fun i => i < N.sqrt) ⊆ range N.sqrt :=
        fun _ hi => mem_range.mpr (mem_filter.mp hi).2
      have hc := card_le_card hsub
      rw [card_range] at hc
      unfold cap
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hsq : (N.sqrt : ℝ)*N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
      have hcr : (((r.filter fun i => i < N.sqrt).card) : ℝ) ≤ N.sqrt := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg N.sqrt : (0:ℝ) ≤ _)]
    rw [← sum_sub_distrib]
    refine le_trans (sum_le_sum ?_) hcap
    intro i hi
    unfold count
    rw [sum_boole]
    have hlate : (((r.filter fun j => b i j).card) : ℝ) ≤ N / (A i : ℝ) := by
      rw [le_div_iff₀ (hn i)]
      exact_mod_cast (Nat.mul_le_mul_right (A i) (late_row ha hp N i)).trans
        (Nat.div_mul_le_self _ _)
    by_cases h : i < N.sqrt
    · simp only [cap, w, h, if_true, if_neg (not_le.mpr h), mul_zero, sub_zero]
      exact_mod_cast early_row ha hp h
    · simp only [cap, w, h, if_false, if_pos (le_of_not_gt h), sub_nonpos]
      rwa [← div_eq_mul_inv]
  · rw [sum_comm (s := r) (t := r) (f := count), ← sum_sub_distrib]
    have ht : (∑ _ ∈ r, (2 : ℝ)) = 2*((N : ℝ)+1) := by
      simp [r, mul_comm]
    rw [← ht]
    apply sum_le_sum
    intro j hj
    unfold count
    rw [sum_boole]
    unfold w
    split_ifs with h
    · rw [← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ (hn j)]
      have hpos : 0 < A j := by have := hp j; omega
      have hl := late_column ha hp h (Nat.le_of_lt_succ (mem_range.mp hj))
      have hq := Nat.mul_le_mul_right (A j) (Nat.add_le_add_right hl 1)
      rw [show (r.filter fun i => b i j).card = ((range (N+1)).filter fun i =>
        i < j ∧ ∑ t ∈ Icc i j, A t ≤ N).card from rfl]
      rw [add_comm (2 : ℝ)]
      have hl' := Nat.lt_div_mul_add (a := N) hpos
      rw [add_mul, one_mul] at hq
      have hv := le_trans hl'.le hq
      rw [add_mul, one_mul] at hv
      norm_cast
      nlinarith
    · rw [mul_zero]
      have := Nat.cast_nonneg ((r.filter fun i => b i j).card) (α := ℝ)
      linarith

theorem scaled_error {A : ℕ → ℕ} (ha : Monotone A) (hp : ∀ i, i+1 ≤ A i)
    {N : ℕ} (hN : 0 < N) :
    |(((range (N+1) ×ˢ range (N+1)).filter fun ij =>
      ij.1 < ij.2 ∧ ∑ t ∈ Icc ij.1 ij.2, A t ≤ N).card : ℝ) / (N * Real.log 2) -
      (∑ i ∈ range (N+1), if N.sqrt ≤ i then (A i : ℝ)⁻¹ else 0) / Real.log 2| ≤
        4 / Real.log 2 := by
  let B : ℝ := ((range (N+1) ×ˢ range (N+1)).filter fun ij =>
      ij.1 < ij.2 ∧ ∑ t ∈ Icc ij.1 ij.2, A t ≤ N).card
  let R := ∑ i ∈ range (N+1), if N.sqrt ≤ i then (A i : ℝ)⁻¹ else 0
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : |B - N*R| ≤ 2*((N : ℝ)+1) := reciprocal_window ha hp N
  change |B/(N * Real.log 2) - R/Real.log 2| ≤ _
  rw [← div_div, ← sub_div, abs_div, abs_of_pos hl]
  apply div_le_div_of_nonneg_right _ hl.le
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', div_le_iff₀ hn']
  linarith

theorem transfer {A : ℕ → ℕ} (ha : Monotone A) (hp : ∀ i, i+1 ≤ A i)
    (hg : (fun k => (A k : ℝ)) =o[atTop] (fun k : ℕ => (k+1 : ℝ)*Real.log k)) :
    let D (k : ℕ) := Real.log k / ((A k : ℝ)/(k+1 : ℝ))
    let S (k : ℕ) := (∑ i ∈ range (A k+1),
      if (A k).sqrt ≤ i then (A i : ℝ)⁻¹ else 0) / Real.log 2
    let B (k : ℕ) := (((range (A k+1) ×ˢ range (A k+1)).filter fun ij =>
      ij.1 < ij.2 ∧ ∑ t ∈ Icc ij.1 ij.2, A t ≤ A k).card : ℝ) / (A k * Real.log 2)
    (B ~[atTop] D ↔ S ~[atTop] D) := by
  intro D S B
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have herr : (B - S) =o[atTop] D := by
    apply IsLittleO.of_bound
    intro c hc
    filter_upwards [hg.bound (show 0 < c*Real.log 2/4 by positivity),
      eventually_ge_atTop (1 : ℕ)] with k hk hk1
    have hAk : 0 < A k := by have := hp k; omega
    have hp' : 0 < (A k : ℝ) := by positivity
    have hk' : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have hd : 0 ≤ D k := by unfold D; positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd]
    refine le_trans (scaled_error ha hp hAk) ?_
    simp only [Real.norm_eq_abs, abs_of_pos hp', abs_of_nonneg
      (show 0 ≤ (k+1 : ℝ)*Real.log k by positivity)] at hk
    unfold D
    rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ hl hp']
    nlinarith
  constructor
  · intro h
    apply (h.add_isLittleO herr.neg_left).congr_left
    filter_upwards with k
    simp
  · intro h
    apply (h.add_isLittleO herr).congr_left
    filter_upwards with k
    simp

/-- A sublogarithmic upper bound for the average gap. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k => (A k : ℝ)) =o[atTop] (fun k : ℕ => (k+1 : ℝ)*Real.log k)

/-- One-dimensional reciprocal mass, with no interval counts. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k : ℕ => (∑ i ∈ range (A k+1),
      if (A k).sqrt ≤ i then (A i : ℝ)⁻¹ else 0) / Real.log 2) ~[atTop]
        (fun k : ℕ => Real.log k / ((A k : ℝ)/(k+1 : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2.H1 := by
  intro h₁ h₂ A hA
  have hp : ∀ i, i+1 ≤ A i := by
    intro i
    induction i with
    | zero => simp [hA.1]
    | succ i ih =>
      exact (Nat.succ_le_succ ih).trans (hA.2.1 (Nat.lt_succ_self i))
  exact (transfer hA.2.1.monotone hp (h₁ A hA)).mpr (h₂ A hA)

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1
