import OMAStatements.S_wp_de_polignac_s_conjecture

/-!
# Separating prime pairs from triples by logarithmic weight

On the block [2^j, 2^(j+1)), each pair receives weight (j+1)/p.
A triple sieve of dimension three makes the total weight of pairs
with an intermediate prime summable. Thus even divergence of the
pair series, without a pointwise lower bound, forces infinitely many gaps.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R2

open Finset

private lemma block_bound (d B : ℕ) (C : ℝ)
    (sieve : ∀ i : ℕ, 0 < i → i < d → ∀ j : ℕ,
      ((((Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
        2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
        2 ^ (j / 10) ≤ (p + d).minFac).card : ℝ) * ((j : ℝ) + 1) ^ 3) ≤ C * 2 ^ j)
    (bound : ∀ p : ℕ, p.Prime → (p + d).Prime →
      (∀ q : ℕ, p < q → q < p + d → ¬ q.Prime) → p ≤ B)
    (s : Finset ℕ) (j : ℕ)
    (hs : ∀ p ∈ s, B < p ∧ p.Prime ∧ (p + d).Prime)
    (hj : ∀ p ∈ s, Nat.log 2 p = j) :
    (∑ p ∈ s, ((Nat.log 2 p : ℝ) + 1) / p) ≤
      ((Ioo 0 d).card : ℝ) * C * (1 / ((j : ℝ) + 1) ^ 2) := by
  let T (i : ℕ) := (Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
    2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
    2 ^ (j / 10) ≤ (p + d).minFac
  have lower (p : ℕ) (hp : p ∈ s) : 2 ^ j ≤ p := by
    rw [← hj p hp]
    exact Nat.pow_log_le_self 2 (hs p hp).2.1.ne_zero
  have cover : s ⊆ (Ioo 0 d).biUnion T := by
    intro p hp
    obtain ⟨hB, h₀, hd⟩ := hs p hp
    have hmid : ¬ (∀ q : ℕ, p < q → q < p + d → ¬ q.Prime) :=
      fun h => hB.not_ge (bound p h₀ hd h)
    push Not at hmid
    obtain ⟨q, hpq, hqd, hq⟩ := hmid
    refine mem_biUnion.mpr ⟨q - p, mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    rw [hj p hp] at hu
    have ht : 2 ^ (j / 10) ≤ p :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self j 10)).trans (lower p hp)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨lower p hp, hu⟩, ?_⟩
    rw [show p + (q - p) = q by omega, h₀.minFac_eq, hq.minFac_eq, hd.minFac_eq]
    exact ⟨ht, by omega, by omega⟩
  have hcard : (s.card : ℝ) ≤ ∑ i ∈ Ioo 0 d, ((T i).card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  have hcount : (s.card : ℝ) * ((j : ℝ) + 1) ^ 3 ≤
      ((Ioo 0 d).card : ℝ) * (C * 2 ^ j) := by
    apply le_trans (mul_le_mul_of_nonneg_right hcard (by positivity))
    rw [sum_mul]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := Ioo 0 d) fun i hi => sieve i (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2 j)
  calc
    _ ≤ ∑ _p ∈ s, ((j : ℝ) + 1) / 2 ^ j := by
      refine sum_le_sum fun p hp => ?_
      rw [hj p hp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast lower p hp)
    _ = (s.card : ℝ) * ((j : ℝ) + 1) ^ 3 / (2 ^ j * ((j : ℝ) + 1) ^ 2) := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ ((Ioo 0 d).card : ℝ) * (C * 2 ^ j) / (2 ^ j * ((j : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp

/-- Divergence for the two endpoint forms, with no condition in between. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → Even d →
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p + d).Prime then
      ((Nat.log 2 p : ℝ) + 1) / p else 0)

/-- An upper sieve for three translates, uniform over the interior shift
for each fixed span. The sieve discards prime factors below 2^⌊j/10⌋. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ i : ℕ, 0 < i → i < d → ∀ j : ℕ,
      ((((Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
        2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
        2 ^ (j / 10) ≤ (p + d).minFac).card : ℝ) * ((j : ℝ) + 1) ^ 3) ≤ C * 2 ^ j

theorem main : H1 → H2 → type_of% @OMA.S_wp_de_polignac_s_conjecture.main := by
  intro pairs triples d hd he hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨C, hC, sieve⟩ := triples d hd he
  let f (p : ℕ) : ℝ := if B < p ∧ p.Prime ∧ (p + d).Prime then
    ((Nat.log 2 p : ℝ) + 1) / p else 0
  let g (j : ℕ) : ℝ := ((Ioo 0 d).card : ℝ) * C * (1 / ((j : ℝ) + 1) ^ 2)
  have hsum : Summable g := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa only [g, Nat.cast_add, Nat.cast_one] using h.mul_left (((Ioo 0 d).card : ℝ) * C)
  have hf : Summable f := by
    apply summable_of_sum_le (c := ∑' j, g j) (by
      intro p
      simp only [f, Pi.zero_apply]
      split <;> positivity)
    intro u
    let s := u.filter fun p => B < p ∧ p.Prime ∧ (p + d).Prime
    let w (p : ℕ) := ((Nat.log 2 p : ℝ) + 1) / p
    have hm : ∀ p ∈ s, Nat.log 2 p ∈ s.image (Nat.log 2) :=
      fun p hp => mem_image_of_mem _ hp
    calc
      ∑ p ∈ u, f p = ∑ p ∈ s, w p := by
        unfold s
        rw [sum_filter]
      _ = ∑ j ∈ s.image (Nat.log 2), ∑ p ∈ s with Nat.log 2 p = j, w p :=
        (sum_fiberwise_of_maps_to hm w).symm
      _ ≤ ∑ j ∈ s.image (Nat.log 2), g j := by
        refine sum_le_sum fun j _ => block_bound d B C sieve
          (fun p hp hpd hgap => hB (show p ∈ _ from ⟨hp, hpd, hgap⟩)) _ j ?_ ?_
        · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
        · exact fun p hp => (mem_filter.mp hp).2
      _ ≤ ∑' j, g j := hsum.sum_le_tsum _ (fun j _ => by unfold g; positivity)
  apply pairs d hd he
  apply hf.congr_atTop
  filter_upwards [Filter.eventually_gt_atTop B] with p hp
  simp [f, hp]

end OMA.R_wp_de_polignac_s_conjecture_R2
