import OMAStatements.S_oeis_a376084

/-!
# Cryptarithmically unique primes via a one-dimensional sieve

Credit: @Cameron-Lyons
Source: https://oeis.org/A376084

The decimal block of primes has scale 10^n / n, as noted by @eltociear
on the desk for R1.H1. The permutation argument builds on desk
note 883014 by @perturbedmuffin. The distribution
problem below has a growing modulus on the original number and only a
*fixed* modulus on the substituted number. This allows a different
threshold in n for each desired saving and each digit permutation.
-/

namespace OMA.R_oeis_a376084_R2

open Filter Finset OMA.S_oeis_a376084

/-- Chebyshev lower bound in a decimal block. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * 10 ^ n ≤ (n : ℝ) * A006879 n

/-- A one-dimensional upper-bound sieve, uniform in the fixed positive mass. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (A : ℕ → Finset ℕ) (δ : ℝ), 0 < δ → (
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ (10 ^ (n / 8)) ^ 2 → d.Coprime 10 →
    |(d : ℝ) * (((A n).filter fun x => d ∣ x).card : ℝ) - δ * 10 ^ n| * (n : ℝ) ^ 8 ≤ 10 ^ n) →
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (((A n).filter fun p => p.Prime ∧ 10 ^ (n / 8) < p).card : ℝ) ≤ C * δ * 10 ^ n

/-- A fixed digit substitution can be tested by sets of arbitrarily small
positive mass that are well distributed on multiples. The test is only
required to include inputs whose substituted value is prime. -/
def H3 : Prop :=
  ∀ σ : Equiv.Perm (Fin 10),
    (∃ a b c d : Fin 10, a.val + b.val = c.val + d.val ∧
      (σ a).val + (σ b).val ≠ (σ c).val + (σ d).val) →
    ∀ ε : ℝ, 0 < ε → ∃ (A : ℕ → Finset ℕ) (δ : ℝ), 0 < δ ∧ δ < ε ∧
    (∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ (10 ^ (n / 8)) ^ 2 → d.Coprime 10 →
    |(d : ℝ) * (((A n).filter fun x => d ∣ x).card : ℝ) - δ * 10 ^ n| * (n : ℝ) ^ 8 ≤ 10 ^ n) ∧
    ∀ᶠ n : ℕ in atTop, ∀ p q : ℕ, p < 10 ^ n → 10 ^ (n-1) ≤ q → q.Prime →
      (∀ i < n, σ (Fin.ofNat 10 (p / 10 ^ i)) = Fin.ofNat 10 (q / 10 ^ i)) → p ∈ A n

section

private theorem digits_determine {n x y : ℕ} (hx : x < 10 ^ n) (hy : y < 10 ^ n)
    (h : ∀ i < n, x / 10 ^ i % 10 = y / 10 ^ i % 10) : x = y := by
  induction n generalizing x y with
  | zero => simp only [pow_zero] at hx hy; omega
  | succ n ih =>
    have hdiv : x / 10 = y / 10 := by
      apply ih
      · rwa [Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← pow_succ]
      · rwa [Nat.div_lt_iff_lt_mul (by decide : 0 < 10), ← pow_succ]
      · intro i hi
        simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i+1) (by omega)
    have hmod := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at hmod
    omega

private theorem match_digits {n p q : ℕ} (hp : (Nat.digits 10 p).length = n)
    (h : SamePattern p q) :
    ∃ σ : Equiv.Perm (Fin 10), ∀ i < n, σ (Fin.ofNat 10 (p / 10 ^ i)) = Fin.ofNat 10 (q / 10 ^ i) := by
  classical
  let f : Fin n → Fin 10 := fun i => Fin.ofNat 10 (p / 10 ^ i.val)
  let g : Fin n → Fin 10 := fun i => Fin.ofNat 10 (q / 10 ^ i.val)
  have he (i j : Fin n) : f i = f j ↔ g i = g j := by
    simpa only [Nat.getD_digits _ _ (by decide : 2 ≤ 10), f, g, Fin.ofNat, Fin.mk.injEq] using
      h.2 i j (hp.symm ▸ i.isLt) (hp.symm ▸ j.isLt)
  let v : Set.range f → Fin n := fun a => a.property.choose
  have hv (a : Set.range f) : f (v a) = a.val := a.property.choose_spec
  have inj : Function.Injective (fun a : Set.range f => g (v a)) := by
    intro a b hab
    exact Subtype.ext ((hv a).symm.trans (((he _ _).mpr hab).trans (hv b)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : Set.range f => a.val) (fun a => g (v a)) Subtype.val_injective inj
  refine ⟨σ, fun i hi => ?_⟩
  let a : Set.range f := ⟨f ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩⟩
  exact (hσ a).trans ((he (v a) ⟨i, hi⟩).mp (hv a))

private theorem affine_cases (σ : Equiv.Perm (Fin 10)) (h : ¬ (∃ a b c d : Fin 10, a.val + b.val = c.val + d.val ∧
      (σ a).val + (σ b).val ≠ (σ c).val + (σ d).val)) :
    (∀ i, σ i = i) ∨ (∀ i, (σ i).val + i.val = 9) := by
  have rec' (i : Fin 10) :
      (σ i).val + i.val * (σ 0).val = (σ 0).val + i.val * (σ 1).val := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have step : (σ i.succ).val + (σ 0).val = (σ i.castSucc).val + (σ 1).val := by
        by_contra hn
        exact h ⟨i.succ, 0, i.castSucc, 1, by simp, hn⟩
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_mul, one_mul] at ih ⊢
      omega
  have h9 := rec' 9
  have hne : (σ 0).val ≠ (σ 1).val := fun e => (by decide : (0 : Fin 10) ≠ 1)
    (σ.injective (Fin.ext e))
  have h9' : (9 : Fin 10).val = 9 := rfl
  rw [h9'] at h9
  rcases (show ((σ 0).val = 0 ∧ (σ 1).val = 1) ∨
      ((σ 0).val = 9 ∧ (σ 1).val = 8) by omega) with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · left
    intro i
    exact Fin.ext (by simpa [h0, h1] using rec' i)
  · right
    intro i
    have hi := rec' i
    rw [h0, h1] at hi
    omega

private theorem length_eq {n p : ℕ} (hn : 2 ≤ n) (hp : 10 ^ (n-1) ≤ p) (hp' : p < 10 ^ n) :
    (Nat.digits 10 p).length = n := by
  have := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hp
  have := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hp'
  omega

private theorem witness {n p q : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hq : q.Prime)
    (hpl : 10 ^ (n-1) ≤ p) (hpu : p < 10 ^ n) (h : SamePattern p q) (hne : q ≠ p) :
    ∃ σ : Equiv.Perm (Fin 10), (∃ a b c d : Fin 10, a.val + b.val = c.val + d.val ∧
      (σ a).val + (σ b).val ≠ (σ c).val + (σ d).val) ∧
      ∀ i < n, σ (Fin.ofNat 10 (p / 10 ^ i)) = Fin.ofNat 10 (q / 10 ^ i) := by
  have lp := length_eq hn hpl hpu
  have lq := h.1.symm.trans lp
  have hql : 10 ^ (n-1) ≤ q :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) q).1 (by omega)
  have hqu : q < 10 ^ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) q).1 lq.le
  obtain ⟨σ, hσ⟩ := match_digits lp h
  refine ⟨σ, ?_, hσ⟩
  by_contra hlin
  rcases affine_cases σ hlin with hid | href
  · apply hne
    apply digits_determine hqu hpu
    intro i hi
    exact congrArg Fin.val ((hσ i hi).symm.trans (hid _))
  · have last := href (Fin.ofNat 10 (p / 10 ^ 0))
    rw [hσ 0 (by omega)] at last
    simp [Fin.ofNat] at last
    have hten : 10 ^ 1 ≤ (10 : ℕ) ^ (n-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    norm_num at hten
    omega

end

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a376084.main := by
  classical
  rintro ⟨c, hc, hlo⟩ h₂ h₃
  let block := fun n : ℕ => (Ico (10 ^ (n-1)) (10 ^ n)).filter Nat.Prime
  let uniqueBlock := fun n : ℕ =>
    (block n).filter fun p => ∀ q : ℕ, q.Prime → SamePattern p q → q = p
  let nonlinear := fun σ : Equiv.Perm (Fin 10) =>
    ∃ a b c d : Fin 10, a.val + b.val = c.val + d.val ∧
      (σ a).val + (σ b).val ≠ (σ c).val + (σ d).val
  let hits := fun (σ : Equiv.Perm (Fin 10)) (n : ℕ) =>
    (block n).filter fun p => nonlinear σ ∧
      ∃ q : ℕ, 10 ^ (n-1) ≤ q ∧ q.Prime ∧
        ∀ i < n, σ (Fin.ofNat 10 (p / 10 ^ i)) = Fin.ofNat 10 (q / 10 ^ i)
  have block_card (n : ℕ) : (block n).card = A006879 n := by
    rw [← Set.ncard_coe_finset, A006879]
    congr 1
    ext p
    simp [block, and_comm]

  have unique_card (n : ℕ) : (uniqueBlock n).card = a n := by
    rw [← Set.ncard_coe_finset, a]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, uniqueBlock,
      block, mem_filter, mem_Ico]
    tauto

  have missing_le (S : Finset (Equiv.Perm (Fin 10))) (hS : ∀ σ, σ ∈ S)
      (n : ℕ) (hn : 2 ≤ n) :
      A006879 n - a n ≤ ∑ σ ∈ S, (hits σ n).card := by
    have hu : uniqueBlock n ⊆ block n := filter_subset _ _
    have hs : block n \ uniqueBlock n ⊆ S.biUnion (fun σ => hits σ n) := by
      intro p hp
      obtain ⟨hp, hu'⟩ := mem_sdiff.mp hp
      have hnq : ¬ ∀ q : ℕ, q.Prime → SamePattern p q → q = p :=
        fun hh => hu' (mem_filter.mpr ⟨hp, hh⟩)
      push Not at hnq
      obtain ⟨q, hq, h, hne⟩ := hnq
      obtain ⟨hI, hpr⟩ := mem_filter.mp hp
      obtain ⟨hpl, hpu⟩ := mem_Ico.mp hI
      obtain ⟨σ, hnl, hw⟩ := witness hn hpr hq hpl hpu h hne
      exact mem_biUnion.mpr ⟨σ, hS _, mem_filter.mpr ⟨hp, hnl, q, (Nat.lt_digits_length_iff (by decide : 1 < 10) q).1
        (by have := length_eq hn hpl hpu; have := h.1; omega), hq, hw⟩⟩
    rw [← block_card, ← unique_card, ← card_sdiff_of_subset hu]
    exact (card_le_card hs).trans card_biUnion_le

  have hits_small (σ : Equiv.Perm (Fin 10)) :
      Tendsto (fun n : ℕ => (n : ℝ) * (hits σ n).card / 10 ^ n) atTop (nhds 0) := by
    obtain ⟨C, hC, hC'⟩ := h₂
    refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (by positivity),
      fun b hb => ?_⟩
    by_cases hσ : nonlinear σ
    · obtain ⟨A, δ, hδ, hδb, hA, htest⟩ := h₃ σ hσ (b / C) (by positivity)
      filter_upwards [hC' _ _ hδ hA, htest, eventually_ge_atTop 2] with n hbound htestn hn
      have hsub : hits σ n ⊆ (A n).filter fun p => p.Prime ∧ 10 ^ (n/8) < p := by
        intro p hp
        obtain ⟨hblock, _, q, hqlo, hq, hmatch⟩ := mem_filter.mp hp
        obtain ⟨hI, hprime⟩ := mem_filter.mp hblock
        obtain ⟨hpl, hpu⟩ := mem_Ico.mp hI
        have hlev : (10 : ℕ) ^ (n/8) < 10 ^ (n-1) :=
          Nat.pow_lt_pow_right (by decide : 1 < 10) (by omega)
        exact mem_filter.mpr ⟨htestn p q hpu hqlo hq hmatch, hprime, hlev.trans_le hpl⟩
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 10 ^ n)).2
      exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg n)).trans hbound)
          (mul_lt_mul_of_pos_right ((lt_div_iff₀' hC).mp hδb) (by positivity))
    · exact Eventually.of_forall fun n => by simpa [hits, hσ] using hb

  have missing_small :
      Tendsto (fun n : ℕ => (n : ℝ) * (A006879 n - a n : ℕ) / 10 ^ n) atTop (nhds 0) := by
    let S : Finset (Equiv.Perm (Fin 10)) := univ
    have hsum : Tendsto (fun n : ℕ => ∑ σ ∈ S, (n : ℝ) * (hits σ n).card / 10 ^ n)
        atTop (nhds 0) := by
      simpa only [sum_const_zero] using tendsto_finsetSum S
        (fun σ _ => hits_small σ)
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hsum
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [← sum_div, ← mul_sum, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (missing_le S mem_univ n hn))
        (Nat.cast_nonneg n)) (by positivity)

  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (A006879 n : ℝ) := by
    filter_upwards [hlo] with n hn
    exact pos_of_mul_pos_right ((show 0 < c * 10 ^ n by positivity).trans_le hn)
      (Nat.cast_nonneg n)
  have hfrac : Tendsto (fun n : ℕ => ((A006879 n - a n : ℕ) : ℝ) / A006879 n)
      atTop (nhds 0) := by
    have hlim := missing_small.div_const c
    rw [zero_div] at hlim
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
    filter_upwards [hlo, hpos] with n hn hp
    rw [div_div]
    apply (div_le_div_iff₀ hp (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (A006879 n - a n) (α := ℝ))]
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hfrac
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hpos] with n hp
  have hle : a n ≤ A006879 n := by
    rw [← block_card, ← unique_card]
    exact card_le_card (filter_subset _ _)
  rw [Nat.cast_sub hle, sub_div, div_self hp.ne']
  ring

end OMA.R_oeis_a376084_R2
