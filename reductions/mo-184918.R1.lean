import OMAStatements.S_mo_184918

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_184918_R1

open scoped BigOperators
open OMA.S_mo_184918 (gap)

/-- Among primes followed by a short gap, the subseries with preceding gap at least
`sqrt p` converges. The prime under consideration has index `n + 1`. -/
def H1 : Prop :=
  Summable (fun n : ℕ =>
    if (gap (n + 1) : ℝ) < Real.log (Nat.nth Nat.Prime (n + 1)) /
        Real.log (Real.log (Nat.nth Nat.Prime (n + 1))) ∧
        Real.sqrt (Nat.nth Nat.Prime (n + 1)) ≤ (gap n : ℝ)
    then (1 : ℝ) / (Nat.nth Nat.Prime (n + 1) : ℝ) else 0)

/-- The remaining short-forward-gap primes have preceding gap strictly below `sqrt p`.
No convergence estimate is assumed for these primes beyond this hypothesis itself. -/
def H2 : Prop :=
  Summable (fun n : ℕ =>
    if (gap (n + 1) : ℝ) < Real.log (Nat.nth Nat.Prime (n + 1)) /
        Real.log (Real.log (Nat.nth Nat.Prime (n + 1))) ∧
        (gap n : ℝ) < Real.sqrt (Nat.nth Nat.Prime (n + 1))
    then (1 : ℝ) / (Nat.nth Nat.Prime (n + 1) : ℝ) else 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_184918.main := by
  intro h₁ h₂
  let p := Nat.nth Nat.Prime
  let r (n : ℕ) : ℝ := 1 / (p n : ℝ)
  let t (n : ℕ) : ℝ := Real.log (p n) / Real.log (Real.log (p n))
  let a (n : ℕ) : ℝ :=
    if (gap (n + 1) : ℝ) < t (n + 1) ∧ Real.sqrt (p (n + 1)) ≤ (gap n : ℝ)
    then r (n + 1) else 0
  let b (n : ℕ) : ℝ :=
    if (gap (n + 1) : ℝ) < t (n + 1) ∧ (gap n : ℝ) < Real.sqrt (p (n + 1))
    then r (n + 1) else 0
  have ha : Summable a := h₁
  have hb : Summable b := h₂
  -- Shifting by one omits only the first prime, which has no preceding gap.
  apply (summable_nat_add_iff 1).mp
  change Summable (fun n : ℕ => if (gap (n + 1) : ℝ) < t (n + 1) then r (n + 1) else 0)
  have hsplit : (fun n : ℕ => if (gap (n + 1) : ℝ) < t (n + 1) then r (n + 1) else 0) =
      (fun n : ℕ => a n + b n) := by
    funext n
    by_cases hshort : (gap (n + 1) : ℝ) < t (n + 1)
    · by_cases hprev : Real.sqrt (p (n + 1)) ≤ (gap n : ℝ)
      · simp [a, b, hshort, hprev, not_lt_of_ge hprev]
      · simp [a, b, hshort, hprev, lt_of_not_ge hprev]
    · simp [a, b, hshort]
  rw [hsplit]
  exact ha.add hb

/-- Charge each reciprocal to the integers in its preceding prime interval. These
intervals are disjoint (the finite-sum comparison is `Finset.sum_schlomilch_le'`). -/
theorem prove_H1 : H1 := by
  let p := Nat.nth Nat.Prime
  let f (m : ℕ) : ℝ := (m : ℝ) ^ (-(3 / 2) : ℝ)
  let g (n : ℕ) : ℝ :=
    if (gap (n + 1) : ℝ) < Real.log (p (n + 1)) / Real.log (Real.log (p (n + 1))) ∧
        Real.sqrt (p (n + 1)) ≤ (gap n : ℝ)
    then 1 / (p (n + 1) : ℝ) else 0
  change Summable g
  have hpos (n : ℕ) : 0 < p n := (Nat.prime_nth_prime n).pos
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hf_nonneg (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hf_mono : ∀ ⦃m n : ℕ⦄, 1 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    exact Real.rpow_le_rpow_of_nonpos hm' (by exact_mod_cast hmn) (by norm_num)
  have hf_sum : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hg_nonneg (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    split <;> positivity
  have hcharge (n : ℕ) : g n ≤ (p (n + 1) - p n) • f (p (n + 1)) := by
    dsimp [g]
    split
    · rename_i h
      let x : ℝ := p (n + 1)
      have hx : 0 < x := by
        change 0 < (p (n + 1) : ℝ)
        exact_mod_cast hpos (n + 1)
      have hs : Real.sqrt x * x ^ (-(3 / 2) : ℝ) = 1 / x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx,
          show (1 / 2 + -(3 / 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
      rw [nsmul_eq_mul]
      change 1 / x ≤ (gap n : ℝ) * x ^ (-(3 / 2) : ℝ)
      rw [← hs]
      exact mul_le_mul_of_nonneg_right h.2 (Real.rpow_nonneg hx.le _)
    · rw [nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (hf_nonneg _)
  have hbound (N : ℕ) : (∑ n ∈ Finset.range N, g n) ≤ ∑' m, f m := by
    calc
      (∑ n ∈ Finset.range N, g n) ≤
          ∑ n ∈ Finset.range N, (p (n + 1) - p n) • f (p (n + 1)) :=
        Finset.sum_le_sum (fun n _ => hcharge n)
      _ ≤ ∑ m ∈ Finset.Ico (p 0 + 1) (p N + 1), f m :=
        Finset.sum_schlomilch_le' hf_mono hpos hp.monotone N
      _ ≤ ∑' m, f m := Summable.sum_le_tsum _ (fun m _ => hf_nonneg m) hf_sum
  apply (summable_iff_not_tendsto_nat_atTop_of_nonneg hg_nonneg).2
  intro ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_gt_atTop (∑' m, f m))
  exact (not_lt_of_ge (hbound N)) (hN N le_rfl)

end OMA.R_mo_184918_R1
