import OMAStatements.S_oeis_a049096

-- Reduction oeis-a049096.R1. Credit: @wanghaozong88.

/-!
The classes 3 modulo 6, 10 modulo 20 and 55 modulo 110 force square divisors
9, 25 and 121. Their union contains 147 out of 660 residues, so any density
of qualifying exponents is at least 49/220. The one-based enumeration then
has limiting slope at most 220/49, strictly below 9/2. The remaining steps
concern only the density of the exponents and its strict upper bound.
-/

namespace A049096Density

/-- A congruence certificate for a prime square dividing an exponential term. -/
lemma not_squarefree_progression (p d r k : ℕ) (hp : p.Prime)
    (hd : 2 ^ d ≡ 1 [MOD p * p]) (hr : 2 ^ r + 1 ≡ 0 [MOD p * p])
    (hk : k % d = r) : ¬ Squarefree (2 ^ k + 1) := by
  intro hs
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  apply Nat.modEq_zero_iff_dvd.mp
  have he : k = r + d * (k / d) := by
    simpa only [hk] using (Nat.mod_add_div k d).symm
  calc
    2 ^ k + 1 = 2 ^ r * (2 ^ d) ^ (k / d) + 1 := by
      conv_lhs => rw [he, pow_add, pow_mul]
    _ ≡ 2 ^ r * 1 ^ (k / d) + 1 [MOD p * p] :=
      ((hd.pow (k / d)).mul_left _).add_right 1
    _ ≡ 0 [MOD p * p] := by simpa using hr

lemma progression_union (k : ℕ)
    (h : k % 6 = 3 ∨ k % 20 = 10 ∨ k % 110 = 55) :
    ¬ Squarefree (2 ^ k + 1) := by
  rcases h with h | h | h
  · exact not_squarefree_progression 3 6 3 k (by decide) (by decide) (by decide) h
  · exact not_squarefree_progression 5 20 10 k (by decide) (by decide) (by decide) h
  · exact not_squarefree_progression 11 110 55 k (by decide) (by decide) (by decide) h

set_option maxRecDepth 4096 in
lemma count_certified_periods (t : ℕ) :
    147 * t ≤ Nat.count (fun k : ℕ => ¬ Squarefree (2 ^ k + 1)) (660 * t) := by
  let P := fun k : ℕ => k % 6 = 3 ∨ k % 20 = 10 ∨ k % 110 = 55
  have count_one : Nat.count P 660 = 147 := by decide
  have count_blocks (u : ℕ) : 147 * u ≤ Nat.count P (660 * u) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.count_add]
      apply Nat.add_le_add ih
      rw [← count_one]
      apply Nat.count_mono_left
      intro k _ hk
      dsimp [P] at hk ⊢
      omega
  exact (count_blocks t).trans (Nat.count_mono_left fun k _ hk => progression_union k hk)

end A049096Density

namespace A049096Density

open Filter Topology

/-- If the count has positive density, the one-based enumeration has reciprocal slope. -/
lemma nth_inverse_density (p : ℕ → Prop) [DecidablePred p] (hi : (Set.ofPred p).Infinite)
    {d : ℝ} (hd : 0 < d)
    (hlim : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.nth p (n - 1) : ℝ) / n) atTop (𝓝 d⁻¹) := by
  have ht : Tendsto (Nat.nth p) atTop atTop := (Nat.nth_strictMono hi).tendsto_atTop
  have hcount : Tendsto (fun n : ℕ => (n : ℝ) / Nat.nth p n) atTop (𝓝 d) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hi] using hlim.comp ht
  have hone : Tendsto (fun n : ℕ => 1 / (Nat.nth p n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
  have hnext : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Nat.nth p n) atTop (𝓝 d) := by
    simpa only [add_zero, add_div, Pi.add_apply] using hcount.add hone
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, inv_div] using hnext.inv₀ hd.ne'

/-- Sampling at multiples of the common period passes the finite density certificate to the limit. -/
lemma density_lower_of_blocks (p : ℕ → Prop) [DecidablePred p] {d : ℝ}
    (hblocks : ∀ t : ℕ, 147 * t ≤ Nat.count p (660 * t))
    (hlim : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 d)) :
    (49 : ℝ) / 220 ≤ d := by
  have ht : Tendsto (fun t : ℕ => 660 * t) atTop atTop :=
    (show StrictMono (fun t : ℕ => 660 * t) from fun _ _ h => by dsimp; omega).tendsto_atTop
  apply ge_of_tendsto (hlim.comp ht)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with t htpos
  change (49 : ℝ) / 220 ≤ (Nat.count p (660 * t) : ℝ) / (660 * t : ℕ)
  have pos : 0 < ((660 * t : ℕ) : ℝ) := by exact_mod_cast (show 0 < 660 * t by omega)
  apply (le_div_iff₀ pos).mpr
  have hcast : 147 * (t : ℝ) ≤ (Nat.count p (660 * t) : ℝ) := by exact_mod_cast hblocks t
  push_cast
  linarith

end A049096Density

namespace OMA.R_oeis_a049096_R1

open Filter Topology

/-- The exponents for which the exponential is not squarefree have a natural density. -/
def H1 : Prop :=
  ∃ d : ℝ, Tendsto
    (fun n : ℕ => (Nat.count (fun k : ℕ => ¬ Squarefree (2 ^ k + 1)) n : ℝ) / n)
    atTop (𝓝 d)

/-- Upper density is strictly less than one quarter, with a uniform positive gap. -/
def H2 : Prop :=
  ∃ q : ℝ, q < 1 / 4 ∧ ∀ᶠ n : ℕ in atTop,
    (Nat.count (fun k : ℕ => ¬ Squarefree (2 ^ k + 1)) n : ℝ) / n ≤ q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a049096.main := by
  rintro ⟨d, hd⟩ ⟨q, hq, hupper⟩
  let P := fun k : ℕ => ¬ Squarefree (2 ^ k + 1)
  have hi : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    refine ⟨6 * k + 3, ?_, by omega⟩
    exact A049096Density.progression_union _ (Or.inl (by omega))
  have hfloor : (49 : ℝ) / 220 ≤ d :=
    A049096Density.density_lower_of_blocks P A049096Density.count_certified_periods hd
  have hdpos : 0 < d := by linarith
  have hdq : d ≤ q := le_of_tendsto hd hupper
  have hceil : d⁻¹ ≤ (220 : ℝ) / 49 := by
    rw [inv_eq_one_div, div_le_iff₀ hdpos]
    linarith
  refine ⟨d⁻¹, ?_, by linarith, A049096Density.nth_inverse_density P hi hdpos hd⟩
  rw [inv_eq_one_div, lt_div_iff₀ hdpos]
  linarith

end OMA.R_oeis_a049096_R1
