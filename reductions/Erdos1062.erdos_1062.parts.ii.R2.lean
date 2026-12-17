import FormalConjectures.ErdosProblems.«1062»
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Interval.Set.Nat

/-!
# A cutoff reduction for Erdős problem 1062

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R2

open Erdos1062 Filter
open scoped Classical Topology

/-- In `(n/4,n]` the only possible proper multiples of `a` are `2a` and `3a`.
In particular a fork must contain both, and hence has `a ≤ n/3`. -/
private theorem cutoff_four_multiple {n a b : ℕ} (ha : n / 4 < a)
    (hb : b ∈ Set.Ioc (n / 4) n) (hne : b ≠ a) (hd : a ∣ b) :
    b = 2 * a ∨ b = 3 * a := by
  obtain ⟨k, rfl⟩ := hd
  have hb₁ : n / 4 < a * k := hb.1
  have hb₂ : a * k ≤ n := hb.2
  match k with
  | 0 => simp at hb₁
  | 1 => simp at hne
  | 2 => exact Or.inl (Nat.mul_comm _ _)
  | 3 => exact Or.inr (Nat.mul_comm _ _)
  | k + 4 =>
    have hm : a * 4 ≤ a * (k + 4) := Nat.mul_le_mul_left a (by omega)
    omega

private theorem forkFree_top_third (n : ℕ) : ForkFree (Set.Ioc (n / 3) n) := by
  intro a ha
  have ha₁ : n / 3 < a := ha.1
  apply Set.subsingleton_of_forall_eq (2 * a)
  rintro b ⟨⟨hb, hba⟩, hd⟩
  have hb₁ : n / 3 < b := hb.1
  have hb₂ : b ≤ n := hb.2
  rcases cutoff_four_multiple (by omega : n / 4 < a) ⟨by omega, hb₂⟩ hba hd with h | h
  · exact h
  · omega

/-- Exact maximum in the first cutoff interval, `(n/4,n]`. -/
def H1 : Prop :=
  ∀ n : ℕ, IsGreatest
    {k : ℕ | ∃ A ⊆ Set.Ioc (n / 4) n, ForkFree A ∧ A.ncard = k}
    (n - n / 3)

/-- Existence of the normalized extremal limits for the remaining cutoffs, `m + 5`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ c : ℝ,
    Tendsto (fun n : ℕ =>
      (Nat.findGreatest (fun k =>
        ∃ A ⊆ Set.Ioc (n / (m + 5)) n, ForkFree A ∧ A.ncard = k) n : ℝ) / n)
      atTop (𝓝 c)

/-- Given the fixed-cutoff densities at `m + 4`, their supremum is irrational. -/
def H3 : Prop :=
  ∀ c : ℕ → ℝ,
    (∀ m : ℕ, Tendsto (fun n : ℕ =>
      (Nat.findGreatest (fun k =>
        ∃ A ⊆ Set.Ioc (n / (m + 4)) n, ForkFree A ∧ A.ncard = k) n : ℝ) / n)
      atTop (𝓝 (c m))) → Irrational (⨆ m, c m)

/-- Each `a` between `n/4` and `n/3` forces a deletion. The three possible locations
of that deletion lie in disjoint bands, so two such `a` cannot charge the same deletion. -/
theorem cutoff_four_exact : H1 := by
  intro n
  refine ⟨⟨Set.Ioc (n / 3) n, ?_, forkFree_top_third n, Set.ncard_Ioc_nat _ _⟩, ?_⟩
  · intro a ha
    have ha₁ : n / 3 < a := ha.1
    exact ⟨by omega, ha.2⟩
  · rintro k ⟨A, hsub, hfree, rfl⟩
    let pick (a : ℕ) := if a ∈ A then (if 2 * a ∈ A then 3 * a else 2 * a) else a
    have hpick (a : ℕ) : pick a = a ∨ pick a = 2 * a ∨ pick a = 3 * a := by
      unfold pick
      split_ifs <;> simp
    have hmiss (a : ℕ) (ha : a ∈ Set.Ioc (n / 4) (n / 3)) : pick a ∉ A := by
      have ha₁ : n / 4 < a := ha.1
      by_cases haA : a ∈ A
      · by_cases h₂A : 2 * a ∈ A
        · simp only [pick, if_pos haA, if_pos h₂A]
          intro h₃
          have eq23 : 2 * a = 3 * a := hfree a haA
            ⟨⟨h₂A, by simp only [Set.mem_singleton_iff]; omega⟩, ⟨2, by omega⟩⟩
            ⟨⟨h₃, by simp only [Set.mem_singleton_iff]; omega⟩, ⟨3, by omega⟩⟩
          omega
        · simpa only [pick, if_pos haA, if_neg h₂A] using h₂A
      · simpa only [pick, if_neg haA] using haA
    have hmaps (a : ℕ) (ha : a ∈ Set.Ioc (n / 4) (n / 3)) :
        pick a ∈ Set.Ioc (n / 4) n \ A := by
      have ha₁ : n / 4 < a := ha.1
      have ha₂ : a ≤ n / 3 := ha.2
      refine ⟨?_, hmiss a ha⟩
      rw [Set.mem_Ioc]
      rcases hpick a with h | h | h <;> rw [h] <;> omega
    have hinj : Set.InjOn pick (Set.Ioc (n / 4) (n / 3)) := by
      intro a ha b hb hab
      have ha₁ : n / 4 < a := ha.1
      have ha₂ : a ≤ n / 3 := ha.2
      have hb₁ : n / 4 < b := hb.1
      have hb₂ : b ≤ n / 3 := hb.2
      rcases hpick a with h | h | h <;> rcases hpick b with h' | h' | h' <;> omega
    have hfin : (Set.Ioc (n / 4) n).Finite := Set.finite_Ioc _ _
    have hcard := Set.ncard_le_ncard_of_injOn pick hmaps hinj
      (hfin.subset Set.sdiff_subset)
    rw [Set.ncard_sdiff' hsub hfin, Set.ncard_Ioc_nat, Set.ncard_Ioc_nat] at hcard
    have hA := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_Ioc_nat] at hA
    omega

private theorem forkFree_of_subset {A B : Set ℕ} (h : B ⊆ A) (hA : ForkFree A) :
    ForkFree B := by
  intro a ha b hb c hc
  exact hA a (h ha) ⟨⟨h hb.1.1, hb.1.2⟩, hb.2⟩ ⟨⟨h hc.1.1, hc.1.2⟩, hc.2⟩

private theorem greatest_forkFree (n : ℕ) {T : Set ℕ} (hT : T ⊆ Set.Icc 1 n) :
    IsGreatest {k : ℕ | ∃ A ⊆ T, ForkFree A ∧ A.ncard = k}
      (Nat.findGreatest (fun k => ∃ A ⊆ T, ForkFree A ∧ A.ncard = k) n) := by
  refine ⟨Nat.findGreatest_spec (Nat.zero_le n) ?_, ?_⟩
  · exact ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
  · rintro k ⟨A, hA, hf, rfl⟩
    apply Nat.le_findGreatest _ ⟨A, hA, hf, rfl⟩
    have hcard := Set.ncard_le_ncard (hA.trans hT) (Set.finite_Icc 1 n)
    simpa [Set.ncard_Icc_nat] using hcard

private theorem cutoff_sub (q n : ℕ) : Set.Ioc q n ⊆ Set.Icc 1 n := by
  intro a ha
  have ha₁ : q < a := ha.1
  exact ⟨by omega, ha.2⟩

/-- Deleting the first `q` integers loses at most `q` elements of an optimal set. -/
private theorem cutoff_bounds (q n : ℕ) :
    let k := Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc q n, ForkFree A ∧ A.ncard = k) n
    k ≤ f n ∧ f n ≤ k + q := by
  intro k
  have hk : IsGreatest {s : ℕ | ∃ A ⊆ Set.Ioc q n, ForkFree A ∧ A.ncard = s} k :=
    greatest_forkFree n (cutoff_sub q n)
  have hf : IsGreatest {s : ℕ | ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = s} (f n) :=
    greatest_forkFree n (subset_rfl : Set.Icc 1 n ⊆ Set.Icc 1 n)
  constructor
  · obtain ⟨A, hA, hAF, hcard⟩ := hk.1
    exact hf.2 ⟨A, hA.trans (cutoff_sub q n), hAF, hcard⟩
  · obtain ⟨A, hA, hAF, hcard⟩ := hf.1
    let B := A \ Set.Icc (1 : ℕ) q
    have hB : B ⊆ Set.Ioc q n := by
      intro a ha
      have ham : a ∈ A ∧ a ∉ Set.Icc (1 : ℕ) q := ha
      refine ⟨lt_of_not_ge (fun h => ham.2 ⟨(hA ham.1).1, h⟩), (hA ham.1).2⟩
    have hkB : B.ncard ≤ k :=
      hk.2 ⟨B, hB, forkFree_of_subset Set.sdiff_subset hAF, rfl⟩
    have hsize := Set.ncard_le_ncard_sdiff_add_ncard A (Set.Icc (1 : ℕ) q)
      (Set.finite_Icc 1 q)
    rw [Set.ncard_Icc_nat] at hsize
    change A.ncard ≤ B.ncard + (q + 1 - 1) at hsize
    omega

private theorem top_third_density :
    Tendsto (fun n : ℕ => ((n - n / 3 : ℕ) : ℝ) / n) atTop (𝓝 (2 / 3 : ℝ)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (a := (1 / 3 : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hf : Tendsto (fun n : ℕ => ((n / 3 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 3 : ℝ)) := by
    convert h using 1
    ext n
    change ((n / 3 : ℕ) : ℝ) / n = (⌊(1 / 3 : ℝ) * n⌋₊ : ℝ) / n
    rw [show (1 / 3 : ℝ) * n = (n : ℝ) / (↑(3 : ℕ) : ℝ) by simp; ring,
      Nat.floor_div_natCast, Nat.floor_natCast]
  have ht : Tendsto (fun n : ℕ => 1 - ((n / 3 : ℕ) : ℝ) / n) atTop (𝓝 (2 / 3 : ℝ)) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).sub hf using 1 <;> norm_num
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Nat.cast_sub (show n / 3 ≤ n by omega), sub_div, div_self hn']

/-- The cutoff limits give the lower bound at every cutoff and the upper bound
up to `1/m`. Letting the cutoff parameter grow identifies the limit with their supremum. -/
theorem main : H1 → H2 → H3 → type_of% @Erdos1062.erdos_1062.parts.ii := by
  intro h₁ h₂ h₃
  let g (m n : ℕ) := Nat.findGreatest (fun k =>
    ∃ A ⊆ Set.Ioc (n / (m + 4)) n, ForkFree A ∧ A.ncard = k) n
  let r (m n : ℕ) := (g m n : ℝ) / n
  have hg₀ (n : ℕ) : g 0 n = n - n / 3 :=
    (greatest_forkFree n (cutoff_sub (n / 4) n)).unique (h₁ n)
  have hzero : Tendsto (r 0) atTop (𝓝 (2 / 3 : ℝ)) := by
    simpa only [r, hg₀] using top_third_density
  have htail (m : ℕ) : ∃ c : ℝ, Tendsto (r (m + 1)) atTop (𝓝 c) := h₂ m
  choose d hd using htail
  let c : ℕ → ℝ := fun m => Nat.casesOn m (2 / 3) d
  have hc (m : ℕ) : Tendsto (r m) atTop (𝓝 (c m)) := by
    cases m with
    | zero => exact hzero
    | succ m => exact hd m
  have hrle (m n : ℕ) : r m n ≤ (f n : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast (cutoff_bounds (n / (m + 4)) n).1)
      (Nat.cast_nonneg n)
  have hupper (m n : ℕ) (hn : 0 < n) :
      (f n : ℝ) / n ≤ r m n + 1 / ((m : ℝ) + 4) := by
    have hnat : f n ≤ g m n + n / (m + 4) := (cutoff_bounds (n / (m + 4)) n).2
    have hreal : (f n : ℝ) ≤ (g m n : ℝ) + ((n / (m + 4) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hdiv : ((n / (m + 4) : ℕ) : ℝ) ≤ (n : ℝ) / ((m : ℝ) + 4) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (Nat.cast_div_le (α := ℝ) (m := n) (n := m + 4))
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    calc
      (f n : ℝ) / n ≤ ((g m n : ℝ) + (n : ℝ) / ((m : ℝ) + 4)) / n :=
        div_le_div_of_nonneg_right (hreal.trans (add_le_add (le_refl _) hdiv)) (Nat.cast_nonneg n)
      _ = r m n + 1 / ((m : ℝ) + 4) := by
        rw [add_div]
        unfold r
        field_simp
  have hbdd : BddAbove (Set.range c) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    apply le_of_tendsto (hc m)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hgn : g m n ≤ n := Nat.findGreatest_le n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact (div_le_one hn').2 (by exact_mod_cast hgn)
  let L : ℝ := ⨆ m, c m
  refine ⟨L, ?_, h₃ c hc⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨m, hm⟩ := (lt_ciSup_iff hbdd).1 ha
    filter_upwards [(hc m).eventually_const_lt hm] with n han
    exact han.trans_le (hrle m n)
  · intro b hb
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    have hsmall : 1 / ((m : ℝ) + 4) < b - L :=
      (one_div_le_one_div_of_le (by positivity) (by linarith : (m : ℝ) + 1 ≤ m + 4)).trans_lt hm
    have hcm : c m ≤ L := le_ciSup hbdd m
    have hlt : c m < b - 1 / ((m : ℝ) + 4) := by linarith
    filter_upwards [(hc m).eventually_lt_const hlt, eventually_gt_atTop (0 : ℕ)] with n hnb hn
    have hu := hupper m n hn
    linarith

end OMA.R_Erdos1062_erdos_1062_parts_ii_R2
