import OMAReductions.R_Erdos25_erdos_25_R1
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncation of delayed congruence sieves

A delayed residue class with modulus `d` contributes at most `H_{⌊N/d⌋}/d` to the
harmonic sum up to `N`. Summing this over omitted classes gives a uniform approximation
by finite sieves whenever the reciprocals of the moduli are summable.
-/

-- Reduction Erdos25.erdos_25.R1.H2.R1 of step Erdos25.erdos_25.R1.H2
-- Credit: @scsa007316

namespace OMA.R_Erdos25_erdos_25_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- Logarithmic averages of a finite congruence sieve are Cauchy. Such a sieve is eventually periodic. -/
def H1 : Prop :=
  ∀ (I : Finset ℕ) (d r : ℕ → ℕ), (∀ i, 0 < d i) → StrictMono d → (∀ i, r i < d i) →
    CauchySeq (fun n : ℕ =>
      (∑ k ∈ (Iic n).filter (fun k => ∀ i ∈ I, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log n)

/-- The infinite-sieve question restricted to divergent sums of reciprocal moduli. -/
def H2 : Prop :=
  ∀ (d r : ℕ → ℕ), (∀ i, 0 < d i) → StrictMono d → (∀ i, r i < d i) →
    ¬ Summable (fun i => (d i : ℝ)⁻¹) →
    CauchySeq (fun n : ℕ =>
      (∑ k ∈ (Iic n).filter (fun k => ∀ i, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log n)

lemma delayed_class_mass (d r N : ℕ) (hd : 0 < d) :
    (∑ k ∈ (Iic N).filter (fun k => d ≤ k ∧ k % d = r), (k : ℝ)⁻¹) ≤
      (d : ℝ)⁻¹ * ∑ q ∈ Icc 1 (N / d), (q : ℝ)⁻¹ := by
  classical
  let s := (Iic N).filter (fun k => d ≤ k ∧ k % d = r)
  have mem {k : ℕ} (hk : k ∈ s) : k ≤ N ∧ d ≤ k ∧ k % d = r := by
    simpa [s] using hk
  have inj : Set.InjOn (fun k => k / d) s := by
    intro a ha b hb hq
    change a / d = b / d at hq
    have ea := Nat.mod_add_div a d
    have eb := Nat.mod_add_div b d
    rw [(mem ha).2.2] at ea
    rw [(mem hb).2.2, ← hq] at eb
    exact ea.symm.trans eb
  have sub : s.image (fun k => k / d) ⊆ Icc 1 (N / d) := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨(Nat.div_pos (mem hk).2.1 hd), Nat.div_le_div_right (mem hk).1⟩
  change (∑ k ∈ s, (k : ℝ)⁻¹) ≤ _
  calc
    _ ≤ ∑ k ∈ s, (d : ℝ)⁻¹ * ((k / d : ℕ) : ℝ)⁻¹ := by
      apply sum_le_sum
      intro k hk
      rw [← mul_inv_rev]
      have hq := Nat.div_pos (mem hk).2.1 hd
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.div_mul_le_self k d
    _ = (d : ℝ)⁻¹ * ∑ q ∈ s.image (fun k => k / d), (q : ℝ)⁻¹ := by
      rw [mul_sum, sum_image inj]
    _ ≤ _ := by
      gcongr

lemma delayed_union_mass (I : Finset ℕ) (d r : ℕ → ℕ) (N : ℕ) (hd : ∀ i ∈ I, 0 < d i) :
    (∑ k ∈ (Iic N).filter (fun k => ∃ i ∈ I, d i ≤ k ∧ k % d i = r i), (k : ℝ)⁻¹) ≤
      (∑ i ∈ I, (d i : ℝ)⁻¹) * ∑ q ∈ Icc 1 N, (q : ℝ)⁻¹ := by
  classical
  let s := fun i => (Iic N).filter (fun k => d i ≤ k ∧ k % d i = r i)
  have hunion : (Iic N).filter (fun k => ∃ i ∈ I, d i ≤ k ∧ k % d i = r i) = I.biUnion s := by
    ext k
    simp only [mem_filter, mem_Iic, mem_biUnion, s]
    aesop
  rw [hunion, sum_mul]
  calc
    _ ≤ ∑ i ∈ I, ∑ k ∈ s i, (k : ℝ)⁻¹ := by
      clear hunion hd
      induction I using Finset.induction_on with
      | empty => simp
      | @insert i I hi ih =>
        rw [biUnion_insert, sum_insert hi]
        have he := sum_union_inter (s₁ := s i) (s₂ := I.biUnion s) (f := fun k => (k : ℝ)⁻¹)
        have hn : 0 ≤ ∑ k ∈ s i ∩ I.biUnion s, (k : ℝ)⁻¹ := sum_nonneg (by intros; positivity)
        linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      refine (delayed_class_mass (d i) (r i) N (hd i hi)).trans ?_
      gcongr
      exact Nat.div_le_self N (d i)

lemma finite_sieve_gap (I : Finset ℕ) (d r : ℕ → ℕ) (N : ℕ) (hd : ∀ i, 0 < d i)
    (hm : StrictMono d) (hN : 3 ≤ N) :
    |(∑ k ∈ (Iic N).filter (fun k => ∀ i ∈ I, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log N -
     (∑ k ∈ (Iic N).filter (fun k => ∀ i, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log N| ≤
      2 * ∑ i ∈ Iic N \ I, (d i : ℝ)⁻¹ := by
  classical
  let A := (Iic N).filter (fun k => ∀ i, k < d i ∨ k % d i ≠ r i)
  let B := (Iic N).filter (fun k => ∀ i ∈ I, k < d i ∨ k % d i ≠ r i)
  let T := Iic N \ I
  have hAB : A ⊆ B := by
    intro k hk
    obtain ⟨hkN, hh⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hkN, fun i _ => hh i⟩
  have hbad : B \ A ⊆ (Iic N).filter (fun k => ∃ i ∈ T, d i ≤ k ∧ k % d i = r i) := by
    intro k hk
    obtain ⟨hb, ha⟩ := mem_sdiff.mp hk
    obtain ⟨hkN, hp⟩ := mem_filter.mp hb
    have hfail : ¬ ∀ i, k < d i ∨ k % d i ≠ r i := fun hh => ha (mem_filter.mpr ⟨hkN, hh⟩)
    push Not at hfail
    obtain ⟨i, hle, heq⟩ := hfail
    refine mem_filter.mpr ⟨hkN, i, mem_sdiff.mpr ⟨mem_Iic.mpr ?_, ?_⟩, hle, heq⟩
    · exact (hm.id_le i).trans (hle.trans (mem_Iic.mp hkN))
    · intro hi
      exact (hp i hi).elim (Nat.not_lt.mpr hle) (fun hn => hn heq)
  have hmass := (sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ)⁻¹) hbad
    (by intros; positivity)).trans (delayed_union_mass T d r N (fun i _ => hd i))
  have hlog : 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast hN))
  have hpos : 0 < Real.log N := by linarith
  have hh : (∑ k ∈ Icc 1 N, (k : ℝ)⁻¹) ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log N
  change |(∑ k ∈ B, (k : ℝ)⁻¹) / _ - (∑ k ∈ A, (k : ℝ)⁻¹) / _| ≤ 2 * ∑ i ∈ T, (d i : ℝ)⁻¹
  rw [← sub_div, ← sum_sdiff_eq_sub hAB, abs_of_nonneg (by positivity), div_le_iff₀ hpos]
  calc
    _ ≤ _ := hmass
    _ ≤ (∑ i ∈ T, (d i : ℝ)⁻¹) * (2 * Real.log N) := by
      apply mul_le_mul_of_nonneg_left (hh.trans (by linarith))
      positivity
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos25_erdos_25_R1.H2 := by
  classical
  intro hfin hdiv d r hd hm hr K hK
  let f := fun n : ℕ =>
    (∑ k ∈ (Iic n).filter (fun k => ∀ i, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log n
  let g := fun (I : Finset ℕ) (n : ℕ) =>
    (∑ k ∈ (Iic n).filter (fun k => ∀ i ∈ I, k < d i ∨ k % d i ≠ r i), (k : ℝ)⁻¹) / Real.log n
  have hc : CauchySeq f := by
    by_cases hs : Summable (fun i => (d i : ℝ)⁻¹)
    · apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨I, hI⟩ := summable_iff_vanishing_norm.mp hs (ε / 8) (by positivity)
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp (hfin I d r hd hm hr) (ε / 4) (by positivity)
      refine ⟨max 3 M, ?_⟩
      have gap (n : ℕ) (hn : max 3 M ≤ n) : dist (g I n) (f n) ≤ 2 * (ε / 8) := by
        rw [Real.dist_eq]
        refine (finite_sieve_gap I d r n hd hm ((le_max_left ..).trans hn)).trans ?_
        have htail := hI (Iic n \ I) (disjoint_left.mpr (fun _ hi hiI => (mem_sdiff.mp hi).2 hiI))
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at htail
        linarith
      intro m hm' n hn'
      have hp : dist (g I m) (g I n) < ε / 4 := hM m ((le_max_right ..).trans hm') n ((le_max_right ..).trans hn')
      have hmg := gap m hm'
      have hng := gap n hn'
      have htri := dist_triangle (f m) (g I m) (f n)
      have htri' := dist_triangle (g I m) (g I n) (f n)
      rw [dist_comm (f m) (g I m)] at htri
      linarith
    · exact hdiv d r hd hm hr hs
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (1 / K) (by positivity)
  refine ⟨N, fun m n hm' hn' => ?_⟩
  simpa only [f, Real.dist_eq, sum_div] using (hN m hm' n hn').le

end OMA.R_Erdos25_erdos_25_R1_H2_R1
