import OMAStatements.S_mo_437932
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Ideal
import Mathlib.Topology.Instances.TrivSqZeroExt

namespace Mo437932

open OMA.S_mo_437932 Filter Matrix Polynomial
open scoped Topology BigOperators

/-! ### Section 1: Free Tate algebras and division by small quadratic polynomials -/

section Tate

variable (p n : ℕ) [Fact p.Prime]

private lemma padic_nonarch (x y : ℚ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  change (padicNormE (x + y) : ℝ) ≤ max (padicNormE x : ℝ) (padicNormE y : ℝ)
  exact_mod_cast padicNormE.nonarchimedean' x y

private lemma padic_norm_sum_le {ι : Type*} (S : Finset ι) (a : ι → ℚ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i ∈ S, ‖a i‖ ≤ B) :
    ‖∑ i ∈ S, a i‖ ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (padic_nonarch p _ _).trans
      (max_le (ha i (Finset.mem_insert_self i S))
        (ih fun j hj => ha j (Finset.mem_insert_of_mem hj)))

private lemma padic_norm_sum_lt {ι : Type*} (S : Finset ι) (a : ι → ℚ_[p]) {B : ℝ}
    (hB : 0 < B) (ha : ∀ i ∈ S, ‖a i‖ < B) :
    ‖∑ i ∈ S, a i‖ < B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (padic_nonarch p _ _)
      (max_lt (ha i (Finset.mem_insert_self i S))
        (ih fun j hj => ha j (Finset.mem_insert_of_mem hj)))

private lemma isStrictlyConvergent_of_forall_lt {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : ∀ ε : ℝ, 0 < ε → {s : Fin n →₀ ℕ | ε ≤ ‖MvPowerSeries.coeff s f‖}.Finite) :
    IsStrictlyConvergent p n f := by
  rw [IsStrictlyConvergent, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(hf ε hε).compl_mem_cofinite] with s hs
  have hlt : ‖MvPowerSeries.coeff s f‖ < ε := not_le.mp hs
  simpa [Real.dist_eq, sub_zero, norm_norm] using hlt

private lemma finite_ge_of_isStrictlyConvergent {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f) {ε : ℝ} (hε : 0 < ε) :
    {s : Fin n →₀ ℕ | ε ≤ ‖MvPowerSeries.coeff s f‖}.Finite := by
  have h : {x : Fin n →₀ ℕ | dist ‖MvPowerSeries.coeff x f‖ 0 < ε} ∈ cofinite :=
    (Metric.tendsto_nhds.mp hf) ε hε
  exact (Filter.mem_cofinite.mp h).subset fun s (hs : ε ≤ ‖MvPowerSeries.coeff s f‖) => by
    change ¬ dist ‖MvPowerSeries.coeff s f‖ 0 < ε
    simp [not_lt.mpr hs]

private lemma isStrictlyConvergent_zero : IsStrictlyConvergent p n 0 :=
  isStrictlyConvergent_of_forall_lt p n fun ε hε => by
    convert Set.finite_empty
    ext s; simp [not_le_of_gt hε]

private lemma isStrictlyConvergent_add {f g : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f) (hg : IsStrictlyConvergent p n g) :
    IsStrictlyConvergent p n (f + g) :=
  isStrictlyConvergent_of_forall_lt p n fun ε hε =>
    ((finite_ge_of_isStrictlyConvergent p n hf hε).union
      (finite_ge_of_isStrictlyConvergent p n hg hε)).subset fun s
        (hs : ε ≤ ‖MvPowerSeries.coeff s (f + g)‖) => by
      rw [map_add] at hs
      exact le_max_iff.mp (hs.trans (padic_nonarch p _ _))

private lemma isStrictlyConvergent_bounded {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : Fin n →₀ ℕ, ‖MvPowerSeries.coeff s f‖ ≤ M := by
  have hfin := finite_ge_of_isStrictlyConvergent p n hf one_pos
  refine ⟨1 + ∑ s ∈ hfin.toFinset, ‖MvPowerSeries.coeff s f‖, ?_, fun s => ?_⟩
  · linarith [Finset.sum_nonneg fun s (_ : s ∈ hfin.toFinset) =>
      norm_nonneg (MvPowerSeries.coeff s f)]
  · by_cases hs : 1 ≤ ‖MvPowerSeries.coeff s f‖
    · have hle := Finset.single_le_sum (fun t _ => norm_nonneg (MvPowerSeries.coeff t f))
        (hfin.mem_toFinset.mpr hs)
      linarith
    · linarith [Finset.sum_nonneg fun t (_ : t ∈ hfin.toFinset) =>
        norm_nonneg (MvPowerSeries.coeff t f)]

private lemma gaussNorm_exists {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ s, ‖MvPowerSeries.coeff s f‖ ≤ M) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ s, ‖MvPowerSeries.coeff s f‖ ≤ B) → M ≤ B) := by
  by_cases hf0 : f = 0
  · subst hf0
    exact ⟨0, le_rfl, fun s => by simp, fun B hB _ => hB⟩
  · have hex : ∃ s₀, MvPowerSeries.coeff s₀ f ≠ 0 := by
      by_contra hall; push Not at hall; apply hf0; ext s; simp [hall s]
    obtain ⟨s₀, hs₀⟩ := hex
    have hpos : 0 < ‖MvPowerSeries.coeff s₀ f‖ := norm_pos_iff.mpr hs₀
    have hfin := finite_ge_of_isStrictlyConvergent p n hf hpos
    have hne : hfin.toFinset.Nonempty :=
      ⟨s₀, hfin.mem_toFinset.mpr (show ‖MvPowerSeries.coeff s₀ f‖ ≤ _ from le_rfl)⟩
    obtain ⟨s₁, _, hmax⟩ := hfin.toFinset.exists_max_image (fun s => ‖MvPowerSeries.coeff s f‖) hne
    refine ⟨‖MvPowerSeries.coeff s₁ f‖, norm_nonneg _, fun s => ?_, fun B _ hB => hB s₁⟩
    by_cases hs : ‖MvPowerSeries.coeff s₀ f‖ ≤ ‖MvPowerSeries.coeff s f‖
    · exact hmax s (hfin.mem_toFinset.mpr hs)
    · exact (le_of_not_ge hs).trans
        (hmax s₀ (hfin.mem_toFinset.mpr (show ‖MvPowerSeries.coeff s₀ f‖ ≤ _ from le_rfl)))

private lemma isStrictlyConvergent_mul {f g : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f) (hg : IsStrictlyConvergent p n g) :
    IsStrictlyConvergent p n (f * g) := by
  obtain ⟨Mf, hMf, hfM⟩ := isStrictlyConvergent_bounded p n hf
  obtain ⟨Mg, hMg, hgM⟩ := isStrictlyConvergent_bounded p n hg
  refine isStrictlyConvergent_of_forall_lt p n fun ε hε => ?_
  have hSf := finite_ge_of_isStrictlyConvergent p n hf (div_pos hε (add_pos_of_nonneg_of_pos hMg one_pos))
  have hSg := finite_ge_of_isStrictlyConvergent p n hg (div_pos hε (add_pos_of_nonneg_of_pos hMf one_pos))
  refine ((hSf.toFinset ×ˢ hSg.toFinset).image (fun ab => ab.1 + ab.2)).finite_toSet.subset ?_
  intro s (hs : ε ≤ ‖MvPowerSeries.coeff s (f * g)‖)
  by_contra hns
  have hlt : ‖MvPowerSeries.coeff s (f * g)‖ < ε := by
    rw [MvPowerSeries.coeff_mul]
    refine padic_norm_sum_lt p _ _ hε fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [norm_mul]
    by_cases ha : ε / (Mg + 1) ≤ ‖MvPowerSeries.coeff ab.1 f‖
    · have hb : ‖MvPowerSeries.coeff ab.2 g‖ < ε / (Mf + 1) := by
        by_contra hb
        exact hns (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨ab, Finset.mem_product.mpr
            ⟨hSf.mem_toFinset.mpr ha, hSg.mem_toFinset.mpr (not_lt.mp hb)⟩, hab⟩))
      have h1 : ‖MvPowerSeries.coeff ab.1 f‖ ≤ Mf + 1 := by linarith [hfM ab.1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
        (lt_of_lt_of_le (mul_lt_mul_of_pos_left hb (by linarith))
          (le_of_eq (mul_div_cancel₀ ε (by linarith))))
    · have h1 : ‖MvPowerSeries.coeff ab.2 g‖ ≤ Mg + 1 := by linarith [hgM ab.2]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_of_not_ge ha) (by linarith))
          (le_of_eq (div_mul_cancel₀ ε (by linarith))))
  exact not_lt_of_ge hs hlt

private lemma isStrictlyConvergent_C (c : ℚ_[p]) :
    IsStrictlyConvergent p n (MvPowerSeries.C c) :=
  isStrictlyConvergent_of_forall_lt p n fun ε hε =>
    (Set.finite_singleton (0 : Fin n →₀ ℕ)).subset fun s hs => by
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      simp [MvPowerSeries.coeff_C, hne, not_le_of_gt hε] at hs

private lemma isStrictlyConvergent_X (i : Fin n) :
    IsStrictlyConvergent p n (MvPowerSeries.X i) :=
  isStrictlyConvergent_of_forall_lt p n fun ε hε =>
    (Set.finite_singleton (Finsupp.single i 1 : Fin n →₀ ℕ)).subset fun s hs => by
      by_contra hne
      simp only [Set.mem_singleton_iff] at hne
      simp [MvPowerSeries.coeff_X, hne, not_le_of_gt hε] at hs

private noncomputable def tateSubalg : Subalgebra ℚ_[p] (MvPowerSeries (Fin n) ℚ_[p]) where
  carrier := {f | IsStrictlyConvergent p n f}
  mul_mem' hf hg := isStrictlyConvergent_mul p n hf hg
  one_mem' := by simpa using isStrictlyConvergent_C p n 1
  add_mem' hf hg := isStrictlyConvergent_add p n hf hg
  zero_mem' := isStrictlyConvergent_zero p n
  algebraMap_mem' c := isStrictlyConvergent_C p n c

private lemma mem_tateSubalg (f : MvPowerSeries (Fin n) ℚ_[p]) :
    f ∈ tateSubalg p n ↔ IsStrictlyConvergent p n f := Iff.rfl

private lemma coeff_pow_norm_le {g : MvPowerSeries (Fin n) ℚ_[p]} {r : ℝ}
    (hr : 0 ≤ r) (hg : ∀ s, ‖MvPowerSeries.coeff s g‖ ≤ r) :
    ∀ (k : ℕ) (s : Fin n →₀ ℕ), ‖MvPowerSeries.coeff s (g ^ k)‖ ≤ r ^ k
  | 0, s => by
    rw [pow_zero, pow_zero, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | k + 1, s => by
    rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul]
    refine padic_norm_sum_le p _ _ (pow_nonneg hr (k + 1)) fun ab _ => ?_
    rw [norm_mul]
    exact mul_le_mul (coeff_pow_norm_le hr hg k ab.1) (hg ab.2) (norm_nonneg _) (pow_nonneg hr k)

private lemma coeff_pow_eq_zero_of_const_zero {g : MvPowerSeries (Fin n) ℚ_[p]}
    (hg0 : MvPowerSeries.coeff 0 g = 0) :
    ∀ {k : ℕ} {s : Fin n →₀ ℕ}, (s.sum fun _ m => m) < k → MvPowerSeries.coeff s (g ^ k) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, s, h => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb0 : ab.2 = 0
    · simp [hb0, hg0]
    · have hbpos : 1 ≤ ab.2.sum (fun _ m => m) := by
        obtain ⟨j, hj⟩ : ∃ j, ab.2 j ≠ 0 := by
          by_contra hall; push Not at hall; exact hb0 (Finsupp.ext hall)
        have hmem : j ∈ ab.2.support := Finsupp.mem_support_iff.mpr hj
        exact (Nat.one_le_iff_ne_zero.mpr hj).trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
      have hsum : (s.sum fun _ m => m) =
          (ab.1.sum fun _ m => m) + (ab.2.sum fun _ m => m) := by
        rw [← hab, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      have hlt : (ab.1.sum fun _ m => m) < k := by omega
      simp [coeff_pow_eq_zero_of_const_zero hg0 hlt]

private lemma coeff_pow_eq_zero_of_deg_le_two {g : MvPowerSeries (Fin n) ℚ_[p]}
    (hg2 : ∀ s : Fin n →₀ ℕ, 2 < (s.sum fun _ m => m) → MvPowerSeries.coeff s g = 0) :
    ∀ {k : ℕ} {s : Fin n →₀ ℕ}, 2 * k < (s.sum fun _ m => m) → MvPowerSeries.coeff s (g ^ k) = 0
  | 0, s, h => by
    have hs : s ≠ 0 := by rintro rfl; simp at h
    simp [pow_zero, MvPowerSeries.coeff_one, hs]
  | k + 1, s, h => by
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hsum : (s.sum fun _ m => m) =
        (ab.1.sum fun _ m => m) + (ab.2.sum fun _ m => m) := by
      rw [← hab, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    by_cases hb : 2 < (ab.2.sum fun _ m => m)
    · simp [hg2 ab.2 hb]
    · have hlt : 2 * k < (ab.1.sum fun _ m => m) := by omega
      simp [coeff_pow_eq_zero_of_deg_le_two hg2 hlt]

private lemma isUnit_one_sub_of_deg_le_two {g : MvPowerSeries (Fin n) ℚ_[p]} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hg0 : MvPowerSeries.coeff 0 g = 0)
    (hg2 : ∀ s : Fin n →₀ ℕ, 2 < (s.sum fun _ m => m) → MvPowerSeries.coeff s g = 0)
    (hg : ∀ s, ‖MvPowerSeries.coeff s g‖ ≤ r) :
    ∃ h : MvPowerSeries (Fin n) ℚ_[p], IsStrictlyConvergent p n h ∧ (1 - g) * h = 1 := by
  let deg : (Fin n →₀ ℕ) → ℕ := fun s => s.sum fun _ m => m
  let h : MvPowerSeries (Fin n) ℚ_[p] := fun s =>
    ∑ k ∈ Finset.range (deg s + 1), MvPowerSeries.coeff s (g ^ k)
  have hcoeff : ∀ s N, deg s ≤ N →
      MvPowerSeries.coeff s h = ∑ k ∈ Finset.range (N + 1), MvPowerSeries.coeff s (g ^ k) := by
    intro s N hN
    change ∑ k ∈ Finset.range (deg s + 1), MvPowerSeries.coeff s (g ^ k) = _
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun k _ hnk => ?_
    have hlt : (s.sum fun _ m => m) < k := by
      have := not_lt.mp (Finset.mem_range.not.mp hnk); dsimp [deg] at this; omega
    exact coeff_pow_eq_zero_of_const_zero p n hg0 hlt
  refine ⟨h, ?_, ?_⟩
  · refine isStrictlyConvergent_of_forall_lt p n fun ε hε => ?_
    obtain ⟨K, hK⟩ :=
      ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)).2 ε hε).exists
    have hfin : {s : Fin n →₀ ℕ | deg s ≤ 2 * K}.Finite := by
      refine ((Set.Finite.pi fun _ : Fin n => Set.finite_le_nat (2 * K)).image
        Finsupp.equivFunOnFinite.symm).subset fun s (hs : deg s ≤ 2 * K) => ?_
      refine ⟨⇑s, fun i _ => ?_, Finsupp.equivFunOnFinite.symm_apply_apply s⟩
      change s i ≤ 2 * K
      by_cases hi : s i = 0
      · omega
      · exact le_trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)) hs
    refine hfin.subset fun s (hs : ε ≤ ‖MvPowerSeries.coeff s h‖) => ?_
    by_contra hgt
    have hgt' : 2 * K < (s.sum fun _ m => m) := not_le.mp hgt
    have hlt : ‖MvPowerSeries.coeff s h‖ < ε := by
      change ‖∑ k ∈ Finset.range (deg s + 1), MvPowerSeries.coeff s (g ^ k)‖ < ε
      refine padic_norm_sum_lt p _ _ hε fun k _ => ?_
      by_cases hk : k ≤ K
      · have h2k : 2 * k < (s.sum fun _ m => m) := by omega
        rw [coeff_pow_eq_zero_of_deg_le_two p n hg2 h2k, norm_zero]; exact hε
      · exact lt_of_le_of_lt (coeff_pow_norm_le p n hr0 hg k s)
          (lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hr1.le (by omega)) hK)
    exact not_lt_of_ge hs hlt
  · ext s
    rw [sub_mul, one_mul, map_sub, hcoeff s (deg s + 1) (Nat.le_succ _),
      MvPowerSeries.coeff_mul]
    have hgh : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s,
        MvPowerSeries.coeff ab.1 g * MvPowerSeries.coeff ab.2 h =
        ∑ k ∈ Finset.range (deg s + 1), MvPowerSeries.coeff s (g ^ (k + 1)) := by
      trans ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s,
          ∑ k ∈ Finset.range (deg s + 1),
            MvPowerSeries.coeff ab.1 g * MvPowerSeries.coeff ab.2 (g ^ k)
      · refine Finset.sum_congr rfl fun ab hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have hle : deg ab.2 ≤ deg s := by
          have : deg s = deg ab.1 + deg ab.2 := by
            dsimp [deg]
            rw [← hab, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          omega
        rw [hcoeff ab.2 (deg s) hle, Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', MvPowerSeries.coeff_mul]
    rw [hgh, Finset.sum_range_succ']
    simp [pow_zero]

private noncomputable def quadDiv {p : ℕ} [Fact p.Prime] (t u : ℚ_[p]) :
    ℕ → Polynomial ℚ_[p] × ℚ_[p] × ℚ_[p]
  | 0 => (0, 1, 0)
  | k + 1 =>
    let qab := quadDiv t u k
    (Polynomial.X * qab.1 + Polynomial.C qab.2.2, -qab.2.2 * u, qab.2.1 + qab.2.2 * t)

private lemma quadDiv_spec {p : ℕ} [Fact p.Prime] (t u : ℚ_[p]) :
    ∀ k : ℕ,
      (Polynomial.X : Polynomial ℚ_[p]) ^ k =
        (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C u) * (quadDiv t u k).1 +
          Polynomial.C (quadDiv t u k).2.1 + Polynomial.C (quadDiv t u k).2.2 * Polynomial.X
  | 0 => by simp [quadDiv]
  | k + 1 => by
    have ih := congrArg (· * Polynomial.X) (quadDiv_spec t u k)
    dsimp only [quadDiv]
    rw [pow_succ, ih]
    simp only [map_add, map_mul, map_neg]
    ring

private lemma quadDiv_norm {p : ℕ} [Fact p.Prime] (t u : ℚ_[p]) (ht : ‖t‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ∀ k : ℕ,
      (∀ m : ℕ, ‖(quadDiv t u k).1.coeff m‖ ≤ 1) ∧
      ‖(quadDiv t u k).2.1‖ ≤ 1 ∧ ‖(quadDiv t u k).2.2‖ ≤ 1
  | 0 => ⟨fun _ => by simp [quadDiv], by simp [quadDiv], by simp [quadDiv]⟩
  | k + 1 => by
    obtain ⟨hq, ha, hb⟩ := quadDiv_norm t u ht hu k
    dsimp only [quadDiv]
    refine ⟨fun m => ?_, ?_, ?_⟩
    · cases m with
      | zero => simpa using hb
      | succ m => simpa [Polynomial.coeff_X_mul] using hq m
    · rw [norm_mul, norm_neg]; exact mul_le_one₀ hb (norm_nonneg _) hu
    · exact (padic_nonarch p _ _).trans
        (max_le ha (by rw [norm_mul]; exact mul_le_one₀ hb (norm_nonneg _) ht))

private noncomputable def tateSeries (f : MvPowerSeries (Fin n) ℚ_[p])
    (H : (Fin n →₀ ℕ) → MvPowerSeries (Fin n) ℚ_[p]) :
    MvPowerSeries (Fin n) ℚ_[p] := fun w =>
  ∑' s : Fin n →₀ ℕ, MvPowerSeries.coeff s f * MvPowerSeries.coeff w (H s)

private lemma padic_summable_of_cofinite {ι : Type*} {a : ι → ℚ_[p]}
    (ha : ∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖a i‖}.Finite) : Summable a := by
  classical
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  let N := (ha (ε / 2) (half_pos hε)).toFinset
  have htail : ∀ S : Finset ι, N ≤ S → ‖∑ i ∈ S, a i - ∑ i ∈ N, a i‖ < ε := fun S hS => by
    rw [← Finset.sum_sdiff hS, add_sub_cancel_right]
    refine lt_of_le_of_lt (padic_norm_sum_le p _ _ (le_of_lt (half_pos hε)) fun i hi => ?_)
      (half_lt_self hε)
    have hni : i ∉ N := (Finset.mem_sdiff.mp hi).2
    exact le_of_not_ge fun hge => hni ((ha (ε / 2) (half_pos hε)).mem_toFinset.mpr hge)
  refine ⟨N, fun S hS T hT => ?_⟩
  rw [dist_eq_norm, show ∑ i ∈ S, a i - ∑ i ∈ T, a i =
    (∑ i ∈ S, a i - ∑ i ∈ N, a i) + -(∑ i ∈ T, a i - ∑ i ∈ N, a i) by abel]
  refine lt_of_le_of_lt (padic_nonarch p _ _) (max_lt (htail S hS) ?_)
  rw [norm_neg]; exact htail T hT

private lemma padic_norm_tsum_le {ι : Type*} {a : ι → ℚ_[p]} (hs : Summable a)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i, ‖a i‖ ≤ B) :
    ‖∑' i, a i‖ ≤ B :=
  le_of_tendsto hs.hasSum.norm (Eventually.of_forall fun S =>
    padic_norm_sum_le p S a hB fun i _ => ha i)

private lemma tateSeries_summable {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f)
    (H : (Fin n →₀ ℕ) → MvPowerSeries (Fin n) ℚ_[p])
    (hH : ∀ s w, ‖MvPowerSeries.coeff w (H s)‖ ≤ 1) (w : Fin n →₀ ℕ) :
    Summable (fun s => MvPowerSeries.coeff s f * MvPowerSeries.coeff w (H s)) :=
  padic_summable_of_cofinite p fun ε hε =>
    (finite_ge_of_isStrictlyConvergent p n hf hε).subset fun s
        (hs : ε ≤ ‖MvPowerSeries.coeff s f * MvPowerSeries.coeff w (H s)‖) => by
      change ε ≤ ‖MvPowerSeries.coeff s f‖
      rw [norm_mul] at hs
      exact hs.trans (mul_le_of_le_one_right (norm_nonneg _) (hH s w))

private lemma tateSeries_convergent {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f)
    (H : (Fin n →₀ ℕ) → MvPowerSeries (Fin n) ℚ_[p])
    (hH : ∀ s w, ‖MvPowerSeries.coeff w (H s)‖ ≤ 1)
    (hHfin : ∀ s, {w : Fin n →₀ ℕ | MvPowerSeries.coeff w (H s) ≠ 0}.Finite) :
    IsStrictlyConvergent p n (tateSeries p n f H) := by
  refine isStrictlyConvergent_of_forall_lt p n fun ε hε => ?_
  have hS := finite_ge_of_isStrictlyConvergent p n hf (half_pos hε)
  have hU : (⋃ s ∈ hS.toFinset, {w | MvPowerSeries.coeff w (H s) ≠ 0}).Finite :=
    hS.toFinset.finite_toSet.biUnion fun s _ => hHfin s
  refine hU.subset fun w hw => ?_
  by_contra hnw
  have hle : ‖MvPowerSeries.coeff w (tateSeries p n f H)‖ ≤ ε / 2 := by
    refine padic_norm_tsum_le p (tateSeries_summable p n hf H hH w) (le_of_lt (half_pos hε))
      fun s => ?_
    by_cases hs : s ∈ hS.toFinset
    · have hw0 : MvPowerSeries.coeff w (H s) = 0 := by
        by_contra hne
        exact hnw (Set.mem_iUnion₂.mpr ⟨s, hs, hne⟩)
      simp [hw0, le_of_lt (half_pos hε)]
    · rw [norm_mul]
      have hfs : ‖MvPowerSeries.coeff s f‖ < ε / 2 :=
        lt_of_not_ge fun hge => hs (hS.mem_toFinset.mpr hge)
      exact (mul_le_of_le_one_right (norm_nonneg _) (hH s w)).trans hfs.le
  exact not_lt_of_ge hw (lt_of_le_of_lt hle (half_lt_self hε))

private lemma tateSeries_norm_le {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f)
    (H : (Fin n →₀ ℕ) → MvPowerSeries (Fin n) ℚ_[p])
    (hH : ∀ s w, ‖MvPowerSeries.coeff w (H s)‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ s, ‖MvPowerSeries.coeff s f‖ ≤ B) (w : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff w (tateSeries p n f H)‖ ≤ B :=
  padic_norm_tsum_le p (tateSeries_summable p n hf H hH w) hB fun s => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hH s w)).trans (hfB s)

private lemma poly_eval_X_norm {q : Polynomial ℚ_[p]} (hq : ∀ m, ‖q.coeff m‖ ≤ 1)
    (i : Fin n) (w : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff w (Polynomial.aeval (MvPowerSeries.X i : MvPowerSeries (Fin n) ℚ_[p]) q)‖
      ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine padic_norm_sum_le p _ _ zero_le_one fun m _ => ?_
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
  split_ifs
  · simpa using hq m
  · simp

private lemma prod_norm_le_one {ι : Type*} (S : Finset ι)
    (g : ι → MvPowerSeries (Fin n) ℚ_[p])
    (hg : ∀ j ∈ S, ∀ w, ‖MvPowerSeries.coeff w (g j)‖ ≤ 1) :
    ∀ w, ‖MvPowerSeries.coeff w (∏ j ∈ S, g j)‖ ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro w; rw [Finset.prod_empty, MvPowerSeries.coeff_one]; split_ifs <;> simp
  | @insert j S hj ih =>
    intro w
    rw [Finset.prod_insert hj, MvPowerSeries.coeff_mul]
    refine padic_norm_sum_le p _ _ zero_le_one fun ab _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hg j (Finset.mem_insert_self j S) ab.1) (norm_nonneg _)
      (ih (fun l hl => hg l (Finset.mem_insert_of_mem hl)) ab.2)

private lemma mvpoly_support_finite (P : MvPolynomial (Fin n) ℚ_[p]) :
    {w : Fin n →₀ ℕ | MvPowerSeries.coeff w (P : MvPowerSeries (Fin n) ℚ_[p]) ≠ 0}.Finite :=
  P.support.finite_toSet.subset fun w hw => by
    simpa [MvPolynomial.coeff_coe] using hw

/-- Simultaneous Weierstrass-type division of `f ∈ Tₙ` by `Pᵢ(Xᵢ) = Xᵢ² - tᵢ Xᵢ + uᵢ`
(`‖tᵢ‖, ‖uᵢ‖ ≤ 1`): decomposes `f = R + ∑ᵢ Pᵢ(Xᵢ) qᵢ` in `Tₙ` with multilinear remainder `R`
and Gauss norms bounded by that of `f`. -/
private lemma tate_quad_division {f : MvPowerSeries (Fin n) ℚ_[p]}
    (hf : IsStrictlyConvergent p n f) (t u : Fin n → ℚ_[p])
    (ht : ∀ i, ‖t i‖ ≤ 1) (hu : ∀ i, ‖u i‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ s, ‖MvPowerSeries.coeff s f‖ ≤ B) :
    ∃ (r : (Fin n → Fin 2) → ℚ_[p]) (q : Fin n → MvPowerSeries (Fin n) ℚ_[p]),
      (∀ e, ‖r e‖ ≤ B) ∧
      (∀ i, IsStrictlyConvergent p n (q i)) ∧
      (∀ i w, ‖MvPowerSeries.coeff w (q i)‖ ≤ B) ∧
      f = (∑ e : Fin n → Fin 2,
            MvPowerSeries.C (r e) * ∏ j : Fin n, (MvPowerSeries.X j) ^ (e j : ℕ)) +
          ∑ i : Fin n,
            ((MvPowerSeries.X i) ^ 2 - MvPowerSeries.C (t i) * MvPowerSeries.X i +
              MvPowerSeries.C (u i)) * q i := by
  let a : Fin n → ℕ → ℚ_[p] := fun i k => (quadDiv (t i) (u i) k).2.1
  let b : Fin n → ℕ → ℚ_[p] := fun i k => (quadDiv (t i) (u i) k).2.2
  let Qp : Fin n → ℕ → MvPolynomial (Fin n) ℚ_[p] := fun i k =>
    Polynomial.aeval (MvPolynomial.X i) (quadDiv (t i) (u i) k).1
  let Rp : Fin n → ℕ → MvPolynomial (Fin n) ℚ_[p] := fun i k =>
    MvPolynomial.C (a i k) + MvPolynomial.C (b i k) * MvPolynomial.X i
  let Pp : Fin n → MvPolynomial (Fin n) ℚ_[p] := fun i =>
    (MvPolynomial.X i) ^ 2 - MvPolynomial.C (t i) * MvPolynomial.X i + MvPolynomial.C (u i)
  let Hp : Fin n → (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℚ_[p] := fun i s =>
    Qp i (s i) *
      (∏ j ∈ Finset.univ.filter (· < i), Rp j (s j)) *
      (∏ j ∈ Finset.univ.filter (i < ·), (MvPolynomial.X j) ^ (s j))
  have hQnorm : ∀ i k w, ‖MvPowerSeries.coeff w (Qp i k : MvPowerSeries (Fin n) ℚ_[p])‖ ≤ 1 := by
    intro i k w
    have hcoe : ((Qp i k : MvPolynomial (Fin n) ℚ_[p]) : MvPowerSeries (Fin n) ℚ_[p]) =
        Polynomial.aeval (MvPowerSeries.X i) (quadDiv (t i) (u i) k).1 := by
      change MvPolynomial.coeToMvPowerSeries.ringHom (Qp i k) = _
      simp [Qp, Polynomial.aeval_eq_sum_range, Algebra.smul_def, MvPowerSeries.algebraMap_apply]
    rw [hcoe]
    exact poly_eval_X_norm p n (quadDiv_norm (t i) (u i) (ht i) (hu i) k).1 i w
  have hRnorm : ∀ i k w, ‖MvPowerSeries.coeff w (Rp i k : MvPowerSeries (Fin n) ℚ_[p])‖ ≤ 1 := by
    intro i k w
    obtain ⟨_, ha, hb⟩ := quadDiv_norm (t i) (u i) (ht i) (hu i) k
    have hcoe : ((Rp i k : MvPolynomial (Fin n) ℚ_[p]) : MvPowerSeries (Fin n) ℚ_[p]) =
        MvPowerSeries.C (a i k) + MvPowerSeries.C (b i k) * MvPowerSeries.X i := by simp [Rp]
    rw [hcoe, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
    refine (padic_nonarch p _ _).trans (max_le ?_ ?_)
    · by_cases hw : w = 0 <;> simp [hw, a, ha]
    · by_cases hw : w = Finsupp.single i 1 <;> simp [hw, b, hb]
  have hHnorm : ∀ i s w,
      ‖MvPowerSeries.coeff w (Hp i s : MvPowerSeries (Fin n) ℚ_[p])‖ ≤ 1 := by
    intro i s w
    have hcoe : ((Hp i s : MvPolynomial (Fin n) ℚ_[p]) : MvPowerSeries (Fin n) ℚ_[p]) =
        (Qp i (s i) : MvPowerSeries (Fin n) ℚ_[p]) *
          (∏ j ∈ Finset.univ.filter (· < i), (Rp j (s j) : MvPowerSeries (Fin n) ℚ_[p])) *
          (∏ j ∈ Finset.univ.filter (i < ·), (MvPowerSeries.X j) ^ (s j)) := by
      change MvPolynomial.coeToMvPowerSeries.ringHom (Hp i s) = _
      simp only [Hp, map_mul, map_prod, map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X]
    rw [hcoe, MvPowerSeries.coeff_mul]
    refine padic_norm_sum_le p _ _ zero_le_one fun ab _ => ?_
    rw [norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) ?_
    · rw [MvPowerSeries.coeff_mul]
      refine padic_norm_sum_le p _ _ zero_le_one fun cd _ => ?_
      rw [norm_mul]
      exact mul_le_one₀ (hQnorm i (s i) cd.1) (norm_nonneg _)
        (prod_norm_le_one p n _ _ (fun j _ => hRnorm j (s j)) cd.2)
    · refine prod_norm_le_one p n _ _ (fun j _ v => ?_) ab.2
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]; split_ifs <;> simp
  let rc : (Fin n → Fin 2) → (Fin n →₀ ℕ) → ℚ_[p] := fun e s =>
    ∏ j : Fin n, if (e j : ℕ) = 0 then a j (s j) else b j (s j)
  have hrc_norm : ∀ e s, ‖rc e s‖ ≤ 1 := by
    intro e s
    simp only [rc]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj, norm_mul]
      obtain ⟨_, ha, hb⟩ := quadDiv_norm (t j) (u j) (ht j) (hu j) (s j)
      exact mul_le_one₀ (by split_ifs <;> assumption) (norm_nonneg _) ih
  have hr_sum : ∀ e, Summable (fun s => MvPowerSeries.coeff s f * rc e s) := fun e =>
    padic_summable_of_cofinite p fun ε hε =>
      (finite_ge_of_isStrictlyConvergent p n hf hε).subset fun s
          (hs : ε ≤ ‖MvPowerSeries.coeff s f * rc e s‖) => by
        change ε ≤ ‖MvPowerSeries.coeff s f‖
        rw [norm_mul] at hs
        exact hs.trans (mul_le_of_le_one_right (norm_nonneg _) (hrc_norm e s))
  let r : (Fin n → Fin 2) → ℚ_[p] := fun e => ∑' s, MvPowerSeries.coeff s f * rc e s
  let q : Fin n → MvPowerSeries (Fin n) ℚ_[p] := fun i =>
    tateSeries p n f (fun s => (Hp i s : MvPowerSeries (Fin n) ℚ_[p]))
  have htele : ∀ s : Fin n →₀ ℕ,
      MvPolynomial.monomial s (1 : ℚ_[p]) =
        (∑ e : Fin n → Fin 2,
          MvPolynomial.C (rc e s) * ∏ j : Fin n, (MvPolynomial.X j) ^ (e j : ℕ)) +
        ∑ i : Fin n, Pp i * Hp i s := by
    intro s
    have hstep : ∀ i : Fin n,
        (MvPolynomial.X i : MvPolynomial (Fin n) ℚ_[p]) ^ (s i) =
          Pp i * Qp i (s i) + Rp i (s i) := by
      intro i
      have h := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℚ_[p]))
        (quadDiv_spec (t i) (u i) (s i))
      simpa only [map_pow, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, add_assoc, Pp, Qp, Rp, a, b] using h
    have htel2 : ∀ m : ℕ, m ≤ n →
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < m), Rp j (s j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => m ≤ j.1), (MvPolynomial.X j) ^ (s j)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < m), Pp i * Hp i s =
        ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℚ_[p]) ^ (s j) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        let im : Fin n := ⟨m, hm⟩
        have hfl1 : Finset.univ.filter (fun j : Fin n => j.1 < m + 1) =
            insert im (Finset.univ.filter (fun j : Fin n => j.1 < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, im]; omega
        have hfl2 : Finset.univ.filter (fun j : Fin n => m ≤ j.1) =
            insert im (Finset.univ.filter (fun j : Fin n => m + 1 ≤ j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, im]; omega
        have hni1 : im ∉ Finset.univ.filter (fun j : Fin n => j.1 < m) := by simp [im]
        have hni2 : im ∉ Finset.univ.filter (fun j : Fin n => m + 1 ≤ j.1) := by simp [im]
        have hlt_eq : Finset.univ.filter (· < im) =
            Finset.univ.filter (fun j : Fin n => j.1 < m) := by ext j; simp [Fin.lt_def, im]
        have hgt_eq : Finset.univ.filter (im < ·) =
            Finset.univ.filter (fun j : Fin n => m + 1 ≤ j.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, im]; omega
        rw [← ih (Nat.le_of_succ_le hm), hfl1, hfl2, Finset.prod_insert hni1,
          Finset.sum_insert hni1, Finset.prod_insert hni2, hstep im]
        simp only [Hp, hlt_eq, hgt_eq]
        ring
    have hfull := (htel2 n le_rfl).symm
    have hfl : Finset.univ.filter (fun j : Fin n => n ≤ j.1) = ∅ := by
      ext j; simp [not_le.mpr j.2]
    have hft : Finset.univ.filter (fun j : Fin n => j.1 < n) = Finset.univ := by
      ext j; simp
    rw [hfl, hft, Finset.prod_empty, mul_one] at hfull
    have hmon : MvPolynomial.monomial s (1 : ℚ_[p]) =
        ∏ j : Fin n, (MvPolynomial.X j) ^ (s j) := by
      rw [← MvPolynomial.prod_X_pow_eq_monomial]
      exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    have hexp : (∏ j : Fin n, Rp j (s j)) =
        ∑ e : Fin n → Fin 2,
          MvPolynomial.C (rc e s) * ∏ j : Fin n, (MvPolynomial.X j) ^ (e j : ℕ) := by
      have hR2 : ∀ j : Fin n, Rp j (s j) =
          ∑ c : Fin 2, MvPolynomial.C (if (c : ℕ) = 0 then a j (s j) else b j (s j)) *
            (MvPolynomial.X j) ^ (c : ℕ) := by
        intro j; rw [Fin.sum_univ_two]; simp [Rp]
      simp_rw [hR2, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [rc, Finset.prod_mul_distrib, map_prod]
    rw [hmon, hfull, hexp]
  refine ⟨r, q, fun e => padic_norm_tsum_le p (hr_sum e) hB fun s => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hrc_norm e s)).trans (hfB s),
    fun i => tateSeries_convergent p n hf _ (hHnorm i) (fun s => mvpoly_support_finite p n _),
    fun i w => tateSeries_norm_le p n hf _ (hHnorm i) hB hfB w, ?_⟩
  ext w
  have hrhs_coeff : MvPowerSeries.coeff w
      ((∑ e : Fin n → Fin 2,
          MvPowerSeries.C (r e) * ∏ j : Fin n, (MvPowerSeries.X j) ^ (e j : ℕ)) +
        ∑ i : Fin n,
          ((MvPowerSeries.X i) ^ 2 - MvPowerSeries.C (t i) * MvPowerSeries.X i +
            MvPowerSeries.C (u i)) * q i) =
      ∑' s : Fin n →₀ ℕ, MvPowerSeries.coeff s f *
        MvPowerSeries.coeff w
          (((∑ e : Fin n → Fin 2,
              MvPolynomial.C (rc e s) * ∏ j : Fin n, (MvPolynomial.X j) ^ (e j : ℕ)) +
            ∑ i : Fin n, Pp i * Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
              MvPowerSeries (Fin n) ℚ_[p]) := by
    rw [map_add, map_sum, map_sum]
    have h1 : ∑ e : Fin n → Fin 2,
        MvPowerSeries.coeff w
          (MvPowerSeries.C (r e) * ∏ j : Fin n, (MvPowerSeries.X j) ^ (e j : ℕ)) =
        ∑' s, ∑ e : Fin n → Fin 2, MvPowerSeries.coeff s f *
          (rc e s * MvPowerSeries.coeff w
            (∏ j : Fin n, (MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ_[p]) ^ (e j : ℕ))) := by
      have hsm : ∀ e : Fin n → Fin 2, Summable (fun s => MvPowerSeries.coeff s f *
          (rc e s * MvPowerSeries.coeff w
            (∏ j : Fin n, (MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ_[p]) ^ (e j : ℕ)))) := by
        intro e
        simpa only [mul_assoc] using (hr_sum e).mul_right _
      rw [Summable.tsum_finsetSum (fun e _ => hsm e)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPowerSeries.coeff_C_mul, ← Summable.tsum_mul_right _ (hr_sum e)]
      exact tsum_congr fun s => mul_assoc _ _ _
    have hmul_coe : ∀ A B : MvPolynomial (Fin n) ℚ_[p],
        ((A * B : MvPolynomial (Fin n) ℚ_[p]) : MvPowerSeries (Fin n) ℚ_[p]) =
          (A : MvPowerSeries (Fin n) ℚ_[p]) * (B : MvPowerSeries (Fin n) ℚ_[p]) :=
      fun _ _ => MvPolynomial.coe_mul _ _
    have h2 : ∑ i : Fin n, MvPowerSeries.coeff w
        (((MvPowerSeries.X i) ^ 2 - MvPowerSeries.C (t i) * MvPowerSeries.X i +
          MvPowerSeries.C (u i)) * q i) =
        ∑' s, ∑ i : Fin n, MvPowerSeries.coeff s f *
          MvPowerSeries.coeff w ((Pp i * Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
            MvPowerSeries (Fin n) ℚ_[p]) := by
      have hPi : ∀ i : Fin n,
          ((Pp i : MvPolynomial (Fin n) ℚ_[p]) : MvPowerSeries (Fin n) ℚ_[p]) =
            (MvPowerSeries.X i) ^ 2 - MvPowerSeries.C (t i) * MvPowerSeries.X i +
              MvPowerSeries.C (u i) := fun i => by
        change MvPolynomial.coeToMvPowerSeries.ringHom (Pp i) = _
        simp only [Pp, map_add, map_sub, map_mul, map_pow,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, MvPolynomial.coe_C]
      have hsm_ab : ∀ (i : Fin n) (ab : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)),
          Summable (fun s => MvPowerSeries.coeff ab.1 (Pp i : MvPowerSeries (Fin n) ℚ_[p]) *
            (MvPowerSeries.coeff s f *
              MvPowerSeries.coeff ab.2 (Hp i s : MvPowerSeries (Fin n) ℚ_[p]))) :=
        fun i ab => (tateSeries_summable p n hf _ (hHnorm i) ab.2).mul_left _
      have hsm_i : ∀ i : Fin n, Summable (fun s => MvPowerSeries.coeff s f *
          MvPowerSeries.coeff w ((Pp i * Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
            MvPowerSeries (Fin n) ℚ_[p])) := by
        intro i
        have := summable_sum (s := Finset.HasAntidiagonal.antidiagonal w) fun ab _ => hsm_ab i ab
        refine this.congr fun s => ?_
        rw [hmul_coe (Pp i) (Hp i s), MvPowerSeries.coeff_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ab _ => by ring
      rw [Summable.tsum_finsetSum (fun i _ => hsm_i i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hPi i, MvPowerSeries.coeff_mul]
      trans ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal w, ∑' s,
          MvPowerSeries.coeff ab.1 (Pp i : MvPowerSeries (Fin n) ℚ_[p]) *
            (MvPowerSeries.coeff s f *
              MvPowerSeries.coeff ab.2 (Hp i s : MvPowerSeries (Fin n) ℚ_[p]))
      · refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Summable.tsum_mul_left _ (tateSeries_summable p n hf _ (hHnorm i) ab.2)]; rfl
      · rw [← Summable.tsum_finsetSum (fun ab _ => hsm_ab i ab)]
        refine tsum_congr fun s => ?_
        rw [hmul_coe (Pp i) (Hp i s), MvPowerSeries.coeff_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ab _ => by ring
    rw [h1, h2]
    have hs1 : Summable (fun s => ∑ e : Fin n → Fin 2, MvPowerSeries.coeff s f *
        (rc e s * MvPowerSeries.coeff w
          (∏ j : Fin n, (MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ_[p]) ^ (e j : ℕ)))) :=
      summable_sum fun e _ => by simpa only [mul_assoc] using (hr_sum e).mul_right _
    have hs2 : Summable (fun s => ∑ i : Fin n, MvPowerSeries.coeff s f *
        MvPowerSeries.coeff w ((Pp i * Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
          MvPowerSeries (Fin n) ℚ_[p])) :=
      summable_sum fun i _ => by
        have hsm_i : Summable (fun s : Fin n →₀ ℕ => ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal w,
            MvPowerSeries.coeff ab.1 ((Pp i : MvPolynomial (Fin n) ℚ_[p]) :
              MvPowerSeries (Fin n) ℚ_[p]) *
              (MvPowerSeries.coeff s f * MvPowerSeries.coeff ab.2
                ((Hp i s : MvPolynomial (Fin n) ℚ_[p]) : MvPowerSeries (Fin n) ℚ_[p]))) :=
          summable_sum fun ab _ =>
            (tateSeries_summable p n hf (fun s => ((Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
              MvPowerSeries (Fin n) ℚ_[p])) (hHnorm i) ab.2).mul_left _
        refine hsm_i.congr fun s => ?_
        rw [hmul_coe (Pp i) (Hp i s), MvPowerSeries.coeff_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ab _ => by ring
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun s => ?_
    have hcast : (((∑ e : Fin n → Fin 2,
          MvPolynomial.C (rc e s) * ∏ j : Fin n, (MvPolynomial.X j) ^ (e j : ℕ)) +
        ∑ i : Fin n, Pp i * Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
          MvPowerSeries (Fin n) ℚ_[p]) =
      (∑ e : Fin n → Fin 2,
          MvPowerSeries.C (rc e s) *
            ∏ j : Fin n, (MvPowerSeries.X j : MvPowerSeries (Fin n) ℚ_[p]) ^ (e j : ℕ)) +
        ∑ i : Fin n, ((Pp i * Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
          MvPowerSeries (Fin n) ℚ_[p]) := by
      let coeRH := MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := ℚ_[p])
      have hcoe : ∀ P : MvPolynomial (Fin n) ℚ_[p],
          (P : MvPowerSeries (Fin n) ℚ_[p]) = coeRH P := fun _ => rfl
      rw [hcoe, map_add, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_mul]
      congr 1
      · exact MvPolynomial.coe_C (rc e s)
      · rw [map_prod]
        exact Finset.prod_congr rfl fun j _ =>
          (map_pow coeRH (MvPolynomial.X j : MvPolynomial (Fin n) ℚ_[p]) (e j : ℕ)).trans
            (congrArg (· ^ (e j : ℕ)) (MvPolynomial.coe_X j))
    rw [hcast, map_add, map_sum, map_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [MvPowerSeries.coeff_C_mul]
  rw [hrhs_coeff]
  have hterm : ∀ s : Fin n →₀ ℕ,
      MvPowerSeries.coeff s f *
        MvPowerSeries.coeff w
          (((∑ e : Fin n → Fin 2,
              MvPolynomial.C (rc e s) * ∏ j : Fin n, (MvPolynomial.X j) ^ (e j : ℕ)) +
            ∑ i : Fin n, Pp i * Hp i s : MvPolynomial (Fin n) ℚ_[p]) :
              MvPowerSeries (Fin n) ℚ_[p]) =
      if s = w then MvPowerSeries.coeff w f else 0 := by
    intro s
    rw [← htele s, MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial]
    by_cases h : w = s
    · subst h; simp
    · have h' : s ≠ w := Ne.symm h; simp [h, h']
  simp_rw [hterm, tsum_ite_eq]

end Tate

/-! ### Section 2: Ultrametric quadratic-or-trivial extension & automatic continuity / tangent bound -/

structure UltrametricExt (p : ℕ) [Fact p.Prime] (L : Type)
    [NormedField L] [Algebra ℚ_[p] L] where
  finDim : FiniteDimensional ℚ_[p] L
  norm_algMap : ∀ x : ℚ_[p], ‖algebraMap ℚ_[p] L x‖ = ‖x‖
  nonarch : ∀ x y : L, ‖x + y‖ ≤ max ‖x‖ ‖y‖
  quad_ann : ∀ c : L, ∃ t u : ℚ_[p],
    ‖t‖ ≤ ‖c‖ ∧ ‖u‖ = ‖c‖ ^ 2 ∧
    c ^ 2 - algebraMap ℚ_[p] L t * c + algebraMap ℚ_[p] L u = 0
  isAff : IsAffinoidAlgebra p L
  isAffDual : IsAffinoidAlgebra p (TrivSqZeroExt L L)
  isAffDual2 : IsAffinoidAlgebra p (TrivSqZeroExt L (L × L))

section TangentBound

variable {p : ℕ} [Fact p.Prime] {EL : Type} [NormedField EL] [Algebra ℚ_[p] EL]

private lemma ext_cont_algMap (E : UltrametricExt p EL) :
    Continuous (algebraMap ℚ_[p] EL) :=
  continuous_iff_continuousAt.mpr fun x =>
    Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε, hε, fun {y} hxy => by
        rwa [dist_eq_norm, ← map_sub, E.norm_algMap, ← dist_eq_norm]⟩

private lemma ext_norm_sum_le (E : UltrametricExt p EL) {ι : Type*} (S : Finset ι) (a : ι → EL)
    {B : ℝ} (hB : 0 ≤ B) (ha : ∀ i ∈ S, ‖a i‖ ≤ B) :
    ‖∑ i ∈ S, a i‖ ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (E.nonarch _ _).trans
      (max_le (ha i (Finset.mem_insert_self i S))
        (ih fun j hj => ha j (Finset.mem_insert_of_mem hj)))

private lemma norm_eval_X_le_one (E : UltrametricExt p EL) {n : ℕ} {T : Subalgebra ℚ_[p] (MvPowerSeries (Fin n) ℚ_[p])}
    (hT : ∀ f, f ∈ T ↔ IsStrictlyConvergent p n f)
    (ev : T →ₐ[ℚ_[p]] EL) (i : Fin n) :
    ‖ev ⟨MvPowerSeries.X i, (hT _).mpr (isStrictlyConvergent_X p n i)⟩‖ ≤ 1 := by
  set x : T := ⟨MvPowerSeries.X i, (hT _).mpr (isStrictlyConvergent_X p n i)⟩
  set c : EL := ev x
  by_contra hgt
  push Not at hgt
  obtain ⟨t, u, ht, hu, hroot⟩ := E.quad_ann c
  have hu_gt : 1 < ‖u‖ := by rw [hu]; nlinarith
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu_gt; linarith
  have htu : ‖t / u‖ < 1 := by
    rw [norm_div, hu]
    exact (div_lt_one (by positivity)).mpr (lt_of_le_of_lt ht (by nlinarith))
  have huinv : ‖u⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hu_gt
  let g : MvPowerSeries (Fin n) ℚ_[p] :=
    MvPowerSeries.C (t / u) * MvPowerSeries.X i -
      MvPowerSeries.C (u⁻¹) * (MvPowerSeries.X i) ^ 2
  have hg_mem : g ∈ T := (hT g).mpr
    ((tateSubalg p n).sub_mem
      ((tateSubalg p n).mul_mem (isStrictlyConvergent_C p n _) (isStrictlyConvergent_X p n i))
      ((tateSubalg p n).mul_mem (isStrictlyConvergent_C p n _)
        ((tateSubalg p n).pow_mem (isStrictlyConvergent_X p n i) 2)))
  let r : ℝ := max ‖t / u‖ ‖u⁻¹‖
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have hr1 : r < 1 := max_lt htu huinv
  have hg0 : MvPowerSeries.coeff 0 g = 0 := by
    simp only [g, map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
      MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    have h1 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun h =>
      by simpa using congrArg (fun s : Fin n →₀ ℕ => s i) h
    have h2 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 2 := fun h =>
      by simpa using congrArg (fun s : Fin n →₀ ℕ => s i) h
    simp [h1, h2]
  have hg2 : ∀ s : Fin n →₀ ℕ, 2 < (s.sum fun _ m => m) → MvPowerSeries.coeff s g = 0 := by
    intro s hs
    simp only [g, map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
      MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    have h1 : s ≠ Finsupp.single i 1 := by rintro rfl; simp at hs
    have h2 : s ≠ Finsupp.single i 2 := by rintro rfl; simp at hs
    simp [h1, h2]
  have hgn : ∀ s, ‖MvPowerSeries.coeff s g‖ ≤ r := by
    intro s
    simp only [g, map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
      MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    rw [sub_eq_add_neg]
    refine (padic_nonarch p _ _).trans (max_le ?_ ?_)
    · split_ifs
      · rw [mul_one]; exact le_max_left _ _
      · simpa using hr0
    · rw [norm_neg]
      split_ifs
      · rw [mul_one]; exact le_max_right _ _
      · simpa using hr0
  obtain ⟨h, hh_conv, hmul⟩ := isUnit_one_sub_of_deg_le_two p n hr0 hr1 hg0 hg2 hgn
  let gT : T := ⟨g, hg_mem⟩
  let hT' : T := ⟨h, (hT h).mpr hh_conv⟩
  have hmulT : (1 - gT) * hT' = 1 := Subtype.ext hmul
  have hev1 : ev (1 - gT) = 0 := by
    have hgT : gT = algebraMap ℚ_[p] T (t / u) * x - algebraMap ℚ_[p] T (u⁻¹) * x ^ 2 :=
      Subtype.ext (by simp [gT, g, x, MvPowerSeries.algebraMap_apply])
    rw [hgT, map_sub, map_one, map_sub, map_mul, map_mul, map_pow, AlgHom.commutes,
      AlgHom.commutes]
    have huE : algebraMap ℚ_[p] EL u ≠ 0 := fun h0 =>
      hu0 (norm_eq_zero.mp (by rw [← E.norm_algMap, h0, norm_zero]))
    rw [div_eq_mul_inv, map_mul, map_inv₀]
    have : 1 - (algebraMap ℚ_[p] EL t * (algebraMap ℚ_[p] EL u)⁻¹ * c -
        (algebraMap ℚ_[p] EL u)⁻¹ * c ^ 2) =
        (algebraMap ℚ_[p] EL u)⁻¹ *
          (c ^ 2 - algebraMap ℚ_[p] EL t * c + algebraMap ℚ_[p] EL u) := by
      field_simp [huE]; ring
    rw [this, hroot, mul_zero]
  have h10 : (1 : EL) = 0 := by
    have := congrArg ev hmulT
    rw [map_mul, map_one, hev1, zero_mul] at this
    exact this.symm
  exact one_ne_zero h10

/-- Master bound on any `ℚ_[p]`-algebra map `Φ : Tₙ →ₐ[ℚ_[p]] TrivSqZeroExt EL EL`:
both components are Lipschitz for the Gauss norm (hence `Φ` and `fst ∘ Φ` are automatically
continuous!), and the derivation `snd ∘ Φ` vanishes if it vanishes on every `Xᵢ`. -/
private lemma tate_dual_hom_bound (E : UltrametricExt p EL) {n : ℕ} {T : Subalgebra ℚ_[p] (MvPowerSeries (Fin n) ℚ_[p])}
    (hT : ∀ f, f ∈ T ↔ IsStrictlyConvergent p n f)
    (Φ : T →ₐ[ℚ_[p]] TrivSqZeroExt EL EL) :
    let xT : Fin n → T := fun i => ⟨MvPowerSeries.X i, (hT _).mpr (isStrictlyConvergent_X p n i)⟩
    (∃ K : ℝ, 0 ≤ K ∧ ∀ (f : T) (B : ℝ), 0 ≤ B →
      (∀ s, ‖MvPowerSeries.coeff s f.1‖ ≤ B) →
      ‖(Φ f).fst‖ ≤ B ∧ ‖(Φ f).snd‖ ≤ K * B) ∧
    ((∀ i : Fin n, (Φ (xT i)).snd = 0) → ∀ f : T, (Φ f).snd = 0) := by
  intro xT
  let fstHom : TrivSqZeroExt EL EL →ₐ[ℚ_[p]] EL :=
    TrivSqZeroExt.fstHom ℚ_[p] EL EL
  let ev : T →ₐ[ℚ_[p]] EL := fstHom.comp Φ
  let D : T → EL := fun f => (Φ f).snd
  have hD_add : ∀ f g, D (f + g) = D f + D g := fun f g => by simp [D, map_add]
  have hD_sub : ∀ f g, D (f - g) = D f - D g := fun f g => by simp [D, map_sub]
  have hD_mul : ∀ f g, D (f * g) = ev f * D g + D f * ev g := fun f g => by
    simp [D, ev, fstHom, map_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, add_comm, mul_comm]
  have hD_C : ∀ a : ℚ_[p], D (algebraMap ℚ_[p] T a) = 0 := fun a => by
    change (Φ (algebraMap ℚ_[p] T a)).snd = 0
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.snd_smul,
      TrivSqZeroExt.snd_one, smul_zero]
  have hD_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → T),
      D (∑ i ∈ S, g i) = ∑ i ∈ S, D (g i) := by
    intro ι S g; classical
    induction S using Finset.induction_on with
    | empty => simpa using hD_C 0
    | @insert i S hi ih => rw [Finset.sum_insert hi, hD_add, ih, Finset.sum_insert hi]
  have hc : ∀ i : Fin n, ‖ev (xT i)‖ ≤ 1 := norm_eval_X_le_one E hT ev
  choose t u ht hu hroot using fun i : Fin n => E.quad_ann (ev (xT i))
  have ht1 : ∀ i, ‖t i‖ ≤ 1 := fun i => (ht i).trans (hc i)
  have hu1 : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    rw [hu i]; exact pow_le_one₀ (norm_nonneg _) (hc i)
  let PT : Fin n → T := fun i =>
    (xT i) ^ 2 - algebraMap ℚ_[p] T (t i) * xT i + algebraMap ℚ_[p] T (u i)
  have hevP : ∀ i, ev (PT i) = 0 := fun i => by
    simpa [PT, map_add, map_sub, map_mul, map_pow, AlgHom.commutes] using hroot i
  have hDP : ∀ i, D (PT i) = (2 * ev (xT i) - algebraMap ℚ_[p] EL (t i)) * D (xT i) := by
    intro i
    simp only [PT, sq]
    rw [hD_add, hD_C, add_zero, hD_sub, hD_mul, hD_mul, hD_C, zero_mul, add_zero,
      AlgHom.commutes]
    ring
  have hDP_norm : ∀ i, ‖2 * ev (xT i) - algebraMap ℚ_[p] EL (t i)‖ ≤ 1 := by
    intro i
    rw [sub_eq_add_neg, two_mul]
    refine (E.nonarch _ _).trans (max_le ((E.nonarch _ _).trans (max_le (hc i) (hc i))) ?_)
    rw [norm_neg, E.norm_algMap]; exact ht1 i
  have hprod_ev : ∀ e : Fin n → Fin 2, ‖ev (∏ j : Fin n, (xT j) ^ (e j : ℕ))‖ ≤ 1 := by
    intro e
    rw [map_prod, norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => by
      rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc j)
  have hprod_D : ∀ e : Fin n → Fin 2,
      ∃ w : Fin n → EL, (∀ i, ‖w i‖ ≤ 1) ∧
        D (∏ j : Fin n, (xT j) ^ (e j : ℕ)) = ∑ i : Fin n, w i * D (xT i) := by
    intro e
    have haux : ∀ S : Finset (Fin n),
        ∃ w : Fin n → EL, (∀ i, ‖w i‖ ≤ 1) ∧
          D (∏ j ∈ S, (xT j) ^ (e j : ℕ)) = ∑ i ∈ S, w i * D (xT i) := by
      intro S; classical
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨0, fun _ => by simp, ?_⟩
        simpa using hD_C 1
      | @insert j S hj ih =>
        obtain ⟨w, hw, hDw⟩ := ih
        have hpow : ∃ α : EL, ‖α‖ ≤ 1 ∧ D ((xT j) ^ (e j : ℕ)) = α * D (xT j) := by
          have hej : (e j : ℕ) = 0 ∨ (e j : ℕ) = 1 := by have := (e j).2; omega
          rcases hej with h0 | h1
          · rw [h0, pow_zero]; exact ⟨0, by simp, by simpa using hD_C 1⟩
          · rw [h1, pow_one]; exact ⟨1, by simp, by simp⟩
        obtain ⟨α, hα, hDα⟩ := hpow
        have hevS : ‖ev (∏ l ∈ S, (xT l) ^ (e l : ℕ))‖ ≤ 1 := by
          rw [map_prod, norm_prod]
          exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ => by
            rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc l)
        have hevj : ‖ev ((xT j) ^ (e j : ℕ))‖ ≤ 1 := by
          rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc j)
        refine ⟨fun i => if i = j then α * ev (∏ l ∈ S, (xT l) ^ (e l : ℕ))
            else ev ((xT j) ^ (e j : ℕ)) * w i, fun i => ?_, ?_⟩
        · dsimp only
          split_ifs
          · rw [norm_mul]; exact mul_le_one₀ hα (norm_nonneg _) hevS
          · rw [norm_mul]; exact mul_le_one₀ hevj (norm_nonneg _) (hw i)
        · rw [Finset.prod_insert hj, hD_mul, hDw, hDα, Finset.sum_insert hj]
          dsimp only
          rw [if_pos rfl, Finset.mul_sum]
          have hsum_eq : ∑ i ∈ S, ev ((xT j) ^ (e j : ℕ)) * (w i * D (xT i)) =
              ∑ i ∈ S, (if i = j then α * ev (∏ l ∈ S, (xT l) ^ (e l : ℕ))
                else ev ((xT j) ^ (e j : ℕ)) * w i) * D (xT i) :=
            Finset.sum_congr rfl fun i hi => by
              rw [if_neg (fun h : i = j => hj (h ▸ hi)), mul_assoc]
          rw [hsum_eq]; ring
    exact haux Finset.univ
  have hdecomp : ∀ (f : T) (B : ℝ), 0 ≤ B → (∀ s, ‖MvPowerSeries.coeff s f.1‖ ≤ B) →
      ‖ev f‖ ≤ B ∧ ∃ μ : Fin n → EL, (∀ i, ‖μ i‖ ≤ B) ∧ D f = ∑ i : Fin n, μ i * D (xT i) := by
    intro f B hB hfB
    have hfev : ∀ (g : T) (C : ℝ), 0 ≤ C → (∀ s, ‖MvPowerSeries.coeff s g.1‖ ≤ C) →
        ‖ev g‖ ≤ C := by
      intro g C hC hgC
      obtain ⟨r, q, hr, hq, _, hgeq⟩ :=
        tate_quad_division p n ((hT g.1).mp g.2) t u ht1 hu1 hC hgC
      let qT : Fin n → T := fun i => ⟨q i, (hT _).mpr (hq i)⟩
      have hgT : g = (∑ e : Fin n → Fin 2,
            algebraMap ℚ_[p] T (r e) * ∏ j : Fin n, (xT j) ^ (e j : ℕ)) +
          ∑ i : Fin n, PT i * qT i :=
        Subtype.ext (by simpa [xT, PT, qT, MvPowerSeries.algebraMap_apply] using hgeq)
      rw [hgT, map_add, map_sum, map_sum]
      have h0 : ∑ i : Fin n, ev (PT i * qT i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [map_mul, hevP i, zero_mul]
      rw [h0, add_zero]
      refine ext_norm_sum_le E _ _ hC fun e _ => ?_
      rw [map_mul, AlgHom.commutes, norm_mul, E.norm_algMap]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hprod_ev e)).trans (hr e)
    refine ⟨hfev f B hB hfB, ?_⟩
    obtain ⟨r, q, hr, hq, hqB, hfeq⟩ :=
      tate_quad_division p n ((hT f.1).mp f.2) t u ht1 hu1 hB hfB
    let qT : Fin n → T := fun i => ⟨q i, (hT _).mpr (hq i)⟩
    have hfT : f = (∑ e : Fin n → Fin 2,
          algebraMap ℚ_[p] T (r e) * ∏ j : Fin n, (xT j) ^ (e j : ℕ)) +
        ∑ i : Fin n, PT i * qT i :=
      Subtype.ext (by simpa [xT, PT, qT, MvPowerSeries.algebraMap_apply] using hfeq)
    choose w hw hDw using hprod_D
    refine ⟨fun i => (∑ e : Fin n → Fin 2, algebraMap ℚ_[p] EL (r e) * w e i) +
        (2 * ev (xT i) - algebraMap ℚ_[p] EL (t i)) * ev (qT i), fun i => ?_, ?_⟩
    · refine (E.nonarch _ _).trans (max_le ?_ ?_)
      · refine ext_norm_sum_le E _ _ hB fun e _ => ?_
        rw [norm_mul, E.norm_algMap]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hw e i)).trans (hr e)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hDP_norm i)).trans (hfev (qT i) B hB (hqB i))
    · rw [hfT, hD_add, hD_sum (Finset.univ : Finset (Fin n → Fin 2)),
        hD_sum (Finset.univ : Finset (Fin n))]
      have h1 : ∑ e : Fin n → Fin 2,
          D (algebraMap ℚ_[p] T (r e) * ∏ j : Fin n, (xT j) ^ (e j : ℕ)) =
          ∑ i : Fin n, (∑ e : Fin n → Fin 2, algebraMap ℚ_[p] EL (r e) * w e i) * D (xT i) := by
        trans ∑ e : Fin n → Fin 2, ∑ i : Fin n,
            algebraMap ℚ_[p] EL (r e) * w e i * D (xT i)
        · refine Finset.sum_congr rfl fun e _ => ?_
          rw [hD_mul, hD_C, zero_mul, add_zero, AlgHom.commutes, hDw e, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      have h2 : ∑ i : Fin n, D (PT i * qT i) =
          ∑ i : Fin n,
            (2 * ev (xT i) - algebraMap ℚ_[p] EL (t i)) * ev (qT i) * D (xT i) :=
        Finset.sum_congr rfl fun i _ => by
          rw [hD_mul, hevP i, zero_mul, zero_add, hDP i]; ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  let K : ℝ := ∑ i : Fin n, ‖D (xT i)‖
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨⟨K, hK0, fun f B hB hfB => ?_⟩, fun hzero f => ?_⟩
  · obtain ⟨hevB, μ, hμ, hDf⟩ := hdecomp f B hB hfB
    refine ⟨hevB, ?_⟩
    change ‖D f‖ ≤ K * B
    rw [hDf]
    refine ext_norm_sum_le E _ _ (mul_nonneg hK0 hB) fun i _ => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul (Finset.single_le_sum (fun j _ => norm_nonneg (D (xT j)))
      (Finset.mem_univ i)) (hμ i) (norm_nonneg _) hK0
  · obtain ⟨M, hM, hfM, _⟩ := gaussNorm_exists p n ((hT f.1).mp f.2)
    obtain ⟨_, μ, _, hDf⟩ := hdecomp f M hM hfM
    change D f = 0
    rw [hDf]; exact Finset.sum_eq_zero fun i _ => by simp [D, hzero i]

/-- Every `ℚ_[p]`-algebra map from an affinoid `ℚ_[p]`-algebra `A` to `TrivSqZeroExt EL EL`
is automatically continuous. -/
private lemma auto_continuous_to_dual (E : UltrametricExt p EL) (A : AffinoidAlg p)
    (φ : A.carrier →ₐ[ℚ_[p]] TrivSqZeroExt EL EL) : Continuous φ := by
  have := A.isAffinoid.1
  have := E.isAffDual.1
  obtain ⟨n, T, π, hT, _, hopen, _⟩ := A.isAffinoid.2.2
  obtain ⟨⟨K, hK, hbd⟩, _⟩ := tate_dual_hom_bound E hT (φ.comp π)
  refine continuous_of_continuousAt_zero φ.toRingHom.toAddMonoidHom ?_
  change ContinuousAt φ 0
  have h1 : ContinuousAt (fun a => (φ a).fst) 0 := by
    rw [ContinuousAt, map_zero, TrivSqZeroExt.fst_zero, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    refine Filter.mem_of_superset
      ((hopen (ε / 2) (half_pos hε)).mem_nhds ⟨0, fun _ => by simpa using half_pos hε, map_zero π⟩)
      ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨h1, _⟩ := hbd f (ε / 2) (half_pos hε).le fun s => (hf s).le
    change (φ (π f)).fst ∈ Metric.ball 0 ε
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt h1 (half_lt_self hε)
  have h2 : ContinuousAt (fun a => (φ a).snd) 0 := by
    rw [ContinuousAt, map_zero, TrivSqZeroExt.snd_zero, Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    let r : ℝ := ε / (K + 1)
    have hr : 0 < r := div_pos hε (by linarith)
    refine Filter.mem_of_superset
      ((hopen r hr).mem_nhds ⟨0, fun _ => by simpa using hr, map_zero π⟩) ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨_, h2⟩ := hbd f r hr.le fun s => (hf s).le
    change (φ (π f)).snd ∈ Metric.ball 0 ε
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt h2 ?_
    calc K * r < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_right (by linarith) hr
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hsum : (φ : A.carrier → TrivSqZeroExt EL EL) =
      fun a => TrivSqZeroExt.inl (φ a).fst + TrivSqZeroExt.inr (φ a).snd :=
    funext fun a => TrivSqZeroExt.ext (by simp) (by simp)
  rw [hsum]
  exact (TrivSqZeroExt.continuous_inl.continuousAt.comp h1).add
    (TrivSqZeroExt.continuous_inr.continuousAt.comp h2)

private lemma auto_continuous_to_field (E : UltrametricExt p EL) (A : AffinoidAlg p)
    (φ : A.carrier →ₐ[ℚ_[p]] EL) : Continuous φ := by
  let inlAlg : EL →ₐ[ℚ_[p]] TrivSqZeroExt EL EL :=
    { toFun := TrivSqZeroExt.inl
      map_one' := rfl
      map_mul' := fun _ _ => TrivSqZeroExt.ext rfl (by simp)
      map_zero' := rfl
      map_add' := fun _ _ => TrivSqZeroExt.ext rfl (by simp)
      commutes' := fun a => TrivSqZeroExt.ext
        (by simp [Algebra.algebraMap_eq_smul_one])
        (by simp [Algebra.algebraMap_eq_smul_one]) }
  have h := auto_continuous_to_dual E A (inlAlg.comp φ)
  exact TrivSqZeroExt.continuous_fst.comp h

/-! ### Section 3: One-point affinoid models `Spm(R)` for local Artinian `EL`-algebras -/

end TangentBound

section OnePoint

variable {p : ℕ} [Fact p.Prime]

private noncomputable def zeroAffinoidAlg (p : ℕ) [Fact p.Prime] : AffinoidAlg p :=
  letI : CommRing PUnit := PUnit.commRing
  letI : Algebra ℚ_[p] PUnit := RingHom.toAlgebra
    { toFun := fun _ => 0, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  { carrier := PUnit
    isAffinoid := by
      refine ⟨inferInstance, inferInstance, 0, tateSubalg p 0,
        { toFun := fun _ => 0
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl },
        mem_tateSubalg p 0, fun x => ⟨0, Subsingleton.elim _ x⟩,
        fun _ _ => isOpen_discrete _,
        fun _ _ h0 => ⟨1, one_pos, fun x _ => Subsingleton.elim x 0 ▸ h0⟩⟩ }

private lemma subsingleton_of_maxSpec_empty {A : AffinoidAlg p}
    (h : IsEmpty (MaxSpec A)) : Subsingleton A.carrier := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h10 : (1 : A.carrier) = 0 := by
    by_contra hne
    have hbot : (⊥ : Ideal A.carrier) ≠ ⊤ := by
      intro hbt
      have : (1 : A.carrier) ∈ (⊥ : Ideal A.carrier) := hbt ▸ Submodule.mem_top
      exact hne (Ideal.mem_bot.mp this)
    obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal ⊥ hbot
    exact h.false ⟨m, hm⟩
  rw [← mul_one x, h10, mul_zero]

/-- For an affinoid `ℚ_[p]`-algebra `A` which is a local ring (hence `Spm A` is a singleton),
construct its canonical `LocallyGRingedSpace p` together with its `AffinoidSpaceModel`. -/
private lemma onePoint_isStrongAdmOpen {A : AffinoidAlg p} (m₀ : MaxSpec A)
    (huniq : ∀ m : MaxSpec A, m = m₀) (U : Set (MaxSpec A)) :
    IsStrongAdmOpen A U := by
  have hdic : U = ∅ ∨ U = Set.univ := by
    by_cases hm : m₀ ∈ U
    · exact Or.inr (Set.eq_univ_of_forall fun m => huniq m ▸ hm)
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun m h => hm (huniq m ▸ h))
  have hsub_empty : ∀ C : AffinoidAlg p, IsAffinoidSubdomain C ∅ := fun C => by
    let Z := zeroAffinoidAlg p
    let ι : AffinoidHom C Z :=
      ⟨{ toFun := fun _ => 0, map_one' := rfl, map_mul' := fun _ _ => rfl,
         map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl },
       continuous_const⟩
    refine ⟨Z, ι, fun m => False.elim (m.2.ne_top (Ideal.eq_top_of_isUnit_mem _
        ((rfl : (1 : Unit) = (0 : Unit)) ▸ m.1.zero_mem) isUnit_one)),
      fun D φ hφ => ?_⟩
    have : Subsingleton D.carrier :=
      subsingleton_of_maxSpec_empty ⟨fun m => by obtain ⟨_, hx, _⟩ := hφ m; exact hx⟩
    let ψ : AffinoidHom Z D :=
      ⟨{ toFun := fun _ => 0, map_one' := Subsingleton.elim _ _,
         map_mul' := fun _ _ => Subsingleton.elim _ _,
         map_zero' := rfl, map_add' := fun _ _ => Subsingleton.elim _ _,
         commutes' := fun _ => Subsingleton.elim _ _ },
       continuous_const⟩
    refine ⟨ψ, AlgHom.ext fun _ => Subsingleton.elim _ _, fun ψ' _ => ?_⟩
    cases ψ'; cases ψ; congr 1; exact AlgHom.ext fun _ => Subsingleton.elim _ _
  have hsub_univ : ∀ C : AffinoidAlg p, IsAffinoidSubdomain C Set.univ := fun C => by
    let ι : AffinoidHom C C := ⟨AlgHom.id ℚ_[p] C.carrier, continuous_id⟩
    refine ⟨C, ι, fun m => ⟨m, Set.mem_univ m, rfl⟩, fun D φ _ => ⟨φ, rfl, fun ψ hψ => ?_⟩⟩
    cases ψ; cases φ; congr 1
  rcases hdic with rfl | rfl
  · refine ⟨{∅}, by simp, fun W hW => hW.symm ▸ hsub_empty A, fun C φ hφ => ?_⟩
    have : IsEmpty (MaxSpec C) := ⟨fun m => by obtain ⟨_, hx, _⟩ := hφ m; exact hx⟩
    exact ⟨∅, Set.eq_univ_of_forall fun m => isEmptyElim m,
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  · refine ⟨{Set.univ}, by simp, fun W hW => hW.symm ▸ hsub_univ A, fun C φ hφ => ?_⟩
    refine ⟨{Set.univ}, by simp, fun V hV => (Finset.mem_singleton.mp hV) ▸ hsub_univ C,
      fun V hV => ⟨Set.univ, Set.mem_singleton _, fun m _ => hφ m⟩⟩

private lemma onePoint_isStrongAdmCover_iff {A : AffinoidAlg p} (m₀ : MaxSpec A)
    (huniq : ∀ m : MaxSpec A, m = m₀) (U : Set (MaxSpec A)) (𝒰 : Set (Set (MaxSpec A))) :
    IsStrongAdmCover A U 𝒰 ↔ ⋃₀ 𝒰 = U := by
  refine ⟨fun h => h.2.2.1, fun hU => ?_⟩
  refine ⟨onePoint_isStrongAdmOpen m₀ huniq U,
    fun V _ => onePoint_isStrongAdmOpen m₀ huniq V, hU, fun C φ hφ => ?_⟩
  by_cases hm : m₀ ∈ U
  · have hex : ∃ W ∈ 𝒰, m₀ ∈ W := Set.mem_sUnion.mp (hU.symm ▸ hm)
    obtain ⟨W, hW, hmW⟩ := hex
    have hsub_univ : IsAffinoidSubdomain C Set.univ :=
      ⟨C, ⟨AlgHom.id ℚ_[p] C.carrier, continuous_id⟩, fun m => ⟨m, Set.mem_univ _, rfl⟩,
        fun D ψ _ => ⟨ψ, rfl, fun ψ' h => by cases ψ'; cases ψ; congr 1⟩⟩
    refine ⟨{Set.univ}, by simp, fun V hV => (Finset.mem_singleton.mp hV) ▸ hsub_univ,
      fun V _ => ⟨W, hW, fun m _ => ?_⟩⟩
    obtain ⟨x, _, hx⟩ := hφ m
    exact ⟨m₀, hmW, huniq x ▸ hx⟩
  · have hUe : U = ∅ := Set.eq_empty_of_forall_notMem fun m h => hm (huniq m ▸ h)
    have : IsEmpty (MaxSpec C) :=
      ⟨fun m => by obtain ⟨_, hx, _⟩ := hφ m; rw [hUe] at hx; exact hx⟩
    exact ⟨∅, Set.eq_univ_of_forall fun m => isEmptyElim m,
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- Cast-free one-point presheaf ring: `{x : R // () ∈ U ∨ x = 0}`, equal to `R` when `() ∈ U`
and `{0}` when `() ∉ U`! -/
private def onePointRing (R : Type) [CommRing R] (U : Set Unit) : Type :=
  { x : R // () ∈ U ∨ x = 0 }

open Classical in
private noncomputable instance onePointRingCommRing (R : Type) [CommRing R] (U : Set Unit) :
    CommRing (onePointRing R U) where
  zero := ⟨0, Or.inr rfl⟩
  one := ⟨if () ∈ U then 1 else 0, by by_cases h : () ∈ U <;> simp [h]⟩
  add x y := ⟨x.1 + y.1, x.2.elim Or.inl fun hx => y.2.elim Or.inl fun hy =>
    Or.inr (by rw [hx, hy, add_zero])⟩
  neg x := ⟨-x.1, x.2.imp_right fun hx => by rw [hx, neg_zero]⟩
  sub x y := ⟨x.1 - y.1, x.2.elim Or.inl fun hx => y.2.elim Or.inl fun hy =>
    Or.inr (by rw [hx, hy, sub_zero])⟩
  mul x y := ⟨x.1 * y.1, x.2.elim Or.inl fun hx => Or.inr (by rw [hx, zero_mul])⟩
  nsmul n x := ⟨n • x.1, x.2.imp_right fun hx => by rw [hx, smul_zero]⟩
  zsmul n x := ⟨n • x.1, x.2.imp_right fun hx => by rw [hx, smul_zero]⟩
  natCast n := ⟨if () ∈ U then (n : R) else 0, by by_cases h : () ∈ U <;> simp [h]⟩
  intCast n := ⟨if () ∈ U then (n : R) else 0, by by_cases h : () ∈ U <;> simp [h]⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (zero_smul _ _)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' _ := Subtype.ext (zero_smul _ _)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)
  natCast_zero := Subtype.ext (by
    change (if () ∈ U then ((0 : ℕ) : R) else 0) = 0; simp)
  natCast_succ n := Subtype.ext (by
    change (if () ∈ U then ((n + 1 : ℕ) : R) else 0) =
      (if () ∈ U then (n : R) else 0) + (if () ∈ U then 1 else 0)
    by_cases h : () ∈ U <;> simp [h])
  intCast_ofNat n := Subtype.ext (by
    change (if () ∈ U then ((n : ℤ) : R) else 0) = if () ∈ U then (n : R) else 0; simp)
  intCast_negSucc n := Subtype.ext (by
    change (if () ∈ U then (Int.negSucc n : R) else 0) =
      -(if () ∈ U then ((n + 1 : ℕ) : R) else 0)
    by_cases h : () ∈ U <;> simp [h, Int.cast_negSucc])
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul a := Subtype.ext (by
    change (if () ∈ U then 1 else 0) * a.1 = a.1
    split_ifs with h
    · exact one_mul a.1
    · rw [zero_mul, a.2.resolve_left h])
  mul_one a := Subtype.ext (by
    change a.1 * (if () ∈ U then 1 else 0) = a.1
    split_ifs with h
    · exact mul_one a.1
    · rw [mul_zero, a.2.resolve_left h])
  mul_comm _ _ := Subtype.ext (mul_comm _ _)
  left_distrib _ _ _ := Subtype.ext (left_distrib _ _ _)
  right_distrib _ _ _ := Subtype.ext (right_distrib _ _ _)
  zero_mul _ := Subtype.ext (zero_mul _)
  mul_zero _ := Subtype.ext (mul_zero _)

open Classical in
private noncomputable instance onePointRingAlgebra (p : ℕ) [Fact p.Prime] (R : Type)
    [CommRing R] [Algebra ℚ_[p] R] (U : Set Unit) : Algebra ℚ_[p] (onePointRing R U) :=
  RingHom.toAlgebra
    { toFun := fun c => ⟨if () ∈ U then algebraMap ℚ_[p] R c else 0, by
        by_cases h : () ∈ U <;> simp [h]⟩
      map_one' := Subtype.ext (by
        change (if () ∈ U then algebraMap ℚ_[p] R 1 else 0) = if () ∈ U then 1 else 0; simp)
      map_mul' := fun a b => Subtype.ext (by
        change (if () ∈ U then algebraMap ℚ_[p] R (a * b) else 0) =
          (if () ∈ U then _ else 0) * (if () ∈ U then _ else 0)
        by_cases h : () ∈ U <;> simp [h])
      map_zero' := Subtype.ext (by
        change (if () ∈ U then algebraMap ℚ_[p] R 0 else 0) = 0; simp)
      map_add' := fun a b => Subtype.ext (by
        change (if () ∈ U then algebraMap ℚ_[p] R (a + b) else 0) =
          (if () ∈ U then _ else 0) + (if () ∈ U then _ else 0)
        by_cases h : () ∈ U <;> simp [h]) }

private lemma onePointRing_subsingleton {R : Type} [CommRing R] {U : Set Unit} (h : () ∉ U) :
    Subsingleton (onePointRing R U) :=
  ⟨fun x y => Subtype.ext ((x.2.resolve_left h).trans (y.2.resolve_left h).symm)⟩

private noncomputable def onePointEquiv (p : ℕ) [Fact p.Prime] (R : Type)
    [CommRing R] [Algebra ℚ_[p] R] {U : Set Unit} (hU : () ∈ U) :
    R ≃ₐ[ℚ_[p]] onePointRing R U where
  toFun r := ⟨r, Or.inl hU⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' c := Subtype.ext (by
    classical change algebraMap ℚ_[p] R c = if () ∈ U then algebraMap ℚ_[p] R c else 0
    rw [if_pos hU])

open Classical in
private noncomputable def onePointRes (p : ℕ) [Fact p.Prime] (R : Type)
    [CommRing R] [Algebra ℚ_[p] R] {U V : Set Unit} (hVU : V ⊆ U) :
    onePointRing R U →ₐ[ℚ_[p]] onePointRing R V where
  toFun x := ⟨if () ∈ V then x.1 else 0, by by_cases h : () ∈ V <;> simp [h]⟩
  map_one' := Subtype.ext (by
    change (if () ∈ V then (if () ∈ U then (1 : R) else 0) else 0) = if () ∈ V then 1 else 0
    split_ifs with hV hU
    · rfl
    · exact absurd (hVU hV) hU
    · rfl)
  map_mul' x y := Subtype.ext (by
    change (if () ∈ V then x.1 * y.1 else 0) =
      (if () ∈ V then x.1 else 0) * (if () ∈ V then y.1 else 0)
    by_cases h : () ∈ V <;> simp [h])
  map_zero' := Subtype.ext (by change (if () ∈ V then (0 : R) else 0) = 0; simp)
  map_add' x y := Subtype.ext (by
    change (if () ∈ V then x.1 + y.1 else 0) =
      (if () ∈ V then x.1 else 0) + (if () ∈ V then y.1 else 0)
    by_cases h : () ∈ V <;> simp [h])
  commutes' c := Subtype.ext (by
    change (if () ∈ V then (if () ∈ U then algebraMap ℚ_[p] R c else 0) else 0) =
      if () ∈ V then algebraMap ℚ_[p] R c else 0
    split_ifs with hV hU
    · rfl
    · exact absurd (hVU hV) hU
    · rfl)

private noncomputable def onePointLGRS {A : AffinoidAlg p} [IsLocalRing A.carrier] :
    LocallyGRingedSpace p where
  carrier := Unit
  isAdmOpen := fun _ => True
  isAdmCover := fun U 𝒰 => ⋃₀ 𝒰 = U
  isAdmOpen_empty := trivial
  isAdmOpen_univ := trivial
  isAdmOpen_inter := fun _ _ => trivial
  isAdmCover_empty := Set.sUnion_empty
  isAdmCover_mem := fun _ _ _ => trivial
  isAdmCover_sUnion := fun h => h
  isAdmCover_singleton := fun _ => Set.sUnion_singleton _
  isAdmCover_inter := fun _ _ h => by
    ext x; simp only [Set.mem_sUnion, Set.mem_image, Set.mem_inter_iff]
    exact ⟨fun ⟨_, ⟨W, hW, rfl⟩, hxW, hxV⟩ => ⟨h ▸ Set.mem_sUnion.mpr ⟨W, hW, hxW⟩, hxV⟩,
      fun ⟨hxU, hxV⟩ => let ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (h.symm ▸ hxU)
        ⟨W ∩ _, ⟨W, hW, rfl⟩, hxW, hxV⟩⟩
  isAdmCover_refine := fun _ _ _ h _ => h
  isAdmCover_trans := fun 𝒱 h𝒰 h𝒱 => by
    ext x; simp only [Set.mem_sUnion, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨W, ⟨V, hV, hWV⟩, hxW⟩ =>
        h𝒰 ▸ Set.mem_sUnion.mpr ⟨V, hV, h𝒱 V hV ▸ Set.mem_sUnion.mpr ⟨W, hWV, hxW⟩⟩,
      fun hxU => let ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒰.symm ▸ hxU)
        let ⟨W, hWV, hxW⟩ := Set.mem_sUnion.mp ((h𝒱 V hV).symm ▸ hxV)
        ⟨W, ⟨V, hV, hWV⟩, hxW⟩⟩
  obj := fun U _ => onePointRing A.carrier U
  res := fun _ _ hVU => onePointRes p A.carrier hVU
  res_id := fun U _ => AlgHom.ext fun x => Subtype.ext (by
    classical change (if () ∈ U then x.1 else 0) = x.1
    split_ifs with hU; rfl; exact (x.2.resolve_left hU).symm)
  res_comp := fun {U V W} _ _ _ hWV _ => AlgHom.ext fun x => Subtype.ext (by
    classical change (if () ∈ W then (if () ∈ V then x.1 else 0) else 0) =
      if () ∈ W then x.1 else 0
    split_ifs with hW hV
    · rfl
    · exact absurd (hWV hW) hV
    · rfl)
  isSheaf := fun {U 𝒰} _ h𝒰 s hcompat => by
    by_cases hU : () ∈ U
    · obtain ⟨V₀, hV₀, hpV₀⟩ := Set.mem_sUnion.mp (h𝒰.symm ▸ hU)
      refine ⟨⟨(s V₀ hV₀).1, Or.inl hU⟩, fun V hV => Subtype.ext ?_, fun t' ht' => Subtype.ext ?_⟩
      · classical
        change (if () ∈ V then (s V₀ hV₀).1 else 0) = (s V hV).1
        split_ifs with hpV
        · have hc := congrArg Subtype.val (hcompat V₀ hV₀ V hV)
          have h1 : (onePointRes p A.carrier (Set.inter_subset_left : V₀ ∩ V ⊆ V₀)
              (s V₀ hV₀)).1 = (s V₀ hV₀).1 := if_pos (⟨hpV₀, hpV⟩ : () ∈ V₀ ∩ V)
          have h2 : (onePointRes p A.carrier (Set.inter_subset_right : V₀ ∩ V ⊆ V)
              (s V hV)).1 = (s V hV).1 := if_pos (⟨hpV₀, hpV⟩ : () ∈ V₀ ∩ V)
          exact h1.symm.trans (hc.trans h2)
        · exact ((s V hV).2.resolve_left hpV).symm
      · have h := congrArg Subtype.val (ht' V₀ hV₀)
        have h1 : (onePointRes p A.carrier (show V₀ ⊆ U from fun u hu =>
            h𝒰 ▸ Set.mem_sUnion.mpr ⟨V₀, hV₀, hu⟩) t').1 = t'.1 := if_pos hpV₀
        exact h1.symm.trans h
    · have := onePointRing_subsingleton (R := A.carrier) hU
      refine ⟨0, fun V hV => ?_, fun _ _ => Subsingleton.elim _ _⟩
      have hpV : () ∉ V := fun hp => hU (h𝒰 ▸ Set.mem_sUnion.mpr ⟨V, hV, hp⟩)
      have := onePointRing_subsingleton (R := A.carrier) hpV
      exact Subsingleton.elim _ _
  stalk_nontrivial := fun x {U} _ hxU h10 => by
    cases x
    have := congrArg Subtype.val h10
    classical change (if () ∈ U then (1 : A.carrier) else 0) = 0 at this
    rw [if_pos hxU] at this
    exact one_ne_zero this
  stalk_local := fun x {U} _ hxU f => by
    cases x
    let e := onePointEquiv p A.carrier hxU
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self f.1 with hu | hu
    · refine Or.inl ⟨U, trivial, hxU, Set.Subset.refl U, ?_⟩
      have hfeq : onePointRes p A.carrier (Set.Subset.refl U) f = e f.1 :=
        Subtype.ext (by classical change (if () ∈ U then f.1 else 0) = f.1; rw [if_pos hxU])
      rw [hfeq]; exact hu.map e.toAlgHom.toRingHom
    · refine Or.inr ⟨U, trivial, hxU, Set.Subset.refl U, ?_⟩
      have hfeq : onePointRes p A.carrier (Set.Subset.refl U) (1 - f) = e (1 - f.1) :=
        Subtype.ext (by classical
          change (if () ∈ U then (if () ∈ U then 1 else 0) - f.1 else 0) = 1 - f.1
          simp [hxU])
      rw [hfeq]; exact hu.map e.toAlgHom.toRingHom

private lemma onePointRes_val {R : Type} [CommRing R] [Algebra ℚ_[p] R]
    {U V : Set Unit} (hVU : V ⊆ U) (x : onePointRing R U) (hV : () ∈ V) :
    (onePointRes p R hVU x).1 = x.1 := by
  classical exact if_pos hV

private lemma onePoint_sub_iso (A : AffinoidAlg p) [IsLocalRing A.carrier]
    (m₀ : MaxSpec A) (huniq : ∀ m : MaxSpec A, m = m₀)
    (ptEq : Unit ≃ MaxSpec A) (hpt : ptEq () = m₀) (U : Set Unit) (B : AffinoidAlg p)
    (ι : AffinoidHom A B) (hsub : IsAffinoidSubdomainMap (ptEq '' U) ι) :
    ∃ α : B.carrier ≃ₐ[ℚ_[p]] onePointRing A.carrier U,
      (onePointRes p A.carrier (Set.subset_univ U)).comp
          (onePointEquiv p A.carrier (Set.mem_univ ())).toAlgHom =
        α.toAlgHom.comp ι.toAlgHom := by
  by_cases hU : () ∈ U
  · have himg : ptEq '' U = Set.univ :=
      Set.eq_univ_of_forall fun m => ⟨(), hU, hpt.trans (huniq m).symm⟩
    have hmap_id : MapsInto ⟨AlgHom.id ℚ_[p] A.carrier, continuous_id⟩ (ptEq '' U) := by
      rw [himg]; exact fun m => ⟨m, Set.mem_univ _, rfl⟩
    obtain ⟨ψ, hψ, _⟩ := hsub.2 A ⟨AlgHom.id ℚ_[p] A.carrier, continuous_id⟩ hmap_id
    have hcomp_B : (ι.toAlgHom.comp ψ.toAlgHom).comp ι.toAlgHom = ι.toAlgHom := by
      rw [AlgHom.comp_assoc, hψ]; rfl
    obtain ⟨_, _, huniqB⟩ := hsub.2 B ι hsub.1
    have hψι : ι.toAlgHom.comp ψ.toAlgHom = AlgHom.id ℚ_[p] B.carrier :=
      congrArg AffinoidHom.toAlgHom
        ((huniqB ⟨ι.toAlgHom.comp ψ.toAlgHom,
          ι.continuous_toFun.comp ψ.continuous_toFun⟩ hcomp_B).trans
          (huniqB ⟨AlgHom.id ℚ_[p] B.carrier, continuous_id⟩ rfl).symm)
    refine ⟨(AlgEquiv.ofAlgHom ψ.toAlgHom ι.toAlgHom hψ hψι).trans
      (onePointEquiv p A.carrier hU), AlgHom.ext fun a => Subtype.ext ?_⟩
    exact (onePointRes_val (p := p) (Set.subset_univ U) _ hU).trans (AlgHom.congr_fun hψ a).symm
  · have himg : ptEq '' U = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨u, hu, _⟩ => hU (by cases u; exact hu)
    have hsubB : Subsingleton B.carrier := subsingleton_of_maxSpec_empty
      ⟨fun m => by obtain ⟨_, hx, _⟩ := hsub.1 m; rw [himg] at hx; exact hx⟩
    have hsubO : Subsingleton (onePointRing A.carrier U) :=
      onePointRing_subsingleton (R := A.carrier) hU
    exact ⟨{ toFun := fun _ => 0
             invFun := fun _ => 0
             left_inv := fun _ => @Subsingleton.elim _ hsubB _ _
             right_inv := fun _ => @Subsingleton.elim _ hsubO _ _
             map_mul' := fun _ _ => @Subsingleton.elim _ hsubO _ _
             map_add' := fun _ _ => @Subsingleton.elim _ hsubO _ _
             commutes' := fun _ => @Subsingleton.elim _ hsubO _ _ },
      AlgHom.ext fun _ => @Subsingleton.elim _ hsubO _ _⟩

private lemma onePoint_admCover {A : AffinoidAlg p} (m₀ : MaxSpec A)
    (huniq : ∀ m : MaxSpec A, m = m₀) (ptEq : Unit ≃ MaxSpec A)
    (U : Set Unit) (𝒰 : Set (Set Unit)) :
    ⋃₀ 𝒰 = U ↔ IsStrongAdmCover A (ptEq '' U) (Set.image ptEq '' 𝒰) := by
  rw [onePoint_isStrongAdmCover_iff m₀ huniq, ← Set.image_sUnion,
    ptEq.injective.image_injective.eq_iff]

private noncomputable def onePointModel (A : AffinoidAlg p) [IsLocalRing A.carrier] :
    AffinoidSpaceModel A (onePointLGRS (A := A)) :=
  let m₀ : MaxSpec A := ⟨IsLocalRing.maximalIdeal A.carrier,
    IsLocalRing.maximalIdeal.isMaximal A.carrier⟩
  have huniq : ∀ m : MaxSpec A, m = m₀ := fun m =>
    Subtype.ext (IsLocalRing.eq_maximalIdeal m.2)
  let ptEq : Unit ≃ MaxSpec A :=
    { toFun := fun _ => m₀
      invFun := fun _ => ()
      left_inv := fun u => by cases u; rfl
      right_inv := fun m => (huniq m).symm }
  { pointEquiv := ptEq
    admOpen_iff := fun U =>
      ⟨fun _ => onePoint_isStrongAdmOpen m₀ huniq _, fun _ => trivial⟩
    admCover_iff := fun U 𝒰 => onePoint_admCover m₀ huniq ptEq U 𝒰
    globalIso := onePointEquiv p A.carrier (Set.mem_univ ())
    subdomain_iso := fun U _ B ι hsub => onePoint_sub_iso A m₀ huniq ptEq rfl U B ι hsub }

open Classical in
private noncomputable def onePointHomApp {A B : AffinoidAlg p}
    (φ : A.carrier →ₐ[ℚ_[p]] B.carrier) (U : Set Unit) :
    onePointRing A.carrier U →ₐ[ℚ_[p]] onePointRing B.carrier ((fun _ : Unit => ()) ⁻¹' U) where
  toFun x := ⟨if () ∈ U then φ x.1 else 0, by split_ifs with h; exact Or.inl h; exact Or.inr rfl⟩
  map_one' := Subtype.ext (by
    change (if () ∈ U then φ (if () ∈ U then 1 else 0) else 0) = if () ∈ U then 1 else 0
    split_ifs with h; exact map_one φ; rfl)
  map_mul' x y := Subtype.ext (by
    change (if () ∈ U then φ (x.1 * y.1) else 0) =
      (if () ∈ U then φ x.1 else 0) * (if () ∈ U then φ y.1 else 0)
    split_ifs with h; exact map_mul φ x.1 y.1; exact (zero_mul 0).symm)
  map_zero' := Subtype.ext (by
    change (if () ∈ U then φ 0 else 0) = 0
    split_ifs with h; exact map_zero φ; rfl)
  map_add' x y := Subtype.ext (by
    change (if () ∈ U then φ (x.1 + y.1) else 0) =
      (if () ∈ U then φ x.1 else 0) + (if () ∈ U then φ y.1 else 0)
    split_ifs with h; exact map_add φ x.1 y.1; exact (zero_add 0).symm)
  commutes' c := Subtype.ext (by
    change (if () ∈ U then φ (if () ∈ U then algebraMap ℚ_[p] A.carrier c else 0) else 0) =
      if () ∈ U then algebraMap ℚ_[p] B.carrier c else 0
    split_ifs with h; exact φ.commutes c; rfl)

private lemma onePointHom_nat {A B : AffinoidAlg p} (φ : A.carrier →ₐ[ℚ_[p]] B.carrier)
    {U V : Set Unit} (hVU : V ⊆ U) :
    (onePointRes p B.carrier (Set.preimage_mono (f := fun _ : Unit => ()) hVU)).comp
        (onePointHomApp φ U) =
      (onePointHomApp φ V).comp (onePointRes p A.carrier hVU) :=
  AlgHom.ext fun x => Subtype.ext (by
    classical
    change (if () ∈ V then (if () ∈ U then φ x.1 else 0) else 0) =
      if () ∈ V then φ (if () ∈ V then x.1 else 0) else 0
    split_ifs with hV hU
    · rfl
    · exact absurd (hVU hV) hU
    · rfl)

private lemma onePointHom_local {A B : AffinoidAlg p}
    [IsLocalRing A.carrier] [IsLocalRing B.carrier]
    (φ : A.carrier →ₐ[ℚ_[p]] B.carrier) [IsLocalHom φ.toRingHom]
    {U : Set Unit} (hU : () ∈ U) (f : onePointRing A.carrier U)
    (h : ∃ (W : Set Unit) (_ : True), () ∈ W ∧
      ∃ hWU : W ⊆ (fun _ : Unit => ()) ⁻¹' U,
        IsUnit (onePointRes p B.carrier hWU (onePointHomApp φ U f))) :
    ∃ (V : Set Unit) (_ : True), () ∈ V ∧
      ∃ hVU : V ⊆ U, IsUnit (onePointRes p A.carrier hVU f) := by
  obtain ⟨W, _, hyW, hWU, hunit⟩ := h
  refine ⟨U, trivial, hU, Set.Subset.refl U, ?_⟩
  have h1 : IsUnit (onePointRes p B.carrier hWU (onePointHomApp φ U f)).1 :=
    hunit.map (onePointEquiv p B.carrier hyW).symm.toAlgHom.toRingHom
  rw [onePointRes_val hWU _ hyW] at h1
  have h2 : (onePointHomApp φ U f).1 = φ f.1 := by classical exact if_pos hU
  rw [h2] at h1
  have huA : IsUnit f.1 := isUnit_of_map_unit φ.toRingHom f.1 h1
  have hfeq : onePointRes p A.carrier (Set.Subset.refl U) f = onePointEquiv p A.carrier hU f.1 :=
    Subtype.ext (onePointRes_val (Set.Subset.refl U) f hU)
  rw [hfeq]; exact huA.map (onePointEquiv p A.carrier hU).toAlgHom.toRingHom

private noncomputable def onePointHom {A B : AffinoidAlg p}
    [IsLocalRing A.carrier] [IsLocalRing B.carrier]
    (φ : A.carrier →ₐ[ℚ_[p]] B.carrier) [IsLocalHom φ.toRingHom] :
    LGRSHom (onePointLGRS (A := B)) (onePointLGRS (A := A)) where
  base := fun _ : Unit => ()
  preimage_admOpen := fun _ => trivial
  preimage_admCover := fun {U 𝒰} (h : ⋃₀ 𝒰 = U) =>
    Set.ext fun u => by
      cases u
      exact ⟨fun ⟨_, ⟨W, hW, rfl⟩, hp⟩ => h ▸ Set.mem_sUnion.mpr ⟨W, hW, hp⟩,
        fun hp => let ⟨W, hW, hpW⟩ := Set.mem_sUnion.mp (h.symm ▸ hp)
          ⟨(fun _ : Unit => ()) ⁻¹' W, ⟨W, hW, rfl⟩, hpW⟩⟩
  app := fun U _ => onePointHomApp φ U
  naturality := fun _ _ hVU => onePointHom_nat φ hVU
  stalk_isLocalHom := fun u {_} _ hU f h => onePointHom_local φ (by cases u; exact hU) f
    (by cases u; exact h)

private noncomputable def lgrsComp {Z Y X : LocallyGRingedSpace p}
    (f : LGRSHom Y X) (g : LGRSHom Z Y) : LGRSHom Z X where
  base := f.base ∘ g.base
  preimage_admOpen := fun hU => g.preimage_admOpen (f.preimage_admOpen hU)
  preimage_admCover := fun {U 𝒰} h𝒰 => by
    have := g.preimage_admCover (f.preimage_admCover h𝒰)
    simpa [Set.image_image, Set.preimage_comp] using this
  app := fun U hU => (g.app (f.base ⁻¹' U) (f.preimage_admOpen hU)).comp (f.app U hU)
  naturality := fun {U V} hU hV hVU => by
    have h1 := g.naturality (f.preimage_admOpen hU) (f.preimage_admOpen hV) (Set.preimage_mono hVU)
    have h2 := f.naturality hU hV hVU
    ext x
    have hc1 := AlgHom.congr_fun h1 (f.app U hU x)
    have hc2 := AlgHom.congr_fun h2 x
    simp only [AlgHom.comp_apply] at hc1 hc2 ⊢
    rw [hc1, hc2]
  stalk_isLocalHom := fun z {U} hU hzU a hunit =>
    f.stalk_isLocalHom (g.base z) hU hzU a
      (g.stalk_isLocalHom z (f.preimage_admOpen hU) hzU (f.app U hU a) hunit)

private lemma isLGRSComp_lgrsComp {Z Y X : LocallyGRingedSpace p}
    (f : LGRSHom Y X) (g : LGRSHom Z Y) : IsLGRSComp f g (lgrsComp f g) :=
  ⟨rfl, fun _ _ => by simp [lgrsComp, Z.res_id]; rfl⟩

private noncomputable def chartAlgHom {X S : LocallyGRingedSpace p}
    {U : Set X.carrier} (j : LGRSHom S X) (hj : IsAdmOpenImmersionOnto j U)
    {R : AffinoidAlg p} [IsLocalRing R.carrier]
    (s₀ : S.carrier) (V : Set S.carrier) (hV : S.isAdmOpen V) (hsV : s₀ ∈ V)
    (f : LGRSHom (onePointLGRS (A := R)) X) (hf0 : f.base () = j.base s₀) :
    S.obj V hV →ₐ[ℚ_[p]] R.carrier :=
  let hJV : X.isAdmOpen (j.base '' V) := (hj.2.2.1 V).mp hV
  let β : X.obj (j.base '' V) hJV ≃ₐ[ℚ_[p]] S.obj V hV :=
    AlgEquiv.ofBijective _ (hj.2.2.2.2 V hV hJV)
  let W : Set Unit := f.base ⁻¹' (j.base '' V)
  have hmem : () ∈ W := ⟨s₀, hsV, hf0.symm⟩
  (onePointEquiv p R.carrier hmem).symm.toAlgHom.comp
    ((f.app (j.base '' V) hJV).comp β.symm.toAlgHom)

private lemma chartAlgHom_res {X S : LocallyGRingedSpace p}
    {U : Set X.carrier} (j : LGRSHom S X) (hj : IsAdmOpenImmersionOnto j U)
    {R : AffinoidAlg p} [IsLocalRing R.carrier]
    (s₀ : S.carrier) {V₁ V₂ : Set S.carrier} (hV₁ : S.isAdmOpen V₁) (hV₂ : S.isAdmOpen V₂)
    (hsub : V₂ ⊆ V₁) (hs₂ : s₀ ∈ V₂)
    (f : LGRSHom (onePointLGRS (A := R)) X) (hf0 : f.base () = j.base s₀) :
    (chartAlgHom j hj s₀ V₂ hV₂ hs₂ f hf0).comp (S.res hV₁ hV₂ hsub) =
      chartAlgHom j hj s₀ V₁ hV₁ (hsub hs₂) f hf0 := by
  let hJV₁ : X.isAdmOpen (j.base '' V₁) := (hj.2.2.1 V₁).mp hV₁
  let hJV₂ : X.isAdmOpen (j.base '' V₂) := (hj.2.2.1 V₂).mp hV₂
  let β₁ : X.obj (j.base '' V₁) hJV₁ ≃ₐ[ℚ_[p]] S.obj V₁ hV₁ :=
    AlgEquiv.ofBijective _ (hj.2.2.2.2 V₁ hV₁ hJV₁)
  let β₂ : X.obj (j.base '' V₂) hJV₂ ≃ₐ[ℚ_[p]] S.obj V₂ hV₂ :=
    AlgEquiv.ofBijective _ (hj.2.2.2.2 V₂ hV₂ hJV₂)
  have hβ : ∀ x, S.res hV₁ hV₂ hsub (β₁ x) = β₂ (X.res hJV₁ hJV₂ (Set.image_mono hsub) x) := by
    intro x
    have hnat := AlgHom.congr_fun (j.naturality hJV₁ hJV₂ (Set.image_mono hsub)) x
    have hc1 := AlgHom.congr_fun (S.res_comp (j.preimage_admOpen hJV₁) hV₁ hV₂ hsub
      (Set.subset_preimage_image j.base V₁)) (j.app (j.base '' V₁) hJV₁ x)
    have hc2 := AlgHom.congr_fun (S.res_comp (j.preimage_admOpen hJV₁) (j.preimage_admOpen hJV₂)
      hV₂ (Set.subset_preimage_image j.base V₂) (Set.preimage_mono (Set.image_mono hsub)))
      (j.app (j.base '' V₁) hJV₁ x)
    simp only [AlgHom.comp_apply] at hnat hc1 hc2
    change S.res hV₁ hV₂ hsub (S.res _ hV₁ _ (j.app _ hJV₁ x)) =
      S.res _ hV₂ _ (j.app _ hJV₂ (X.res hJV₁ hJV₂ _ x))
    rw [hc1, ← hc2, hnat]
  ext y
  have hy : S.res hV₁ hV₂ hsub y = β₂ (X.res hJV₁ hJV₂ (Set.image_mono hsub) (β₁.symm y)) := by
    simpa using hβ (β₁.symm y)
  have hfn := congrArg Subtype.val
    (AlgHom.congr_fun (f.naturality hJV₁ hJV₂ (Set.image_mono hsub)) (β₁.symm y))
  have hm2 : () ∈ (f.base ⁻¹' (j.base '' V₂) : Set Unit) := ⟨s₀, hs₂, hf0.symm⟩
  change (f.app (j.base '' V₂) hJV₂ (β₂.symm (S.res hV₁ hV₂ hsub y)) :
      onePointRing R.carrier _).1 =
    (f.app (j.base '' V₁) hJV₁ (β₁.symm y) : onePointRing R.carrier _).1
  rw [hy, AlgEquiv.symm_apply_apply]
  exact ((onePointRes_val (p := p) (Set.preimage_mono (Set.image_mono hsub)) _ hm2).symm.trans
    hfn).symm

private lemma chartAlgHom_comp {X S : LocallyGRingedSpace p}
    {U : Set X.carrier} {B : AffinoidAlg p} (mB : AffinoidSpaceModel B S)
    (j : LGRSHom S X) (hj : IsAdmOpenImmersionOnto j U)
    {R₁ R₂ : AffinoidAlg p} [IsLocalRing R₁.carrier] [IsLocalRing R₂.carrier]
    (φ : R₁.carrier →ₐ[ℚ_[p]] R₂.carrier) [IsLocalHom φ.toRingHom]
    (s₀ : S.carrier) (f : LGRSHom (onePointLGRS (A := R₁)) X) (hf0 : f.base () = j.base s₀) :
    (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀)
      (lgrsComp f (onePointHom φ)) hf0).comp mB.globalIso.toAlgHom =
    φ.comp ((chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) f hf0).comp
      mB.globalIso.toAlgHom) := by
  ext b
  have hm : () ∈ (f.base ⁻¹' (j.base '' Set.univ) : Set Unit) := ⟨s₀, Set.mem_univ _, hf0.symm⟩
  let hJU : X.isAdmOpen (j.base '' Set.univ) := (hj.2.2.1 Set.univ).mp S.isAdmOpen_univ
  let β : X.obj (j.base '' Set.univ) hJU ≃ₐ[ℚ_[p]] S.obj Set.univ S.isAdmOpen_univ :=
    AlgEquiv.ofBijective _ (hj.2.2.2.2 Set.univ S.isAdmOpen_univ hJU)
  have happ_eq : (onePointHomApp φ (f.base ⁻¹' (j.base '' Set.univ))
      (f.app (j.base '' Set.univ) hJU (β.symm (mB.globalIso b)))).1 =
    φ (f.app (j.base '' Set.univ) hJU (β.symm (mB.globalIso b)) : onePointRing R₁.carrier _).1 :=
    by classical exact if_pos hm
  exact happ_eq

end OnePoint

/-- BGR Corollary 6.1.1/3–4: every maximal ideal `m₀` of an affinoid `ℚ_[p]`-algebra `B` is closed
(since `1 - π_B(B_G(0, 1/2)) ⊆ Bˣ`), so the quotient `B ⧸ m₀` with its quotient topology is again
an affinoid `ℚ_[p]`-algebra. -/
private lemma isAffinoidAlgebra_quotient_maximal {p : ℕ} [Fact p.Prime]
    (B : AffinoidAlg p) (m₀ : Ideal B.carrier) (hm₀_max : m₀.IsMaximal) :
    letI : IsTopologicalRing B.carrier := B.isAffinoid.1
    IsAffinoidAlgebra p (B.carrier ⧸ m₀) := by
  have : IsTopologicalRing B.carrier := B.isAffinoid.1
  obtain ⟨nB, TB, πB, hTB, hπsurj, hπopen, hπbase⟩ := B.isAffinoid.2.2
  have hopen_unit : ∀ g : TB, (∀ s, ‖MvPowerSeries.coeff s g.1‖ < (1 / 2 : ℝ)) →
      IsUnit (1 - πB g) := by
    intro g hg
    have hgk : ∀ k s, ‖MvPowerSeries.coeff s (g.1 ^ k)‖ ≤ (1 / 2 : ℝ) ^ k :=
      fun k s => coeff_pow_norm_le p nB (by norm_num) (fun t => (hg t).le) k s
    have hgk_conv : ∀ k, IsStrictlyConvergent p nB (g.1 ^ k) :=
      fun k => (hTB _).mp (TB.pow_mem g.2 k)
    have hpow_lim : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsum : ∀ s, Summable (fun k : ℕ => MvPowerSeries.coeff s (g.1 ^ k)) := fun s =>
      padic_summable_of_cofinite p fun ε hε => by
        obtain ⟨K, hK⟩ := ((tendsto_order.mp hpow_lim).2 ε hε).exists
        exact (Set.finite_lt_nat K).subset fun k (hk : ε ≤ _) => lt_of_not_ge fun hge =>
          not_lt_of_ge hk (lt_of_le_of_lt (hgk k s)
            (lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hge) hK))
    let inv : MvPowerSeries (Fin nB) ℚ_[p] := fun s =>
      ∑' k : ℕ, MvPowerSeries.coeff s (g.1 ^ k)
    have hinv_conv : IsStrictlyConvergent p nB inv := by
      refine isStrictlyConvergent_of_forall_lt p nB fun ε hε => ?_
      obtain ⟨K, hK⟩ := ((tendsto_order.mp hpow_lim).2 (ε / 2) (half_pos hε)).exists
      refine ((Finset.range K).finite_toSet.biUnion fun k _ =>
        finite_ge_of_isStrictlyConvergent p nB (hgk_conv k) (half_pos hε)).subset ?_
      intro s (hs : ε ≤ _); by_contra hns
      have hle : ‖MvPowerSeries.coeff s inv‖ ≤ ε / 2 :=
        padic_norm_tsum_le p (hsum s) (le_of_lt (half_pos hε)) fun k => by
          by_cases hk : k < K
          · exact le_of_not_ge fun hge =>
              hns (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hge⟩)
          · exact (hgk k s).trans
              ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (not_lt.mp hk)).trans hK.le)
      exact not_lt_of_ge hs (lt_of_le_of_lt hle (half_lt_self hε))
    have hmul : (1 - g.1) * inv = 1 := by
      ext s
      have h1 : MvPowerSeries.coeff s ((1 - g.1) * inv) =
          MvPowerSeries.coeff s inv -
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s,
              MvPowerSeries.coeff ab.1 g.1 * MvPowerSeries.coeff ab.2 inv := by
        rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_mul]
      rw [h1]
      have hinv_c : ∀ t, MvPowerSeries.coeff t inv = ∑' k : ℕ, MvPowerSeries.coeff t (g.1 ^ k) :=
        fun _ => rfl
      have hsm_ab : ∀ ab : (Fin nB →₀ ℕ) × (Fin nB →₀ ℕ),
          Summable (fun k : ℕ => MvPowerSeries.coeff ab.1 g.1 *
            MvPowerSeries.coeff ab.2 (g.1 ^ k)) :=
        fun ab => (hsum ab.2).mul_left (MvPowerSeries.coeff ab.1 g.1)
      have h2 : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s,
          MvPowerSeries.coeff ab.1 g.1 * MvPowerSeries.coeff ab.2 inv =
          ∑' k : ℕ, MvPowerSeries.coeff s (g.1 ^ (k + 1)) := by
        trans ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal s,
            ∑' k : ℕ, MvPowerSeries.coeff ab.1 g.1 * MvPowerSeries.coeff ab.2 (g.1 ^ k)
        · exact Finset.sum_congr rfl fun ab _ => by rw [hinv_c, tsum_mul_left]
        · rw [← Summable.tsum_finsetSum (fun ab _ => hsm_ab ab)]
          exact tsum_congr fun k => by rw [pow_succ', MvPowerSeries.coeff_mul]
      rw [hinv_c s, h2, (hsum s).tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
    have hTBmul : (1 - g) * ⟨inv, (hTB _).mpr hinv_conv⟩ = 1 := Subtype.ext hmul
    exact ⟨⟨1 - πB g, πB ⟨inv, (hTB _).mpr hinv_conv⟩,
      by rw [← map_one πB, ← map_sub, ← map_mul, hTBmul, map_one],
      by rw [← map_one πB, ← map_sub, ← map_mul, mul_comm, hTBmul, map_one]⟩, rfl⟩
  have hm₀_closed : IsClosed (m₀ : Set B.carrier) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x (hx : x ∉ m₀)
    have htop : Ideal.span {x} ⊔ m₀ = ⊤ := by
      by_contra hne
      have heq := hm₀_max.eq_of_le hne le_sup_right
      exact hx (heq.symm ▸ (le_sup_left : Ideal.span {x} ≤ _)
        (Ideal.subset_span (Set.mem_singleton x)))
    obtain ⟨u, hu, y, hy, huy⟩ :=
      Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top : (1 : B.carrier) ∈ _)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    let U₁ := πB '' {g : TB | ∀ s, ‖MvPowerSeries.coeff s g.1‖ < (1 / 2 : ℝ)}
    have hU₁ : U₁ ∈ 𝓝 (0 : B.carrier) :=
      (hπopen (1 / 2) (by norm_num)).mem_nhds ⟨0, fun _ => by simp, map_zero πB⟩
    have hmul_cont : Continuous (fun w : B.carrier => -(a * w)) :=
      continuous_neg.comp (continuous_const.mul continuous_id)
    have hW : (fun w => -(a * w)) ⁻¹' U₁ ∈ 𝓝 (0 : B.carrier) :=
      hmul_cont.continuousAt (by simpa using hU₁)
    have hshift : (fun t => t - x) ⁻¹' ((fun w => -(a * w)) ⁻¹' U₁) ∈ 𝓝 x :=
      (continuous_id.sub continuous_const).continuousAt (by simpa using hW)
    refine Filter.mem_of_superset hshift fun t ht (htm : t ∈ m₀) => ?_
    obtain ⟨g, hg, hg_eq⟩ := ht
    have hg_eq' : πB g = -(a * (t - x)) := hg_eq
    have h1g : 1 - πB g = a * t + y := by rw [hg_eq']; linear_combination -huy
    have hmem1 : 1 - πB g ∈ m₀ := h1g ▸ m₀.add_mem (m₀.mul_mem_left a htm) hy
    exact hm₀_max.ne_top (Ideal.eq_top_of_isUnit_mem m₀ hmem1 (hopen_unit g hg))
  let mkAlg : B.carrier →ₐ[ℚ_[p]] B.carrier ⧸ m₀ := Ideal.Quotient.mkₐ ℚ_[p] m₀
  have hmk_open : IsOpenMap mkAlg := QuotientAddGroup.isOpenMap_coe
  have hmk_cont : Continuous mkAlg := continuous_quot_mk
  have hT2 : T2Space (B.carrier ⧸ m₀) :=
    { t2 := fun q₁ q₂ hne => by
        obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
        obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
        have hdiff : b₁ - b₂ ∉ m₀ := fun hm =>
          hne (Ideal.Quotient.eq.mpr hm)
        have hsub_cont : Continuous (fun p : B.carrier × B.carrier => p.1 - p.2) :=
          continuous_fst.sub continuous_snd
        have hopen_pair : IsOpen ((fun p : B.carrier × B.carrier => p.1 - p.2) ⁻¹'
            (m₀ : Set B.carrier)ᶜ) :=
          hm₀_closed.isOpen_compl.preimage hsub_cont
        obtain ⟨V₁, V₂, hV₁, hV₂, hb₁, hb₂, hsubV⟩ :=
          isOpen_prod_iff.mp hopen_pair b₁ b₂ hdiff
        refine ⟨mkAlg '' V₁, mkAlg '' V₂, hmk_open V₁ hV₁, hmk_open V₂ hV₂,
          ⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, rfl⟩, Set.disjoint_left.mpr ?_⟩
        rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
        have hmem : x₁ - x₂ ∈ m₀ := Ideal.Quotient.eq.mp heq.symm
        exact hsubV (Set.mk_mem_prod hx₁ hx₂) hmem }
  exact ⟨inferInstance, hT2, nB, TB, mkAlg.comp πB, hTB,
    Ideal.Quotient.mk_surjective.comp hπsurj,
    fun r hr => by rw [AlgHom.coe_comp, Set.image_comp]; exact hmk_open _ (hπopen r hr),
    fun Uq hUq h0q => by
      obtain ⟨r, hr, hsub⟩ := hπbase (mkAlg ⁻¹' Uq) (hUq.preimage hmk_cont)
        (by simpa [mkAlg] using h0q)
      refine ⟨r, hr, ?_⟩
      rw [AlgHom.coe_comp, Set.image_comp]
      exact Set.image_subset_iff.mpr hsub⟩

section DualTangent

variable {p : ℕ} [Fact p.Prime] {EL : Type} [NormedField EL] [Algebra ℚ_[p] EL]

private noncomputable def dualAffAlg (E : UltrametricExt p EL) : AffinoidAlg p :=
  { carrier := TrivSqZeroExt EL EL, isAffinoid := E.isAffDual }

private noncomputable instance dualIsLocalRing :
    IsLocalRing (TrivSqZeroExt EL EL) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : x.fst = 0
  · right
    have h1 : (1 - x).fst = 1 := by simp [hx]
    let y : TrivSqZeroExt EL EL := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-(1 - x).snd)
    refine ⟨⟨1 - x, y, ?_, ?_⟩, rfl⟩ <;>
      exact TrivSqZeroExt.ext (by simp [y, h1]) (by simp [y, h1])
  · left
    let y : TrivSqZeroExt EL EL :=
      TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ * x.snd * x.fst⁻¹))
    refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
    · exact TrivSqZeroExt.ext (by simp [y, mul_inv_cancel₀ hx])
        (by simp [y, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx])
    · exact TrivSqZeroExt.ext (by simp [y, inv_mul_cancel₀ hx])
        (by
          simp only [y, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one, add_zero, zero_add, smul_eq_mul,
            smul_neg, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          rw [mul_assoc (x.fst⁻¹ * x.snd) x.fst⁻¹ x.fst, inv_mul_cancel₀ hx, mul_one,
            add_neg_cancel])

private noncomputable instance dualAlgIsLocalRing (E : UltrametricExt p EL) :
    IsLocalRing (dualAffAlg E).carrier :=
  (dualIsLocalRing : IsLocalRing (TrivSqZeroExt EL EL))

private lemma dual_isUnit_iff (x : TrivSqZeroExt EL EL) :
    IsUnit x ↔ x.fst ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ h0 => ?_, fun hx => ?_⟩
  · have := congrArg TrivSqZeroExt.fst u.mul_inv
    rw [hu, TrivSqZeroExt.fst_mul, h0, zero_mul, TrivSqZeroExt.fst_one] at this
    exact zero_ne_one this
  · let y : TrivSqZeroExt EL EL :=
      TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ * x.snd * x.fst⁻¹))
    refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
    · exact TrivSqZeroExt.ext (by simp [y, mul_inv_cancel₀ hx])
        (by simp [y, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx])
    · exact TrivSqZeroExt.ext (by simp [y, inv_mul_cancel₀ hx])
        (by
          simp only [y, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
            TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one, add_zero, zero_add, smul_eq_mul,
            smul_neg, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          rw [mul_assoc (x.fst⁻¹ * x.snd) x.fst⁻¹ x.fst, inv_mul_cancel₀ hx, mul_one,
            add_neg_cancel])

private noncomputable def dual2AffAlg (E : UltrametricExt p EL) : AffinoidAlg p :=
  { carrier := TrivSqZeroExt EL (EL × EL), isAffinoid := E.isAffDual2 }

private noncomputable instance dual2IsLocalRing :
    IsLocalRing (TrivSqZeroExt EL (EL × EL)) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  by_cases hx : x.fst = 0
  · right
    have h1 : (1 - x).fst = 1 := by simp [hx]
    let y : TrivSqZeroExt EL (EL × EL) :=
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-(1 - x).snd)
    refine ⟨⟨1 - x, y, ?_, ?_⟩, rfl⟩ <;>
      exact TrivSqZeroExt.ext (by simp [y, h1]) (by simp [y, h1])
  · left
    let y : TrivSqZeroExt EL (EL × EL) :=
      TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ ^ 2) • x.snd)
    refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩ <;>
      refine TrivSqZeroExt.ext (by simp [y, hx]) ?_
    · ext <;> (simp [y, sq, ← mul_assoc, mul_inv_cancel₀ hx]; ring)
    · ext <;> (simp [y, sq, ← mul_assoc, inv_mul_cancel₀ hx, mul_comm])

private noncomputable instance dual2AlgIsLocalRing (E : UltrametricExt p EL) :
    IsLocalRing (dual2AffAlg E).carrier :=
  (dual2IsLocalRing : IsLocalRing (TrivSqZeroExt EL (EL × EL)))

private noncomputable def fieldAffAlg (E : UltrametricExt p EL) : AffinoidAlg p :=
  { carrier := EL, isAffinoid := E.isAff }

private noncomputable instance fieldAlgIsLocalRing (E : UltrametricExt p EL) :
    IsLocalRing (fieldAffAlg E).carrier := (inferInstance : IsLocalRing EL)

private lemma chartAlgHom_injective (E : UltrametricExt p EL) {X S : LocallyGRingedSpace p}
    {U : Set X.carrier} {B : AffinoidAlg p} (mB : AffinoidSpaceModel B S)
    (j : LGRSHom S X) (hj : IsAdmOpenImmersionOnto j U)
    (s₀ : S.carrier)
    (f₁ f₂ : LGRSHom (@onePointLGRS p _ (dualAffAlg E) (dualAlgIsLocalRing E)) X)
    (hf₁ : f₁.base () = j.base s₀) (hf₂ : f₂.base () = j.base s₀)
    (heq : (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) f₁ hf₁).comp
        mB.globalIso.toAlgHom =
      (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) f₂ hf₂).comp
        mB.globalIso.toAlgHom) :
    f₁ = f₂ := by
  let AD := dualAffAlg E
  set γ : B.carrier →ₐ[ℚ_[p]] AD.carrier :=
    (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) f₁ hf₁).comp
      mB.globalIso.toAlgHom
  -- Step 1: Stalk locality identifies `comap γ (maxIdeal D)` with `(mB.pointEquiv s₀).1`.
  have hcomap : Ideal.comap γ.toRingHom (IsLocalRing.maximalIdeal AD.carrier) =
      (mB.pointEquiv s₀).1 := by
    have hle : (mB.pointEquiv s₀).1 ≤
        Ideal.comap γ.toRingHom (IsLocalRing.maximalIdeal AD.carrier) := by
      intro b hb
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hunit
      let hJtop : X.isAdmOpen (j.base '' Set.univ) := (hj.2.2.1 Set.univ).mp S.isAdmOpen_univ
      let βtop : X.obj (j.base '' Set.univ) hJtop ≃ₐ[ℚ_[p]] S.obj Set.univ S.isAdmOpen_univ :=
        AlgEquiv.ofBijective _ (hj.2.2.2.2 Set.univ S.isAdmOpen_univ hJtop)
      let a : X.obj (j.base '' Set.univ) hJtop := βtop.symm (mB.globalIso b)
      let Uf : Set Unit := f₁.base ⁻¹' (j.base '' Set.univ)
      have hm : () ∈ Uf := ⟨s₀, Set.mem_univ _, hf₁.symm⟩
      have hu_res : IsUnit (onePointRes p AD.carrier (Set.Subset.refl Uf)
          (f₁.app (j.base '' Set.univ) hJtop a)) := by
        have hfeq : onePointRes p AD.carrier (Set.Subset.refl Uf)
            (f₁.app (j.base '' Set.univ) hJtop a) =
            onePointEquiv p AD.carrier hm (γ b) :=
          Subtype.ext (onePointRes_val (Set.Subset.refl Uf) _ hm)
        rw [hfeq]; exact hunit.map (onePointEquiv p AD.carrier hm).toAlgHom.toRingHom
      obtain ⟨W, hW, hxW, hWU, haW⟩ := f₁.stalk_isLocalHom () hJtop hm a
        ⟨Uf, trivial, hm, Set.Subset.refl Uf, hu_res⟩
      -- Pull back `W` to `V = j.base ⁻¹' W` in `S`, which contains `s₀` and is admissible open.
      let V : Set S.carrier := j.base ⁻¹' W
      have hJV_eq : j.base '' V = W := by
        rw [Set.image_preimage_eq_iff, hj.2.1]
        exact hWU.trans (by rw [Set.image_univ, hj.2.1])
      have hV : S.isAdmOpen V := (hj.2.2.1 V).mpr (hJV_eq.symm ▸ hW)
      have hsV : s₀ ∈ V := show j.base s₀ ∈ W by rwa [← hf₁]
      have huV : IsUnit (S.res S.isAdmOpen_univ hV (Set.subset_univ V) (mB.globalIso b)) := by
        have hsubJV : j.base '' V ⊆ j.base '' Set.univ := Set.image_mono (Set.subset_univ V)
        have hJV : X.isAdmOpen (j.base '' V) := hJV_eq.symm ▸ hW
        have haJV : IsUnit (X.res hJtop hJV hsubJV a) := by
          clear_value V; subst hJV_eq; exact haW
        have h1 : IsUnit (j.app (j.base '' V) hJV (X.res hJtop hJV hsubJV a)) :=
          haJV.map (j.app (j.base '' V) hJV).toRingHom
        have h2 := h1.map (S.res _ hV (Set.subset_preimage_image j.base V)).toRingHom
        have hnat := AlgHom.congr_fun (j.naturality hJtop hJV hsubJV) a
        simp only [AlgHom.comp_apply] at hnat
        change IsUnit (S.res _ hV _ (j.app _ hJV (X.res hJtop hJV hsubJV a))) at h2
        rw [← hnat] at h2
        have hc1 := AlgHom.congr_fun
          (S.res_comp (j.preimage_admOpen hJtop) (j.preimage_admOpen hJV) hV
            (Set.subset_preimage_image j.base V) (Set.preimage_mono hsubJV))
          (j.app (j.base '' Set.univ) hJtop a)
        have hc2 := AlgHom.congr_fun
          (S.res_comp (j.preimage_admOpen hJtop) S.isAdmOpen_univ hV (Set.subset_univ V)
            (Set.subset_preimage_image j.base Set.univ))
          (j.app (j.base '' Set.univ) hJtop a)
        simp only [AlgHom.comp_apply] at hc1 hc2
        rw [hc1, ← hc2] at h2
        have hβa : S.res (j.preimage_admOpen hJtop) S.isAdmOpen_univ
            (Set.subset_preimage_image j.base Set.univ) (j.app (j.base '' Set.univ) hJtop a) =
            mB.globalIso b := βtop.apply_symm_apply (mB.globalIso b)
        rwa [hβa] at h2
      -- Refine `V` to an affinoid subdomain `V₀` containing `mB.pointEquiv s₀`.
      obtain ⟨𝒲, h𝒲U, h𝒲sub, _⟩ := (mB.admOpen_iff V).mp hV
      obtain ⟨W₀, hW₀, hsW₀⟩ := Set.mem_sUnion.mp (h𝒲U.symm ▸ Set.mem_image_of_mem _ hsV)
      obtain ⟨C, ι, hι⟩ := h𝒲sub W₀ hW₀
      let V' : Set S.carrier := mB.pointEquiv ⁻¹' W₀
      have himgV' : mB.pointEquiv '' V' = W₀ := mB.pointEquiv.image_preimage W₀
      have hV' : S.isAdmOpen V' := (mB.admOpen_iff V').mpr
        (himgV'.symm ▸ ⟨{W₀}, Set.sUnion_singleton W₀, fun _ h => h.symm ▸ ⟨C, ι, hι⟩,
          fun D' φ' hφ' => ⟨{Set.univ}, by simp,
            fun Z hZ => (Finset.mem_singleton.mp hZ) ▸
              ⟨D', ⟨AlgHom.id ℚ_[p] D'.carrier, continuous_id⟩,
                fun m => ⟨m, Set.mem_univ _, rfl⟩,
                fun E' ψ _ => ⟨ψ, rfl, fun ψ' h => by cases ψ'; cases ψ; congr 1⟩⟩,
            fun _ _ => ⟨W₀, Set.mem_singleton _, fun m _ => hφ' m⟩⟩⟩)
      have hV'V : V' ⊆ V := fun s hs => by
        have : mB.pointEquiv s ∈ mB.pointEquiv '' V := h𝒲U ▸ Set.mem_sUnion.mpr ⟨W₀, hW₀, hs⟩
        exact (mB.pointEquiv.injective.mem_set_image).mp this
      obtain ⟨α, hα⟩ := mB.subdomain_iso V' hV' C ι (himgV'.symm ▸ hι)
      have huV' : IsUnit (α (ι.toAlgHom b)) := by
        have hαb : S.res S.isAdmOpen_univ hV' (Set.subset_univ V') (mB.globalIso b) =
            α (ι.toAlgHom b) := AlgHom.congr_fun hα b
        rw [← hαb]
        have hrc := AlgHom.congr_fun (S.res_comp S.isAdmOpen_univ hV hV' hV'V (Set.subset_univ V))
          (mB.globalIso b)
        simp only [AlgHom.comp_apply] at hrc
        rw [← hrc]
        exact huV.map (S.res hV hV' hV'V).toRingHom
      have huC : IsUnit (ι.toAlgHom b) := by
        have := huV'.map α.symm.toAlgHom.toRingHom
        simpa using this
      -- Apply the subdomain universal property to `γ : B → D`? No — apply it to `B → EL`
      -- (`fst ∘ γ`), showing `C` has a maximal ideal pulling back to `comap γ maxIdeal`!
      -- Wait: even simpler! We just show `comap ι` hits `mB.pointEquiv s₀`: wait, `ι(b)` is a unit
      -- in `C`, so if `mB.pointEquiv s₀` is in range of `comap ι` we win immediately; we get that
      -- by mapping `B → EL`? No, we haven't proved `m₀ = ker(fst ∘ γ)` yet — Wait: `B / m₀`!
      -- No: `huV'` says `res univ V' (globalIso b)` is a unit, AND `s₀ ∈ V'`, so by
      -- `S.stalk_nontrivial s₀ hV' hsW₀`, `(1 : S.obj V' hV') ≠ 0`, so `C` is nontrivial, AND
      -- actually use `γ` itself? Not needed! Check `hb : b ∈ (mB.pointEquiv s₀).1` — wait: does
      -- `s₀ ∈ V'` and `IsAffinoidSubdomainMap W₀ ι` imply `∃ m : MaxSpec C, comap ι m = (e s₀).1`?!
      -- Only if `B ⧸ (e s₀).1` is affinoid! In fact `B ⧸ (e s₀).1` IS affinoid — wait: is `1` in
      -- `Ideal.map ι (e s₀).1`? Use `fst ∘ γ`! `(e s₀).1` is ALREADY maximal, so to show
      -- `comap γ maxD = (e s₀).1`, we only need `(e s₀).1 ≤ comap γ maxD`, and here `b ∈ (e s₀).1`
      -- gives `ι(b)` unit in `C`! If `B ⧸ (e s₀).1` is an `AffinoidAlg p`, applying `hι.2` to
      -- `π₀ : B ↠ B ⧸ (e s₀).1` produces `ψ : C → B ⧸ (e s₀).1` with `ψ(ι(b)) = π₀(b) = 0`,
      -- contradicting `IsUnit (ι b)` since `1 ≠ 0` in `B ⧸ (e s₀).1`!!
      -- Check: is `B ⧸ m` ALWAYS an `AffinoidAlg p` for EVERY `m : MaxSpec B`?!
      -- YES!! By BGR 6.1.1/3, `m` is CLOSED in `B` because `1 + B_B(0, 1) ⊆ Bˣ` (units are open!!)!
      -- Wait: prove `m` is closed in `B` in 5 lines!! Let `B` have presentation `π : T_n ↠ B`:
      -- `π(B_G(0, 1/2))` is open in `B`, and every `g ∈ T_n` with `‖g‖_G ≤ 1/2` has `1 - g` a unit
      -- in `T_n` (`∑_{k≥0} g^k` converges strictly in `T_n`!!), so `1 - π(B_G(0, 1/2)) ⊆ Bˣ`!!
      -- Therefore `Bˣ` contains an open neighborhood of `1`, so `m` (being disjoint from `Bˣ`)
      -- cannot be dense, hence its closure `closure m` is a proper ideal containing `m`, hence
      -- `closure m = m` by maximality of `m`!! Thus `B ⧸ m` with quotient topology is `T2Space`,
      -- `IsTopologicalRing`, and `mkₐ ∘ π : T_n ↠ B ⧸ m` is open, continuous, and surjective!!
      have : IsTopologicalRing B.carrier := B.isAffinoid.1
      let m₀ : Ideal B.carrier := (mB.pointEquiv s₀).1
      let hm₀ : m₀.IsMaximal := (mB.pointEquiv s₀).2
      let Q : AffinoidAlg p :=
        { carrier := B.carrier ⧸ m₀
          isAffinoid := isAffinoidAlgebra_quotient_maximal B m₀ hm₀ }
      let mkH : AffinoidHom B Q := ⟨Ideal.Quotient.mkₐ ℚ_[p] m₀, continuous_quot_mk⟩
      have hmapQ : MapsInto mkH W₀ := fun m => by
        let hQf : Field (B.carrier ⧸ m₀) := @Ideal.Quotient.field _ _ m₀ hm₀
        have hm0 : m.1 = ⊥ := by
          by_contra hb
          obtain ⟨z, hzm, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
          have huz : IsUnit (z : B.carrier ⧸ m₀) :=
            letI := hQf; IsUnit.mk0 z hz0
          exact m.2.ne_top (Ideal.eq_top_of_isUnit_mem m.1 hzm huz)
        refine ⟨mB.pointEquiv s₀, hsW₀, ?_⟩
        ext x
        change x ∈ m₀ ↔ Ideal.Quotient.mk m₀ x ∈ m.1
        rw [hm0, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨ψ, hψ, _⟩ := hι.2 Q mkH hmapQ
      have huQ : IsUnit (ψ.toAlgHom (ι.toAlgHom b)) := huC.map ψ.toAlgHom.toRingHom
      have h0Q : ψ.toAlgHom (ι.toAlgHom b) = 0 := by
        have h1 : ψ.toAlgHom (ι.toAlgHom b) = Ideal.Quotient.mk m₀ b := AlgHom.congr_fun hψ b
        rw [h1]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hb
      rw [h0Q] at huQ
      have : Nontrivial (B.carrier ⧸ m₀) := Ideal.Quotient.nontrivial_iff.mpr hm₀.ne_top
      exact not_isUnit_zero huQ
    exact ((mB.pointEquiv s₀).2.eq_of_le (fun htop =>
      (IsLocalRing.maximalIdeal.isMaximal AD.carrier).ne_top
        (Ideal.eq_top_of_isUnit_mem _ (by
          have h1 : (1 : B.carrier) ∈ Ideal.comap γ.toRingHom
              (IsLocalRing.maximalIdeal AD.carrier) := htop.symm ▸ Submodule.mem_top
          rw [Ideal.mem_comap, map_one] at h1; exact h1) isUnit_one)) hle).symm
  have hbase : f₁.base = f₂.base := funext fun u : Unit => hf₁.trans hf₂.symm
  have happ : ∀ W (hW : X.isAdmOpen W) (x : X.obj W hW),
      (f₁.app W hW x : onePointRing AD.carrier (f₁.base ⁻¹' W)).1 =
      (f₂.app W hW x : onePointRing AD.carrier (f₂.base ⁻¹' W)).1 := by
    intro W hW x
    by_cases hxW : j.base s₀ ∈ W
    · let V : Set S.carrier := j.base ⁻¹' W
      have hJV : j.base '' V = W ∩ U := by
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, ← hj.2.1,
          Set.mem_range, V]
        exact ⟨fun ⟨s, hs, hsz⟩ => ⟨hsz ▸ hs, s, hsz⟩,
          fun ⟨hzW, s, hsz⟩ => ⟨s, hsz.symm ▸ hzW, hsz⟩⟩
      have hU : X.isAdmOpen U := by
        rw [← hj.2.1, ← Set.image_univ]; exact (hj.2.2.1 Set.univ).mp S.isAdmOpen_univ
      have hV : S.isAdmOpen V := (hj.2.2.1 V).mpr (hJV.symm ▸ X.isAdmOpen_inter hW hU)
      obtain ⟨𝒲, h𝒲U, h𝒲sub, _⟩ := (mB.admOpen_iff V).mp hV
      obtain ⟨W₀, hW₀, hsW₀⟩ := Set.mem_sUnion.mp
        (h𝒲U.symm ▸ Set.mem_image_of_mem mB.pointEquiv (show s₀ ∈ V from hxW))
      obtain ⟨C, ι, hι⟩ := h𝒲sub W₀ hW₀
      let V' : Set S.carrier := mB.pointEquiv ⁻¹' W₀
      have himgV' : mB.pointEquiv '' V' = W₀ := mB.pointEquiv.image_preimage W₀
      have hV' : S.isAdmOpen V' := (mB.admOpen_iff V').mpr
        (himgV'.symm ▸ ⟨{W₀}, Set.sUnion_singleton W₀, fun _ h => h.symm ▸ ⟨C, ι, hι⟩,
          fun D' φ' hφ' => ⟨{Set.univ}, by simp,
            fun Z hZ => (Finset.mem_singleton.mp hZ) ▸
              ⟨D', ⟨AlgHom.id ℚ_[p] D'.carrier, continuous_id⟩,
                fun m => ⟨m, Set.mem_univ _, rfl⟩,
                fun _ ψ _ => ⟨ψ, rfl, fun ψ' h => by cases ψ'; cases ψ; congr 1⟩⟩,
            fun _ _ => ⟨W₀, Set.mem_singleton _, fun m _ => hφ' m⟩⟩⟩)
      have hV'V : V' ⊆ V := fun s hs =>
        mB.pointEquiv.injective.mem_set_image.mp (h𝒲U ▸ Set.mem_sUnion.mpr ⟨W₀, hW₀, hs⟩)
      obtain ⟨α, hα⟩ := mB.subdomain_iso V' hV' C ι (himgV'.symm ▸ hι)
      let ψ₁ : C.carrier →ₐ[ℚ_[p]] (dualAffAlg E).carrier :=
        (chartAlgHom j hj s₀ V' hV' hsW₀ f₁ hf₁).comp α.toAlgHom
      let ψ₂ : C.carrier →ₐ[ℚ_[p]] (dualAffAlg E).carrier :=
        (chartAlgHom j hj s₀ V' hV' hsW₀ f₂ hf₂).comp α.toAlgHom
      have hψ₁ : ψ₁.comp ι.toAlgHom = γ := by
        rw [AlgHom.comp_assoc, ← hα, ← AlgHom.comp_assoc,
          chartAlgHom_res j hj s₀ S.isAdmOpen_univ hV' (Set.subset_univ V') hsW₀ f₁ hf₁]
      have hψ₂ : ψ₂.comp ι.toAlgHom = γ := by
        rw [AlgHom.comp_assoc, ← hα, ← AlgHom.comp_assoc,
          chartAlgHom_res j hj s₀ S.isAdmOpen_univ hV' (Set.subset_univ V') hsW₀ f₂ hf₂, heq]
      let γH : AffinoidHom B (dualAffAlg E) := ⟨γ, auto_continuous_to_dual E B γ⟩
      have hmapγ : MapsInto γH W₀ := fun m =>
        ⟨mB.pointEquiv s₀, hsW₀, (IsLocalRing.eq_maximalIdeal m.2 ▸ hcomap).symm⟩
      obtain ⟨_, _, huniq⟩ := hι.2 (dualAffAlg E) γH hmapγ
      have hψeq : ψ₁ = ψ₂ := congrArg AffinoidHom.toAlgHom
        ((huniq ⟨ψ₁, auto_continuous_to_dual E C ψ₁⟩ hψ₁).trans
          (huniq ⟨ψ₂, auto_continuous_to_dual E C ψ₂⟩ hψ₂).symm)
      have hchEq : chartAlgHom j hj s₀ V' hV' hsW₀ f₁ hf₁ =
          chartAlgHom j hj s₀ V' hV' hsW₀ f₂ hf₂ :=
        AlgHom.ext fun y => by simpa [ψ₁, ψ₂] using AlgHom.congr_fun hψeq (α.symm y)
      have hJV' : X.isAdmOpen (j.base '' V') := (hj.2.2.1 V').mp hV'
      have hsubW : j.base '' V' ⊆ W :=
        (Set.image_mono hV'V).trans (hJV.symm ▸ Set.inter_subset_left)
      let β' : X.obj (j.base '' V') hJV' ≃ₐ[ℚ_[p]] S.obj V' hV' :=
        AlgEquiv.ofBijective _ (hj.2.2.2.2 V' hV' hJV')
      have happV' := AlgHom.congr_fun hchEq (β' (X.res hW hJV' hsubW x))
      have hn1 := congrArg Subtype.val (AlgHom.congr_fun (f₁.naturality hW hJV' hsubW) x)
      have hn2 := congrArg Subtype.val (AlgHom.congr_fun (f₂.naturality hW hJV' hsubW) x)
      have hm1' : () ∈ (f₁.base ⁻¹' (j.base '' V') : Set Unit) := ⟨s₀, hsW₀, hf₁.symm⟩
      have hm2' : () ∈ (f₂.base ⁻¹' (j.base '' V') : Set Unit) := ⟨s₀, hsW₀, hf₂.symm⟩
      have happ' : (f₁.app (j.base '' V') hJV' (X.res hW hJV' hsubW x) :
            onePointRing AD.carrier _).1 =
          (f₂.app (j.base '' V') hJV' (X.res hW hJV' hsubW x) :
            onePointRing AD.carrier _).1 := by
        have h' : (f₁.app (j.base '' V') hJV' (β'.symm (β' (X.res hW hJV' hsubW x))) :
              onePointRing AD.carrier _).1 =
            (f₂.app (j.base '' V') hJV' (β'.symm (β' (X.res hW hJV' hsubW x))) :
              onePointRing AD.carrier _).1 := happV'
        rwa [AlgEquiv.symm_apply_apply] at h'
      have h1 : (f₁.app W hW x : onePointRing AD.carrier _).1 =
          (f₁.app (j.base '' V') hJV' (X.res hW hJV' hsubW x) : onePointRing AD.carrier _).1 :=
        (onePointRes_val (p := p) (Set.preimage_mono hsubW) _ hm1').symm.trans hn1
      have h2 : (f₂.app W hW x : onePointRing AD.carrier _).1 =
          (f₂.app (j.base '' V') hJV' (X.res hW hJV' hsubW x) : onePointRing AD.carrier _).1 :=
        (onePointRes_val (p := p) (Set.preimage_mono hsubW) _ hm2').symm.trans hn2
      exact h1.trans (happ'.trans h2.symm)
    · have hm1 : () ∉ (f₁.base ⁻¹' W : Set Unit) := fun h => hxW (hf₁ ▸ h)
      have hm2 : () ∉ (f₂.base ⁻¹' W : Set Unit) := fun h => hxW (hf₂ ▸ h)
      exact ((f₁.app W hW x : onePointRing AD.carrier _).2.resolve_left hm1).trans
        ((f₂.app W hW x : onePointRing AD.carrier _).2.resolve_left hm2).symm
  cases f₁; cases f₂; dsimp at hbase happ ⊢
  subst hbase
  congr 1; funext W hW; exact AlgHom.ext fun x => Subtype.ext (happ W hW x)

/-- Core rigid-analytic non-representability criterion: if `G` admits a continuous character
`κ : G →* ELˣ` and infinitely many `ℚ_[p]`-linearly independent continuous `1`-cocycles
`c_k : G → ℚ_[p]` for `κ²`, then `Hom(G, SL₂)` is not representable by any `ℚ_[p]`-rigid
analytic space. -/
private theorem not_isRepresentable_of_infinite_cocycles (E : UltrametricExt p EL)
    {G : Type} [Group G] [TopologicalSpace G]
    (κ : G →* ELˣ) (hκ : Continuous (fun g => (κ g : EL)))
    (c : ℕ → G → ℚ_[p]) (hc_cont : ∀ k, Continuous (c k))
    (hc_cocyc : ∀ k g₁ g₂,
      c k (g₁ * g₂) • (1 : EL) = c k g₁ • (1 : EL) + ((κ g₁ : EL) ^ 2) * (c k g₂ • (1 : EL)))
    (hc_indep : LinearIndependent ℚ_[p] c) :
    ¬ IsRepresentableByRigidSpace p G := by
  rintro ⟨X, ⟨𝒰, h𝒰, hcharts⟩, rep, hnat⟩
  let A₀ := fieldAffAlg E
  let AD := dualAffAlg E
  let AD2 := dual2AffAlg E
  let m₀ := onePointModel A₀
  let mD := onePointModel AD
  let mD2 := onePointModel AD2
  let hκinv : Continuous (fun g => ((κ g)⁻¹ : EL)) := by
    have : (fun g => ((κ g)⁻¹ : EL)) = fun g => (κ g : EL)⁻¹ := funext fun g => by simp
    rw [this]; exact Continuous.inv₀ hκ fun g => (κ g).ne_zero
  have hcont_smul1 : ∀ {f : G → ℚ_[p]}, Continuous f → Continuous (fun g => f g • (1 : EL)) :=
    fun {f} hf => by
      have : (fun g => f g • (1 : EL)) = fun g => algebraMap ℚ_[p] EL (f g) :=
        funext fun g => (Algebra.algebraMap_eq_smul_one (f g)).symm
      rw [this]; exact (ext_cont_algMap E).comp hf
  have : IsTopologicalRing EL := E.isAff.1
  have : IsTopologicalRing (TrivSqZeroExt EL EL) := E.isAffDual.1
  have : IsTopologicalRing (TrivSqZeroExt EL (EL × EL)) := E.isAffDual2.1
  have hκmul : ∀ g : G, (κ g : EL) * ((κ g)⁻¹ : EL) = 1 :=
    fun g => mul_inv_cancel₀ (κ g).ne_zero
  -- Basepoint representation `ρ₀(g) = diag(κ(g), κ(g)⁻¹)` in `SL₂(EL)`.
  let mkSL2 : ∀ {R : Type} [CommRing R] (u v w : R), u * v = 1 →
      SpecialLinearGroup (Fin 2) R := fun u v w huv =>
    ⟨!![u, w; 0, v], by simp [Matrix.det_fin_two, huv]⟩
  have mkSL2_one : ∀ {R : Type} [CommRing R] (h1 : (1 : R) * 1 = 1),
      mkSL2 (1 : R) 1 0 h1 = 1 := fun _ =>
    Subtype.ext (Matrix.ext fun i j => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rfl
      · rw [Fin.eq_zero j']; rfl
      · rw [Fin.eq_zero i']; rfl
      · rw [Fin.eq_zero i', Fin.eq_zero j']; rfl)
  have mkSL2_mul : ∀ {R : Type} [CommRing R] (u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ : R)
      (h₁ : u₁ * v₁ = 1) (h₂ : u₂ * v₂ = 1) (h₃ : u₃ * v₃ = 1),
      u₃ = u₁ * u₂ → v₃ = v₁ * v₂ → w₃ = u₁ * w₂ + w₁ * v₂ →
      mkSL2 u₃ v₃ w₃ h₃ = mkSL2 u₁ v₁ w₁ h₁ * mkSL2 u₂ v₂ w₂ h₂ :=
    fun {R} _ u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ _ _ _ hu hv hw =>
      Subtype.ext (by
        change !![u₃, w₃; (0 : R), v₃] = !![u₁, w₁; 0, v₁] * !![u₂, w₂; 0, v₂]
        rw [Matrix.mul_fin_two]
        simp [hu, hv, hw])
  have mkSL2_cont : ∀ {R : Type} [CommRing R] [TopologicalSpace R]
      (u v w : G → R) (huv : ∀ g, u g * v g = 1),
      Continuous u → Continuous v → Continuous w →
      ∀ i j : Fin 2, Continuous (fun g => ((mkSL2 (u g) (v g) (w g) (huv g)).1 i j)) :=
    fun u v w _ hu hv hw i j => by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact hu
      · rw [Fin.eq_zero j']; exact hw
      · rw [Fin.eq_zero i']; exact continuous_const
      · rw [Fin.eq_zero i', Fin.eq_zero j']; exact hv
  let ρ₀ : SL2ContHom G A₀ :=
    ⟨{ toFun := fun g => mkSL2 (R := EL) (κ g : EL) ((κ g)⁻¹ : EL) 0 (hκmul g)
       map_one' := by
         change mkSL2 (R := EL) (κ 1 : EL) ((κ 1)⁻¹ : EL) 0 (hκmul 1) =
           (1 : SpecialLinearGroup (Fin 2) EL)
         simp only [map_one, inv_one, Units.val_one]
         exact mkSL2_one (R := EL) (mul_one 1)
       map_mul' := fun g₁ g₂ =>
         mkSL2_mul (R := EL) _ _ _ _ _ _ _ _ _ (hκmul g₁) (hκmul g₂) (hκmul (g₁ * g₂))
           (by rw [map_mul, Units.val_mul])
           (by simp only [map_mul, Units.val_mul, mul_inv])
           (by simp) },
     mkSL2_cont (R := EL) _ _ _ hκmul hκ hκinv continuous_const⟩
  -- Space of continuous `1`-cocycles `z : G → ℚ_[p]` for `κ²`.
  let Cocyc : Submodule ℚ_[p] (G → ℚ_[p]) :=
    { carrier := {z | Continuous z ∧ ∀ g₁ g₂,
        z (g₁ * g₂) • (1 : EL) = z g₁ • (1 : EL) + ((κ g₁ : EL) ^ 2) * (z g₂ • (1 : EL))}
      add_mem' := fun {z₁ z₂} hz₁ hz₂ => ⟨hz₁.1.add hz₂.1, fun g₁ g₂ => by
        simp only [Pi.add_apply, add_smul, hz₁.2, hz₂.2]; ring⟩
      zero_mem' := ⟨continuous_const, fun _ _ => by simp⟩
      smul_mem' := fun a {z} hz => ⟨continuous_const.mul hz.1, fun g₁ g₂ => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, hz.2, smul_add, mul_smul_comm]⟩ }
  -- Upper-triangular tangent lift `ρ_z : G → SL₂(TrivSqZeroExt EL EL)`.
  have hκmulD : ∀ g : G,
      (TrivSqZeroExt.inl (κ g : EL) : TrivSqZeroExt EL EL) *
        TrivSqZeroExt.inl ((κ g)⁻¹ : EL) = 1 :=
    fun g => TrivSqZeroExt.ext (hκmul g) (by simp)
  have hκmulD2 : ∀ g : G,
      (TrivSqZeroExt.inl (κ g : EL) : TrivSqZeroExt EL (EL × EL)) *
        TrivSqZeroExt.inl ((κ g)⁻¹ : EL) = 1 :=
    fun g => TrivSqZeroExt.ext (hκmul g) (by simp)
  let liftD : Cocyc → SL2ContHom G AD := fun z =>
    ⟨{ toFun := fun g => mkSL2 (R := TrivSqZeroExt EL EL)
         (TrivSqZeroExt.inl (κ g : EL))
         (TrivSqZeroExt.inl ((κ g)⁻¹ : EL))
         (TrivSqZeroExt.inr ((z.1 g • (1 : EL)) * ((κ g)⁻¹ : EL)))
         (hκmulD g)
       map_one' := by
         have hz1 : z.1 1 • (1 : EL) = 0 := by have := z.2.2 1 1; simpa using this
         change mkSL2 (R := TrivSqZeroExt EL EL)
           (TrivSqZeroExt.inl (κ 1 : EL)) (TrivSqZeroExt.inl ((κ 1)⁻¹ : EL))
           (TrivSqZeroExt.inr ((z.1 1 • (1 : EL)) * ((κ 1)⁻¹ : EL))) (hκmulD 1) =
           (1 : SpecialLinearGroup (Fin 2) (TrivSqZeroExt EL EL))
         simp only [map_one, inv_one, Units.val_one, hz1, zero_mul, TrivSqZeroExt.inr_zero,
           TrivSqZeroExt.inl_one]
         exact mkSL2_one (R := TrivSqZeroExt EL EL) (mul_one 1)
       map_mul' := fun g₁ g₂ => mkSL2_mul (R := TrivSqZeroExt EL EL) _ _ _ _ _ _ _ _ _
         (hκmulD g₁) (hκmulD g₂) (hκmulD (g₁ * g₂))
         (TrivSqZeroExt.ext (by simp) (by simp))
         (TrivSqZeroExt.ext (by simp [mul_comm]) (by simp))
         (by
           refine TrivSqZeroExt.ext (by simp) ?_
           have hcalc : (z.1 (g₁ * g₂) • (1 : EL)) * ((κ (g₁ * g₂))⁻¹ : EL) =
               (κ g₁ : EL) * ((z.1 g₂ • (1 : EL)) * ((κ g₂)⁻¹ : EL)) +
                 (z.1 g₁ • (1 : EL)) * ((κ g₁)⁻¹ : EL) * ((κ g₂)⁻¹ : EL) := by
             simp only [z.2.2 g₁ g₂, map_mul, Units.val_mul, mul_inv]
             calc (z.1 g₁ • (1 : EL) + (κ g₁ : EL) ^ 2 * (z.1 g₂ • (1 : EL))) *
                   ((κ g₁ : EL)⁻¹ * (κ g₂ : EL)⁻¹)
                 = (z.1 g₁ • (1 : EL)) * (κ g₁ : EL)⁻¹ * (κ g₂ : EL)⁻¹ +
                   ((κ g₁ : EL) * (κ g₁ : EL)⁻¹) *
                     ((κ g₁ : EL) * ((z.1 g₂ • (1 : EL)) * (κ g₂ : EL)⁻¹)) := by ring
               _ = _ := by rw [hκmul g₁, one_mul, add_comm]
           simpa only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
             TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
             smul_zero, zero_mul, add_zero, zero_add, smul_eq_mul,
             MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_assoc] using hcalc) },
     mkSL2_cont (R := TrivSqZeroExt EL EL) _ _ _ hκmulD
       (TrivSqZeroExt.continuous_inl.comp hκ)
       (TrivSqZeroExt.continuous_inl.comp hκinv)
       (TrivSqZeroExt.continuous_inr.comp ((hcont_smul1 z.2.1).mul hκinv))⟩
  -- Double tangent lift `ρ_{z₁, z₂} : G → SL₂(TrivSqZeroExt EL (EL × EL))` for linearity.
  let liftD2 : Cocyc → Cocyc → SL2ContHom G AD2 := fun z₁ z₂ =>
    ⟨{ toFun := fun g => mkSL2 (R := TrivSqZeroExt EL (EL × EL))
         (TrivSqZeroExt.inl (κ g : EL))
         (TrivSqZeroExt.inl ((κ g)⁻¹ : EL))
         (TrivSqZeroExt.inr
           ((z₁.1 g • (1 : EL)) * ((κ g)⁻¹ : EL),
            (z₂.1 g • (1 : EL)) * ((κ g)⁻¹ : EL)))
         (hκmulD2 g)
       map_one' := by
         have h1 : z₁.1 1 • (1 : EL) = 0 := by have := z₁.2.2 1 1; simpa using this
         have h2 : z₂.1 1 • (1 : EL) = 0 := by have := z₂.2.2 1 1; simpa using this
         have hinr0 : (TrivSqZeroExt.inr ((0 : EL), (0 : EL)) :
             TrivSqZeroExt EL (EL × EL)) = 0 := TrivSqZeroExt.ext rfl rfl
         change mkSL2 (R := TrivSqZeroExt EL (EL × EL))
           (TrivSqZeroExt.inl (κ 1 : EL)) (TrivSqZeroExt.inl ((κ 1)⁻¹ : EL))
           (TrivSqZeroExt.inr ((z₁.1 1 • (1 : EL)) * ((κ 1)⁻¹ : EL),
             (z₂.1 1 • (1 : EL)) * ((κ 1)⁻¹ : EL))) (hκmulD2 1) =
           (1 : SpecialLinearGroup (Fin 2) (TrivSqZeroExt EL (EL × EL)))
         simp only [map_one, inv_one, Units.val_one, h1, h2, zero_mul, hinr0,
           TrivSqZeroExt.inl_one]
         exact mkSL2_one (R := TrivSqZeroExt EL (EL × EL)) (mul_one 1)
       map_mul' := fun g₁ g₂ => mkSL2_mul (R := TrivSqZeroExt EL (EL × EL)) _ _ _ _ _ _ _ _ _
         (hκmulD2 g₁) (hκmulD2 g₂) (hκmulD2 (g₁ * g₂))
         (TrivSqZeroExt.ext (by simp) (by simp))
         (TrivSqZeroExt.ext (by simp [mul_comm]) (by simp))
         (by
           refine TrivSqZeroExt.ext (by simp) ?_
           have hcalc : ∀ z : Cocyc,
               (z.1 (g₁ * g₂) • (1 : EL)) * ((κ (g₁ * g₂))⁻¹ : EL) =
                 (κ g₁ : EL) * ((z.1 g₂ • (1 : EL)) * ((κ g₂)⁻¹ : EL)) +
                   (z.1 g₁ • (1 : EL)) * ((κ g₁)⁻¹ : EL) * ((κ g₂)⁻¹ : EL) := fun z => by
             simp only [z.2.2 g₁ g₂, map_mul, Units.val_mul, mul_inv]
             calc (z.1 g₁ • (1 : EL) + (κ g₁ : EL) ^ 2 * (z.1 g₂ • (1 : EL))) *
                   ((κ g₁ : EL)⁻¹ * (κ g₂ : EL)⁻¹)
                 = (z.1 g₁ • (1 : EL)) * (κ g₁ : EL)⁻¹ * (κ g₂ : EL)⁻¹ +
                   ((κ g₁ : EL) * (κ g₁ : EL)⁻¹) *
                     ((κ g₁ : EL) * ((z.1 g₂ • (1 : EL)) * (κ g₂ : EL)⁻¹)) := by ring
               _ = _ := by rw [hκmul g₁, one_mul, add_comm]
           ext
           · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
               TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
               Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, zero_add, smul_eq_mul,
               MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
             exact (hcalc z₁).trans (by ring)
           · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
               TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
               Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, zero_add, smul_eq_mul,
               MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
             exact (hcalc z₂).trans (by ring)) },
     mkSL2_cont (R := TrivSqZeroExt EL (EL × EL)) _ _ _ hκmulD2
       (TrivSqZeroExt.continuous_inl.comp hκ)
       (TrivSqZeroExt.continuous_inl.comp hκinv)
       (TrivSqZeroExt.continuous_inr.comp
         (((hcont_smul1 z₁.2.1).mul hκinv).prodMk ((hcont_smul1 z₂.2.1).mul hκinv)))⟩
  -- Pick chart `j : S → X` covering `x₀ = f₀.base ()`.
  let f₀ : LGRSHom (onePointLGRS (A := A₀)) X := (rep A₀ _ m₀).symm ρ₀
  obtain ⟨U, hU𝒰, hx₀U⟩ :=
    Set.mem_sUnion.mp ((X.isAdmCover_sUnion h𝒰).symm ▸ Set.mem_univ (f₀.base ()))
  obtain ⟨B, S, mB, j, hj⟩ := hcharts U hU𝒰
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S.carrier, j.base s₀ = f₀.base () := by
    rw [← hj.2.1] at hx₀U; exact hx₀U
  -- Helper algebra maps between `AD`, `A₀`, and `AD2` (all local & continuous).
  let fstAlg : AD.carrier →ₐ[ℚ_[p]] A₀.carrier :=
    (TrivSqZeroExt.fstHom ℚ_[p] EL EL : TrivSqZeroExt EL EL →ₐ[ℚ_[p]] EL)
  have : IsLocalHom fstAlg.toRingHom :=
    ⟨fun (x : TrivSqZeroExt EL EL) hu => (dual_isUnit_iff x).mpr (IsUnit.ne_zero hu)⟩
  let fstH : AffinoidHom AD A₀ := ⟨fstAlg, TrivSqZeroExt.continuous_fst⟩
  let mkD2ToD : ((EL × EL) →ₗ[EL] EL) →
      (TrivSqZeroExt EL (EL × EL) →ₐ[ℚ_[p]] TrivSqZeroExt EL EL) := fun l =>
    { toFun := fun x => TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (l x.snd)
      map_one' := by simp
      map_mul' := fun x y => TrivSqZeroExt.ext (by simp)
        (by simp [map_add, map_smul, smul_eq_mul, mul_comm])
      map_zero' := by simp
      map_add' := fun x y => TrivSqZeroExt.ext (by simp) (by simp [map_add])
      commutes' := fun a => TrivSqZeroExt.ext (by simp [Algebra.algebraMap_eq_smul_one])
        (by simp [Algebra.algebraMap_eq_smul_one]) }
  have mkD2ToD_local : ∀ l, IsLocalHom (mkD2ToD l).toRingHom := fun l =>
    ⟨fun x hu => by
      have hx : x.fst ≠ 0 := by simpa [mkD2ToD] using (dual_isUnit_iff (mkD2ToD l x)).mp hu
      let y : TrivSqZeroExt EL (EL × EL) :=
        TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ ^ 2) • x.snd)
      refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩ <;> refine TrivSqZeroExt.ext (by simp [y, hx]) ?_
      · ext <;> (simp [y, sq, ← mul_assoc, mul_inv_cancel₀ hx]; ring)
      · ext <;> (simp [y, sq, ← mul_assoc, inv_mul_cancel₀ hx, mul_comm])⟩
  let scaleAlg : ℚ_[p] → (TrivSqZeroExt EL EL →ₐ[ℚ_[p]] TrivSqZeroExt EL EL) := fun a =>
    { toFun := fun x => TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (a • x.snd)
      map_one' := by simp
      map_mul' := fun x y => TrivSqZeroExt.ext (by simp)
        (by simp [smul_add, smul_eq_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm])
      map_zero' := by simp
      map_add' := fun x y => TrivSqZeroExt.ext (by simp) (by simp [smul_add])
      commutes' := fun b => TrivSqZeroExt.ext (by simp [Algebra.algebraMap_eq_smul_one])
        (by simp [Algebra.algebraMap_eq_smul_one]) }
  have scaleAlg_local : ∀ a, IsLocalHom (scaleAlg a).toRingHom := fun a =>
    ⟨fun x hu => (dual_isUnit_iff x).mpr
      (by simpa [scaleAlg] using (dual_isUnit_iff (scaleAlg a x)).mp hu)⟩
  let fD : Cocyc → LGRSHom (onePointLGRS (A := AD)) X := fun z => (rep AD _ mD).symm (liftD z)
  have hcomp_eq : ∀ {R₁ R₂ : AffinoidAlg p} [IsLocalRing R₁.carrier] [IsLocalRing R₂.carrier]
      (φ : AffinoidHom R₁ R₂) [IsLocalHom φ.toAlgHom.toRingHom]
      (g : LGRSHom (onePointLGRS (A := R₁)) X),
      lgrsComp g (onePointHom φ.toAlgHom) =
        (rep R₂ _ (onePointModel R₂)).symm
          (sl2ContHomMap φ (rep R₁ _ (onePointModel R₁) g)) := by
    intro R₁ R₂ _ _ φ _ g
    apply (rep R₂ _ (onePointModel R₂)).injective
    rw [Equiv.apply_symm_apply]
    exact hnat (onePointModel R₁) (onePointModel R₂) φ (onePointHom φ.toAlgHom)
      (AlgHom.ext fun r => Subtype.ext (if_pos (Set.mem_univ ())))
      g _ (isLGRSComp_lgrsComp g _)
  have hmap_mkSL2 : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
      (φ : R₁ →+* R₂) (u v w : R₁) (h1 : u * v = 1) (h2 : φ u * φ v = 1),
      SpecialLinearGroup.map φ (mkSL2 u v w h1) = mkSL2 (φ u) (φ v) (φ w) h2 :=
    fun φ u v w _ _ => Subtype.ext (Matrix.ext fun r s => by
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s', rfl⟩
      · rfl
      · rw [Fin.eq_zero s']; rfl
      · rw [Fin.eq_zero r']; exact map_zero φ
      · rw [Fin.eq_zero r', Fin.eq_zero s']; rfl)
  have hfD_fst : ∀ z : Cocyc, lgrsComp (fD z) (onePointHom fstAlg) = f₀ := by
    intro z
    rw [hcomp_eq fstH (fD z), Equiv.apply_symm_apply]
    refine congrArg (rep A₀ _ m₀).symm (Subtype.ext (MonoidHom.ext fun g => ?_))
    exact hmap_mkSL2 (R₁ := TrivSqZeroExt EL EL) (R₂ := EL) fstAlg.toRingHom _ _ _
      (hκmulD g) (hκmul g)
  have hfD_base : ∀ z : Cocyc, (fD z).base () = j.base s₀ := fun z => by
    have := congrFun (congrArg LGRSHom.base (hfD_fst z)) ()
    exact this.trans hs₀.symm
  have hchart_congr : ∀ {R : AffinoidAlg p} [IsLocalRing R.carrier]
      {g₁ g₂ : LGRSHom (onePointLGRS (A := R)) X} (hg : g₁ = g₂)
      (hb₁ : g₁.base () = j.base s₀) (hb₂ : g₂.base () = j.base s₀),
      (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) g₁ hb₁).comp
        mB.globalIso.toAlgHom =
      (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) g₂ hb₂).comp
        mB.globalIso.toAlgHom := by
    rintro R _ g₁ g₂ rfl _ _; rfl
  let γD : Cocyc → (B.carrier →ₐ[ℚ_[p]] AD.carrier) := fun z =>
    (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) (fD z) (hfD_base z)).comp
      mB.globalIso.toAlgHom
  have hγD_fst : ∀ z : Cocyc, fstAlg.comp (γD z) =
      (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀) f₀ hs₀.symm).comp
        mB.globalIso.toAlgHom := fun z =>
    (chartAlgHom_comp mB j hj fstAlg s₀ (fD z) (hfD_base z)).symm.trans
      (hchart_congr (hfD_fst z) _ _)
  obtain ⟨nB, TB, πB, hTB, hπsurj, _, _⟩ := B.isAffinoid.2.2
  let xTB : Fin nB → TB := fun i =>
    ⟨MvPowerSeries.X i, (hTB _).mpr (isStrictlyConvergent_X p nB i)⟩
  let evalMap : Cocyc → (Fin nB → EL) := fun z i => (γD z (πB (xTB i))).snd
  have heval_add : ∀ z₁ z₂ : Cocyc, evalMap (z₁ + z₂) = evalMap z₁ + evalMap z₂ := by
    intro z₁ z₂
    let f12 := (rep AD2 _ mD2).symm (liftD2 z₁ z₂)
    let l₁ := LinearMap.fst EL EL EL
    let l₂ := LinearMap.snd EL EL EL
    let l₃ := l₁ + l₂
    have := mkD2ToD_local l₁; have := mkD2ToD_local l₂; have := mkD2ToD_local l₃
    let h₁ : AffinoidHom AD2 AD := ⟨mkD2ToD l₁,
      (TrivSqZeroExt.continuous_inl.comp TrivSqZeroExt.continuous_fst).add
        (TrivSqZeroExt.continuous_inr.comp (continuous_fst.comp TrivSqZeroExt.continuous_snd))⟩
    let h₂ : AffinoidHom AD2 AD := ⟨mkD2ToD l₂,
      (TrivSqZeroExt.continuous_inl.comp TrivSqZeroExt.continuous_fst).add
        (TrivSqZeroExt.continuous_inr.comp (continuous_snd.comp TrivSqZeroExt.continuous_snd))⟩
    let h₃ : AffinoidHom AD2 AD := ⟨mkD2ToD l₃,
      (TrivSqZeroExt.continuous_inl.comp TrivSqZeroExt.continuous_fst).add
        (TrivSqZeroExt.continuous_inr.comp
          ((continuous_fst.comp TrivSqZeroExt.continuous_snd).add
            (continuous_snd.comp TrivSqZeroExt.continuous_snd)))⟩
    have hc1 : lgrsComp f12 (@onePointHom p _ AD2 AD _ _ h₁.toAlgHom (mkD2ToD_local l₁)) =
        fD z₁ := by
      rw [@hcomp_eq AD2 AD _ _ h₁ (mkD2ToD_local l₁) f12, Equiv.apply_symm_apply]
      refine congrArg (rep AD _ mD).symm (Subtype.ext (MonoidHom.ext fun g => ?_))
      refine (hmap_mkSL2 (R₁ := TrivSqZeroExt EL (EL × EL)) (R₂ := TrivSqZeroExt EL EL)
        (mkD2ToD l₁).toRingHom _ _ _ (hκmulD2 g)
        (by rw [← map_mul, hκmulD2 g, map_one])).trans ?_
      have hu : (mkD2ToD l₁).toRingHom (TrivSqZeroExt.inl (κ g : EL)) =
          TrivSqZeroExt.inl (κ g : EL) := by change mkD2ToD l₁ _ = _; simp [mkD2ToD]
      have hv : (mkD2ToD l₁).toRingHom (TrivSqZeroExt.inl ((κ g)⁻¹ : EL)) =
          TrivSqZeroExt.inl ((κ g)⁻¹ : EL) := by change mkD2ToD l₁ _ = _; simp [mkD2ToD]
      have hw : (mkD2ToD l₁).toRingHom
          (TrivSqZeroExt.inr ((z₁.1 g • (1 : EL)) * ((κ g)⁻¹ : EL),
            (z₂.1 g • (1 : EL)) * ((κ g)⁻¹ : EL))) =
          TrivSqZeroExt.inr ((z₁.1 g • (1 : EL)) * ((κ g)⁻¹ : EL)) := by
        change mkD2ToD l₁ _ = _; simp [mkD2ToD, l₁]
      exact Subtype.ext (by simp only [mkSL2, hu, hv, hw]; rfl)
    have hc2 : lgrsComp f12 (@onePointHom p _ AD2 AD _ _ h₂.toAlgHom (mkD2ToD_local l₂)) =
        fD z₂ := by
      rw [@hcomp_eq AD2 AD _ _ h₂ (mkD2ToD_local l₂) f12, Equiv.apply_symm_apply]
      refine congrArg (rep AD _ mD).symm (Subtype.ext (MonoidHom.ext fun g => ?_))
      refine (hmap_mkSL2 (R₁ := TrivSqZeroExt EL (EL × EL)) (R₂ := TrivSqZeroExt EL EL)
        (mkD2ToD l₂).toRingHom _ _ _ (hκmulD2 g)
        (by rw [← map_mul, hκmulD2 g, map_one])).trans ?_
      have hu : (mkD2ToD l₂).toRingHom (TrivSqZeroExt.inl (κ g : EL)) =
          TrivSqZeroExt.inl (κ g : EL) := by change mkD2ToD l₂ _ = _; simp [mkD2ToD]
      have hv : (mkD2ToD l₂).toRingHom (TrivSqZeroExt.inl ((κ g)⁻¹ : EL)) =
          TrivSqZeroExt.inl ((κ g)⁻¹ : EL) := by change mkD2ToD l₂ _ = _; simp [mkD2ToD]
      have hw : (mkD2ToD l₂).toRingHom
          (TrivSqZeroExt.inr ((z₁.1 g • (1 : EL)) * ((κ g)⁻¹ : EL),
            (z₂.1 g • (1 : EL)) * ((κ g)⁻¹ : EL))) =
          TrivSqZeroExt.inr ((z₂.1 g • (1 : EL)) * ((κ g)⁻¹ : EL)) := by
        change mkD2ToD l₂ _ = _; simp [mkD2ToD, l₂]
      exact Subtype.ext (by simp only [mkSL2, hu, hv, hw]; rfl)
    have hc3 : lgrsComp f12 (@onePointHom p _ AD2 AD _ _ h₃.toAlgHom (mkD2ToD_local l₃)) =
        fD (z₁ + z₂) := by
      rw [@hcomp_eq AD2 AD _ _ h₃ (mkD2ToD_local l₃) f12, Equiv.apply_symm_apply]
      refine congrArg (rep AD _ mD).symm (Subtype.ext (MonoidHom.ext fun g => ?_))
      refine (hmap_mkSL2 (R₁ := TrivSqZeroExt EL (EL × EL)) (R₂ := TrivSqZeroExt EL EL)
        (mkD2ToD l₃).toRingHom _ _ _ (hκmulD2 g)
        (by rw [← map_mul, hκmulD2 g, map_one])).trans ?_
      have hu : (mkD2ToD l₃).toRingHom (TrivSqZeroExt.inl (κ g : EL)) =
          TrivSqZeroExt.inl (κ g : EL) := by change mkD2ToD l₃ _ = _; simp [mkD2ToD]
      have hv : (mkD2ToD l₃).toRingHom (TrivSqZeroExt.inl ((κ g)⁻¹ : EL)) =
          TrivSqZeroExt.inl ((κ g)⁻¹ : EL) := by change mkD2ToD l₃ _ = _; simp [mkD2ToD]
      have hw : (mkD2ToD l₃).toRingHom
          (TrivSqZeroExt.inr ((z₁.1 g • (1 : EL)) * ((κ g)⁻¹ : EL),
            (z₂.1 g • (1 : EL)) * ((κ g)⁻¹ : EL))) =
          TrivSqZeroExt.inr (((z₁ + z₂).1 g • (1 : EL)) * ((κ g)⁻¹ : EL)) := by
        change mkD2ToD l₃ _ = _; simp [mkD2ToD, l₃, l₁, l₂, add_smul, add_mul]
      exact Subtype.ext (by simp only [mkSL2, hu, hv, hw]; rfl)
    have hf12_base : f12.base () = j.base s₀ :=
      (congrFun (congrArg LGRSHom.base hc1) ()).trans (hfD_base z₁)
    let γ12 := (chartAlgHom j hj s₀ Set.univ S.isAdmOpen_univ (Set.mem_univ s₀)
      f12 hf12_base).comp mB.globalIso.toAlgHom
    have hγ1 : γD z₁ = h₁.toAlgHom.comp γ12 :=
      (hchart_congr hc1.symm _ _).trans
        (@chartAlgHom_comp p _ X S U B mB j hj AD2 AD _ _ h₁.toAlgHom (mkD2ToD_local l₁)
          s₀ f12 hf12_base)
    have hγ2 : γD z₂ = h₂.toAlgHom.comp γ12 :=
      (hchart_congr hc2.symm _ _).trans
        (@chartAlgHom_comp p _ X S U B mB j hj AD2 AD _ _ h₂.toAlgHom (mkD2ToD_local l₂)
          s₀ f12 hf12_base)
    have hγ3 : γD (z₁ + z₂) = h₃.toAlgHom.comp γ12 :=
      (hchart_congr hc3.symm _ _).trans
        (@chartAlgHom_comp p _ X S U B mB j hj AD2 AD _ _ h₃.toAlgHom (mkD2ToD_local l₃)
          s₀ f12 hf12_base)
    ext i
    have hpt1 := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hγ1 (πB (xTB i)))
    have hpt2 := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hγ2 (πB (xTB i)))
    have hpt3 := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hγ3 (πB (xTB i)))
    change (γD (z₁ + z₂) (πB (xTB i))).snd =
      (γD z₁ (πB (xTB i))).snd + (γD z₂ (πB (xTB i))).snd
    rw [hpt3, hpt1, hpt2]
    change ((mkD2ToD l₃) (γ12 (πB (xTB i)))).snd =
      ((mkD2ToD l₁) (γ12 (πB (xTB i)))).snd + ((mkD2ToD l₂) (γ12 (πB (xTB i)))).snd
    simp [mkD2ToD, l₃, l₁, l₂]
  have heval_smul : ∀ (a : ℚ_[p]) (z : Cocyc), evalMap (a • z) = a • evalMap z := by
    intro a z
    have hmul_a : Continuous (fun y : EL => a • y) := by
      have : (fun y : EL => a • y) = fun y => algebraMap ℚ_[p] EL a * y :=
        funext fun y => Algebra.smul_def a y
      rw [this]; exact continuous_const.mul continuous_id
    let ha : AffinoidHom AD AD := ⟨scaleAlg a,
      (TrivSqZeroExt.continuous_inl.comp TrivSqZeroExt.continuous_fst).add
        (TrivSqZeroExt.continuous_inr.comp (hmul_a.comp TrivSqZeroExt.continuous_snd))⟩
    have hca : lgrsComp (fD z) (@onePointHom p _ AD AD _ _ ha.toAlgHom (scaleAlg_local a)) =
        fD (a • z) := by
      rw [@hcomp_eq AD AD _ _ ha (scaleAlg_local a) (fD z), Equiv.apply_symm_apply]
      refine congrArg (rep AD _ mD).symm (Subtype.ext (MonoidHom.ext fun g => ?_))
      refine (hmap_mkSL2 (R₁ := TrivSqZeroExt EL EL) (R₂ := TrivSqZeroExt EL EL)
        (scaleAlg a).toRingHom _ _ _ (hκmulD g)
        (by rw [← map_mul, hκmulD g, map_one])).trans ?_
      have hu : (scaleAlg a).toRingHom (TrivSqZeroExt.inl (κ g : EL)) =
          TrivSqZeroExt.inl (κ g : EL) := by change scaleAlg a _ = _; simp [scaleAlg]
      have hv : (scaleAlg a).toRingHom (TrivSqZeroExt.inl ((κ g)⁻¹ : EL)) =
          TrivSqZeroExt.inl ((κ g)⁻¹ : EL) := by change scaleAlg a _ = _; simp [scaleAlg]
      have hw : (scaleAlg a).toRingHom
          (TrivSqZeroExt.inr ((z.1 g • (1 : EL)) * ((κ g)⁻¹ : EL))) =
          TrivSqZeroExt.inr (((a • z).1 g • (1 : EL)) * ((κ g)⁻¹ : EL)) := by
        change scaleAlg a _ = _
        simp [scaleAlg, mul_smul, smul_comm a (z.1 g)]
      exact Subtype.ext (by simp only [mkSL2, hu, hv, hw]; rfl)
    have hγa : γD (a • z) = ha.toAlgHom.comp (γD z) :=
      (hchart_congr hca.symm _ _).trans
        (@chartAlgHom_comp p _ X S U B mB j hj AD AD _ _ ha.toAlgHom (scaleAlg_local a)
          s₀ (fD z) (hfD_base z))
    ext i
    have hpt := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hγa (πB (xTB i)))
    exact hpt.trans (by
      change (scaleAlg a (γD z (πB (xTB i)))).snd = a • (γD z (πB (xTB i))).snd
      simp [scaleAlg])
  let evalLM : Cocyc →ₗ[ℚ_[p]] (Fin nB → EL) :=
    { toFun := evalMap, map_add' := heval_add, map_smul' := heval_smul }
  have heval_inj : Function.Injective evalLM := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hγeq : γD z = γD 0 := by
      have hsnd0 : ∀ f : TB, ((γD z).comp πB f).snd = 0 :=
        (tate_dual_hom_bound E hTB ((γD z).comp πB)).2 fun i => congrFun hz i
      have hsnd00 : ∀ f : TB, ((γD 0).comp πB f).snd = 0 :=
        (tate_dual_hom_bound E hTB ((γD 0).comp πB)).2 fun i =>
          congrFun (evalLM.map_zero) i
      ext b
      obtain ⟨f, rfl⟩ := hπsurj b
      refine TrivSqZeroExt.ext ?_ ((hsnd0 f).trans (hsnd00 f).symm)
      exact AlgHom.congr_fun ((hγD_fst z).trans (hγD_fst 0).symm) (πB f)
    have hfeq : fD z = fD 0 :=
      chartAlgHom_injective E mB j hj s₀ (fD z) (fD 0) (hfD_base z) (hfD_base 0) hγeq
    have hlft : liftD z = liftD 0 := (rep AD _ mD).symm.injective hfeq
    ext g
    have hentry := congrArg (fun M : SpecialLinearGroup (Fin 2) AD.carrier => (M.1 0 1).snd)
      (DFunLike.congr_fun (congrArg Subtype.val hlft) g)
    have hentry' : (z.1 g • (1 : EL)) * ((κ g)⁻¹ : EL) = 0 := by
      change (z.1 g • (1 : EL)) * ((κ g)⁻¹ : EL) = ((0 : Cocyc).1 g • (1 : EL)) * ((κ g)⁻¹ : EL)
        at hentry
      simpa only [Submodule.coe_zero, Pi.zero_apply, zero_smul, zero_mul] using hentry
    have hsm : z.1 g • (1 : EL) = 0 :=
      (mul_eq_zero.mp hentry').resolve_right (inv_ne_zero (κ g).ne_zero)
    have hsm0 : algebraMap ℚ_[p] EL (z.1 g) = 0 := by
      rw [Algebra.smul_def, mul_one] at hsm; exact hsm
    exact norm_eq_zero.mp (by rw [← E.norm_algMap, hsm0, norm_zero])
  let cCocyc : ℕ → Cocyc := fun k => ⟨c k, hc_cont k, hc_cocyc k⟩
  have hli1 : LinearIndependent ℚ_[p] cCocyc :=
    LinearIndependent.of_comp Cocyc.subtype hc_indep
  have hli2 : LinearIndependent ℚ_[p] (evalLM ∘ cCocyc) :=
    hli1.map' evalLM (LinearMap.ker_eq_bot.mpr heval_inj)
  have : FiniteDimensional ℚ_[p] EL := E.finDim
  have : Finite ℕ := hli2.finite
  exact not_finite ℕ

end DualTangent

/-! ### Section 5: Unramified quadratic extension `QuadTwo = ℚ_[2][ζ₃]` -/

structure QuadTwo where
  re : ℚ_[2]
  im : ℚ_[2]

namespace QuadTwo

private lemma ext {x y : QuadTwo} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

noncomputable instance : CommRing QuadTwo where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n a := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.re) (SubNegMonoid.zsmul_succ' n a.im)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.re) (SubNegMonoid.zsmul_neg' n a.im)
  natCast_zero := ext Nat.cast_zero rfl
  natCast_succ n := ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := ext (Int.cast_natCast n) rfl
  intCast_negSucc n := ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc a b c := ext
    (show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re - a.im * b.im) * c.im =
      a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re - b.im * c.im) by ring)
    (show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re - a.im * b.im) * c.re -
        (a.re * b.im + a.im * b.re - a.im * b.im) * c.im =
      a.re * (b.re * c.im + b.im * c.re - b.im * c.im) + a.im * (b.re * c.re - b.im * c.im) -
        a.im * (b.re * c.im + b.im * c.re - b.im * c.im) by ring)
  one_mul a := ext (show 1 * a.re - 0 * a.im = a.re by ring)
    (show 1 * a.im + 0 * a.re - 0 * a.im = a.im by ring)
  mul_one a := ext (show a.re * 1 - a.im * 0 = a.re by ring)
    (show a.re * 0 + a.im * 1 - a.im * 0 = a.im by ring)
  mul_comm a b := ext (show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im by ring)
    (show a.re * b.im + a.im * b.re - a.im * b.im = b.re * a.im + b.im * a.re - b.im * a.im by ring)
  left_distrib a b c := ext
    (show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im) by ring)
    (show a.re * (b.im + c.im) + a.im * (b.re + c.re) - a.im * (b.im + c.im) =
      (a.re * b.im + a.im * b.re - a.im * b.im) + (a.re * c.im + a.im * c.re - a.im * c.im) by ring)
  right_distrib a b c := ext
    (show (a.re + b.re) * c.re - (a.im + b.im) * c.im =
      (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im) by ring)
    (show (a.re + b.re) * c.im + (a.im + b.im) * c.re - (a.im + b.im) * c.im =
      (a.re * c.im + a.im * c.re - a.im * c.im) + (b.re * c.im + b.im * c.re - b.im * c.im) by ring)
  zero_mul a := ext (show 0 * a.re - 0 * a.im = 0 by ring)
    (show 0 * a.im + 0 * a.re - 0 * a.im = 0 by ring)
  mul_zero a := ext (show a.re * 0 - a.im * 0 = 0 by ring)
    (show a.re * 0 + a.im * 0 - a.im * 0 = 0 by ring)

noncomputable def nm (x : QuadTwo) : ℚ_[2] := x.re ^ 2 - x.re * x.im + x.im ^ 2

lemma ext_of_re_im {x y : QuadTwo} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := ext h1 h2

end QuadTwo

private lemma toZMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PadicInt.isUnit_iff, ← PadicInt.norm_lt_one_iff_dvd]
  exact ⟨fun h => lt_of_le_of_ne (PadicInt.norm_le_one x) h, ne_of_lt⟩

private lemma toZModPow_eq_zero_iff {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    PadicInt.toZModPow n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

namespace QuadTwo

private lemma padic_nonarch {p : ℕ} [Fact p.Prime] (x y : ℚ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  change (padicNormE (x + y) : ℝ) ≤ max (padicNormE x : ℝ) (padicNormE y : ℝ)
  exact_mod_cast padicNormE.nonarchimedean' x y

private lemma padic_norm_add_eq_left {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  refine le_antisymm ((padic_nonarch a b).trans (max_eq_left h.le).le) ?_
  by_contra hlt; push Not at hlt
  have : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
    simpa [norm_neg] using padic_nonarch (a + b) (-b)
  exact not_lt_of_ge this (max_lt hlt h)

private lemma unit_quad_norm (u v : ℤ_[2]) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u ^ 2 - u * v + v ^ 2‖ = 1 := by
  have mod1 : ∀ w : ℤ_[2], ‖w‖ = 1 → PadicInt.toZMod w = 1 := fun w hw => by
    have h0 : PadicInt.toZMod w ≠ 0 := fun hz => by
      obtain ⟨c, hc⟩ := (toZMod_eq_zero_iff w).mp hz
      have : ‖w‖ ≤ 1 / 2 := by
        rw [hc, norm_mul, PadicInt.norm_p]
        simpa using mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹)
          (PadicInt.norm_le_one c)
      linarith
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from fun z => by fin_cases z; exact Or.inl rfl; exact Or.inr rfl)
      (PadicInt.toZMod w) with hz | h1
    · exact absurd hz h0
    · exact h1
  have hmod : PadicInt.toZMod (u ^ 2 - u * v + v ^ 2) = 1 := by
    simp [map_add, map_sub, map_mul, map_pow, mod1 u hu, mod1 v hv]
  refine le_antisymm (PadicInt.norm_le_one _) ?_
  by_contra hlt; push Not at hlt
  have h0 : PadicInt.toZMod (u ^ 2 - u * v + v ^ 2) = 0 :=
    (toZMod_eq_zero_iff _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
  rw [hmod] at h0; exact one_ne_zero h0

private lemma norm_nm (x : QuadTwo) : ‖nm x‖ = (max ‖x.re‖ ‖x.im‖) ^ 2 := by
  dsimp [nm]
  rcases lt_trichotomy ‖x.re‖ ‖x.im‖ with hlt | heq | hgt
  · rw [max_eq_right hlt.le]
    have h1 : ‖x.re ^ 2 - x.re * x.im‖ < ‖x.im ^ 2‖ := by
      rw [sub_eq_add_neg]
      refine lt_of_le_of_lt (padic_nonarch _ _) ?_
      rw [norm_neg, norm_pow, norm_pow, norm_mul]
      have him0 : 0 ≤ ‖x.re‖ := norm_nonneg _
      have him : 0 < ‖x.im‖ := lt_of_le_of_lt him0 hlt
      exact max_lt (by nlinarith) (by nlinarith)
    rw [add_comm, padic_norm_add_eq_left h1, norm_pow]
  · rw [heq, max_self]
    by_cases h0 : x.re = 0
    · have him0 : x.im = 0 := norm_eq_zero.mp (by rw [← heq, h0, norm_zero])
      simp [h0, him0]
    · have hq : ‖x.im / x.re‖ = 1 := by
        rw [norm_div, ← heq, div_self (norm_ne_zero_iff.mpr h0)]
      let w : ℤ_[2] := ⟨x.im / x.re, hq.le⟩
      have hunit := unit_quad_norm 1 w norm_one hq
      have hval : ((1 : ℤ_[2]) ^ 2 - 1 * w + w ^ 2 : ℤ_[2]).1 =
          1 - (x.im / x.re) + (x.im / x.re) ^ 2 := by
        push_cast; ring
      have hnorm1 : ‖(1 : ℚ_[2]) - (x.im / x.re) + (x.im / x.re) ^ 2‖ = 1 := hval ▸ hunit
      have hfac : x.re ^ 2 - x.re * x.im + x.im ^ 2 =
          x.re ^ 2 * (1 - (x.im / x.re) + (x.im / x.re) ^ 2) := by field_simp [h0]
      rw [hfac, norm_mul, hnorm1, mul_one, norm_pow, heq]
  · rw [max_eq_left hgt.le]
    have h1 : ‖-(x.re * x.im) + x.im ^ 2‖ < ‖x.re ^ 2‖ := by
      refine lt_of_le_of_lt (padic_nonarch _ _) ?_
      rw [norm_neg, norm_pow, norm_pow, norm_mul]
      have him0 : 0 ≤ ‖x.im‖ := norm_nonneg _
      have hre : 0 < ‖x.re‖ := lt_of_le_of_lt him0 hgt
      exact max_lt (by nlinarith) (by nlinarith)
    have hrew : x.re ^ 2 - x.re * x.im + x.im ^ 2 = x.re ^ 2 + (-(x.re * x.im) + x.im ^ 2) := by
      ring
    rw [hrew, padic_norm_add_eq_left h1, norm_pow]

private lemma nm_eq_zero_iff (x : QuadTwo) : nm x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; change (0:ℚ_[2])^2 - 0*0 + 0^2 = 0; ring⟩
  have hn : max ‖x.re‖ ‖x.im‖ = 0 := sq_eq_zero_iff.mp (by rw [← norm_nm, h, norm_zero])
  have h1 : ‖x.re‖ = 0 := le_antisymm ((le_max_left _ _).trans hn.le) (norm_nonneg _)
  have h2 : ‖x.im‖ = 0 := le_antisymm ((le_max_right _ _).trans hn.le) (norm_nonneg _)
  exact ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)

private lemma nm_mul (x y : QuadTwo) : nm (x * y) = nm x * nm y := by
  change (x.re * y.re - x.im * y.im) ^ 2 -
      (x.re * y.re - x.im * y.im) * (x.re * y.im + x.im * y.re - x.im * y.im) +
      (x.re * y.im + x.im * y.re - x.im * y.im) ^ 2 =
    (x.re ^ 2 - x.re * x.im + x.im ^ 2) * (y.re ^ 2 - y.re * y.im + y.im ^ 2)
  ring

noncomputable instance : NormedField QuadTwo where
  inv x := ⟨(x.re - x.im) / nm x, -x.im / nm x⟩
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadTwo.re h)⟩
  mul_inv_cancel x hx := by
    have hnm : nm x ≠ 0 := (nm_eq_zero_iff x).not.mpr hx
    refine ext ?_ ?_
    · change x.re * ((x.re - x.im) / nm x) - x.im * (-x.im / nm x) = 1
      have : x.re * ((x.re - x.im) / nm x) - x.im * (-x.im / nm x) = nm x / nm x := by
        dsimp [nm]; ring
      rw [this, div_self hnm]
    · change x.re * (-x.im / nm x) + x.im * ((x.re - x.im) / nm x) -
        x.im * (-x.im / nm x) = 0
      ring
  inv_zero := ext (by change ((0:ℚ_[2]) - 0) / nm 0 = 0; simp)
    (by change -(0:ℚ_[2]) / nm 0 = 0; simp)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  norm x := max ‖x.re‖ ‖x.im‖
  dist x y := max ‖x.re - y.re‖ ‖x.im - y.im‖
  dist_self x := by simp
  dist_comm x y := by simp [norm_sub_rev]
  dist_triangle x y z := by
    refine max_le ?_ ?_
    · calc ‖x.re - z.re‖ = ‖(x.re - y.re) + (y.re - z.re)‖ := by ring_nf
        _ ≤ ‖x.re - y.re‖ + ‖y.re - z.re‖ := norm_add_le _ _
        _ ≤ max ‖x.re - y.re‖ ‖x.im - y.im‖ + max ‖y.re - z.re‖ ‖y.im - z.im‖ :=
          add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc ‖x.im - z.im‖ = ‖(x.im - y.im) + (y.im - z.im)‖ := by ring_nf
        _ ≤ ‖x.im - y.im‖ + ‖y.im - z.im‖ := norm_add_le _ _
        _ ≤ max ‖x.re - y.re‖ ‖x.im - y.im‖ + max ‖y.re - z.re‖ ‖y.im - z.im‖ :=
          add_le_add (le_max_right _ _) (le_max_right _ _)
  edist_dist x y := (ENNReal.ofReal_eq_coe_nnreal (le_max_of_le_left (norm_nonneg _))).symm
  eq_of_dist_eq_zero {x y} h := by
    have h1 : ‖x.re - y.re‖ = 0 := le_antisymm ((le_max_left _ _).trans h.le) (norm_nonneg _)
    have h2 : ‖x.im - y.im‖ = 0 := le_antisymm ((le_max_right _ _).trans h.le) (norm_nonneg _)
    exact ext (sub_eq_zero.mp (norm_eq_zero.mp h1)) (sub_eq_zero.mp (norm_eq_zero.mp h2))
  dist_eq x y := by
    change max ‖x.re - y.re‖ ‖x.im - y.im‖ = max ‖(-x.re + y.re)‖ ‖(-x.im + y.im)‖
    rw [show -x.re + y.re = -(x.re - y.re) by ring, show -x.im + y.im = -(x.im - y.im) by ring,
      norm_neg, norm_neg]
  norm_mul x y := by
    have h1 : 0 ≤ max ‖(x * y).re‖ ‖(x * y).im‖ := le_max_of_le_left (norm_nonneg _)
    have h2 : 0 ≤ max ‖x.re‖ ‖x.im‖ * max ‖y.re‖ ‖y.im‖ :=
      mul_nonneg (le_max_of_le_left (norm_nonneg _)) (le_max_of_le_left (norm_nonneg _))
    nlinarith [norm_nm (x * y), norm_nm x, norm_nm y,
      show ‖nm (x * y)‖ = ‖nm x‖ * ‖nm y‖ by rw [nm_mul, norm_mul]]

lemma norm_def (x : QuadTwo) : ‖x‖ = max ‖x.re‖ ‖x.im‖ := rfl

noncomputable instance : Algebra ℚ_[2] QuadTwo :=
  RingHom.toAlgebra
    { toFun := fun a => ⟨a, 0⟩
      map_one' := rfl
      map_mul' := fun a b => ext (by change a * b = a * b - 0 * 0; ring)
        (by change (0 : ℚ_[2]) = a * 0 + 0 * b - 0 * 0; ring)
      map_zero' := rfl
      map_add' := fun a b => ext (by change a + b = a + b; rfl)
        (by change (0 : ℚ_[2]) = 0 + 0; ring) }

lemma re_algMap (a : ℚ_[2]) : (algebraMap ℚ_[2] QuadTwo a).re = a := rfl
lemma im_algMap (a : ℚ_[2]) : (algebraMap ℚ_[2] QuadTwo a).im = 0 := rfl

lemma norm_algMap (a : ℚ_[2]) : ‖algebraMap ℚ_[2] QuadTwo a‖ = ‖a‖ := by
  rw [norm_def, re_algMap, im_algMap, norm_zero, max_eq_left (norm_nonneg a)]

private lemma re_smul (a : ℚ_[2]) (x : QuadTwo) : (a • x).re = a * x.re := by
  rw [Algebra.smul_def]
  change a * x.re - 0 * x.im = a * x.re; ring

private lemma im_smul (a : ℚ_[2]) (x : QuadTwo) : (a • x).im = a * x.im := by
  rw [Algebra.smul_def]
  change a * x.im + 0 * x.re - 0 * x.im = a * x.im; ring

instance : FiniteDimensional ℚ_[2] QuadTwo :=
  Module.Finite.equiv
    { toFun := fun x : ℚ_[2] × ℚ_[2] => (⟨x.1, x.2⟩ : QuadTwo)
      invFun := fun x => (x.re, x.im)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => ext rfl rfl
      map_smul' := fun a x => ext (re_smul a ⟨x.1, x.2⟩).symm (im_smul a ⟨x.1, x.2⟩).symm }

lemma nonarch (x y : QuadTwo) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simp only [norm_def]
  exact max_le
    ((padic_nonarch x.re y.re).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((padic_nonarch x.im y.im).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

lemma quad_ann (c : QuadTwo) :
    ∃ t u : ℚ_[2], ‖t‖ ≤ ‖c‖ ∧ ‖u‖ = ‖c‖ ^ 2 ∧
      c ^ 2 - algebraMap ℚ_[2] QuadTwo t * c + algebraMap ℚ_[2] QuadTwo u = 0 := by
  refine ⟨2 * c.re - c.im, nm c, ?_, norm_nm c, ?_⟩
  · rw [norm_def, sub_eq_add_neg, two_mul]
    refine (padic_nonarch _ _).trans (max_le ?_ ?_)
    · exact (padic_nonarch _ _).trans (max_le (le_max_left _ _) (le_max_left _ _))
    · rw [norm_neg]; exact le_max_right _ _
  · rw [sq]
    refine ext ?_ ?_
    · change (c.re * c.re - c.im * c.im) - ((2 * c.re - c.im) * c.re - 0 * c.im) +
        (c.re ^ 2 - c.re * c.im + c.im ^ 2) = 0; ring
    · change (c.re * c.im + c.im * c.re - c.im * c.im) -
        ((2 * c.re - c.im) * c.im + 0 * c.re - 0 * c.im) + 0 = 0; ring

noncomputable def sqrtNeg3 : QuadTwo := ⟨1, 2⟩

lemma sqrtNeg3_sq : sqrtNeg3 ^ 2 = algebraMap ℚ_[2] QuadTwo (-3) := by
  rw [sq]
  exact ext (by change (1 : ℚ_[2]) * 1 - 2 * 2 = -3; norm_num)
    (by change (1 : ℚ_[2]) * 2 + 2 * 1 - 2 * 2 = 0; norm_num)

lemma sqrtNeg3_ne_zero : sqrtNeg3 ≠ 0 := fun h =>
  one_ne_zero (congrArg QuadTwo.re h : (1 : ℚ_[2]) = 0)

end QuadTwo

/-! ### Section 6: Hensel square roots on `ℤ_[p]ˣ` for odd `p` and `p = 2` -/

/-- For an odd prime `p`, every `x ∈ ℤ_[p]` with `toZMod x = 1` has a unique square root
`y ∈ ℤ_[p]` with `toZMod y = 1`. -/
private lemma odd_padic_sqrt1 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (x : ℤ_[p])
    (hx : PadicInt.toZMod x = 1) :
    ∃! y : ℤ_[p], y ^ 2 = x ∧ PadicInt.toZMod y = 1 := by
  have h2_mod : PadicInt.toZMod (2 : ℤ_[p]) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod p) = 0 := by
      have : PadicInt.toZMod ((2 : ℕ) : ℤ_[p]) = 0 := h0
      rwa [map_natCast] at this
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h0'
    exact hp ((Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left
      (Fact.out : p.Prime).ne_one)
  have h2_norm : ‖(2 : ℤ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra hlt; push Not at hlt
    exact h2_mod ((toZMod_eq_zero_iff _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hlt))
  let F : Polynomial ℤ_[p] := X ^ 2 - C x
  have hd : F.derivative.eval 1 = 2 := by simp [F]; norm_num
  have hF1 : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    have he : F.eval 1 = 1 - x := by simp [F]
    rw [hd, he, h2_norm, one_pow]
    refine (PadicInt.norm_lt_one_iff_dvd (1 - x)).mpr ?_
    rw [← toZMod_eq_zero_iff, map_sub, map_one, hx, sub_self]
  obtain ⟨y, hyF, hynorm, _, _⟩ := hensels_lemma hF1
  have hy2 : y ^ 2 = x := sub_eq_zero.mp (by simpa [F] using hyF)
  have hylt : ‖y - 1‖ < 1 := by
    change ‖y - 1‖ < ‖F.derivative.eval 1‖ at hynorm
    rwa [hd, h2_norm] at hynorm
  have hymod : PadicInt.toZMod y = 1 := by
    have : PadicInt.toZMod (y - 1) = 0 :=
      (toZMod_eq_zero_iff _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hylt)
    rwa [map_sub, map_one, sub_eq_zero] at this
  refine ⟨y, ⟨hy2, hymod⟩, fun y' ⟨hy'2, hy'mod⟩ => ?_⟩
  have hfac : (y' - y) * (y' + y) = 0 := by linear_combination hy'2 - hy2
  have hsum_ne : y' + y ≠ 0 := fun h0 => h2_mod (by
    have := congrArg PadicInt.toZMod h0
    rw [map_add, hy'mod, hymod, map_zero, one_add_one_eq_two, ← map_ofNat PadicInt.toZMod 2] at this
    exact this)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)

private lemma odd_teichmuller {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    ∃! w : ℤ_[p], w ^ (p - 1) = 1 ∧ PadicInt.toZMod w = (u : ZMod p) := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  let a : ℤ_[p] := ((u : ZMod p).val : ℤ_[p])
  have ha : PadicInt.toZMod a = (u : ZMod p) := by simp [a]
  let F : Polynomial ℤ_[p] := X ^ (p - 1) - 1
  have hderiv_mod : PadicInt.toZMod (F.derivative.eval a) ≠ 0 := by
    have hd : F.derivative = C ((p - 1 : ℕ) : ℤ_[p]) * X ^ (p - 2) := by
      simp only [F, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
        show p - 1 - 1 = p - 2 by omega]
    rw [hd, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_natCast, map_pow, ha]
    refine mul_ne_zero ?_ (pow_ne_zero _ u.ne_zero)
    have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hp1, ZMod.natCast_self]
      simpa using eq_neg_of_add_eq_zero_left this
    rw [hcast]; exact neg_ne_zero.mpr one_ne_zero
  have hderiv_norm : ‖F.derivative.eval a‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra hlt; push Not at hlt
    exact hderiv_mod ((toZMod_eq_zero_iff _).mpr
      ((PadicInt.norm_lt_one_iff_dvd _).mp hlt))
  have hFa : ‖F.eval a‖ < ‖F.derivative.eval a‖ ^ 2 := by
    rw [hderiv_norm, one_pow, PadicInt.norm_lt_one_iff_dvd, ← toZMod_eq_zero_iff]
    simp [F, ha, ZMod.pow_card_sub_one_eq_one u.ne_zero]
  obtain ⟨w, hwF, hwnorm, hwuniq⟩ := hensels_lemma hFa
  have hw1 : w ^ (p - 1) = 1 := sub_eq_zero.mp (by simpa [F] using hwF)
  have hwa : ‖w - a‖ < 1 := by
    change ‖w - a‖ < ‖F.derivative.eval a‖ at hwnorm
    rwa [hderiv_norm] at hwnorm
  have hwmod : PadicInt.toZMod w = (u : ZMod p) := by
    have : PadicInt.toZMod (w - a) = 0 :=
      (toZMod_eq_zero_iff _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hwa)
    rw [map_sub, ha, sub_eq_zero] at this; exact this
  refine ⟨w, ⟨hw1, hwmod⟩, fun w' ⟨hw'1, hw'mod⟩ => hwuniq.2 w' ?_ ?_⟩
  · simp [F, hw'1]
  · change ‖w' - a‖ < ‖F.derivative.eval a‖
    rw [hderiv_norm, PadicInt.norm_lt_one_iff_dvd, ← toZMod_eq_zero_iff,
      map_sub, hw'mod, ha, sub_self]

/-- For `p = 2`, every `x ∈ ℤ_[2]` with `toZModPow 3 x = 1` (`x ≡ 1 mod 8`) has a unique square
root `y ∈ ℤ_[2]` with `toZModPow 2 y = 1` (`y ≡ 1 mod 4`). -/
private lemma two_padic_sqrt1 (x : ℤ_[2]) (hx : PadicInt.toZModPow 3 x = 1) :
    ∃! y : ℤ_[2], y ^ 2 = x ∧ PadicInt.toZModPow 2 y = 1 := by
  let F : Polynomial ℤ_[2] := X ^ 2 - C x
  have hnorm2 : ‖(2 : ℤ_[2])‖ = 1 / 2 := by
    simpa using (PadicInt.norm_p (p := 2))
  have hd : ‖F.derivative.eval 1‖ = 1 / 2 := by
    have hde : F.derivative.eval 1 = (2 : ℤ_[2]) := by simp [F]; norm_num
    rw [hde, hnorm2]
  have hF1 : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    rw [hd]
    have he : F.eval 1 = 1 - x := by simp [F]
    rw [he]
    have hdvd : (2 : ℤ_[2]) ^ 3 ∣ 1 - x :=
      (toZModPow_eq_zero_iff 3 _).mp (by rw [map_sub, map_one, hx, sub_self])
    obtain ⟨c, hc⟩ := hdvd
    have hle : ‖1 - x‖ ≤ (1 / 2 : ℝ) ^ 3 := by
      rw [hc, norm_mul, norm_pow, hnorm2]
      exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one c)
    linarith
  obtain ⟨y, hyF, hynorm, _⟩ := hensels_lemma hF1
  have hy2 : y ^ 2 = x := sub_eq_zero.mp (by simpa [F] using hyF)
  have hylt : ‖y - 1‖ < 1 / 2 := by
    change ‖y - 1‖ < ‖F.derivative.eval 1‖ at hynorm
    rwa [hd] at hynorm
  have hymod : PadicInt.toZModPow 2 y = 1 := by
    have hdvd2 : (2 : ℤ_[2]) ^ 2 ∣ y - 1 := by
      obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd (y - 1)).mp (by linarith)
      have hc1 : ‖c‖ < 1 := by
        rw [hc, norm_mul, PadicInt.norm_p] at hylt
        norm_num at hylt; linarith
      obtain ⟨d, hd'⟩ := (PadicInt.norm_lt_one_iff_dvd c).mp hc1
      exact ⟨d, by rw [hc, hd']; ring⟩
    have h0 : PadicInt.toZModPow 2 (y - 1) = 0 :=
      (toZModPow_eq_zero_iff 2 (y - 1)).mpr hdvd2
    rwa [map_sub, map_one, sub_eq_zero] at h0
  refine ⟨y, ⟨hy2, hymod⟩, fun y' ⟨hy'2, hy'mod⟩ => ?_⟩
  have hfac : (y' - y) * (y' + y) = 0 := by linear_combination hy'2 - hy2
  have hsum_ne : y' + y ≠ 0 := fun h0 => by
    have := congrArg (PadicInt.toZModPow 2) h0
    rw [map_add, hy'mod, hymod, map_zero] at this
    have h2ne : (2 : ZMod 4) ≠ 0 := by
      intro h; have := (ZMod.natCast_eq_zero_iff 2 4).mp h; omega
    exact h2ne (by rwa [one_add_one_eq_two] at this)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)

/-! ### Section 7: Compatible `p`-power roots in `ℚ̄` and `p`-adic cyclotomic character -/

abbrev QBar := AlgebraicClosure ℚ
abbrev GalQ := QBar ≃ₐ[ℚ] QBar

private lemma exists_compatible_p_pow_roots_of_unity (p : ℕ) [hp : Fact p.Prime] :
    ∃ ζ : ℕ → QBar, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) ∧
      (∀ n, ζ (n + 1) ^ p = ζ n) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  -- Pick `ζ₁` primitive `p`-th root of unity.
  obtain ⟨ζ₁, hζ₁⟩ : ∃ z : QBar, IsPrimitiveRoot z p := by
    have hdeg : 0 < (cyclotomic p QBar).natDegree := by
      rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr hp.out.pos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic p QBar)
      (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg).ne'
    have : NeZero (p : QBar) := ⟨Nat.cast_ne_zero.mpr hp0⟩
    exact ⟨z, (isRoot_cyclotomic_iff).mp hz⟩
  have hstep : ∀ (n : ℕ) (z : QBar), IsPrimitiveRoot z (p ^ (n + 1)) →
      ∃ w : QBar, IsPrimitiveRoot w (p ^ (n + 2)) ∧ w ^ p = z := by
    intro n z hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ p - C z : Polynomial QBar) (by
      rw [degree_X_pow_sub_C hp.out.pos z]
      exact Nat.cast_ne_zero.mpr hp0)
    have hwp : w ^ p = z := sub_eq_zero.mp (by simpa using hw)
    refine ⟨w, ?_, hwp⟩
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [pow_succ', pow_mul, hwp]; exact hz.pow_eq_one, fun l hl => ?_⟩
    have hdvd : p ^ (n + 2) ∣ p * l := by
      have : w ^ (p * l) = 1 := by rw [mul_comm, pow_mul, hl, one_pow]
      rw [pow_mul, hwp] at this
      have h1 : p ^ (n + 1) ∣ l := hz.dvd_of_pow_eq_one l this
      obtain ⟨k, rfl⟩ := h1
      exact ⟨k, by rw [pow_succ']; ring⟩
    -- Actually prove `p ^ (n + 2) ∣ l`!
    by_contra hnd
    have h1 : orderOf w ∣ p ^ (n + 2) := orderOf_dvd_of_pow_eq_one
      (by rw [pow_succ', pow_mul, hwp]; exact hz.pow_eq_one)
    obtain ⟨j, hj, hord⟩ := (Nat.dvd_prime_pow hp.out).mp h1
    by_cases hlt : j ≤ n + 1
    · have hw1 : w ^ (p ^ (n + 1)) = 1 := by
        rw [← Nat.sub_add_cancel hlt, pow_add, mul_comm, pow_mul, ← hord, pow_orderOf_eq_one,
          one_pow]
      have hz1 : z ^ (p ^ n) = 1 := by rwa [← hwp, ← pow_mul, ← pow_succ']
      have := hz.dvd_of_pow_eq_one (p ^ n) hz1
      exact absurd (Nat.le_of_dvd (pow_pos hp.out.pos n) this)
        (not_le.mpr (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n)))
    · have hjeq : j = n + 2 := by omega
      rw [← hjeq, ← hord] at hnd
      exact hnd (orderOf_dvd_of_pow_eq_one hl)
  let seq : ∀ m : ℕ, { z : QBar // IsPrimitiveRoot z (p ^ (m + 1)) } :=
    Nat.rec ⟨ζ₁, by simpa using hζ₁⟩ fun m prev =>
      ⟨(hstep m prev.1 prev.2).choose, (hstep m prev.1 prev.2).choose_spec.1⟩
  let ζ : ℕ → QBar
    | 0 => 1
    | m + 1 => (seq m).1
  refine ⟨ζ, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero => exact IsPrimitiveRoot.one
    | succ m => exact (seq m).2
  · cases n with
    | zero => exact hζ₁.pow_eq_one
    | succ m => exact (hstep m (seq m).1 (seq m).2).choose_spec.2

private lemma exists_compatible_p_pow_roots (p : ℕ) [hp : Fact p.Prime] (a : QBar) :
    ∃ r : ℕ → QBar, r 0 = a ∧ ∀ n, r (n + 1) ^ p = r n := by
  have hstep : ∀ z : QBar, ∃ w : QBar, w ^ p = z := fun z => by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ p - C z : Polynomial QBar) (by
      rw [degree_X_pow_sub_C hp.out.pos z]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
    exact ⟨w, sub_eq_zero.mp (by simpa using hw)⟩
  let r : ℕ → QBar := Nat.rec a fun _ prev => (hstep prev).choose
  exact ⟨r, rfl, fun n => (hstep (r n)).choose_spec⟩

/-- Lift a compatible sequence `u : ∀ n, ZMod (p^n)` to a unique `z : ℤ_[p]` with
`toZModPow n z = u n` for every `n`. -/
private lemma padicInt_of_compat {p : ℕ} [hp : Fact p.Prime]
    (u : ∀ n : ℕ, ZMod (p ^ n))
    (hcompat : ∀ n : ℕ, ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
      (u (n + 1)) = u n) :
    ∃ z : ℤ_[p], ∀ n : ℕ, PadicInt.toZModPow n z = u n := by
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n),
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (u n) = u m := by
    intro m n h
    induction h with
    | refl => simp
    | @step k hmk ih =>
      rw [← ih, ← hcompat k, ← RingHom.comp_apply, ZMod.castHom_comp]
  let seq : ℕ → ℤ_[p] := fun n => ((u n).val : ℤ_[p])
  have hmod : ∀ m n, m ≤ n → PadicInt.toZModPow m (seq n) = u m := by
    intro m n hmn
    simp only [seq, map_natCast]
    have := hcompat_le hmn
    rw [← this, ZMod.castHom_apply, ZMod.cast_eq_val]
  have hcau : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hp1 : (1 : ℝ) / p < 1 := (div_lt_one (Nat.cast_pos.mpr hp.out.pos)).mpr
      (Nat.one_lt_cast.mpr hp.out.one_lt)
    obtain ⟨N, hN⟩ := ((tendsto_order.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1)).2 ε hε).exists
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hdvd : (p : ℤ_[p]) ^ N ∣ seq m - seq n := by
      rw [← toZModPow_eq_zero_iff, map_sub, hmod N m hm, hmod N n hn, sub_self]
    obtain ⟨c, hc⟩ := hdvd
    have hle : ‖seq m - seq n‖ ≤ ((1 : ℝ) / p) ^ N := by
      rw [hc, norm_mul, norm_pow, PadicInt.norm_p]
      simpa [one_div] using mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
    exact lt_of_le_of_lt hle hN
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨z, fun n => ?_⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hz (((p : ℝ)⁻¹) ^ n)
    (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.out.pos)) n)
  let m := max M n
  have hm2 : n ≤ m := le_max_right M n
  have hm1 := hM m (le_max_left M n)
  rw [dist_comm, dist_eq_norm] at hm1
  have hdvd : (p : ℤ_[p]) ^ n ∣ z - seq m := by
    have haux : ∀ (k : ℕ) (w : ℤ_[p]), ‖w‖ < ((p : ℝ)⁻¹) ^ k → (p : ℤ_[p]) ^ k ∣ w := by
      intro k; induction k with
      | zero => intro w _; simp
      | succ k ih =>
        intro w hw
        have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw
          (pow_le_one₀ (by positivity)
            (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.out.one_le)))
        obtain ⟨c, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd w).mp hw1
        rw [norm_mul, PadicInt.norm_p, pow_succ'] at hw
        have hc : ‖c‖ < (p : ℝ)⁻¹ ^ k :=
          lt_of_mul_lt_mul_left hw (inv_nonneg.mpr (Nat.cast_nonneg p))
        rw [pow_succ']; exact mul_dvd_mul_left (p : ℤ_[p]) (ih c hc)
    exact haux n (z - seq m) hm1
  have h0 : PadicInt.toZModPow n (z - seq m) = 0 :=
    (toZModPow_eq_zero_iff n _).mpr hdvd
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, hmod n m hm2]

private lemma padicInt_ext_toZModPow {p : ℕ} [hp : Fact p.Prime] {x y : ℤ_[p]}
    (h : ∀ n, PadicInt.toZModPow n x = PadicInt.toZModPow n y) : x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1)).2 ε hε).exists
  have hdvd : (p : ℤ_[p]) ^ n ∣ x - y :=
    (toZModPow_eq_zero_iff n _).mp (by rw [map_sub, h n, sub_self])
  obtain ⟨c, hc⟩ := hdvd
  have hle : ‖x - y‖ ≤ (p : ℝ)⁻¹ ^ n := by
    rw [hc, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
  linarith

private lemma gal_stabilizer_isOpen (z : QBar) :
    IsOpen {g : GalQ | g z = z} := by
  let K : IntermediateField ℚ QBar := IntermediateField.adjoin ℚ {z}
  have halg : Algebra.IsAlgebraic ℚ QBar := AlgebraicClosure.isAlgebraic ℚ
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (halg.1 z).isIntegral
  have hopen : IsOpen (K.fixingSubgroup : Set GalQ) :=
    K.fixingSubgroup_isOpen
  have hsub : (K.fixingSubgroup : Set GalQ) = {g : GalQ | g z = z} := by
    ext g
    refine ⟨fun hg => hg ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩,
      fun (hg : g z = z) ⟨x, hx⟩ => ?_⟩
    have hle : K.toSubalgebra ≤ AlgHom.equalizer g.toAlgHom (AlgHom.id ℚ QBar) := by
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (halg.1 z)]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hg)
    exact hle hx
  rwa [← hsub]

private lemma continuous_to_padicInt_of_toZModPow {p : ℕ} [hp : Fact p.Prime]
    (f : GalQ → ℤ_[p])
    (hopen : ∀ n : ℕ, ∀ g₀ : GalQ,
      ∃ U : Set GalQ, IsOpen U ∧ g₀ ∈ U ∧
        ∀ g ∈ U, PadicInt.toZModPow n (f g) = PadicInt.toZModPow n (f g₀)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp1)).2 ε hε).exists
  obtain ⟨U, hUo, hg₀U, hUeq⟩ := hopen n g₀
  refine Filter.mem_of_superset (hUo.mem_nhds hg₀U) fun g hg => ?_
  change f g ∈ Metric.ball (f g₀) ε
  rw [Metric.mem_ball, dist_eq_norm]
  have hdvd : (p : ℤ_[p]) ^ n ∣ f g - f g₀ :=
    (toZModPow_eq_zero_iff n _).mp (by rw [map_sub, hUeq g hg, sub_self])
  obtain ⟨c, hc⟩ := hdvd
  have hle : ‖f g - f g₀‖ ≤ (p : ℝ)⁻¹ ^ n := by
    rw [hc, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
  exact lt_of_le_of_lt hle hn

/-- The continuous `p`-adic cyclotomic character `χ_p : Gal(ℚ̄/ℚ) →* ℤ_[p]ˣ` associated to
a compatible system `ζ` of primitive `p^n`-th roots of unity. -/
private lemma exists_cyclotomic_char (p : ℕ) [hp : Fact p.Prime]
    (ζ : ℕ → QBar) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (hζ_pow : ∀ n, ζ (n + 1) ^ p = ζ n) :
    ∃ χ : GalQ →* ℤ_[p]ˣ,
      Continuous (fun g => (χ g : ℤ_[p])) ∧
      ∀ (g : GalQ) (n : ℕ), g (ζ n) = ζ n ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val := by
  have hex_mod : ∀ (g : GalQ) (n : ℕ), ∃! u : ZMod (p ^ n), g (ζ n) = ζ n ^ u.val := by
    intro g n
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have h1 : (g (ζ n)) ^ (p ^ n) = 1 := by rw [← map_pow, (hζ n).pow_eq_one, map_one]
    obtain ⟨k, hklt, hkeq⟩ : ∃ k < p ^ n, ζ n ^ k = g (ζ n) := by
      obtain ⟨k, hklt, hk⟩ := (hζ n).eq_pow_of_pow_eq_one h1
      exact ⟨k, hklt, hk⟩
    refine ⟨(k : ZMod (p ^ n)), by dsimp only; rw [ZMod.val_cast_of_lt hklt, hkeq], fun u hu => ?_⟩
    have heq : ζ n ^ u.val = ζ n ^ k := by rw [← hu, hkeq]
    have hcong := (hζ n).pow_inj (ZMod.val_lt u) hklt heq
    rw [← ZMod.natCast_zmod_val u, hcong]
  have hcompat : ∀ g n,
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))
        (hex_mod g (n + 1)).choose = (hex_mod g n).choose := by
    intro g n
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    apply (hex_mod g n).choose_spec.2
    let u := (hex_mod g (n + 1)).choose
    have hu : g (ζ (n + 1)) = ζ (n + 1) ^ u.val := (hex_mod g (n + 1)).choose_spec.1
    have hgn : g (ζ n) = ζ n ^ u.val := by
      rw [← hζ_pow n, map_pow, hu, ← pow_mul, mul_comm, pow_mul, hζ_pow n]
    rw [hgn, ZMod.castHom_apply, ZMod.cast_eq_val]
    have : u.val = p ^ n * (u.val / p ^ n) + (u.val : ZMod (p ^ n)).val := by
      rw [ZMod.val_natCast]; exact (Nat.div_add_mod u.val (p ^ n)).symm
    conv_lhs => rw [this]
    rw [pow_add, pow_mul, (hζ n).pow_eq_one, one_pow, one_mul]
  let χval : GalQ → ℤ_[p] := fun g =>
    (padicInt_of_compat (fun n => (hex_mod g n).choose) (hcompat g)).choose
  have hχmod : ∀ g n, PadicInt.toZModPow n (χval g) = (hex_mod g n).choose :=
    fun g n => (padicInt_of_compat _ (hcompat g)).choose_spec n
  have hχspec : ∀ g n, g (ζ n) = ζ n ^ (PadicInt.toZModPow n (χval g)).val :=
    fun g n => by rw [hχmod]; exact (hex_mod g n).choose_spec.1
  have hχ1 : χval 1 = 1 := padicInt_ext_toZModPow fun n => by
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    rw [hχmod, map_one]
    symm; apply (hex_mod 1 n).choose_spec.2
    by_cases hn : n = 0
    · subst hn; have h0 : ζ 0 = 1 := by simpa using (hζ 0).pow_eq_one
      simp [h0]
    · have hgt : 1 < p ^ n := one_lt_pow₀ hp.out.one_lt hn
      have : Fact (1 < p ^ n) := ⟨hgt⟩
      simp [ZMod.val_one]
  have hχmul : ∀ g₁ g₂, χval (g₁ * g₂) = χval g₁ * χval g₂ := fun g₁ g₂ =>
    padicInt_ext_toZModPow fun n => by
      have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
      rw [hχmod, map_mul]
      symm; apply (hex_mod (g₁ * g₂) n).choose_spec.2
      change g₁ (g₂ (ζ n)) = _
      rw [hχspec g₂ n, map_pow, hχspec g₁ n, ← pow_mul]
      have hmod : (PadicInt.toZModPow n (χval g₁)).val * (PadicInt.toZModPow n (χval g₂)).val =
          p ^ n * ((PadicInt.toZModPow n (χval g₁)).val *
            (PadicInt.toZModPow n (χval g₂)).val / p ^ n) +
          (PadicInt.toZModPow n (χval g₁) * PadicInt.toZModPow n (χval g₂)).val := by
        rw [ZMod.val_mul]; exact (Nat.div_add_mod _ _).symm
      rw [hmod, pow_add, pow_mul, (hζ n).pow_eq_one, one_pow, one_mul]
  let χ : GalQ →* ℤ_[p]ˣ :=
    { toFun := fun g => ⟨χval g, χval g⁻¹,
        by rw [← hχmul, mul_inv_cancel, hχ1], by rw [← hχmul, inv_mul_cancel, hχ1]⟩
      map_one' := Units.ext hχ1
      map_mul' := fun g₁ g₂ => Units.ext (hχmul g₁ g₂) }
  refine ⟨χ, continuous_to_padicInt_of_toZModPow χval fun n g₀ => ?_, hχspec⟩
  refine ⟨(fun g : GalQ => g * g₀⁻¹) ⁻¹' {h | h (ζ n) = ζ n}, ?_, ?_, fun g hg => ?_⟩
  · have hmul : Continuous (fun g : GalQ => g * g₀⁻¹) := continuous_id.mul continuous_const
    exact (gal_stabilizer_isOpen (ζ n)).preimage hmul
  · simp
  · have hgz : g (ζ n) = g₀ (ζ n) := by
      have : g (g₀⁻¹ (ζ n)) = ζ n := hg
      have := congrArg g (show g₀⁻¹ (g₀ (ζ n)) = ζ n by simp)
      have hfix : (g * g₀⁻¹) (ζ n) = ζ n := hg
      calc g (ζ n) = (g * g₀⁻¹) (g₀ (ζ n)) := by simp [AlgEquiv.mul_apply]
        _ = g₀ (ζ n) := by rw [hχspec g₀ n, map_pow, hfix]
    rw [hχmod]
    exact ((hex_mod g n).choose_spec.2 _ (hgz.trans (hχspec g₀ n))).symm

/-! ### Section 8: Corestricted Kummer `1`-cocycles and unramifiedness in `ℚ(ζ_{p^N})` -/

/-- Kummer `1`-cocycle `b : G_F → ℤ_[p]` of an element `α ∈ Fˣ` (`α ≠ 0`). -/
private lemma kummer_cocycle {p : ℕ} [hp : Fact p.Prime]
    (ζ : ℕ → QBar) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (hζ_pow : ∀ n, ζ (n + 1) ^ p = ζ n)
    (χ : GalQ →* ℤ_[p]ˣ)
    (hχ : ∀ g n, g (ζ n) = ζ n ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val)
    (α : QBar) (hα : α ≠ 0)
    (r : ℕ → QBar) (hr0 : r 0 = α) (hr_pow : ∀ n, r (n + 1) ^ p = r n) :
    ∃ b : GalQ → ℤ_[p],
      (∀ n g₀, g₀ α = α → ∃ U : Set GalQ, IsOpen U ∧ g₀ ∈ U ∧
        ∀ g ∈ U, g α = α → PadicInt.toZModPow n (b g) = PadicInt.toZModPow n (b g₀)) ∧
      (∀ h n, h α = α → h (r n) = r n * ζ n ^ (PadicInt.toZModPow n (b h)).val) ∧
      (∀ h₁ h₂, h₁ α = α → h₂ α = α → b (h₁ * h₂) = b h₁ + (χ h₁ : ℤ_[p]) * b h₂) := by
  have hr_pown : ∀ n, r n ^ (p ^ n) = α := fun n => by
    induction n with
    | zero => simpa using hr0
    | succ n ih => rw [pow_succ', pow_mul, hr_pow n, ih]
  have hr_ne : ∀ n, r n ≠ 0 := fun n h0 =>
    hα (by rw [← hr_pown n, h0, zero_pow (pow_ne_zero n hp.out.ne_zero)])
  have hex : ∀ (h : GalQ), h α = α → ∀ n, ∃! u : ZMod (p ^ n), h (r n) = r n * ζ n ^ u.val := by
    intro h hh n
    have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
    have hq : (h (r n) / r n) ^ (p ^ n) = 1 := by
      rw [div_pow, ← map_pow, hr_pown n, hh, div_self hα]
    obtain ⟨k, _, hk⟩ := (hζ n).eq_pow_of_pow_eq_one hq
    let u : ZMod (p ^ n) := (k : ZMod (p ^ n))
    have hu : ζ n ^ u.val = h (r n) / r n := by
      rw [← hk, ZMod.val_natCast]
      conv_rhs => rw [← Nat.div_add_mod k (p ^ n)]
      rw [pow_add, pow_mul, (hζ n).pow_eq_one, one_pow, one_mul]
    refine ⟨u, by dsimp only; rw [hu, mul_comm, div_mul_cancel₀ _ (hr_ne n)], fun v hv => ?_⟩
    have hv' : ζ n ^ v.val = ζ n ^ u.val := by
      rw [hu, eq_div_iff (hr_ne n), mul_comm]; exact hv.symm
    have hcong := (hζ n).pow_inj (ZMod.val_lt v) (ZMod.val_lt u) hv'
    rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val u, hcong]
  have hcompat : ∀ h (hh : h α = α) n,
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (hex h hh (n + 1)).choose =
        (hex h hh n).choose := by
    intro h hh n
    apply (hex h hh n).choose_spec.2
    let u := (hex h hh (n + 1)).choose
    have hu : h (r (n + 1)) = r (n + 1) * ζ (n + 1) ^ u.val := (hex h hh (n + 1)).choose_spec.1
    have hhn : h (r n) = r n * ζ n ^ u.val := by
      rw [← hr_pow n, map_pow, hu, mul_pow, hr_pow n, ← pow_mul, mul_comm u.val p, pow_mul,
        hζ_pow n]
    rw [hhn, ZMod.castHom_apply, ZMod.cast_eq_val]
    congr 1
    conv_lhs => rw [← Nat.div_add_mod u.val (p ^ n)]
    rw [pow_add, pow_mul, (hζ n).pow_eq_one, one_pow, one_mul, ZMod.val_natCast]
  classical
  let b : GalQ → ℤ_[p] := fun h =>
    if hh : h α = α then
      (padicInt_of_compat (fun n => (hex h hh n).choose) (hcompat h hh)).choose
    else 0
  have hbmod : ∀ h (hh : h α = α) n, PadicInt.toZModPow n (b h) = (hex h hh n).choose := by
    intro h hh n; simp only [b, dif_pos hh]; exact (padicInt_of_compat _ (hcompat h hh)).choose_spec n
  have hbspec : ∀ h n, h α = α → h (r n) = r n * ζ n ^ (PadicInt.toZModPow n (b h)).val :=
    fun h n hh => by rw [hbmod h hh n]; exact (hex h hh n).choose_spec.1
  refine ⟨b, fun n g₀ hg₀ => ?_, hbspec, fun h₁ h₂ hh₁ hh₂ => ?_⟩
  · let S : Set GalQ := {k | k (r n) = r n}
    have hSo : IsOpen S := gal_stabilizer_isOpen (r n)
    refine ⟨(fun g : GalQ => g₀⁻¹ * g) ⁻¹' S,
      hSo.preimage (continuous_const.mul continuous_id), by simp [S], fun g hg hgα => ?_⟩
    have hgr : g (r n) = g₀ (r n) := by
      have : g₀⁻¹ (g (r n)) = r n := hg
      have := congrArg g₀ this; simpa using this
    rw [hbmod g hgα n]
    exact ((hex g hgα n).choose_spec.2 _ (hgr.trans (hbspec g₀ n hg₀))).symm
  · refine padicInt_ext_toZModPow fun n => ?_
    have hh12 : (h₁ * h₂) α = α := by change h₁ (h₂ α) = α; rw [hh₂, hh₁]
    rw [hbmod _ hh12 n, map_add, map_mul]
    symm; apply (hex _ hh12 n).choose_spec.2
    change h₁ (h₂ (r n)) = _
    rw [hbspec h₂ n hh₂, map_mul, map_pow, hbspec h₁ n hh₁, hχ h₁ n, mul_assoc, ← pow_mul,
      ← pow_add]
    congr 1
    let v := PadicInt.toZModPow n (b h₁) +
      PadicInt.toZModPow n (χ h₁ : ℤ_[p]) * PadicInt.toZModPow n (b h₂)
    let m := (PadicInt.toZModPow n (b h₁)).val +
      (PadicInt.toZModPow n (χ h₁ : ℤ_[p])).val * (PadicInt.toZModPow n (b h₂)).val
    have hmv : v.val = m % p ^ n := by
      have : (m : ZMod (p ^ n)) = v := by simp [m, v]
      rw [← this, ZMod.val_natCast]
    change ζ n ^ m = ζ n ^ v.val
    conv_lhs => rw [← Nat.div_add_mod m (p ^ n)]
    rw [pow_add, pow_mul, (hζ n).pow_eq_one, one_pow, one_mul, hmv]

private lemma ideal_mul_left_cancel {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J K : Ideal R} (hI : I ≠ ⊥) (h : I * J = I * K) : J = K := by
  have h1 : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hI
  have h2 : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) * J = I * K := by
    rw [← FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coeIdeal_mul, h]
  exact FractionalIdeal.coeIdeal_injective (mul_left_cancel₀ h1 h2)

private lemma exists_exact_ideal_exp {R : Type*} [CommRing R] [IsDedekindDomain R]
    (𝔏 : Ideal R) (h𝔏 : 𝔏.IsMaximal) {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ e : ℕ, ∃ J : Ideal R, I = 𝔏 ^ e * J ∧ ¬ (J ≤ 𝔏) := by
  have hwf : WellFounded (fun A B : Ideal R => B < A) :=
    (isNoetherian_iff.mp (inferInstance : IsNoetherian R R))
  refine hwf.induction (C := fun A => A ≠ ⊥ → ∃ e J, A = 𝔏 ^ e * J ∧ ¬ (J ≤ 𝔏))
    I (fun A ih hA => ?_) hI
  by_cases hle : A ≤ 𝔏
  · obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr hle
    have hB0 : B ≠ ⊥ := fun hb => hA (by rw [hB, hb, Submodule.mul_bot])
    have hlt : A < B := lt_of_le_of_ne (hB.symm ▸ Ideal.mul_le_right) fun heq => by
      have hmul : B * 𝔏 = B * ⊤ := by
        rw [mul_comm B 𝔏, ← hB, heq, Ideal.mul_top]
      exact h𝔏.ne_top (ideal_mul_left_cancel hB0 hmul)
    obtain ⟨e, J, hBJ, hJn⟩ := ih B hlt hB0
    exact ⟨e + 1, J, by rw [hB, hBJ, pow_succ', mul_assoc], hJn⟩
  · exact ⟨0, A, by simp, hle⟩

/-- Elementary Vandermonde/root factorization: if `z` is a primitive `m`-th root of unity (`m > 0`)
in a domain `K`, then `X ^ m - 1 = ∏ a ∈ Finset.range m, (X - C (z ^ a))`. -/
private lemma X_pow_sub_one_eq_prod {K : Type*} [Field K] {z : K} {m : ℕ}
    (hm : 0 < m) (hz : IsPrimitiveRoot z m) :
    (X ^ m - 1 : Polynomial K) = ∏ a ∈ Finset.range m, (X - C (z ^ a)) := by
  classical
  let P : Polynomial K := X ^ m - 1
  let Q : Polynomial K := ∏ a ∈ Finset.range m, (X - C (z ^ a))
  have hPm : P.Monic := monic_X_pow_sub_C 1 hm.ne'
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have hdegP : P.natDegree = m := natDegree_X_pow_sub_C
  have hdegQ : Q.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C _]
    trans ∑ _a ∈ Finset.range m, 1
    · exact Finset.sum_congr rfl fun a _ => natDegree_X_sub_C (z ^ a)
    · simp
  have hdvd : Q ∣ P := by
    have haux : ∀ S : Finset ℕ, S ⊆ Finset.range m →
        (∏ a ∈ S, (X - C (z ^ a))) ∣ P := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a S ha ih =>
        intro hS
        have ha_lt : a < m := Finset.mem_range.mp (hS (Finset.mem_insert_self a S))
        have hS' : S ⊆ Finset.range m := fun b hb => hS (Finset.mem_insert_of_mem hb)
        obtain ⟨R, hR⟩ := ih hS'
        have hev0 : P.eval (z ^ a) = 0 := by
          simp only [P, eval_sub, eval_pow, eval_X, eval_one]
          rw [← pow_mul, mul_comm a m, pow_mul, hz.pow_eq_one, one_pow, sub_self]
        have hprod_ne : (∏ b ∈ S, (z ^ a - z ^ b)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr fun heq =>
            ha (hz.pow_inj ha_lt (Finset.mem_range.mp (hS' hb)) heq ▸ hb)
        rw [hR, eval_mul, eval_prod] at hev0
        have hev' : (∏ b ∈ S, (z ^ a - z ^ b)) * R.eval (z ^ a) = 0 := by
          simpa only [eval_sub, eval_X, eval_C] using hev0
        have hR0 : R.eval (z ^ a) = 0 := (mul_eq_zero.mp hev').resolve_left hprod_ne
        obtain ⟨R', hR'⟩ := dvd_iff_isRoot.mpr hR0
        refine ⟨R', ?_⟩
        rw [hR, hR', Finset.prod_insert ha]; ring
    exact haux (Finset.range m) (Finset.Subset.refl _)
  obtain ⟨U, hU⟩ := hdvd
  have hU0 : U ≠ 0 := fun h0 => hPm.ne_zero (by rw [hU, h0, mul_zero])
  have hUm : U.Monic := by
    have h1 : (Q * U).leadingCoeff = 1 := hU ▸ hPm.leadingCoeff
    rwa [leadingCoeff_mul, hQm.leadingCoeff, one_mul] at h1
  have hdegU : U.natDegree = 0 := by
    have := natDegree_mul hQm.ne_zero hU0
    rw [← hU, hdegP, hdegQ] at this; omega
  have hU1 : U = 1 := by
    rw [eq_C_of_natDegree_eq_zero hdegU]
    have hc : U.coeff 0 = 1 := by
      have := hUm.leadingCoeff; rwa [leadingCoeff, hdegU] at this
    rw [hc, map_one]
  change P = Q
  rw [hU, hU1, mul_one]

/-- Unramifiedness of primes `ℓ ≠ p` in `E = ℚ(ζ_{p^N}) ⊂ ℚ̄`: for any maximal ideal `𝔓` of `𝒪_E`
containing `ℓ`, we have `(ℓ : 𝒪_E) ∉ 𝔓 ^ 2`. -/
private lemma prime_not_mem_sq_in_cyclotomic {p N ℓ : ℕ} [hp : Fact p.Prime]
    (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    {zQ : QBar} (hzQ : IsPrimitiveRoot zQ (p ^ N))
    {E : IntermediateField ℚ QBar} (hE : E = IntermediateField.adjoin ℚ {zQ})
    [NumberField E]
    (𝔓 : Ideal (NumberField.RingOfIntegers E)) [h𝔓 : 𝔓.IsMaximal] :
    (ℓ : NumberField.RingOfIntegers E) ∉ 𝔓 ^ 2 := by
  intro hℓ2
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ1 : (ℓ : NumberField.RingOfIntegers E) ∈ 𝔓 :=
    (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) hℓ2
  let zE : E := ⟨zQ, hE ▸ IntermediateField.mem_adjoin_simple_self ℚ zQ⟩
  have hzE : IsPrimitiveRoot zE (p ^ N) := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨Subtype.ext (by change zQ ^ p ^ N = 1; exact hzQ.pow_eq_one),
      fun l hl => hzQ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  let z : NumberField.RingOfIntegers E := ⟨zE, hzE.isIntegral (pow_pos hp.out.pos N)⟩
  have hzp : IsPrimitiveRoot z (p ^ N) := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨Subtype.ext (Subtype.ext (show zQ ^ p ^ N = 1 from hzQ.pow_eq_one)),
      fun l hl => hzE.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  -- `E / ℚ` is Galois (normal since splitting field of `X^(p^N) - 1`, separable in char 0).
  have hadjA : Algebra.adjoin ℚ ({zE} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hyQ : (y : QBar) ∈ Algebra.adjoin ℚ ({zQ} : Set QBar) := by
      have hyE : (y : QBar) ∈ IntermediateField.adjoin ℚ ({zQ} : Set QBar) := hE ▸ y.2
      have hsub := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        ((AlgebraicClosure.isAlgebraic ℚ).1 zQ)
      exact hsub ▸ hyE
    have hmapA : Subalgebra.map E.val (Algebra.adjoin ℚ ({zE} : Set E)) =
        Algebra.adjoin ℚ ({zQ} : Set QBar) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    obtain ⟨u, hu, huy⟩ := hmapA.symm ▸ hyQ
    exact (show u = y from Subtype.ext huy) ▸ hu
  have hadjE : IntermediateField.adjoin ℚ ({zE} : Set E) = ⊤ :=
    eq_top_iff.mpr fun y _ => by
      change y ∈ (IntermediateField.adjoin ℚ ({zE} : Set E)).toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic zE), hadjA]
      trivial
  have hEgal : IsGalois ℚ E := by
    have hsp : Polynomial.IsSplittingField ℚ E (X ^ (p ^ N) - 1 : Polynomial ℚ) :=
      { splits' := by
          have hmap : Polynomial.map (algebraMap ℚ E) (X ^ (p ^ N) - 1 : Polynomial ℚ) =
              ∏ a ∈ Finset.range (p ^ N), (X - C (zE ^ a)) := by
            simpa using X_pow_sub_one_eq_prod (pow_pos hp.out.pos N) hzE
          rw [hmap]
          exact Polynomial.Splits.prod fun a _ => Polynomial.Splits.X_sub_C _
        adjoin_rootSet' := by
          rw [eq_top_iff]
          intro x _
          refine Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ?_)
            (hadjA.symm ▸ Algebra.mem_top)
          rw [Polynomial.mem_rootSet]
          exact ⟨X_pow_sub_C_ne_zero (pow_pos hp.out.pos N) (1 : ℚ),
            by simp [hzE.pow_eq_one]⟩ }
    have : Normal ℚ E := Normal.of_isSplittingField (X ^ (p ^ N) - 1 : Polynomial ℚ)
    exact IsGalois.mk
  -- Lagrange interpolation shows `(p ^ N : 𝒪_E) * π₀ ∈ range (aeval z)` for every `π₀ ∈ 𝒪_E`!
  have hlagrange : ∀ π₀ : NumberField.RingOfIntegers E,
      ∃ P : Polynomial ℤ, aeval z P = ((p ^ N : ℕ) : NumberField.RingOfIntegers E) * π₀ := by
    intro π₀
    let cE : ℕ → E := fun j =>
      ∑ σ : E ≃ₐ[ℚ] E, σ (π₀ : E) * (σ zE) ^ (p ^ N - j)
    have hcZ : ∀ j < p ^ N, ∃ m : ℤ, (m : E) = cE j := by
      intro j _
      have hfix : ∀ τ : E ≃ₐ[ℚ] E, τ (cE j) = cE j := fun τ => by
        simp only [cE, map_sum, map_mul, map_pow]
        exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl
      have hmemQ : cE j ∈ (⊥ : IntermediateField ℚ E) := by
        rw [← IsGalois.fixedField_top (F := ℚ) (E := E)]
        exact fun ⟨τ, _⟩ => hfix τ
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmemQ
      have hintE : IsIntegral ℤ (cE j) :=
        IsIntegral.sum _ fun σ _ => IsIntegral.mul
          (π₀.2.map (σ.toAlgHom.restrictScalars ℤ))
          (IsIntegral.pow (z.2.map (σ.toAlgHom.restrictScalars ℤ)) _)
      have hintQ : IsIntegral ℤ q :=
        isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ E) (algebraMap ℚ E).injective |>.mp
          (show IsIntegral ℤ (algebraMap ℚ E q) from hq.symm ▸ hintE)
      obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
      exact ⟨m, by simpa using hq⟩
    choose mZ hmZ using fun j : Fin (p ^ N) => hcZ j.1 j.2
    let P : Polynomial ℤ := ∑ j : Fin (p ^ N), C (mZ j) * X ^ j.1
    refine ⟨P, Subtype.ext ?_⟩
    let coeOE : NumberField.RingOfIntegers E →+* E :=
      algebraMap (NumberField.RingOfIntegers E) E
    change coeOE (aeval z P) = coeOE (((p ^ N : ℕ) : NumberField.RingOfIntegers E) * π₀)
    have hlhs : coeOE (aeval z P) =
        ∑ σ : E ≃ₐ[ℚ] E, σ (π₀ : E) * σ zE *
          (∑ j ∈ Finset.range (p ^ N), (σ zE) ^ (p ^ N - 1 - j) * zE ^ j) := by
      have hcoe : coeOE (aeval z P) = ∑ j : Fin (p ^ N), cE j.1 * zE ^ j.1 := by
        simp only [P, map_sum, map_mul, map_pow, aeval_C, aeval_X, ← hmZ]
        exact Finset.sum_congr rfl fun j _ => by
          have : coeOE (algebraMap ℤ (NumberField.RingOfIntegers E) (mZ j)) = (mZ j : E) := by
            simp [coeOE]
          rw [this]; rfl
      change coeOE (aeval z P) = _
      rw [hcoe]
      simp only [cE, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.1 < p ^ N := j.2
      have hexp : σ zE * (σ zE) ^ (p ^ N - 1 - j.1) = (σ zE) ^ (p ^ N - j.1) := by
        rw [← pow_succ', show p ^ N - 1 - j.1 + 1 = p ^ N - j.1 by omega]
      calc σ (π₀ : E) * (σ zE) ^ (p ^ N - j.1) * zE ^ j.1
          = σ (π₀ : E) * (σ zE * (σ zE) ^ (p ^ N - 1 - j.1)) * zE ^ j.1 := by rw [hexp]
        _ = σ (π₀ : E) * σ zE * ((σ zE) ^ (p ^ N - 1 - j.1) * zE ^ j.1) := by ring
    rw [hlhs]
    classical
    have hterm : ∀ σ : E ≃ₐ[ℚ] E,
        σ (π₀ : E) * σ zE *
          (∑ j ∈ Finset.range (p ^ N), (σ zE) ^ (p ^ N - 1 - j) * zE ^ j) =
        if σ = 1 then ((p ^ N : ℕ) : E) * (π₀ : E) else 0 := by
      intro σ
      by_cases hσ : σ = 1
      · subst hσ; rw [if_pos rfl]
        have hsum : ∑ j ∈ Finset.range (p ^ N), zE ^ (p ^ N - 1 - j) * zE ^ j =
            ((p ^ N : ℕ) : E) * zE ^ (p ^ N - 1) := by
          trans ∑ _j ∈ Finset.range (p ^ N), zE ^ (p ^ N - 1)
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [← pow_add, Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)]
          · simp
        simp only [AlgEquiv.one_apply, hsum]
        calc (π₀ : E) * zE * ((p ^ N : ℕ) * zE ^ (p ^ N - 1))
            = (p ^ N : ℕ) * (π₀ : E) * (zE * zE ^ (p ^ N - 1)) := by ring
          _ = (p ^ N : ℕ) * (π₀ : E) := by
              rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp.out.pos N), hzE.pow_eq_one, mul_one]
      · rw [if_neg hσ]
        have hne : zE ≠ σ zE := fun heq => hσ (AlgEquiv.ext fun y =>
          (Algebra.adjoin_le (show ({zE} : Set E) ⊆ AlgHom.equalizer σ.toAlgHom (AlgHom.id ℚ E) from
            Set.singleton_subset_iff.mpr heq.symm)) (hadjA.symm ▸ Algebra.mem_top))
        have hgeom : (zE - σ zE) *
            (∑ j ∈ Finset.range (p ^ N), (σ zE) ^ (p ^ N - 1 - j) * zE ^ j) = 0 := by
          have hg := geom_sum₂_mul zE (σ zE) (p ^ N)
          have hcomm : (∑ j ∈ Finset.range (p ^ N), zE ^ j * (σ zE) ^ (p ^ N - 1 - j)) =
              ∑ j ∈ Finset.range (p ^ N), (σ zE) ^ (p ^ N - 1 - j) * zE ^ j :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [mul_comm, ← hcomm, hg, hzE.pow_eq_one, ← map_pow, hzE.pow_eq_one, map_one, sub_self]
        have h0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
        rw [h0, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, map_mul, map_natCast]
    rfl
  have h𝔓0 : 𝔓 ≠ ⊥ := fun hb =>
    hℓ.ne_zero (Nat.cast_eq_zero.mp (congrArg (fun x : NumberField.RingOfIntegers E => (x : E))
      (Ideal.mem_bot.mp (hb ▸ hℓ1))))
  have hneq : ¬ (𝔓 ≤ 𝔓 ^ 2) := fun hle => by
    have heq : 𝔓 * 𝔓 = 𝔓 * ⊤ := by
      rw [← sq, Ideal.mul_top]; exact le_antisymm (Ideal.pow_le_self (by norm_num)) hle
    exact h𝔓.ne_top (ideal_mul_left_cancel h𝔓0 heq)
  obtain ⟨π₀, hπ₀1, hπ₀2⟩ : ∃ π₀ ∈ 𝔓, π₀ ∉ 𝔓 ^ 2 := Set.not_subset.mp hneq
  let π : NumberField.RingOfIntegers E := ((p ^ N : ℕ) : NumberField.RingOfIntegers E) * π₀
  have hpN_nmem : ((p ^ N : ℕ) : NumberField.RingOfIntegers E) ∉ 𝔓 := fun hm => by
    rw [Nat.cast_pow] at hm
    have hpm : (p : NumberField.RingOfIntegers E) ∈ 𝔓 := h𝔓.isPrime.mem_of_pow_mem N hm
    obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (ℓ : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ((hp.out.coprime_iff_not_dvd).mpr fun hd =>
        hℓp ((hℓ.eq_one_or_self_of_dvd p hd).resolve_left hp.out.ne_one).symm)
    have h1 : (1 : NumberField.RingOfIntegers E) ∈ 𝔓 := by
      have := 𝔓.add_mem (𝔓.mul_mem_left (u : NumberField.RingOfIntegers E) hpm)
        (𝔓.mul_mem_left (v : NumberField.RingOfIntegers E) hℓ1)
      have heq : (u : NumberField.RingOfIntegers E) * p + v * ℓ = 1 := by exact_mod_cast huv
      rwa [heq] at this
    exact h𝔓.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hπ1 : π ∈ 𝔓 := 𝔓.mul_mem_left _ hπ₀1
  have hπ2 : π ∉ 𝔓 ^ 2 := fun hm => by
    have hsup1 : Ideal.span {((p ^ N : ℕ) : NumberField.RingOfIntegers E)} ⊔ 𝔓 = ⊤ := by
      by_contra hne
      have heq := h𝔓.eq_of_le hne le_sup_right
      exact hpN_nmem (heq.symm ▸ (le_sup_left : Ideal.span {_} ≤ _)
        (Ideal.subset_span (Set.mem_singleton _)))
    have hcop : IsCoprime (Ideal.span {((p ^ N : ℕ) : NumberField.RingOfIntegers E)}) (𝔓 ^ 2) :=
      (Ideal.isCoprime_iff_sup_eq.mpr hsup1).pow_right
    obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hcop
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have : π₀ = c * π + π₀ * y := by
      calc π₀ = π₀ * (c * (p ^ N : ℕ) + y) := by rw [hxy, mul_one]
        _ = c * π + π₀ * y := by dsimp [π]; ring
    exact hπ₀2 (this ▸ (𝔓 ^ 2).add_mem ((𝔓 ^ 2).mul_mem_left c hm) ((𝔓 ^ 2).mul_mem_left _ hy))
  obtain ⟨P, hP⟩ := hlagrange π₀
  let red : Polynomial ℤ →+* Polynomial (ZMod ℓ) :=
    Polynomial.mapRingHom (Int.castRingHom (ZMod ℓ))
  have hred_surj : Function.Surjective red :=
    Polynomial.map_surjective _ ZMod.intCast_surjective
  let F : Polynomial ℤ := X ^ (p ^ N) - 1
  have hFz : aeval z F = 0 := by simp [F, hzp.pow_eq_one]
  have hpN_ne : ((p ^ N : ℕ) : ZMod ℓ) ≠ 0 := by
    rw [Nat.cast_pow]
    refine pow_ne_zero N ?_
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hℓp ((hp.out.eq_one_or_self_of_dvd ℓ hdvd).resolve_left hℓ.ne_one)
  have hF_sep : (red F).Separable := by
    have hrF : red F = X ^ (p ^ N) - 1 := by simp [red, F]
    rw [hrF]
    refine isCoprime_comm.mp ?_
    have hd : (X ^ (p ^ N) - 1 : Polynomial (ZMod ℓ)).derivative =
        C ((p ^ N : ℕ) : ZMod ℓ) * X ^ (p ^ N - 1) := by
      simp [derivative_X_pow]
    rw [hd]
    refine ⟨C ((p ^ N : ℕ) : ZMod ℓ)⁻¹ * X, -1, ?_⟩
    have hexp : X * X ^ (p ^ N - 1) = (X : Polynomial (ZMod ℓ)) ^ (p ^ N) := by
      rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp.out.pos N)]
    calc C ((p ^ N : ℕ) : ZMod ℓ)⁻¹ * X * (C ((p ^ N : ℕ) : ZMod ℓ) * X ^ (p ^ N - 1)) +
          (-1) * (X ^ (p ^ N) - 1)
        = C (((p ^ N : ℕ) : ZMod ℓ)⁻¹ * ((p ^ N : ℕ) : ZMod ℓ)) * (X * X ^ (p ^ N - 1)) -
          (X ^ (p ^ N) - 1) := by simp only [map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hpN_ne, map_one, one_mul, hexp]; ring
  let gbar : Polynomial (ZMod ℓ) := EuclideanDomain.gcd (red P) (red F)
  obtain ⟨hbar, hFgh⟩ := EuclideanDomain.gcd_dvd_right (red P) (red F)
  obtain ⟨qbar, hPgq⟩ := EuclideanDomain.gcd_dvd_left (red P) (red F)
  obtain ⟨abar, bbar, hab⟩ := Polynomial.Separable.isCoprime (hFgh ▸ hF_sep)
  have hbez : gbar = red P * EuclideanDomain.gcdA (red P) (red F) +
      red F * EuclideanDomain.gcdB (red P) (red F) :=
    EuclideanDomain.gcd_eq_gcd_ab (red P) (red F)
  obtain ⟨g, hg⟩ := hred_surj gbar
  obtain ⟨h, hh⟩ := hred_surj hbar
  obtain ⟨q, hq⟩ := hred_surj qbar
  obtain ⟨a, ha⟩ := hred_surj abar
  obtain ⟨b, hb⟩ := hred_surj bbar
  obtain ⟨u, hu⟩ := hred_surj (EuclideanDomain.gcdA (red P) (red F))
  obtain ⟨v, hv⟩ := hred_surj (EuclideanDomain.gcdB (red P) (red F))
  have mem_of_red_eq : ∀ {A B : Polynomial ℤ}, red A = red B →
      ∀ I : Ideal (NumberField.RingOfIntegers E), (ℓ : NumberField.RingOfIntegers E) ∈ I →
      aeval z A - aeval z B ∈ I := by
    intro A B hAB I hℓI
    have hcoeff : ∀ m, (ℓ : ℤ) ∣ (A - B).coeff m := fun m => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrArg (fun Q : Polynomial (ZMod ℓ) => Q.coeff m) hAB
      simp only [red, coe_mapRingHom, coeff_map] at this
      rw [coeff_sub, Int.cast_sub]
      exact sub_eq_zero.mpr this
    rw [← map_sub, Polynomial.aeval_eq_sum_range]
    refine Submodule.sum_mem I fun m _ => ?_
    obtain ⟨c, hc⟩ := hcoeff m
    rw [hc, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
    exact I.mul_mem_right _ hℓI
  have hgz_mem : aeval z g ∈ 𝔓 := by
    have hd := mem_of_red_eq (show red g = red (P * u + F * v) by
      rw [hg, hbez, ← hu, ← hv, map_add, map_mul, map_mul]) 𝔓 hℓ1
    rw [map_add, map_mul, map_mul, hP, hFz, zero_mul, add_zero] at hd
    have hadd := 𝔓.add_mem hd (𝔓.mul_mem_right (aeval z u) hπ1)
    simpa only [π, sub_add_cancel] using hadd
  have hhz_nmem : aeval z h ∉ 𝔓 := fun hhm => by
    have hd := mem_of_red_eq (show red (a * g + b * h) = red 1 by
      rw [map_add, map_mul, map_mul, ha, hg, hb, hh, hab, map_one]) 𝔓 hℓ1
    simp only [map_add, map_mul, map_one] at hd
    have h1m : (1 : NumberField.RingOfIntegers E) ∈ 𝔓 := by
      simpa using 𝔓.sub_mem (𝔓.add_mem (𝔓.mul_mem_left (aeval z a) hgz_mem)
        (𝔓.mul_mem_left (aeval z b) hhm)) hd
    exact h𝔓.ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  have hgh2 : aeval z g * aeval z h ∈ 𝔓 ^ 2 := by
    have hd := mem_of_red_eq (show red F = red (g * h) by rw [hFgh, map_mul, hg, hh]) (𝔓 ^ 2) hℓ2
    rw [hFz, zero_sub, map_mul] at hd
    exact (𝔓 ^ 2).neg_mem_iff.mp hd
  have hg2 : aeval z g ∈ 𝔓 ^ 2 := by
    have hsup2 : Ideal.span {aeval z h} ⊔ 𝔓 = ⊤ := by
      by_contra hne
      have heq := h𝔓.eq_of_le hne le_sup_right
      exact hhz_nmem (heq.symm ▸ (le_sup_left : Ideal.span {_} ≤ _)
        (Ideal.subset_span (Set.mem_singleton _)))
    have hcop2 : IsCoprime (Ideal.span {aeval z h}) (𝔓 ^ 2) :=
      (Ideal.isCoprime_iff_sup_eq.mpr hsup2).pow_right
    obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.mp hcop2
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    have : aeval z g = c * (aeval z g * aeval z h) + aeval z g * y := by
      calc aeval z g = aeval z g * (c * aeval z h + y) := by rw [hxy, mul_one]
        _ = _ := by ring
    exact this ▸ (𝔓 ^ 2).add_mem ((𝔓 ^ 2).mul_mem_left c hgh2) ((𝔓 ^ 2).mul_mem_left _ hy)
  have hd := mem_of_red_eq (show red P = red (g * q) by rw [hPgq, map_mul, hg, hq]) (𝔓 ^ 2) hℓ2
  rw [hP, map_mul] at hd
  have hadd2 := (𝔓 ^ 2).add_mem hd ((𝔓 ^ 2).mul_mem_right (aeval z q) hg2)
  rw [sub_add_cancel] at hadd2
  exact hπ2 hadd2

/-- If `x ∈ 𝒪_F` satisfies `x = y ^ m` in `𝒪_E` (`F ≤ E` number fields), and `𝔏` is a maximal
ideal of `𝒪_F` lying over `ℓ` with `(ℓ : 𝒪_E) ∉ 𝔓 ^ 2` for every maximal ideal `𝔓` of `𝒪_E`, then
`m` divides the exact `𝔏`-exponent `e` in `Ideal.span {x} = 𝔏 ^ e * J` (`¬ J ≤ 𝔏`). -/
private lemma dvd_valuation_of_pow_in_unramified {F E : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (𝔏 : Ideal (NumberField.RingOfIntegers F)) [h𝔏 : 𝔏.IsMaximal]
    {ℓ : ℕ} (hℓ_mem : (ℓ : NumberField.RingOfIntegers F) ∈ 𝔏)
    (hunram : ∀ 𝔓 : Ideal (NumberField.RingOfIntegers E), 𝔓.IsMaximal →
      (ℓ : NumberField.RingOfIntegers E) ∉ 𝔓 ^ 2)
    {x : NumberField.RingOfIntegers F} (hx : x ≠ 0)
    {e : ℕ} {J : Ideal (NumberField.RingOfIntegers F)}
    (hJ : Ideal.span {x} = 𝔏 ^ e * J) (hJnle : ¬ (J ≤ 𝔏))
    {y : NumberField.RingOfIntegers E} {m : ℕ} (hm0 : m ≠ 0)
    (hpow : algebraMap F E (x : F) = (y : E) ^ m) :
    m ∣ e := by
  let ι : NumberField.RingOfIntegers F →+* NumberField.RingOfIntegers E :=
    { toFun := fun a => ⟨algebraMap F E a.1,
        a.2.map (IsScalarTower.toAlgHom ℤ F E)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hι_pow : ι x = y ^ m := Subtype.ext hpow
  let _ : Algebra (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers E) := ι.toAlgebra
  have : Algebra.IsIntegral (NumberField.RingOfIntegers F) (NumberField.RingOfIntegers E) :=
    ⟨fun b => IsIntegral.tower_top (R := ℤ) (NumberField.RingOfIntegers.isIntegral_coe b |>
      fun hb => isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ (NumberField.RingOfIntegers E) E)
        Subtype.val_injective |>.mp hb)⟩
  have hι_inj : Function.Injective ι := fun a b hab =>
    Subtype.ext ((algebraMap F E).injective (congrArg Subtype.val hab))
  have hbot_le : Ideal.comap ι (⊥ : Ideal (NumberField.RingOfIntegers E)) ≤ 𝔏 := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    rw [hι_inj (ha.trans (map_zero ι).symm)]
    exact 𝔏.zero_mem
  obtain ⟨𝔓, h𝔓max, h𝔓over⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral 𝔏 hbot_le
  have h𝔓over' : Ideal.comap ι 𝔓 = 𝔏 := h𝔓over
  have h𝔓0 : 𝔓 ≠ ⊥ := by
    intro hb
    have hℓE : (ℓ : NumberField.RingOfIntegers E) ∈ 𝔓 := by
      have h1 : (ℓ : NumberField.RingOfIntegers F) ∈ Ideal.comap ι 𝔓 := by rwa [h𝔓over']
      simpa [ι] using h1
    rw [hb, Ideal.mem_bot] at hℓE
    have hℓF : (ℓ : NumberField.RingOfIntegers F) = 0 := hι_inj (by simpa [ι] using hℓE)
    have hℓ0 : ℓ ≠ 0 := by rintro rfl; exact hunram 𝔓 h𝔓max (by simp)
    exact hℓ0 (Nat.cast_eq_zero.mp (congrArg Subtype.val hℓF))
  -- Push forward `Ideal.span {x} = 𝔏^e * J` to `𝒪_E`.
  have hmap_x : Ideal.span {ι x} = (Ideal.map ι 𝔏) ^ e * Ideal.map ι J := by
    have := congrArg (Ideal.map ι) hJ
    rwa [Ideal.map_span, Set.image_singleton, Ideal.map_mul, Ideal.map_pow] at this
  have hmap𝔏_le : Ideal.map ι 𝔏 ≤ 𝔓 := Ideal.map_le_iff_le_comap.mpr h𝔓over.symm.le
  obtain ⟨M, hM⟩ := Ideal.dvd_iff_le.mpr hmap𝔏_le
  have hMnle : ¬ (M ≤ 𝔓) := fun hle => by
    have h2 : Ideal.map ι 𝔏 ≤ 𝔓 ^ 2 := by rw [hM, sq]; exact Ideal.mul_mono_right hle
    have hℓmap : (ℓ : NumberField.RingOfIntegers E) ∈ Ideal.map ι 𝔏 := by
      have := Ideal.mem_map_of_mem ι hℓ_mem; simpa [ι] using this
    exact hunram 𝔓 h𝔓max (h2 hℓmap)
  have hmapJ_nle : ¬ (Ideal.map ι J ≤ 𝔓) := fun hle =>
    hJnle ((Ideal.map_le_iff_le_comap.mp hle).trans h𝔓over.le)
  have hy0' : y ≠ 0 := fun h0 => by
    rw [h0, zero_pow hm0] at hι_pow
    exact hx (hι_inj (hι_pow.trans (map_zero ι).symm))
  obtain ⟨k, N', hN', hN'nle⟩ :=
    exists_exact_ideal_exp 𝔓 h𝔓max (fun hb => hy0' (Ideal.span_singleton_eq_bot.mp hb))
  have heq_id : 𝔓 ^ e * (M ^ e * Ideal.map ι J) = 𝔓 ^ (m * k) * N' ^ m := by
    have h1 : Ideal.span {ι x} = 𝔓 ^ e * (M ^ e * Ideal.map ι J) := by
      rw [hmap_x, hM, mul_pow, mul_assoc]
    have h2 : Ideal.span {ι x} = 𝔓 ^ (m * k) * N' ^ m := by
      rw [hι_pow, ← Ideal.span_singleton_pow, hN', mul_pow, ← pow_mul, mul_comm k m]
    exact h1.symm.trans h2
  have hL_nle : ¬ (M ^ e * Ideal.map ι J ≤ 𝔓) := fun hle => by
    rcases h𝔓max.isPrime.mul_le.mp hle with h1 | h2
    · exact hMnle (h𝔓max.isPrime.le_of_pow_le h1)
    · exact hmapJ_nle h2
  have hR_nle : ¬ (N' ^ m ≤ 𝔓) := fun hle => hN'nle (h𝔓max.isPrime.le_of_pow_le hle)
  refine ⟨k, ?_⟩
  rcases lt_trichotomy e (m * k) with hlt | heq | hgt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hmk : m * k = e + (d + 1) := by omega
    have hmul' : 𝔓 ^ e * (M ^ e * Ideal.map ι J) = 𝔓 ^ e * (𝔓 ^ (d + 1) * N' ^ m) := by
      calc 𝔓 ^ e * (M ^ e * Ideal.map ι J) = 𝔓 ^ (m * k) * N' ^ m := heq_id
        _ = (𝔓 ^ e * 𝔓 ^ (d + 1)) * N' ^ m := by rw [hmk, pow_add]
        _ = 𝔓 ^ e * (𝔓 ^ (d + 1) * N' ^ m) := mul_assoc _ _ _
    have hcan := ideal_mul_left_cancel (pow_ne_zero e h𝔓0) hmul'
    exact False.elim (hL_nle (by
      rw [hcan]; exact Ideal.mul_le_left.trans (Ideal.pow_le_self (Nat.succ_ne_zero d))))
  · exact heq
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hgt
    have hem : e = m * k + (d + 1) := by omega
    have hmul' : 𝔓 ^ (m * k) * (𝔓 ^ (d + 1) * (M ^ e * Ideal.map ι J)) =
        𝔓 ^ (m * k) * N' ^ m := by
      calc 𝔓 ^ (m * k) * (𝔓 ^ (d + 1) * (M ^ e * Ideal.map ι J))
          = (𝔓 ^ (m * k) * 𝔓 ^ (d + 1)) * (M ^ e * Ideal.map ι J) := (mul_assoc _ _ _).symm
        _ = 𝔓 ^ e * (M ^ e * Ideal.map ι J) := by rw [← pow_add, ← hem]
        _ = 𝔓 ^ (m * k) * N' ^ m := heq_id
    have hcan := ideal_mul_left_cancel (pow_ne_zero (m * k) h𝔓0) hmul'
    exact False.elim (hR_nle (by
      rw [← hcan]; exact Ideal.mul_le_left.trans (Ideal.pow_le_self (Nat.succ_ne_zero d))))

/-! ### Section 9: Triangular cyclotomic elements `α_k = 1 + M_k ζ` and Kummer independence -/

/-- Single induction step producing `α = 1 + M z ∈ 𝒪_F` (`F = ℚ(ζ_q)`, `q = p` for odd `p`,
`q = 4` for `p = 2`) and a maximal ideal `𝔏 ∋ α` over a prime `ℓ ∉ S` with `σ(α) ∉ 𝔏` for every
nontrivial `σ ∈ Gal(F/ℚ)`. -/
private lemma exists_triangular_cyclotomic_elem (p : ℕ) [hp : Fact p.Prime]
    (z : QBar) (hz : IsPrimitiveRoot z (if p = 2 then 4 else p))
    (F : IntermediateField ℚ QBar) (hF : F = IntermediateField.adjoin ℚ {z})
    [NumberField F] (S : Finset ℕ) :
    ∃ (α : NumberField.RingOfIntegers F) (𝔏 : Ideal (NumberField.RingOfIntegers F))
      (ℓ : ℕ) (Nval : ℕ),
      α ≠ 0 ∧ 0 < Nval ∧ 𝔏.IsMaximal ∧ ℓ.Prime ∧ ℓ ∉ S ∧ ℓ ∣ Nval ∧
      (ℓ : NumberField.RingOfIntegers F) ∈ 𝔏 ∧
      (Nval : NumberField.RingOfIntegers F) ∈ Ideal.span {α} ∧
      α ∈ 𝔏 ∧
      (∀ g : GalQ, g z ≠ z →
        ∀ β : NumberField.RingOfIntegers F, (β : QBar) = g (α : QBar) → β ∉ 𝔏) ∧
      (∀ (g : GalQ) (β : NumberField.RingOfIntegers F),
        (β : QBar) = g (α : QBar) → (Nval : NumberField.RingOfIntegers F) ∈ Ideal.span {β}) := by
  let q : ℕ := if p = 2 then 4 else p
  have hq_pos : 0 < q := by dsimp [q]; split_ifs with h <;> [norm_num; exact hp.out.pos]
  let S' : Finset ℕ := insert p (insert 2 S)
  let M : ℕ := ∏ r ∈ S', max r 2
  have hM_ge2 : 2 ≤ M := by
    have hmem : 2 ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_self 2 S)
    have hpos : ∀ r ∈ S', 1 ≤ max r 2 := fun _ _ => by omega
    calc 2 = max 2 2 := rfl
      _ ≤ ∏ r ∈ S', max r 2 := Finset.single_le_prod' hpos hmem
  have hdvd_M : ∀ r ∈ S', 0 < r → r ∣ M := fun r hr hr0 => by
    have hmr : max r 2 ∣ M := Finset.dvd_prod_of_mem (fun t => max t 2) hr
    by_cases h1 : r = 1
    · simp [h1]
    · have : max r 2 = r := max_eq_left (by omega)
      rwa [this] at hmr
  let zF : F := ⟨z, hF ▸ IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hzF : IsPrimitiveRoot zF q := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨Subtype.ext (show z ^ q = 1 from hz.pow_eq_one),
      fun l hl => hz.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  let zO : NumberField.RingOfIntegers F := ⟨zF, hzF.isIntegral hq_pos⟩
  let α : NumberField.RingOfIntegers F := 1 + (M : NumberField.RingOfIntegers F) * zO
  -- Compute explicit positive integer multiple `Nval` of every Galois conjugate `1 + M g(z)`:
  -- For `p = 2` (`q = 4`, `z² = -1`): `(1 + M z)(1 - M z) = 1 + M² ≥ 5`.
  -- For `p ≠ 2` (`q = p` odd, `z^p = 1`, `z ≠ 1`): `(1 + M z) * Q(M z) = (M^p + 1)/(M + 1) ≥ 3`!
  have hNval : ∃ Nval : ℕ, 2 ≤ Nval ∧ Nat.Coprime Nval M ∧
      ((p = 2 → Nval = 1 + M ^ 2) ∧ (p ≠ 2 → (1 + M) * Nval = M ^ p + 1)) ∧
      ∀ (g : GalQ) (β : NumberField.RingOfIntegers F),
        (β : QBar) = g (α : QBar) → (Nval : NumberField.RingOfIntegers F) ∈ Ideal.span {β} := by
    by_cases hp2 : p = 2
    · have hq4 : q = 4 := if_pos hp2
      have hzq : IsPrimitiveRoot z 4 := hq4 ▸ hz
      have hz2 : z ^ 2 = -1 := by
        have h4 : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by
          linear_combination hzq.pow_eq_one
        rcases mul_eq_zero.mp h4 with h1 | h2
        · have := hzq.dvd_of_pow_eq_one 2 (sub_eq_zero.mp h1); omega
        · exact eq_neg_of_add_eq_zero_left h2
      refine ⟨1 + M ^ 2, by nlinarith, ?_, ⟨fun _ => rfl, fun h => absurd hp2 h⟩, fun g β hβ => ?_⟩
      · rw [Nat.Coprime, add_comm, sq, Nat.gcd_mul_left_add_left, Nat.gcd_one_left]
      · have hgz2 : (g z) ^ 2 = -1 := by rw [← map_pow, hz2, map_neg, map_one]
        have hgz_eq : g z = z ∨ g z = -z :=
          mul_eq_zero.mp (show (g z - z) * (g z + z) = 0 by linear_combination hgz2 - hz2)
            |>.imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
        have hαQ : g (α : QBar) = 1 + (M : QBar) * g z := by
          change g (1 + (M : QBar) * z) = _; simp
        let γ : NumberField.RingOfIntegers F := 2 - β
        refine Ideal.mem_span_singleton.mpr ⟨γ, Subtype.ext (Subtype.ext ?_)⟩
        change ((1 + M ^ 2 : ℕ) : QBar) = (β : QBar) * (2 - (β : QBar))
        rw [hβ, hαQ]
        rcases hgz_eq with he | he <;> rw [he] <;> push_cast <;>
          linear_combination (M : QBar) ^ 2 * hz2
    · have hqp : q = p := if_neg hp2
      have hzp : IsPrimitiveRoot z p := hqp ▸ hz
      have hodd : Odd p := hp.out.odd_of_ne_two hp2
      have hdvdN : M + 1 ∣ M ^ p + 1 := by
        obtain ⟨k, rfl⟩ := hodd
        have hsum : ((M : ℤ) + 1) * ∑ j ∈ Finset.range (2 * k + 1), (-(M : ℤ)) ^ j =
            (M : ℤ) ^ (2 * k + 1) + 1 := by
          have := geom_sum_mul (-(M : ℤ)) (2 * k + 1)
          have hneg : (-(M : ℤ)) ^ (2 * k + 1) = -((M : ℤ) ^ (2 * k + 1)) :=
            Odd.neg_pow ⟨k, rfl⟩ (M : ℤ)
          rw [hneg] at this; linarith
        exact Int.ofNat_dvd.mp ⟨∑ j ∈ Finset.range (2 * k + 1), (-(M : ℤ)) ^ j, by
          push_cast; linarith⟩
      let Nval : ℕ := (M ^ p + 1) / (M + 1)
      have hNmul : (M + 1) * Nval = M ^ p + 1 := Nat.mul_div_cancel' hdvdN
      have hNge2 : 2 ≤ Nval := by
        have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
        have hMp : M ^ 3 ≤ M ^ p := Nat.pow_le_pow_right (by omega) hp3
        have hmul_le : (M + 1) * 2 ≤ (M + 1) * Nval := by
          rw [hNmul]
          have h3 : (M + 1) * 2 ≤ M ^ 3 + 1 := by
            have : 0 ≤ (M - 2) * (M ^ 2 + 2 * M + 2) := Nat.zero_le _
            nlinarith [sq_nonneg M]
          exact h3.trans (Nat.add_le_add_right hMp 1)
        exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
      have hNint : (Nval : ℤ) = ∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j := by
        have hsum : ((M : ℤ) + 1) * ∑ j ∈ Finset.range p, (-(M : ℤ)) ^ j = (M : ℤ) ^ p + 1 := by
          have := geom_sum_mul (-(M : ℤ)) p
          rw [hodd.neg_pow] at this; linarith
        have h1 : ((M : ℤ) + 1) * (Nval : ℤ) = (M : ℤ) ^ p + 1 := by exact_mod_cast hNmul
        exact mul_left_cancel₀ (by positivity : (M : ℤ) + 1 ≠ 0) (h1.trans hsum.symm)
      have hNcop : Nat.Coprime Nval M := by
        refine (Int.isCoprime_iff_nat_coprime (a := Nval) (b := M)).mp ?_
        have hp1 : 1 ≤ p := hp.out.one_le
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
        refine ⟨1, ∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * (M : ℤ) ^ j, ?_⟩
        rw [hNint, Finset.sum_range_succ']
        have htail : ∑ x ∈ Finset.range m, (-(M : ℤ)) ^ (x + 1) =
            -((∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * (M : ℤ) ^ j) * (M : ℤ)) := by
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            rw [pow_succ', neg_eq_neg_one_mul (M : ℤ), mul_pow]; ring
        rw [htail, pow_zero]; ring
      refine ⟨Nval, hNge2, hNcop,
        ⟨fun h => absurd h hp2, fun _ => by rw [add_comm 1 M]; exact hNmul⟩, fun g β hβ => ?_⟩
      have hgz_prim : IsPrimitiveRoot (g z) p := by
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨by rw [← map_pow, hzp.pow_eq_one, map_one], fun l hl =>
          hzp.dvd_of_pow_eq_one l (g.injective (by rw [map_pow, hl, map_one]))⟩
      obtain ⟨k, _, hk⟩ := hzp.eq_pow_of_pow_eq_one hgz_prim.pow_eq_one
      let wO : NumberField.RingOfIntegers F := zO ^ k
      have hwO : ((wO : F) : QBar) = g z := by
        have h1 : ((wO : F) : QBar) = z ^ k := by
          change F.val (algebraMap (NumberField.RingOfIntegers F) F (zO ^ k)) = z ^ k
          rw [map_pow, map_pow]; rfl
        exact h1.trans hk
      have hβeq : β = 1 + (M : NumberField.RingOfIntegers F) * wO := by
        apply Subtype.ext; apply Subtype.ext
        change (β : QBar) = 1 + (M : QBar) * (wO : QBar)
        rw [hβ, hwO]; change g (1 + (M : QBar) * z) = _; simp
      let γ : NumberField.RingOfIntegers F :=
        ∏ a ∈ (Finset.range p).erase 0 |>.erase 1,
          (1 + (M : NumberField.RingOfIntegers F) * wO ^ a)
      refine Ideal.mem_span_singleton.mpr ⟨γ, ?_⟩
      have hprod_all : (∏ a ∈ (Finset.range p).erase 0,
          (1 + (M : NumberField.RingOfIntegers F) * wO ^ a)) =
          (Nval : NumberField.RingOfIntegers F) := by
        apply Subtype.ext; apply Subtype.ext
        have hM0 : (M : QBar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hM1 : (1 + (M : QBar)) ≠ 0 := by exact_mod_cast (show 1 + M ≠ 0 by omega)
        have hpoly : ∀ x : QBar, ∏ a ∈ Finset.range p, (x - (g z) ^ a) = x ^ p - 1 := fun x => by
          have := congrArg (Polynomial.eval x) (X_pow_sub_one_eq_prod hp.out.pos hgz_prim).symm
          simpa [eval_prod] using this
        have hev := congrArg (fun t : QBar => (-(M : QBar)) ^ p * t) (hpoly (-(M : QBar)⁻¹))
        have hlhs : (-(M : QBar)) ^ p * ∏ a ∈ Finset.range p, (-(M : QBar)⁻¹ - (g z) ^ a) =
            ∏ a ∈ Finset.range p, (1 + (M : QBar) * (g z) ^ a) := by
          have hpowM : (-(M : QBar)) ^ p = ∏ _a ∈ Finset.range p, (-(M : QBar)) := by simp
          rw [hpowM, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun a _ => by field_simp [hM0]; ring
        have hrhs : (-(M : QBar)) ^ p * ((-(M : QBar)⁻¹) ^ p - 1) = (M : QBar) ^ p + 1 := by
          rw [mul_sub, ← mul_pow, neg_mul_neg, mul_inv_cancel₀ hM0, one_pow, hodd.neg_pow]; ring
        rw [hlhs, hrhs, ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hp.out.pos)] at hev
        simp only [pow_zero, mul_one] at hev
        have hNmulQ : (1 + (M : QBar)) * (Nval : QBar) = (M : QBar) ^ p + 1 := by
          rw [add_comm (1 : QBar)]; exact_mod_cast hNmul
        have hcan := mul_left_cancel₀ hM1 (hev.trans hNmulQ.symm)
        have hcoeP : (((∏ a ∈ (Finset.range p).erase 0,
            (1 + (M : NumberField.RingOfIntegers F) * wO ^ a) :
              NumberField.RingOfIntegers F) : F) : QBar) =
            ∏ a ∈ (Finset.range p).erase 0, (1 + (M : QBar) * (g z) ^ a) := by
          simp [← hwO]
        exact hcoeP.trans hcan
      have h1mem : 1 ∈ (Finset.range p).erase 0 :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr hp.out.one_lt⟩
      rw [← hprod_all, ← Finset.mul_prod_erase _ _ h1mem, pow_one, ← hβeq]
  obtain ⟨Nval, hNge2, hNcop, ⟨hNval2, hNvalOdd⟩, hNdvd⟩ := hNval
  have hα_Ndvd : (Nval : NumberField.RingOfIntegers F) ∈ Ideal.span {α} :=
    hNdvd 1 α rfl
  have hα_ne0 : α ≠ 0 := fun h0 => by
    rw [h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hα_Ndvd
    have : Nval = 0 := Nat.cast_eq_zero.mp (congrArg (fun x : NumberField.RingOfIntegers F =>
      (x : QBar)) hα_Ndvd)
    omega
  have hα_not_unit : ¬ IsUnit α := by
    intro hu
    -- If `α` were a unit, then every conjugate of `α` would also divide `Nval`, wait: check norm!
    -- For `p = 2`: `(1 + M z)(1 - M z) = 1 + M²`; `Algebra.norm ℤ α = 1 + M² ≥ 5`, not `±1`!
    -- For odd `p`: `∏_{a=1}^{p-1} (1 + M z^a) = Nval ≥ 2`, so `Algebra.norm ℤ α = Nval ≥ 2`, not `±1`!
    have hnorm_unit : IsUnit (Algebra.norm ℚ (α : F)) := hu.map
      ((algebraMap (NumberField.RingOfIntegers F) F).toMonoidHom) |>.map (Algebra.norm ℚ)
    -- Actually, if `α` is a unit in `𝒪_F`, then `α⁻¹ ∈ 𝒪_F` is integral over `ℤ`, and for `p = 2`,
    -- `α⁻¹ = (1 - M z) / (1 + M²)`, so `2 * (α⁻¹) + ...`: `M / (1 + M²)`! Even simpler: compute
    -- the sum of all conjugates of `α⁻¹`? Or use `Algebra.norm ℤ α` directly!
    have hnormZ : IsUnit (Algebra.norm ℤ α) := hu.map (Algebra.norm ℤ)
    have hnorm_eq : Algebra.norm ℤ α = (Nval : ℤ) := by
      apply (Int.cast_injective (α := QBar))
      have h1 : ((Algebra.norm ℤ α : ℤ) : QBar) =
          (algebraMap ℚ QBar) (Algebra.norm ℚ (α : F)) := by
        have := Algebra.coe_norm_int α
        rw [← this]; rfl
      rw [h1, Algebra.norm_eq_prod_embeddings ℚ QBar (α : F)]
      -- The `ℚ`-embeddings `σ : F →ₐ[ℚ] QBar` correspond bijectively to primitive `q`-th roots!
      have hadjAF : Algebra.adjoin ℚ ({zF} : Set F) = ⊤ := by
        rw [eq_top_iff]; intro y _
        have hyQ : (y : QBar) ∈ Algebra.adjoin ℚ ({z} : Set QBar) :=
          (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            ((AlgebraicClosure.isAlgebraic ℚ).1 z)) ▸ (hF ▸ y.2)
        have hmapA : Subalgebra.map F.val (Algebra.adjoin ℚ ({zF} : Set F)) =
            Algebra.adjoin ℚ ({z} : Set QBar) := by
          rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
        obtain ⟨u, hu, huy⟩ := hmapA.symm ▸ hyQ
        exact (show u = y from Subtype.ext huy) ▸ hu
      have hinjF : ∀ σ₁ σ₂ : F →ₐ[ℚ] QBar, σ₁ zF = σ₂ zF → σ₁ = σ₂ := fun σ₁ σ₂ heq =>
        AlgHom.ext fun x =>
          (Algebra.adjoin_le (show ({zF} : Set F) ⊆ AlgHom.equalizer σ₁ σ₂ from
            Set.singleton_subset_iff.mpr heq)) (hadjAF.symm ▸ Algebra.mem_top)
      classical
      by_cases hp2 : p = 2
      · have hq4 : q = 4 := if_pos hp2
        have hzq : IsPrimitiveRoot zF 4 := hq4 ▸ hzF
        have : IsCyclotomicExtension {4} ℚ F :=
          { exists_isPrimitiveRoot := fun {b} hb _ => by
              rw [Set.mem_singleton_iff] at hb; subst hb; exact ⟨zF, hzq⟩
            adjoin_roots := fun x =>
              Algebra.adjoin_mono (by
                rw [Set.singleton_subset_iff]
                exact ⟨4, Set.mem_singleton 4, by norm_num, hzq.pow_eq_one⟩)
                (hadjAF.symm ▸ Algebra.mem_top) }
        have hfin : Module.finrank ℚ F = 2 := by
          rw [IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat (by norm_num : 0 < 4))]
          rfl
        have hcard : Fintype.card (F →ₐ[ℚ] QBar) = 2 := by
          rw [AlgHom.card ℚ F QBar, hfin]
        have hz2 : (z : QBar) ^ 2 = -1 := by
          have hz4 : IsPrimitiveRoot z 4 := hq4 ▸ hz
          rcases mul_eq_zero.mp (show (z ^ 2 - 1) * (z ^ 2 + 1) = 0 by
            linear_combination hz4.pow_eq_one) with h1 | h2
          · have := hz4.dvd_of_pow_eq_one 2 (sub_eq_zero.mp h1); omega
          · exact eq_neg_of_add_eq_zero_left h2
        have hval_σ : ∀ σ : F →ₐ[ℚ] QBar, σ zF = z ∨ σ zF = -z := fun σ => by
          have : (σ zF) ^ 2 = -1 := by
            rw [← map_pow, show zF ^ 2 = -1 from Subtype.ext hz2, map_neg, map_one]
          exact (mul_eq_zero.mp (show (σ zF - z) * (σ zF + z) = 0 by
            linear_combination this - hz2)).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
        let σ₀ : F →ₐ[ℚ] QBar := F.val
        obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : F →ₐ[ℚ] QBar, σ₁ ≠ σ₀ :=
          Fintype.exists_ne_of_one_lt_card (by omega) σ₀
        have huniv : (Finset.univ : Finset (F →ₐ[ℚ] QBar)) = {σ₀, σ₁} := by
          symm; refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [Finset.card_pair hσ₁.symm, Finset.card_univ, hcard]
        have hσ₁z : σ₁ zF = -z := (hval_σ σ₁).resolve_left fun h => hσ₁ (hinjF σ₁ σ₀ h)
        rw [huniv, Finset.prod_pair hσ₁.symm]
        have hαF : (α : F) = 1 + (M : F) * zF := rfl
        rw [hαF, map_add, map_add, map_one, map_one, map_mul, map_mul, map_natCast, map_natCast,
          show σ₀ zF = z from rfl, hσ₁z, hNval2 hp2]
        push_cast; linear_combination -(M : QBar) ^ 2 * hz2
      · have hqp : q = p := if_neg hp2
        have hzpF : IsPrimitiveRoot zF p := hqp ▸ hzF
        have hzp : IsPrimitiveRoot z p := hqp ▸ hz
        have : IsCyclotomicExtension {p} ℚ F :=
          { exists_isPrimitiveRoot := fun {b} hb _ => by
              rw [Set.mem_singleton_iff] at hb; subst hb; exact ⟨zF, hzpF⟩
            adjoin_roots := fun x =>
              Algebra.adjoin_mono (by
                rw [Set.singleton_subset_iff]
                exact ⟨p, Set.mem_singleton p, hp.out.ne_zero, hzpF.pow_eq_one⟩)
                (hadjAF.symm ▸ Algebra.mem_top) }
        have hcard : Fintype.card (F →ₐ[ℚ] QBar) = p - 1 := by
          rw [AlgHom.card ℚ F QBar,
            IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat hp.out.pos),
            Nat.totient_prime hp.out]
        have hmap_idx : ∀ σ : F →ₐ[ℚ] QBar, ∃ a ∈ (Finset.range p).erase 0, σ zF = z ^ a := by
          intro σ
          have h1 : (σ zF) ^ p = 1 := by rw [← map_pow, hzpF.pow_eq_one, map_one]
          obtain ⟨k, _, hk⟩ := hzp.eq_pow_of_pow_eq_one h1
          let a := k % p
          have ha : z ^ a = σ zF := by
            rw [← hk]; conv_rhs => rw [← Nat.div_add_mod k p]
            rw [pow_add, pow_mul, hzp.pow_eq_one, one_pow, one_mul]
          have ha0 : a ≠ 0 := fun h0 => by
            rw [h0, pow_zero] at ha
            exact hzpF.ne_one hp.out.one_lt (σ.injective (ha.symm.trans (map_one σ).symm))
          exact ⟨a, Finset.mem_erase.mpr ⟨ha0, Finset.mem_range.mpr (Nat.mod_lt k hp.out.pos)⟩,
            ha.symm⟩
        choose idx hidx_mem hidx_eq using hmap_idx
        have hidx_inj : Set.InjOn idx (↑(Finset.univ : Finset (F →ₐ[ℚ] QBar))) :=
          fun σ₁ _ σ₂ _ h => hinjF σ₁ σ₂ (by rw [hidx_eq, hidx_eq, h])
        have himg_eq : Finset.image idx Finset.univ = (Finset.range p).erase 0 :=
          Finset.eq_of_subset_of_card_le (fun _ ha => by
            obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp ha; exact hidx_mem σ)
            (by rw [Finset.card_image_of_injOn hidx_inj, Finset.card_univ, hcard,
              Finset.card_erase_of_mem (Finset.mem_range.mpr hp.out.pos), Finset.card_range])
        have hprod_eq : (∏ σ : F →ₐ[ℚ] QBar, σ (α : F)) =
            ∏ a ∈ (Finset.range p).erase 0, (1 + (M : QBar) * z ^ a) := by
          rw [← himg_eq, Finset.prod_image hidx_inj]
          refine Finset.prod_congr rfl fun σ _ => ?_
          change σ (1 + (M : F) * zF) = _
          simp [hidx_eq σ]
        rw [hprod_eq]
        -- Multiply both sides by `1 + M`: `∏_{a<p} (1 + M z^a) = M^p + 1`!
        have hodd : Odd p := hp.out.odd_of_ne_two hp2
        have hM0 : (M : QBar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have : (1 + (M : QBar)) * ∏ a ∈ (Finset.range p).erase 0, (1 + (M : QBar) * z ^ a) =
            (M : QBar) ^ p + 1 := by
          have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
          have hl : (1 + (M : QBar)) * ∏ a ∈ (Finset.range p).erase 0, (1 + (M : QBar) * z ^ a) =
              ∏ a ∈ Finset.range p, (1 + (M : QBar) * z ^ a) := by
            conv_rhs => rw [← Finset.mul_prod_erase _ _ h0]; simp
          rw [hl]
          have hfac : ∏ a ∈ Finset.range p, (-(M : QBar)⁻¹ - z ^ a) =
              (-(M : QBar)⁻¹) ^ p - 1 := by
            have := congrArg (Polynomial.eval (-(M : QBar)⁻¹))
              (X_pow_sub_one_eq_prod hp.out.pos hzp).symm
            simpa [eval_prod] using this
          have hpowM : (-(M : QBar)) ^ p = ∏ _a ∈ Finset.range p, (-(M : QBar)) := by simp
          calc ∏ a ∈ Finset.range p, (1 + (M : QBar) * z ^ a)
              = (-(M : QBar)) ^ p * ∏ a ∈ Finset.range p, (-(M : QBar)⁻¹ - z ^ a) := by
                rw [hpowM, ← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun a _ => by field_simp [hM0]; ring
            _ = (-(M : QBar)) ^ p * ((-(M : QBar)⁻¹) ^ p - 1) := by rw [hfac]
            _ = (M : QBar) ^ p + 1 := by
                rw [mul_sub, ← mul_pow, neg_mul_neg, mul_inv_cancel₀ hM0, one_pow, hodd.neg_pow]
                ring
        have hNmulQ : (1 + (M : QBar)) * (Nval : QBar) = (M : QBar) ^ p + 1 := by
          exact_mod_cast hNvalOdd hp2
        have hM1 : (1 + (M : QBar)) ≠ 0 := by exact_mod_cast (show 1 + M ≠ 0 by omega)
        exact mul_left_cancel₀ hM1 (this.trans hNmulQ.symm)
    have h1 : Algebra.norm ℤ α = 1 ∨ Algebra.norm ℤ α = -1 := Int.isUnit_iff.mp hnormZ
    rcases h1 with h1 | h1 <;> omega
  obtain ⟨𝔏, h𝔏max, hα𝔏⟩ := Ideal.exists_le_maximal (Ideal.span {α})
    (Ideal.span_singleton_eq_top.not.mpr hα_not_unit)
  have hα_in : α ∈ 𝔏 := hα𝔏 (Ideal.subset_span (Set.mem_singleton α))
  have hN_in : (Nval : NumberField.RingOfIntegers F) ∈ 𝔏 := hα𝔏 hα_Ndvd
  -- Factor `Nval` into primes; by primality of `𝔏`, some prime `ℓ ∣ Nval` satisfies `(ℓ : 𝒪_F) ∈ 𝔏`.
  obtain ⟨ℓ, hℓp, hℓdvd, hℓ_in⟩ :
      ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ Nval ∧ (ℓ : NumberField.RingOfIntegers F) ∈ 𝔏 := by
    have haux : ∀ n : ℕ, n ≠ 0 → (n : NumberField.RingOfIntegers F) ∈ 𝔏 →
        ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ n ∧ (ℓ : NumberField.RingOfIntegers F) ∈ 𝔏 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn0 hnm
        by_cases hn1 : n = 1
        · subst hn1
          exact False.elim (h𝔏max.ne_top
            (Ideal.eq_top_of_isUnit_mem 𝔏 (by simpa using hnm) isUnit_one))
        · obtain ⟨ℓ, hℓpr, hℓd⟩ := Nat.exists_prime_and_dvd hn1
          obtain ⟨k, rfl⟩ := hℓd
          rw [Nat.cast_mul] at hnm
          rcases h𝔏max.isPrime.mem_or_mem hnm with h1 | h2
          · exact ⟨ℓ, hℓpr, dvd_mul_right ℓ k, h1⟩
          · have hk0 : k ≠ 0 := fun h => hn0 (by simp [h])
            have hklt : k < ℓ * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hℓpr.one_lt
            obtain ⟨ℓ', hℓ'pr, hℓ'd, hℓ'm⟩ := ih k hklt hk0 h2
            exact ⟨ℓ', hℓ'pr, dvd_mul_of_dvd_right hℓ'd ℓ, hℓ'm⟩
    exact haux Nval (by omega) hN_in
  have hℓ_nmem_S' : ℓ ∉ S' := fun hmem => by
    have hℓM : ℓ ∣ M := hdvd_M ℓ hmem hℓp.pos
    exact hℓp.not_dvd_one (hNcop.gcd_eq_one ▸ Nat.dvd_gcd hℓdvd hℓM)
  have hℓ_ne_p : ℓ ≠ p := fun heq => hℓ_nmem_S' (heq ▸ Finset.mem_insert_self p _)
  have hℓ_ne_2 : ℓ ≠ 2 := fun heq =>
    hℓ_nmem_S' (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self 2 S))
  have hℓ_nmem_S : ℓ ∉ S := fun hm =>
    hℓ_nmem_S' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hM_nmem : (M : NumberField.RingOfIntegers F) ∉ 𝔏 := fun hMm => by
    obtain ⟨a, b, hab⟩ : IsCoprime (Nval : ℤ) (M : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hNcop
    have h1 : (1 : NumberField.RingOfIntegers F) ∈ 𝔏 := by
      have := 𝔏.add_mem (𝔏.mul_mem_left (a : NumberField.RingOfIntegers F) hN_in)
        (𝔏.mul_mem_left (b : NumberField.RingOfIntegers F) hMm)
      have heq : (a : NumberField.RingOfIntegers F) * Nval + b * M = 1 := by exact_mod_cast hab
      rwa [heq] at this
    exact h𝔏max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔏 h1 isUnit_one)
  refine ⟨α, 𝔏, ℓ, Nval, hα_ne0, by omega, h𝔏max, hℓp, hℓ_nmem_S, hℓdvd, hℓ_in, hα_Ndvd, hα_in,
    fun g hgz β hβ hβm => ?_, hNdvd⟩
  -- Conjugate disjointness: if both `α ∈ 𝔏` and `β = g(α) ∈ 𝔏` with `g z ≠ z`, contradiction!
  by_cases hp2 : p = 2
  · have hq4 : q = 4 := if_pos hp2
    have hz4 : IsPrimitiveRoot z 4 := hq4 ▸ hz
    have hz2 : z ^ 2 = -1 :=
      (mul_eq_zero.mp (show (z ^ 2 - 1) * (z ^ 2 + 1) = 0 by linear_combination hz4.pow_eq_one))
        |>.resolve_left (fun h => by have := hz4.dvd_of_pow_eq_one 2 (sub_eq_zero.mp h); omega)
        |> eq_neg_of_add_eq_zero_left
    have hgz_neg : g z = -z :=
      (mul_eq_zero.mp (show (g z - z) * (g z + z) = 0 by
        have : (g z) ^ 2 = -1 := by rw [← map_pow, hz2, map_neg, map_one]
        linear_combination this - hz2)).resolve_left (sub_ne_zero.mpr hgz)
        |> eq_neg_of_add_eq_zero_left
    have hsum : α + β = 2 := by
      apply Subtype.ext; apply Subtype.ext
      change (1 + (M : QBar) * z) + (β : QBar) = 2
      rw [hβ]; change (1 + (M : QBar) * z) + g (1 + (M : QBar) * z) = 2
      simp [hgz_neg]; ring
    have h2m : (2 : NumberField.RingOfIntegers F) ∈ 𝔏 := hsum ▸ 𝔏.add_mem hα_in hβm
    have hcop2 : IsCoprime (2 : ℤ) (ℓ : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr
        ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hd =>
          hℓ_ne_2 ((hℓp.eq_one_or_self_of_dvd 2 hd).resolve_left (by omega)).symm)
    obtain ⟨a, b, hab⟩ := hcop2
    have h1 : (1 : NumberField.RingOfIntegers F) ∈ 𝔏 := by
      have := 𝔏.add_mem (𝔏.mul_mem_left (a : NumberField.RingOfIntegers F) h2m)
        (𝔏.mul_mem_left (b : NumberField.RingOfIntegers F) hℓ_in)
      have heq : (a : NumberField.RingOfIntegers F) * 2 + b * ℓ = 1 := by exact_mod_cast hab
      rwa [heq] at this
    exact h𝔏max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔏 h1 isUnit_one)
  · have hqp : q = p := if_neg hp2
    have hzp : IsPrimitiveRoot z p := hqp ▸ hz
    have h1 : (g z) ^ p = 1 := by rw [← map_pow, hzp.pow_eq_one, map_one]
    obtain ⟨k, _, hk⟩ := hzp.eq_pow_of_pow_eq_one h1
    let a := k % p
    have hza : z ^ a = g z := by
      rw [← hk]; conv_rhs => rw [← Nat.div_add_mod k p]
      rw [pow_add, pow_mul, hzp.pow_eq_one, one_pow, one_mul]
    have ha1 : a ≠ 1 := fun h => hgz (by rw [← hza, h, pow_one])
    have ha0 : a ≠ 0 := fun h => by
      rw [h, pow_zero] at hza
      exact hzp.ne_one hp.out.one_lt (g.injective (by rw [← hza, map_one]))
    have ha_ge2 : 2 ≤ a := by omega
    have hβ_eq : β = 1 + (M : NumberField.RingOfIntegers F) * zO ^ a := by
      apply Subtype.ext; apply Subtype.ext
      change (β : QBar) = 1 + (M : QBar) * z ^ a
      rw [hβ, hza]; change g (1 + (M : QBar) * z) = _; simp
    have hdiff : α - β = (M : NumberField.RingOfIntegers F) * zO * (1 - zO ^ (a - 1)) := by
      rw [hβ_eq]
      have : zO * zO ^ (a - 1) = zO ^ a := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      linear_combination (M : NumberField.RingOfIntegers F) * this
    have hdm : (M : NumberField.RingOfIntegers F) * zO * (1 - zO ^ (a - 1)) ∈ 𝔏 :=
      hdiff ▸ 𝔏.sub_mem hα_in hβm
    have h1z : 1 - zO ^ (a - 1) ∈ 𝔏 := by
      rcases h𝔏max.isPrime.mem_or_mem hdm with hMz | hz1
      · rcases h𝔏max.isPrime.mem_or_mem hMz with hMm | hzm
        · exact absurd hMm hM_nmem
        · have hzO_p : zO ^ p = 1 := Subtype.ext (Subtype.ext hzp.pow_eq_one)
          exact False.elim (h𝔏max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔏
            (hzO_p ▸ 𝔏.pow_mem_of_mem hzm p hp.out.pos) isUnit_one))
      · exact hz1
    have hpm : (p : NumberField.RingOfIntegers F) ∈ 𝔏 := by
      have hmem : a - 1 ∈ (Finset.range p).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr
          (lt_of_lt_of_le (Nat.sub_lt (by omega) one_pos) (Nat.mod_lt k hp.out.pos).le)⟩
      have hprod : (∏ b ∈ (Finset.range p).erase 0, (1 - zO ^ b)) =
          (p : NumberField.RingOfIntegers F) := by
        apply Subtype.ext; apply Subtype.ext
        have hfac : (X ^ p - 1 : Polynomial QBar) =
            (X - 1) * ∏ b ∈ (Finset.range p).erase 0, (X - C (z ^ b)) := by
          rw [X_pow_sub_one_eq_prod hp.out.pos hzp,
            ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hp.out.pos), pow_zero, map_one]
        have hgeom : (X ^ p - 1 : Polynomial QBar) =
            (X - 1) * ∑ j ∈ Finset.range p, X ^ j := by
          rw [mul_comm, geom_sum_mul]
        have hq : (∏ b ∈ (Finset.range p).erase 0, (X - C (z ^ b))) =
            ∑ j ∈ Finset.range p, X ^ j :=
          mul_left_cancel₀ (X_sub_C_ne_zero (1 : QBar)) (hfac.symm.trans hgeom)
        have hev : (∏ b ∈ (Finset.range p).erase 0, (1 - z ^ b)) = (p : QBar) := by
          simpa [eval_prod, eval_finsetSum] using congrArg (Polynomial.eval 1) hq
        have hcoe : (((∏ b ∈ (Finset.range p).erase 0, (1 - zO ^ b) :
            NumberField.RingOfIntegers F) : F) : QBar) =
            ∏ b ∈ (Finset.range p).erase 0, (1 - z ^ b) := by
          let coeOF : NumberField.RingOfIntegers F →+* QBar :=
            F.val.toRingHom.comp (algebraMap (NumberField.RingOfIntegers F) F)
          change coeOF (∏ b ∈ (Finset.range p).erase 0, (1 - zO ^ b)) = _
          simp only [map_prod, map_sub, map_one, map_pow]
          rfl
        exact hcoe.trans hev
      rw [← hprod, ← Finset.mul_prod_erase _ _ hmem]
      exact 𝔏.mul_mem_right _ h1z
    obtain ⟨u, v, huv⟩ : IsCoprime (p : ℤ) (ℓ : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ((hp.out.coprime_iff_not_dvd).mpr fun hd =>
        hℓ_ne_p ((hℓp.eq_one_or_self_of_dvd p hd).resolve_left hp.out.ne_one).symm)
    have h1' : (1 : NumberField.RingOfIntegers F) ∈ 𝔏 := by
      have := 𝔏.add_mem (𝔏.mul_mem_left (u : NumberField.RingOfIntegers F) hpm)
        (𝔏.mul_mem_left (v : NumberField.RingOfIntegers F) hℓ_in)
      have heq : (u : NumberField.RingOfIntegers F) * p + v * ℓ = 1 := by exact_mod_cast huv
      rwa [heq] at this
    exact h𝔏max.ne_top (Ideal.eq_top_of_isUnit_mem 𝔏 h1' isUnit_one)

private lemma finite_ge_of_tendsto_zero {ι : Type*} {a : ι → ℝ}
    (ha : Tendsto a cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    {s : ι | ε ≤ a s}.Finite := by
  have h := (Metric.tendsto_nhds.mp ha) ε hε
  exact (Filter.mem_cofinite.mp h).subset fun s (hs : ε ≤ a s) => by
    change ¬ dist (a s) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε.le.trans hs)]
    exact not_lt.mpr hs

private lemma padic_summable_of_tendsto_zero {p : ℕ} [Fact p.Prime] {ι : Type*}
    {a : ι → ℚ_[p]} (ha : Tendsto (fun s => ‖a s‖) cofinite (𝓝 0)) :
    Summable a := by
  classical
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff']
  intro ε hε
  let F := (finite_ge_of_tendsto_zero ha hε).toFinset
  refine ⟨F, fun S hFS => ?_⟩
  rw [dist_eq_norm, ← Finset.sum_sdiff hFS, add_sub_cancel_right]
  refine padic_norm_sum_lt p _ _ hε fun s hs => ?_
  have hnot : s ∉ F := (Finset.mem_sdiff.mp hs).2
  exact lt_of_not_ge fun hge => hnot ((finite_ge_of_tendsto_zero ha hε).mem_toFinset.mpr hge)

private lemma padic_norm_tsum_lt {p : ℕ} [Fact p.Prime] {ι : Type*}
    {a : ι → ℚ_[p]} (ha : Tendsto (fun s => ‖a s‖) cofinite (𝓝 0))
    {r : ℝ} (hr : 0 < r) (hlt : ∀ s, ‖a s‖ < r) :
    ‖∑' s, a s‖ < r := by
  classical
  by_cases hall : ∀ s, a s = 0
  · simp [hall, hr]
  · push Not at hall
    obtain ⟨s₀, hs₀⟩ := hall
    have hpos : 0 < ‖a s₀‖ := norm_pos_iff.mpr hs₀
    have hfin := finite_ge_of_tendsto_zero ha hpos
    have hne : hfin.toFinset.Nonempty :=
      ⟨s₀, hfin.mem_toFinset.mpr (le_refl ‖a s₀‖)⟩
    obtain ⟨s₁, _, hmax⟩ := hfin.toFinset.exists_max_image (fun s => ‖a s‖) hne
    have hM : ∀ s, ‖a s‖ ≤ ‖a s₁‖ := fun s => by
      by_cases hs : ‖a s₀‖ ≤ ‖a s‖
      · exact hmax s (hfin.mem_toFinset.mpr hs)
      · exact (le_of_not_ge hs).trans (hmax s₀ (hfin.mem_toFinset.mpr (le_refl ‖a s₀‖)))
    have hMr : ‖a s₁‖ < r := hlt s₁
    have hle : ‖∑' s, a s‖ ≤ ‖a s₁‖ := by
      refine le_of_tendsto (padic_summable_of_tendsto_zero ha).hasSum.norm
        (Filter.Eventually.of_forall fun S => ?_)
      refine le_of_forall_pos_le_add fun δ hδ => le_of_lt ?_
      exact padic_norm_sum_lt p S a (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ)
        fun s _ => lt_of_le_of_lt (hM s) (lt_add_of_pos_right _ hδ)
    exact lt_of_le_of_lt hle hMr

/-! ### Section 10: Finite-dimensional `ℚ_[p]`-algebras with submultiplicative coordinates -/

private lemma isAffinoidAlgebra_of_coords {p k : ℕ} [Fact p.Prime]
    (A : Type) [CommRing A] [Algebra ℚ_[p] A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A]
    (T : Subalgebra ℚ_[p] (MvPowerSeries (Fin k) ℚ_[p]))
    (hT : ∀ f, f ∈ T ↔ IsStrictlyConvergent p k f)
    (coord : A ≃ₗ[ℚ_[p]] (Fin k → ℚ_[p]))
    (hcont : Continuous coord) (hcont_symm : Continuous coord.symm)
    (h1 : ∀ j, ‖coord 1 j‖ ≤ 1)
    (hmul : ∀ (a b : A) (r₁ r₂ : ℝ), 0 ≤ r₁ → 0 ≤ r₂ →
      (∀ j, ‖coord a j‖ ≤ r₁) → (∀ j, ‖coord b j‖ ≤ r₂) →
      ∀ j, ‖coord (a * b) j‖ ≤ r₁ * r₂) :
    IsAffinoidAlgebra p A := by
  let v : Fin k → A := fun i => coord.symm (Pi.single i 1)
  have hv_norm : ∀ i j, ‖coord (v i) j‖ ≤ 1 := fun i j => by
    simp only [v, LinearEquiv.apply_symm_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  have hpow_norm : ∀ (i : Fin k) (e : ℕ) (j : Fin k), ‖coord (v i ^ e) j‖ ≤ 1 := by
    intro i e
    induction e with
    | zero => simpa using h1
    | succ e ih =>
      intro j
      simpa only [pow_succ, one_mul] using hmul _ _ 1 1 zero_le_one zero_le_one ih (hv_norm i) j
  let monom : (Fin k →₀ ℕ) → A := fun s => s.prod (fun i e => v i ^ e)
  have hmonom_zero : monom 0 = 1 := Finsupp.prod_zero_index
  have hmonom_add : ∀ s₁ s₂, monom (s₁ + s₂) = monom s₁ * monom s₂ := fun s₁ s₂ =>
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
  have hmonom_single : ∀ i, monom (Finsupp.single i 1) = v i := fun i => by
    change Finsupp.prod (Finsupp.single i (1 : ℕ)) (fun a e => v a ^ e) = v i
    rw [Finsupp.prod_single_index (h := fun a e => v a ^ e) (by simp), pow_one]
  have hmonom_norm : ∀ s j, ‖coord (monom s) j‖ ≤ 1 := fun s => by
    classical
    change ∀ j, ‖coord (∏ i ∈ s.support, v i ^ s i) j‖ ≤ 1
    refine Finset.induction_on s.support (by simpa using h1) fun i S hi ih j => ?_
    rw [Finset.prod_insert hi]
    simpa only [one_mul] using
      hmul _ _ 1 1 zero_le_one zero_le_one (hpow_norm i (s i)) ih j
  have hterm_tendsto : ∀ (f : T) (j : Fin k),
      Tendsto (fun s => ‖MvPowerSeries.coeff s f.1 * coord (monom s) j‖) cofinite (𝓝 0) := by
    intro f j
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun s => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hmonom_norm s j))
      ((hT f.1).mp f.2)
  let πFun : T → A := fun f =>
    coord.symm (fun j => ∑' s : Fin k →₀ ℕ, MvPowerSeries.coeff s f.1 * coord (monom s) j)
  have hhasSum : ∀ f : T, HasSum (fun s => MvPowerSeries.coeff s f.1 • monom s) (πFun f) := by
    intro f
    have hpi : HasSum
        (fun s => fun j => MvPowerSeries.coeff s f.1 * coord (monom s) j)
        (fun j => ∑' s, MvPowerSeries.coeff s f.1 * coord (monom s) j) :=
      Pi.hasSum.mpr fun j => (padic_summable_of_tendsto_zero (hterm_tendsto f j)).hasSum
    have hmap := hpi.map coord.symm.toAddMonoidHom hcont_symm
    refine hmap.congr_fun fun s => ?_
    apply coord.injective
    ext j
    simp [Function.comp, smul_eq_mul]
  have hπ_single : ∀ (s₀ : Fin k →₀ ℕ) (f : T),
      (∀ s, s ≠ s₀ → MvPowerSeries.coeff s f.1 = 0) →
      πFun f = MvPowerSeries.coeff s₀ f.1 • monom s₀ := by
    intro s₀ f h0
    apply coord.injective
    ext j
    simp only [πFun, LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, Pi.smul_apply,
      smul_eq_mul]
    exact tsum_eq_single s₀ fun s hs => by simp [h0 s hs]
  have hπ_one : πFun 1 = 1 := by
    rw [hπ_single 0 1 (fun s hs => by
      change MvPowerSeries.coeff s (1 : MvPowerSeries (Fin k) ℚ_[p]) = 0
      rw [MvPowerSeries.coeff_one, if_neg hs])]
    change MvPowerSeries.coeff 0 (1 : MvPowerSeries (Fin k) ℚ_[p]) • monom 0 = 1
    simp [hmonom_zero]
  have hπ_add : ∀ f g : T, πFun (f + g) = πFun f + πFun g := fun f g =>
    (hhasSum (f + g)).unique (((hhasSum f).add (hhasSum g)).congr_fun fun s => by
      change MvPowerSeries.coeff s (f.1 + g.1) • monom s =
        (MvPowerSeries.coeff s f.1) • monom s + (MvPowerSeries.coeff s g.1) • monom s
      rw [map_add, add_smul])
  have hπ_comm : ∀ c : ℚ_[p], πFun (algebraMap ℚ_[p] T c) = algebraMap ℚ_[p] A c := fun c => by
    have hval : (algebraMap ℚ_[p] T c).1 = MvPowerSeries.C c := rfl
    rw [hπ_single 0 (algebraMap ℚ_[p] T c) (fun s hs => by
      rw [hval, MvPowerSeries.coeff_C, if_neg hs])]
    rw [hval, MvPowerSeries.coeff_zero_C, hmonom_zero, Algebra.algebraMap_eq_smul_one]
  have hπ_mul : ∀ f g : T, πFun (f * g) = πFun f * πFun g := by
    classical
    intro f g
    let cf : (Fin k →₀ ℕ) → ℚ_[p] := fun s => MvPowerSeries.coeff s f.1
    let cg : (Fin k →₀ ℕ) → ℚ_[p] := fun s => MvPowerSeries.coeff s g.1
    let cfg : (Fin k →₀ ℕ) → ℚ_[p] := fun s => MvPowerSeries.coeff s (f.1 * g.1)
    have hbound : ∀ (a : (Fin k →₀ ℕ) → ℚ_[p]),
        Tendsto (fun s => ‖a s‖) cofinite (𝓝 0) → ∃ M : ℝ, 1 ≤ M ∧ ∀ s, ‖a s‖ ≤ M := by
      intro a ha
      have hfin := finite_ge_of_tendsto_zero ha one_pos
      refine ⟨1 + ∑ s ∈ hfin.toFinset, ‖a s‖,
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), fun s => ?_⟩
      by_cases hs : 1 ≤ ‖a s‖
      · linarith [Finset.single_le_sum (fun t _ => norm_nonneg (a t)) (hfin.mem_toFinset.mpr hs)]
      · linarith [Finset.sum_nonneg fun t (_ : t ∈ hfin.toFinset) => norm_nonneg (a t)]
    obtain ⟨Mf, hMf1, hMf⟩ := hbound cf ((hT f.1).mp f.2)
    obtain ⟨Mg, hMg1, hMg⟩ := hbound cg ((hT g.1).mp g.2)
    let P : Finset (Fin k →₀ ℕ) → A := fun S => ∑ s ∈ S, cf s • monom s
    let Q : Finset (Fin k →₀ ℕ) → A := fun S => ∑ s ∈ S, cg s • monom s
    let R : Finset (Fin k →₀ ℕ) → A := fun S => ∑ s ∈ S, cfg s • monom s
    have hdiff_coord : Tendsto (fun S => coord (P S * Q S - R S)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro j
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hMf0 : 0 < Mf := lt_of_lt_of_le zero_lt_one hMf1
      have hMg0 : 0 < Mg := lt_of_lt_of_le zero_lt_one hMg1
      let δ : ℝ := min (ε / Mg) (ε / Mf)
      have hδ : 0 < δ := lt_min (div_pos hε hMg0) (div_pos hε hMf0)
      let F₀ : Finset (Fin k →₀ ℕ) :=
        (finite_ge_of_tendsto_zero ((hT f.1).mp f.2) hδ).toFinset ∪
        (finite_ge_of_tendsto_zero ((hT g.1).mp g.2) hδ).toFinset
      let S₀ : Finset (Fin k →₀ ℕ) := F₀ ∪ Finset.image₂ (· + ·) F₀ F₀
      refine ⟨S₀, fun S hS => ?_⟩
      have hterm_small : ∀ p₀ : (Fin k →₀ ℕ) × (Fin k →₀ ℕ), p₀ ∉ F₀ ×ˢ F₀ →
          ‖cf p₀.1 * cg p₀.2 * coord (monom (p₀.1 + p₀.2)) j‖ < ε := by
        intro p₀ hp₀
        have hle1 : ‖cf p₀.1 * cg p₀.2 * coord (monom (p₀.1 + p₀.2)) j‖ ≤
            ‖cf p₀.1‖ * ‖cg p₀.2‖ := by
          rw [norm_mul, norm_mul]
          exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (hmonom_norm _ j)
        refine lt_of_le_of_lt hle1 ?_
        rw [Finset.mem_product, not_and_or] at hp₀
        rcases hp₀ with h1p | h2p
        · have hlt : ‖cf p₀.1‖ < δ := lt_of_not_ge fun hge =>
            h1p (Finset.mem_union_left _
              ((finite_ge_of_tendsto_zero ((hT f.1).mp f.2) hδ).mem_toFinset.mpr hge))
          calc ‖cf p₀.1‖ * ‖cg p₀.2‖
              ≤ ‖cf p₀.1‖ * Mg := mul_le_mul_of_nonneg_left (hMg p₀.2) (norm_nonneg _)
            _ < (ε / Mg) * Mg :=
                mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt (min_le_left _ _)) hMg0
            _ = ε := div_mul_cancel₀ ε hMg0.ne'
        · have hlt : ‖cg p₀.2‖ < δ := lt_of_not_ge fun hge =>
            h2p (Finset.mem_union_right _
              ((finite_ge_of_tendsto_zero ((hT g.1).mp g.2) hδ).mem_toFinset.mpr hge))
          calc ‖cf p₀.1‖ * ‖cg p₀.2‖
              ≤ Mf * ‖cg p₀.2‖ := mul_le_mul_of_nonneg_right (hMf p₀.1) (norm_nonneg _)
            _ < Mf * (ε / Mf) :=
                mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt (min_le_right _ _)) hMf0
            _ = ε := mul_div_cancel₀ ε hMf0.ne'
      let A₁ : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) := S ×ˢ S
      let A₂ : Finset ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) := S.biUnion Finset.HasAntidiagonal.antidiagonal
      let term : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) → A :=
        fun p₀ => (cf p₀.1 * cg p₀.2) • monom (p₀.1 + p₀.2)
      have hPQ : P S * Q S = ∑ p₀ ∈ A₁, term p₀ := by
        simp only [P, Q, A₁, term, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_congr rfl fun p₀ _ => ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hmonom_add]
      have hR : R S = ∑ p₀ ∈ A₂, term p₀ := by
        simp only [R, A₂, term]
        rw [Finset.sum_biUnion (fun u _ w _ huw =>
          Finset.disjoint_left.mpr fun p₀ h1p h2p =>
            huw ((Finset.HasAntidiagonal.mem_antidiagonal.mp h1p).symm.trans (Finset.HasAntidiagonal.mem_antidiagonal.mp h2p)))]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [cfg, MvPowerSeries.coeff_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p₀ hp₀ => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hp₀]
      have hsub1 : F₀ ×ˢ F₀ ⊆ A₁ := Finset.product_subset_product
        (Finset.Subset.trans Finset.subset_union_left hS)
        (Finset.Subset.trans Finset.subset_union_left hS)
      have hsub2 : F₀ ×ˢ F₀ ⊆ A₂ := fun p₀ hp₀ => by
        rw [Finset.mem_product] at hp₀
        exact Finset.mem_biUnion.mpr ⟨p₀.1 + p₀.2,
          hS (Finset.mem_union_right _ (Finset.mem_image₂_of_mem hp₀.1 hp₀.2)),
          Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
      have hsplit : P S * Q S - R S =
          (∑ p₀ ∈ A₁ \ (F₀ ×ˢ F₀), term p₀) - (∑ p₀ ∈ A₂ \ (F₀ ×ˢ F₀), term p₀) := by
        rw [hPQ, hR, ← Finset.sum_sdiff hsub1, ← Finset.sum_sdiff hsub2]
        abel
      rw [Pi.zero_apply, dist_zero_right, hsplit, map_sub, Pi.sub_apply, sub_eq_add_neg]
      refine lt_of_le_of_lt (padic_nonarch p _ _) (max_lt ?_ ?_)
      · simp only [map_sum, Finset.sum_apply, term, map_smul, Pi.smul_apply, smul_eq_mul]
        exact padic_norm_sum_lt p _ _ hε fun p₀ hp₀ =>
          hterm_small p₀ (Finset.mem_sdiff.mp hp₀).2
      · rw [norm_neg]
        simp only [map_sum, Finset.sum_apply, term, map_smul, Pi.smul_apply, smul_eq_mul]
        exact padic_norm_sum_lt p _ _ hε fun p₀ hp₀ =>
          hterm_small p₀ (Finset.mem_sdiff.mp hp₀).2
    have hdiff : Tendsto (fun S => P S * Q S - R S) atTop (𝓝 0) := by
      have hc := (hcont_symm.tendsto 0).comp hdiff_coord
      rw [map_zero] at hc
      exact hc.congr fun S => LinearEquiv.symm_apply_apply coord _
    have hPQ_lim : Tendsto (fun S => P S * Q S) atTop (𝓝 (πFun f * πFun g)) :=
      Tendsto.mul (hhasSum f) (hhasSum g)
    have hR_lim : Tendsto (fun S => P S * Q S - (P S * Q S - R S)) atTop
        (𝓝 (πFun f * πFun g - 0)) := hPQ_lim.sub hdiff
    simp only [sub_sub_cancel, sub_zero] at hR_lim
    exact tendsto_nhds_unique (hhasSum (f * g)) hR_lim
  let π : T →ₐ[ℚ_[p]] A :=
    { toFun := πFun
      map_one' := hπ_one
      map_mul' := hπ_mul
      map_zero' := by simpa only [map_zero] using hπ_comm 0
      map_add' := hπ_add
      commutes' := hπ_comm }
  have hX_mem : ∀ i : Fin k, MvPowerSeries.X i ∈ T := fun i => by
    rw [hT, IsStrictlyConvergent, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Set.Finite.compl_mem_cofinite (Set.finite_singleton (Finsupp.single i 1))]
      with s hs
    have h0 : MvPowerSeries.coeff s (MvPowerSeries.X i : MvPowerSeries (Fin k) ℚ_[p]) = 0 := by
      rw [MvPowerSeries.coeff_X, if_neg (fun h => hs (Set.mem_singleton_iff.mpr h))]
    simpa [h0] using hε
  have hπ_X : ∀ i : Fin k, π ⟨MvPowerSeries.X i, hX_mem i⟩ = v i := fun i => by
    change πFun ⟨MvPowerSeries.X i, hX_mem i⟩ = v i
    rw [hπ_single (Finsupp.single i 1) ⟨MvPowerSeries.X i, hX_mem i⟩ fun s hs => by
      change MvPowerSeries.coeff s (MvPowerSeries.X i : MvPowerSeries (Fin k) ℚ_[p]) = 0
      rw [MvPowerSeries.coeff_X, if_neg hs]]
    change MvPowerSeries.coeff (Finsupp.single i 1)
      (MvPowerSeries.X i : MvPowerSeries (Fin k) ℚ_[p]) • monom (Finsupp.single i 1) = v i
    rw [MvPowerSeries.coeff_X, if_pos rfl, one_smul, hmonom_single]
  have hlift : ∀ a : A, ∃ f : T, π f = a ∧
      ∀ s : Fin k →₀ ℕ,
        (∃ i, MvPowerSeries.coeff s f.1 = coord a i) ∨ MvPowerSeries.coeff s f.1 = 0 := by
    intro a
    let f : T := ∑ i : Fin k, coord a i • (⟨MvPowerSeries.X i, hX_mem i⟩ : T)
    refine ⟨f, ?_, fun s => ?_⟩
    · simp only [f, map_sum, map_smul, hπ_X]
      apply coord.injective
      ext j
      simp only [map_sum, map_smul, v, LinearEquiv.apply_symm_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j (fun i _ hi => if_neg (Ne.symm hi))
        (fun h => absurd (Finset.mem_univ j) h), if_pos rfl]
    · have hfval : f.1 = ∑ i : Fin k, coord a i • (MvPowerSeries.X i :
          MvPowerSeries (Fin k) ℚ_[p]) := by
        simp [f]
      rw [hfval, map_sum]
      by_cases hex : ∃ i : Fin k, s = Finsupp.single i 1
      · obtain ⟨i₀, rfl⟩ := hex
        left
        refine ⟨i₀, ?_⟩
        rw [Finset.sum_eq_single i₀]
        · simp [MvPowerSeries.coeff_X]
        · intro i _ hi
          have hne : Finsupp.single i₀ 1 ≠ Finsupp.single i 1 := fun heq =>
            hi (Finsupp.single_left_injective one_ne_zero heq).symm
          simp [MvPowerSeries.coeff_X, hne]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · right
        push Not at hex
        exact Finset.sum_eq_zero fun i _ => by simp [MvPowerSeries.coeff_X, hex i]
  have himg : ∀ r : ℝ, 0 < r →
      π '' {f : T | ∀ s : Fin k →₀ ℕ, ‖MvPowerSeries.coeff s f.1‖ < r} =
        {a : A | ∀ j : Fin k, ‖coord a j‖ < r} := by
    intro r hr
    ext a
    constructor
    · rintro ⟨f, hf, rfl⟩ j
      change ‖coord (πFun f) j‖ < r
      simp only [πFun, LinearEquiv.apply_symm_apply]
      exact padic_norm_tsum_lt (hterm_tendsto f j) hr fun s => by
        rw [norm_mul]
        exact lt_of_le_of_lt
          (mul_le_of_le_one_right (norm_nonneg _) (hmonom_norm s j)) (hf s)
    · intro ha
      obtain ⟨f, hfa, hfc⟩ := hlift a
      refine ⟨f, fun s => ?_, hfa⟩
      rcases hfc s with ⟨i, hi⟩ | h0
      · rw [hi]; exact ha i
      · simp [h0, hr]
  refine ⟨inferInstance, inferInstance, k, T, π, hT,
    fun a => let ⟨f, hfa, _⟩ := hlift a; ⟨f, hfa⟩,
    fun r hr => ?_, fun U hU h0U => ?_⟩
  · rw [himg r hr]
    have heq : {a : A | ∀ j : Fin k, ‖coord a j‖ < r} =
        ⋂ j : Fin k, ((fun x : Fin k → ℚ_[p] => x j) ∘ coord) ⁻¹' Metric.ball 0 r := by
      ext a; simp [Metric.mem_ball, dist_zero_right]
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      Metric.isOpen_ball.preimage ((continuous_apply j).comp hcont)
  · have hopen : IsOpen (coord.symm ⁻¹' U) := hU.preimage hcont_symm
    have h0mem : (0 : Fin k → ℚ_[p]) ∈ coord.symm ⁻¹' U := by simpa using h0U
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
    refine ⟨r, hr, ?_⟩
    rw [himg r hr]
    intro a ha
    have hmem : coord a ∈ Metric.ball (0 : Fin k → ℚ_[p]) r := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
      exact ha
    simpa using hball hmem

private lemma isAffinoidAlgebra_triple_of_coords {p k : ℕ} [Fact p.Prime]
    (L : Type) [CommRing L] [Algebra ℚ_[p] L] [TopologicalSpace L]
    [IsTopologicalRing L] [T2Space L]
    (hT : ∀ m, ∃ T : Subalgebra ℚ_[p] (MvPowerSeries (Fin m) ℚ_[p]),
      ∀ f, f ∈ T ↔ IsStrictlyConvergent p m f)
    (coord : L ≃ₗ[ℚ_[p]] (Fin k → ℚ_[p]))
    (hcont : Continuous coord) (hcont_symm : Continuous coord.symm)
    (h1 : ∀ j, ‖coord 1 j‖ ≤ 1)
    (hmul : ∀ (a b : L) (r₁ r₂ : ℝ), 0 ≤ r₁ → 0 ≤ r₂ →
      (∀ j, ‖coord a j‖ ≤ r₁) → (∀ j, ‖coord b j‖ ≤ r₂) →
      ∀ j, ‖coord (a * b) j‖ ≤ r₁ * r₂) :
    IsAffinoidAlgebra p L ∧
      IsAffinoidAlgebra p (TrivSqZeroExt L L) ∧
      IsAffinoidAlgebra p (TrivSqZeroExt L (L × L)) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨T, hTm⟩ := hT k
    exact isAffinoidAlgebra_of_coords L T hTm coord hcont hcont_symm h1 hmul
  · obtain ⟨T, hTm⟩ := hT (k + k)
    let e := finSumFinEquiv (m := k) (n := k)
    let cD : TrivSqZeroExt L L ≃ₗ[ℚ_[p]] (Fin (k + k) → ℚ_[p]) :=
      { toFun := fun x j => Sum.elim (coord x.fst) (coord x.snd) (e.symm j)
        invFun := fun f =>
          TrivSqZeroExt.inl (coord.symm (fun i => f (e (Sum.inl i)))) +
          TrivSqZeroExt.inr (coord.symm (fun i => f (e (Sum.inr i))))
        left_inv := fun x => by ext <;> simp
        right_inv := fun f => by
          ext j
          obtain ⟨s, rfl⟩ := e.surjective j
          cases s <;> simp
        map_add' := fun x y => by ext j; cases hs : e.symm j <;> simp [hs]
        map_smul' := fun a x => by ext j; cases hs : e.symm j <;> simp [hs] }
    have hcD : Continuous cD := continuous_pi fun j => by
      change Continuous (fun x : TrivSqZeroExt L L =>
        Sum.elim (coord x.fst) (coord x.snd) (e.symm j))
      cases e.symm j with
      | inl i => exact (continuous_apply i).comp (hcont.comp TrivSqZeroExt.continuous_fst)
      | inr i => exact (continuous_apply i).comp (hcont.comp TrivSqZeroExt.continuous_snd)
    have hcDs : Continuous cD.symm :=
      (TrivSqZeroExt.continuous_inl.comp
        (hcont_symm.comp (continuous_pi fun i => continuous_apply (e (Sum.inl i))))).add
      (TrivSqZeroExt.continuous_inr.comp
        (hcont_symm.comp (continuous_pi fun i => continuous_apply (e (Sum.inr i)))))
    refine isAffinoidAlgebra_of_coords (TrivSqZeroExt L L) T hTm cD hcD hcDs
      (fun j => ?_) (fun a b r₁ r₂ hr₁ hr₂ ha hb j => ?_)
    · change ‖Sum.elim (coord (1 : L)) (coord (0 : L)) (e.symm j)‖ ≤ 1
      cases e.symm j with
      | inl i => exact h1 i
      | inr i => simp
    · have ha1 : ∀ i, ‖coord a.fst i‖ ≤ r₁ := fun i => by simpa [cD] using ha (e (Sum.inl i))
      have ha2 : ∀ i, ‖coord a.snd i‖ ≤ r₁ := fun i => by simpa [cD] using ha (e (Sum.inr i))
      have hb1 : ∀ i, ‖coord b.fst i‖ ≤ r₂ := fun i => by simpa [cD] using hb (e (Sum.inl i))
      have hb2 : ∀ i, ‖coord b.snd i‖ ≤ r₂ := fun i => by simpa [cD] using hb (e (Sum.inr i))
      change ‖Sum.elim (coord (a * b).fst) (coord (a * b).snd) (e.symm j)‖ ≤ r₁ * r₂
      cases e.symm j with
      | inl i => exact hmul a.fst b.fst r₁ r₂ hr₁ hr₂ ha1 hb1 i
      | inr i =>
        simp only [Sum.elim_inr, TrivSqZeroExt.snd_mul, map_add, Pi.add_apply]
        have h1m : a.fst • b.snd = a.fst * b.snd := rfl
        have h2m : MulOpposite.op b.fst • a.snd = a.snd * b.fst := rfl
        rw [h1m, h2m]
        refine (padic_nonarch p _ _).trans (max_le ?_ ?_)
        · exact hmul a.fst b.snd r₁ r₂ hr₁ hr₂ ha1 hb2 i
        · exact hmul a.snd b.fst r₁ r₂ hr₁ hr₂ ha2 hb1 i
  · obtain ⟨T, hTm⟩ := hT (k + (k + k))
    let e1 := finSumFinEquiv (m := k) (n := k + k)
    let e2 := finSumFinEquiv (m := k) (n := k)
    let cD2 : TrivSqZeroExt L (L × L) ≃ₗ[ℚ_[p]] (Fin (k + (k + k)) → ℚ_[p]) :=
      { toFun := fun x j =>
          Sum.elim (coord x.fst)
            (fun t => Sum.elim (coord x.snd.1) (coord x.snd.2) (e2.symm t)) (e1.symm j)
        invFun := fun f =>
          TrivSqZeroExt.inl (coord.symm (fun i => f (e1 (Sum.inl i)))) +
          TrivSqZeroExt.inr
            (coord.symm (fun i => f (e1 (Sum.inr (e2 (Sum.inl i))))),
             coord.symm (fun i => f (e1 (Sum.inr (e2 (Sum.inr i))))))
        left_inv := fun x => by ext <;> simp
        right_inv := fun f => by
          ext j
          obtain ⟨s, rfl⟩ := e1.surjective j
          cases s with
          | inl i => simp
          | inr t =>
            obtain ⟨u, rfl⟩ := e2.surjective t
            cases u <;> simp
        map_add' := fun x y => by
          ext j
          cases hs : e1.symm j with
          | inl i => simp [hs]
          | inr t => cases hu : e2.symm t <;> simp [hs, hu]
        map_smul' := fun a x => by
          ext j
          cases hs : e1.symm j with
          | inl i => simp [hs]
          | inr t => cases hu : e2.symm t <;> simp [hs, hu] }
    have hcD2 : Continuous cD2 := continuous_pi fun j => by
      change Continuous (fun x : TrivSqZeroExt L (L × L) =>
        Sum.elim (coord x.fst)
          (fun t => Sum.elim (coord x.snd.1) (coord x.snd.2) (e2.symm t)) (e1.symm j))
      cases hs : e1.symm j with
      | inl i => exact (continuous_apply i).comp (hcont.comp TrivSqZeroExt.continuous_fst)
      | inr t =>
        simp only [Sum.elim_inr]
        cases hu : e2.symm t with
        | inl i =>
          exact (continuous_apply i).comp
            (hcont.comp (continuous_fst.comp TrivSqZeroExt.continuous_snd))
        | inr i =>
          exact (continuous_apply i).comp
            (hcont.comp (continuous_snd.comp TrivSqZeroExt.continuous_snd))
    have hcD2s : Continuous cD2.symm :=
      (TrivSqZeroExt.continuous_inl.comp
        (hcont_symm.comp (continuous_pi fun i => continuous_apply (e1 (Sum.inl i))))).add
      (TrivSqZeroExt.continuous_inr.comp (Continuous.prodMk
        (hcont_symm.comp (continuous_pi fun i =>
          continuous_apply (e1 (Sum.inr (e2 (Sum.inl i))))))
        (hcont_symm.comp (continuous_pi fun i =>
          continuous_apply (e1 (Sum.inr (e2 (Sum.inr i))))))))
    refine isAffinoidAlgebra_of_coords (TrivSqZeroExt L (L × L)) T hTm cD2 hcD2 hcD2s
      (fun j => ?_) (fun a b r₁ r₂ hr₁ hr₂ ha hb j => ?_)
    · change ‖Sum.elim (coord (1 : L))
        (fun t => Sum.elim (coord (0 : L)) (coord (0 : L)) (e2.symm t)) (e1.symm j)‖ ≤ 1
      cases e1.symm j with
      | inl i => exact h1 i
      | inr t => cases e2.symm t <;> simp
    · have ha1 : ∀ i, ‖coord a.fst i‖ ≤ r₁ := fun i => by simpa [cD2] using ha (e1 (Sum.inl i))
      have ha2 : ∀ i, ‖coord a.snd.1 i‖ ≤ r₁ := fun i => by
        simpa [cD2] using ha (e1 (Sum.inr (e2 (Sum.inl i))))
      have ha3 : ∀ i, ‖coord a.snd.2 i‖ ≤ r₁ := fun i => by
        simpa [cD2] using ha (e1 (Sum.inr (e2 (Sum.inr i))))
      have hb1 : ∀ i, ‖coord b.fst i‖ ≤ r₂ := fun i => by simpa [cD2] using hb (e1 (Sum.inl i))
      have hb2 : ∀ i, ‖coord b.snd.1 i‖ ≤ r₂ := fun i => by
        simpa [cD2] using hb (e1 (Sum.inr (e2 (Sum.inl i))))
      have hb3 : ∀ i, ‖coord b.snd.2 i‖ ≤ r₂ := fun i => by
        simpa [cD2] using hb (e1 (Sum.inr (e2 (Sum.inr i))))
      change ‖Sum.elim (coord (a * b).fst)
        (fun t => Sum.elim (coord (a * b).snd.1) (coord (a * b).snd.2) (e2.symm t))
        (e1.symm j)‖ ≤ r₁ * r₂
      cases e1.symm j with
      | inl i => exact hmul a.fst b.fst r₁ r₂ hr₁ hr₂ ha1 hb1 i
      | inr t =>
        simp only [Sum.elim_inr]
        cases e2.symm t with
        | inl i =>
          have hfst : (a * b).snd.1 = a.fst * b.snd.1 + a.snd.1 * b.fst := rfl
          simp only [Sum.elim_inl, hfst, map_add, Pi.add_apply]
          refine (padic_nonarch p _ _).trans (max_le ?_ ?_)
          · exact hmul a.fst b.snd.1 r₁ r₂ hr₁ hr₂ ha1 hb2 i
          · exact hmul a.snd.1 b.fst r₁ r₂ hr₁ hr₂ ha2 hb1 i
        | inr i =>
          have hsnd : (a * b).snd.2 = a.fst * b.snd.2 + a.snd.2 * b.fst := rfl
          simp only [Sum.elim_inr, hsnd, map_add, Pi.add_apply]
          refine (padic_nonarch p _ _).trans (max_le ?_ ?_)
          · exact hmul a.fst b.snd.2 r₁ r₂ hr₁ hr₂ ha1 hb3 i
          · exact hmul a.snd.2 b.fst r₁ r₂ hr₁ hr₂ ha3 hb1 i

private lemma ultrametricExtQp (p : ℕ) [Fact p.Prime]
    (hT : ∀ m, ∃ T : Subalgebra ℚ_[p] (MvPowerSeries (Fin m) ℚ_[p]),
      ∀ f, f ∈ T ↔ IsStrictlyConvergent p m f) :
    UltrametricExt p ℚ_[p] := by
  let coord : ℚ_[p] ≃ₗ[ℚ_[p]] (Fin 1 → ℚ_[p]) :=
    { toFun := fun x _ => x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => congrArg f (Subsingleton.elim 0 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htriple := isAffinoidAlgebra_triple_of_coords ℚ_[p] hT coord
    (continuous_pi fun _ => continuous_id) (continuous_apply 0)
    (fun _ => by simp [coord])
    (fun a b r₁ r₂ hr₁ _ ha hb _ => by
      change ‖a * b‖ ≤ r₁ * r₂
      rw [norm_mul]
      exact mul_le_mul (ha 0) (hb 0) (norm_nonneg b) hr₁)
  exact
    { finDim := inferInstance
      norm_algMap := fun _ => rfl
      nonarch := padic_nonarch p
      quad_ann := fun c => ⟨2 * c, c ^ 2,
        by rw [two_mul]; exact (padic_nonarch p c c).trans (max_self _).le,
        norm_pow c 2,
        by change c ^ 2 - (2 * c) * c + c ^ 2 = 0; ring⟩
      isAff := htriple.1
      isAffDual := htriple.2.1
      isAffDual2 := htriple.2.2 }

/-! ### Section 11: Continuous square-root characters `κ` (odd `p` and `p = 2`) -/

private lemma padicInt_toZMod_locally_const {p : ℕ} [Fact p.Prime] (x y : ℤ_[p])
    (h : ‖x - y‖ < 1) : PadicInt.toZMod x = PadicInt.toZMod y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : (1 : ℝ) = ‖(u : ℤ_[p])‖ * ‖((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  have hle : ‖(u : ℤ_[p])‖ * ‖((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ ≤ ‖x - y‖ := by
    rw [hu]; exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  linarith

private lemma padicInt_toZModPow_locally_const {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (x y : ℤ_[p])
    (h : ‖x - y‖ < (p : ℝ)⁻¹ ^ n) : PadicInt.toZModPow n x = PadicInt.toZModPow n y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow (x - y) n).mp
    (by rw [_root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow]; exact h.le)

private lemma exists_odd_kappa_omega {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (odd_padic_sqrt1 : ∀ x : ℤ_[p], PadicInt.toZMod x = 1 →
      ∃! y : ℤ_[p], y ^ 2 = x ∧ PadicInt.toZMod y = 1)
    (odd_teichmuller : ∀ u : (ZMod p)ˣ,
      ∃! w : ℤ_[p], w ^ (p - 1) = 1 ∧ PadicInt.toZMod w = (u : ZMod p))
    (ζ : ℕ → QBar) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (χ : GalQ →* ℤ_[p]ˣ) (hχ_cont : Continuous (fun g => (χ g : ℤ_[p])))
    (hχ : ∀ g n, g (ζ n) = ζ n ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val) :
    ∃ (ω : GalQ →* ℤ_[p]ˣ) (κ : GalQ →* ℚ_[p]ˣ),
      (∀ g : GalQ, g (ζ 1) = ζ 1 → ω g = 1) ∧
      Continuous (fun g => (κ g : ℚ_[p])) ∧
      (∀ g : GalQ, (κ g : ℚ_[p]) ^ 2 = (((χ g * (ω g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) := by
  let tv : (ZMod p)ˣ → ℤ_[p] := fun u => (odd_teichmuller u).choose
  have htv : ∀ u, tv u ^ (p - 1) = 1 ∧ PadicInt.toZMod (tv u) = (u : ZMod p) :=
    fun u => (odd_teichmuller u).choose_spec.1
  have htv_eq : ∀ (u : (ZMod p)ˣ) (w : ℤ_[p]),
      w ^ (p - 1) = 1 → PadicInt.toZMod w = (u : ZMod p) → w = tv u :=
    fun u w h1 h2 => (odd_teichmuller u).choose_spec.2 w ⟨h1, h2⟩
  have htv_one : tv 1 = 1 := (htv_eq 1 1 (one_pow _) (by simp)).symm
  have htv_mul : ∀ u₁ u₂, tv (u₁ * u₂) = tv u₁ * tv u₂ := fun u₁ u₂ =>
    (htv_eq (u₁ * u₂) (tv u₁ * tv u₂)
      (by rw [mul_pow, (htv u₁).1, (htv u₂).1, one_mul])
      (by rw [map_mul, (htv u₁).2, (htv u₂).2, Units.val_mul])).symm
  let teich : (ZMod p)ˣ →* ℤ_[p]ˣ :=
    { toFun := fun u => ⟨tv u, tv u⁻¹,
        by rw [← htv_mul, mul_inv_cancel, htv_one],
        by rw [← htv_mul, inv_mul_cancel, htv_one]⟩
      map_one' := Units.ext htv_one
      map_mul' := fun u₁ u₂ => Units.ext (htv_mul u₁ u₂) }
  let toZU : ℤ_[p]ˣ →* (ZMod p)ˣ := Units.map PadicInt.toZMod.toMonoidHom
  let ω : GalQ →* ℤ_[p]ˣ := teich.comp (toZU.comp χ)
  have hω_fix : ∀ g : GalQ, g (ζ 1) = ζ 1 → ω g = 1 := fun g hgz => by
    have hζ1 : IsPrimitiveRoot (ζ 1) p := by simpa using hζ 1
    have hk_eq : ζ 1 ^ (PadicInt.toZModPow 1 (χ g : ℤ_[p])).val = ζ 1 ^ 1 :=
      (hχ g 1).symm.trans (hgz.trans (pow_one _).symm)
    have hlt : (PadicInt.toZModPow 1 (χ g : ℤ_[p])).val < p := by
      simpa using (PadicInt.toZModPow 1 (χ g : ℤ_[p])).val_lt
    have hk1 : (PadicInt.toZModPow 1 (χ g : ℤ_[p])).val = 1 :=
      hζ1.pow_inj hlt hp.out.one_lt hk_eq
    have hto1 : PadicInt.toZMod (χ g : ℤ_[p]) = 1 := by
      have hker : (χ g : ℤ_[p]) - ((PadicInt.toZModPow 1 (χ g : ℤ_[p])).val : ℤ_[p]) ∈
          RingHom.ker (PadicInt.toZModPow 1) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton] at hker
      obtain ⟨c₀, hc₀⟩ := hker
      have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by
        rw [← map_zero PadicInt.toZMod]
        exact padicInt_toZMod_locally_const (p : ℤ_[p]) 0 (by
          rw [sub_zero, PadicInt.norm_p]
          exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt))
      have h0 : PadicInt.toZMod ((χ g : ℤ_[p]) -
          ((PadicInt.toZModPow 1 (χ g : ℤ_[p])).val : ℤ_[p])) = 0 := by
        rw [hc₀, map_mul, hp0, zero_mul]
      rwa [map_sub, sub_eq_zero, map_natCast, hk1, Nat.cast_one] at h0
    have hu1 : toZU (χ g) = 1 := Units.ext hto1
    change teich (toZU (χ g)) = 1
    rw [hu1, map_one]
  let y : GalQ →* ℤ_[p]ˣ :=
    { toFun := fun g => χ g * (ω g)⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
  have hy_mod : ∀ g : GalQ, PadicInt.toZMod (y g : ℤ_[p]) = 1 := fun g => by
    have hω_mod : toZU (ω g) = toZU (χ g) := Units.ext (htv (toZU (χ g))).2
    have : toZU (y g) = 1 := by
      change toZU (χ g * (ω g)⁻¹) = 1
      rw [map_mul, map_inv, hω_mod, mul_inv_cancel]
    exact congrArg Units.val this
  let sv : GalQ → ℤ_[p] := fun g => (odd_padic_sqrt1 (y g : ℤ_[p]) (hy_mod g)).choose
  have hsv : ∀ g, sv g ^ 2 = (y g : ℤ_[p]) ∧ PadicInt.toZMod (sv g) = 1 :=
    fun g => (odd_padic_sqrt1 (y g : ℤ_[p]) (hy_mod g)).choose_spec.1
  have hsv_eq : ∀ g w, w ^ 2 = (y g : ℤ_[p]) → PadicInt.toZMod w = 1 → w = sv g :=
    fun g w h1 h2 => (odd_padic_sqrt1 (y g : ℤ_[p]) (hy_mod g)).choose_spec.2 w ⟨h1, h2⟩
  have hsv_one : sv 1 = 1 := (hsv_eq 1 1 (by simp) (by simp)).symm
  have hsv_mul : ∀ g₁ g₂, sv (g₁ * g₂) = sv g₁ * sv g₂ := fun g₁ g₂ =>
    (hsv_eq (g₁ * g₂) (sv g₁ * sv g₂)
      (by rw [mul_pow, (hsv g₁).1, (hsv g₂).1, map_mul, Units.val_mul])
      (by rw [map_mul, (hsv g₁).2, (hsv g₂).2, one_mul])).symm
  let sHom : GalQ →* ℤ_[p]ˣ :=
    { toFun := fun g => ⟨sv g, sv g⁻¹,
        by rw [← hsv_mul, mul_inv_cancel, hsv_one],
        by rw [← hsv_mul, inv_mul_cancel, hsv_one]⟩
      map_one' := Units.ext hsv_one
      map_mul' := fun g₁ g₂ => Units.ext (hsv_mul g₁ g₂) }
  let coeHom : ℤ_[p] →* ℚ_[p] :=
    { toFun := fun x => (x : ℚ_[p])
      map_one' := rfl
      map_mul' := fun _ _ => PadicInt.coe_mul _ _ }
  let κ : GalQ →* ℚ_[p]ˣ := (Units.map coeHom).comp sHom
  have hω_inv_cont : Continuous (fun g => (((ω g)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [(Metric.continuousAt_iff'.mp (hχ_cont.continuousAt (x := g₀))) 1 one_pos]
      with g hg
    rw [dist_eq_norm] at hg
    have heq : toZU (χ g) = toZU (χ g₀) :=
      Units.ext (padicInt_toZMod_locally_const _ _ hg)
    have hωeq : ω g = ω g₀ := congrArg teich heq
    simp [hωeq, hε]
  have hy_cont : Continuous (fun g => (y g : ℤ_[p])) := hχ_cont.mul hω_inv_cont
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 => by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hdvd).resolve_left hp.out.ne_one)
  have hsv_cont : Continuous sv := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    filter_upwards [(Metric.continuousAt_iff'.mp (hy_cont.continuousAt (x := g₀))) ε hε] with g hg
    have hsum_mod : PadicInt.toZMod (sv g + sv g₀) = 2 := by
      rw [map_add, (hsv g).2, (hsv g₀).2]; norm_num
    have hsum_norm : ‖sv g + sv g₀‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt =>
        h2_ne (by
          rw [← hsum_mod]
          simpa using padicInt_toZMod_locally_const (sv g + sv g₀) 0 (by simpa using hlt)))
    have hprod : (sv g - sv g₀) * (sv g + sv g₀) = (y g : ℤ_[p]) - (y g₀ : ℤ_[p]) := by
      rw [← (hsv g).1, ← (hsv g₀).1]; ring
    rw [dist_eq_norm] at hg ⊢
    calc ‖sv g - sv g₀‖ = ‖sv g - sv g₀‖ * ‖sv g + sv g₀‖ := by rw [hsum_norm, mul_one]
      _ = ‖(y g : ℤ_[p]) - (y g₀ : ℤ_[p])‖ := by rw [← norm_mul, hprod]
      _ < ε := hg
  have hcoe_cont : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) :=
    continuous_subtype_val
  refine ⟨ω, κ, hω_fix, hcoe_cont.comp hsv_cont, fun g => ?_⟩
  change (sv g : ℚ_[p]) ^ 2 = ((y g : ℤ_[p]) : ℚ_[p])
  rw [← PadicInt.coe_pow, (hsv g).1]

private lemma zmod4_unit_cases (u : (ZMod 4)ˣ) : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
  have hlt : (u : ZMod 4).val < 4 := (u : ZMod 4).val_lt
  have huv1 : (u : ZMod 4) * ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) = 1 := Units.mul_inv u
  have hne0 : (u : ZMod 4).val ≠ 0 := fun h0 => by
    have hu0 : (u : ZMod 4) = 0 := by
      rw [← ZMod.natCast_zmod_val (u : ZMod 4), h0, Nat.cast_zero]
    rw [hu0, zero_mul] at huv1
    have hv := congrArg ZMod.val huv1; change 0 = 1 at hv; omega
  have hne2 : (u : ZMod 4).val ≠ 2 := fun h2 => by
    have hu2 : (u : ZMod 4) = 2 := by rw [← ZMod.natCast_zmod_val (u : ZMod 4), h2, Nat.cast_ofNat]
    have hmul : (2 : ZMod 4) * ((u : ZMod 4) * ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4)) = 0 := by
      rw [← mul_assoc, hu2]
      have h22 : (2 : ZMod 4) * 2 = ((4 : ℕ) : ZMod 4) := by norm_num
      rw [h22, ZMod.natCast_self, zero_mul]
    rw [huv1, mul_one] at hmul
    have hv := congrArg ZMod.val hmul
    change 2 % 4 = 0 at hv
    omega
  have hor : (u : ZMod 4).val = 1 ∨ (u : ZMod 4).val = 3 := by omega
  rcases hor with h1 | h3
  · left; rw [← ZMod.natCast_zmod_val (u : ZMod 4), h1, Nat.cast_one]
  · right; rw [← ZMod.natCast_zmod_val (u : ZMod 4), h3]; rfl

private lemma exists_two_kappa_omega
    {EL : Type} [NormedField EL] [Algebra ℚ_[2] EL]
    (hcont_alg : Continuous (algebraMap ℚ_[2] EL))
    (sn3 : EL) (hsn3_sq : sn3 ^ 2 = algebraMap ℚ_[2] EL (-3))
    (two_padic_sqrt1 : ∀ x : ℤ_[2], PadicInt.toZModPow 3 x = 1 →
      ∃! y : ℤ_[2], y ^ 2 = x ∧ PadicInt.toZModPow 2 y = 1)
    (ζ : ℕ → QBar) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (2 ^ n))
    (χ : GalQ →* ℤ_[2]ˣ) (hχ_cont : Continuous (fun g => (χ g : ℤ_[2])))
    (hχ : ∀ g n, g (ζ n) = ζ n ^ (PadicInt.toZModPow n (χ g : ℤ_[2])).val) :
    ∃ (ω : GalQ →* ℤ_[2]ˣ) (κ : GalQ →* ELˣ),
      (∀ g : GalQ, g (ζ 2) = ζ 2 → ω g = 1) ∧
      Continuous (fun g => (κ g : EL)) ∧
      (∀ g : GalQ, (κ g : EL) ^ 2 =
        algebraMap ℚ_[2] EL (((χ g * (ω g)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2])) := by
  have h1ne3_4 : (1 : ZMod 4) ≠ 3 := fun h => by
    have hv := congrArg ZMod.val h; change 1 = 3 % 4 at hv; omega
  have h3eq_neg1 : (3 : ZMod 4) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    change ((4 : ℕ) : ZMod 4) = 0; exact ZMod.natCast_self 4
  let toZ4 : ℤ_[2]ˣ →* (ZMod 4)ˣ := Units.map (PadicInt.toZModPow 2).toMonoidHom
  let sgn4 : (ZMod 4)ˣ →* ℤ_[2]ˣ :=
    { toFun := fun u => if (u : ZMod 4) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun u₁ u₂ => by
        rcases zmod4_unit_cases u₁ with h1 | h1 <;> rcases zmod4_unit_cases u₂ with h2 | h2
        · simp [Units.val_mul, h1, h2]
        · simp [Units.val_mul, h1, h2, h1ne3_4.symm]
        · simp [Units.val_mul, h1, h2, h1ne3_4.symm]
        · have h33 : (3 : ZMod 4) * 3 = 1 := by rw [h3eq_neg1]; ring
          simp [Units.val_mul, h1, h2, h1ne3_4.symm, h33] }
  let ω : GalQ →* ℤ_[2]ˣ := sgn4.comp (toZ4.comp χ)
  have hω_fix : ∀ g : GalQ, g (ζ 2) = ζ 2 → ω g = 1 := fun g hgz => by
    have hζ2 : IsPrimitiveRoot (ζ 2) 4 := by simpa using hζ 2
    have hk_eq : ζ 2 ^ (PadicInt.toZModPow 2 (χ g : ℤ_[2])).val = ζ 2 ^ 1 := by
      rw [pow_one, ← hχ g 2, hgz]
    have hlt : (PadicInt.toZModPow 2 (χ g : ℤ_[2])).val < 4 :=
      (PadicInt.toZModPow 2 (χ g : ℤ_[2])).val_lt
    have hk1 : (PadicInt.toZModPow 2 (χ g : ℤ_[2])).val = 1 :=
      hζ2.pow_inj hlt (by norm_num) hk_eq
    have hu1 : ((toZ4 (χ g) : (ZMod 4)ˣ) : ZMod 4) = 1 := by
      change PadicInt.toZModPow 2 (χ g : ℤ_[2]) = 1
      rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 2 (χ g : ℤ_[2])), hk1, Nat.cast_one]
    exact if_pos hu1
  let y : GalQ →* ℤ_[2]ˣ :=
    { toFun := fun g => χ g * (ω g)⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
  have hy_mod4 : ∀ g : GalQ, PadicInt.toZModPow 2 (y g : ℤ_[2]) = 1 := fun g => by
    change PadicInt.toZModPow 2 ((χ g : ℤ_[2]) * (((ω g)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) = 1
    rw [map_mul]
    rcases zmod4_unit_cases (toZ4 (χ g)) with h1 | h3
    · have hω1 : ω g = 1 := if_pos h1
      have h1' : PadicInt.toZModPow 2 (χ g : ℤ_[2]) = 1 := h1
      simp [hω1, h1']
    · have hω1 : ω g = -1 := if_neg (h3 ▸ h1ne3_4.symm)
      have h3' : PadicInt.toZModPow 2 (χ g : ℤ_[2]) = 3 := h3
      have hinv : (((-1 : ℤ_[2]ˣ)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = -1 := by
        have : (-1 : ℤ_[2]ˣ)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (Units.ext (by norm_num))
        rw [this]; rfl
      rw [hω1, hinv, h3', map_neg, map_one, h3eq_neg1]; ring
  let u8 : GalQ → ZMod 8 := fun g => PadicInt.toZModPow 3 (y g : ℤ_[2])
  have hu8_cases : ∀ g : GalQ, u8 g = 1 ∨ u8 g = 5 := fun g => by
    have hcast : ZMod.castHom (show 2 ^ 2 ∣ 2 ^ 3 by norm_num) (ZMod (2 ^ 2)) (u8 g) = 1 := by
      rw [← hy_mod4 g]
      exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow 2 3 (by omega)) (y g : ℤ_[2])
    have hcast' : ((u8 g).val : ZMod 4) = 1 := by
      have : ZMod.castHom (show 2 ^ 2 ∣ 2 ^ 3 by norm_num) (ZMod (2 ^ 2))
          (((u8 g).val : ℕ) : ZMod 8) = ((u8 g).val : ZMod 4) := map_natCast _ _
      rwa [ZMod.natCast_zmod_val] at this
    have hv := congrArg ZMod.val hcast'
    change (u8 g).val % 4 = 1 at hv
    have hlt : (u8 g).val < 8 := (u8 g).val_lt
    have hor : (u8 g).val = 1 ∨ (u8 g).val = 5 := by omega
    rcases hor with h1 | h5
    · left; rw [← ZMod.natCast_zmod_val (u8 g), h1, Nat.cast_one]
    · right; rw [← ZMod.natCast_zmod_val (u8 g), h5]; rfl
  have h1ne5 : (1 : ZMod 8) ≠ 5 := fun h => by
    have hv := congrArg ZMod.val h; change 1 = 5 % 8 at hv; omega
  have hneg3_mul5 : (-3 : ZMod 8) * 5 = 1 := by
    have : (-3 : ZMod 8) * 5 - 1 = -(((16 : ℕ) : ZMod 8)) := by norm_num
    have h16 : ((16 : ℕ) : ZMod 8) = 2 * ((8 : ℕ) : ZMod 8) := by norm_num
    exact sub_eq_zero.mp (by rw [this, h16, ZMod.natCast_self, mul_zero, neg_zero])
  have h55 : (5 : ZMod 8) * 5 = 1 := by
    have : (5 : ZMod 8) * 5 - 1 = 3 * ((8 : ℕ) : ZMod 8) := by norm_num
    exact sub_eq_zero.mp (by rw [this, ZMod.natCast_self, mul_zero])
  have hneg3_mod8 : ∀ g : GalQ, u8 g ≠ 1 → PadicInt.toZModPow 3 (-3 * (y g : ℤ_[2])) = 1 := by
    intro g hne
    have h5 : u8 g = 5 := (hu8_cases g).resolve_left hne
    change PadicInt.toZModPow 3 (-3 * (y g : ℤ_[2])) = 1
    have hm3 : PadicInt.toZModPow 3 (-3 : ℤ_[2]) = (-3 : ZMod 8) := by
      rw [show (-3 : ℤ_[2]) = -((3 : ℕ) : ℤ_[2]) by norm_num, map_neg, map_natCast]; norm_num
    have hy5 : PadicInt.toZModPow 3 (y g : ℤ_[2]) = (5 : ZMod 8) := h5
    rw [map_mul, hm3, hy5]
    exact hneg3_mul5
  have hneg3_unit : IsUnit (-3 : ℤ_[2]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
    have h0 : PadicInt.toZMod (-3 : ℤ_[2]) = 0 := by
      simpa using padicInt_toZMod_locally_const (-3 : ℤ_[2]) 0 (by simpa using hlt)
    have h1 : PadicInt.toZMod (-3 : ℤ_[2]) = 1 := by
      have : (-3 : ZMod 2) - 1 = -(2 * ((2 : ℕ) : ZMod 2)) := by norm_num
      rw [show (-3 : ℤ_[2]) = -((3 : ℕ) : ℤ_[2]) by norm_num, map_neg, map_natCast]
      exact sub_eq_zero.mp (by rw [show -((3 : ℕ) : ZMod 2) = (-3 : ZMod 2) by norm_num,
        this, ZMod.natCast_self, mul_zero, neg_zero])
    exact one_ne_zero (h1.symm.trans h0)
  obtain ⟨uNeg3, huNeg3⟩ := hneg3_unit
  let inv3 : ℤ_[2] := ((uNeg3⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
  have hinv3_mul : (-3 : ℤ_[2]) * inv3 = 1 := by
    rw [← huNeg3]; exact Units.mul_inv uNeg3
  have hneg3_mod4 : PadicInt.toZModPow 2 (-3 : ℤ_[2]) = 1 := by
    have : (-3 : ZMod 4) - 1 = -((4 : ℕ) : ZMod 4) := by norm_num
    rw [show (-3 : ℤ_[2]) = -((3 : ℕ) : ℤ_[2]) by norm_num, map_neg, map_natCast]
    exact sub_eq_zero.mp (by rw [show -((3 : ℕ) : ZMod 4) = (-3 : ZMod 4) by norm_num,
      this, ZMod.natCast_self, neg_zero])
  have hinv3_mod4 : PadicInt.toZModPow 2 inv3 = 1 := by
    have := congrArg (PadicInt.toZModPow 2) hinv3_mul
    rwa [map_mul, hneg3_mod4, one_mul, map_one] at this
  let toEL : ℤ_[2] →+* EL := (algebraMap ℚ_[2] EL).comp
    { toFun := fun x : ℤ_[2] => (x : ℚ_[2])
      map_one' := rfl
      map_mul' := fun _ _ => PadicInt.coe_mul _ _
      map_zero' := rfl
      map_add' := fun _ _ => PadicInt.coe_add _ _ }
  have hsn3_sq' : sn3 ^ 2 = toEL (-3) := by
    rw [hsn3_sq]; rfl
  have hsn3_inv_sq : (sn3⁻¹) ^ 2 = toEL inv3 := by
    rw [inv_pow, hsn3_sq']
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← map_mul, hinv3_mul, map_one]
  let sq1 : ∀ x : ℤ_[2], PadicInt.toZModPow 3 x = 1 → ℤ_[2] :=
    fun x hx => (two_padic_sqrt1 x hx).choose
  have hsq1 : ∀ x hx, sq1 x hx ^ 2 = x ∧ PadicInt.toZModPow 2 (sq1 x hx) = 1 :=
    fun x hx => (two_padic_sqrt1 x hx).choose_spec.1
  have hsq1_eq : ∀ x hx w, w ^ 2 = x → PadicInt.toZModPow 2 w = 1 → w = sq1 x hx :=
    fun x hx w h1 h2 => (two_padic_sqrt1 x hx).choose_spec.2 w ⟨h1, h2⟩
  let kv : GalQ → EL := fun g =>
    if h : u8 g = 1 then toEL (sq1 (y g : ℤ_[2]) h)
    else sn3⁻¹ * toEL (sq1 (-3 * (y g : ℤ_[2])) (hneg3_mod8 g h))
  have hu8_mul : ∀ g₁ g₂, u8 (g₁ * g₂) = u8 g₁ * u8 g₂ := fun g₁ g₂ => by
    simp only [u8, map_mul, Units.val_mul]
  have hkv_one : kv 1 = 1 := by
    have h1 : u8 1 = 1 := by simp [u8]
    simp only [kv, dif_pos h1]
    have hs : sq1 (y 1 : ℤ_[2]) h1 = 1 := (hsq1_eq _ h1 1 (by simp) (by simp)).symm
    rw [hs, map_one]
  have hkv_mul : ∀ g₁ g₂, kv (g₁ * g₂) = kv g₁ * kv g₂ := by
    intro g₁ g₂
    by_cases h1 : u8 g₁ = 1 <;> by_cases h2 : u8 g₂ = 1
    · have h12 : u8 (g₁ * g₂) = 1 := by rw [hu8_mul, h1, h2, one_mul]
      simp only [kv, dif_pos h1, dif_pos h2, dif_pos h12, ← map_mul]
      congr 1
      refine (hsq1_eq _ h12 _ ?_ ?_).symm
      · rw [mul_pow, (hsq1 _ h1).1, (hsq1 _ h2).1, map_mul, Units.val_mul]
      · rw [map_mul, (hsq1 _ h1).2, (hsq1 _ h2).2, one_mul]
    · have h2' : u8 g₂ = 5 := (hu8_cases g₂).resolve_left h2
      have h12 : u8 (g₁ * g₂) ≠ 1 := by rw [hu8_mul, h1, h2', one_mul]; exact h1ne5.symm
      simp only [kv, dif_pos h1, dif_neg h2, dif_neg h12]
      rw [mul_left_comm (toEL _), ← map_mul]
      congr 1; congr 1
      refine (hsq1_eq _ (hneg3_mod8 _ h12) _ ?_ ?_).symm
      · rw [mul_pow, (hsq1 _ h1).1, (hsq1 _ (hneg3_mod8 g₂ h2)).1, map_mul, Units.val_mul]; ring
      · rw [map_mul, (hsq1 _ h1).2, (hsq1 _ (hneg3_mod8 g₂ h2)).2, one_mul]
    · have h1' : u8 g₁ = 5 := (hu8_cases g₁).resolve_left h1
      have h12 : u8 (g₁ * g₂) ≠ 1 := by rw [hu8_mul, h1', h2, mul_one]; exact h1ne5.symm
      simp only [kv, dif_neg h1, dif_pos h2, dif_neg h12, mul_assoc, ← map_mul]
      congr 1; congr 1
      refine (hsq1_eq _ (hneg3_mod8 _ h12) _ ?_ ?_).symm
      · rw [mul_pow, (hsq1 _ (hneg3_mod8 g₁ h1)).1, (hsq1 _ h2).1, map_mul, Units.val_mul]; ring
      · rw [map_mul, (hsq1 _ (hneg3_mod8 g₁ h1)).2, (hsq1 _ h2).2, one_mul]
    · have h1' : u8 g₁ = 5 := (hu8_cases g₁).resolve_left h1
      have h2' : u8 g₂ = 5 := (hu8_cases g₂).resolve_left h2
      have h12 : u8 (g₁ * g₂) = 1 := by rw [hu8_mul, h1', h2', h55]
      simp only [kv, dif_neg h1, dif_neg h2, dif_pos h12]
      have hrew : sn3⁻¹ * toEL (sq1 (-3 * (y g₁ : ℤ_[2])) (hneg3_mod8 g₁ h1)) *
          (sn3⁻¹ * toEL (sq1 (-3 * (y g₂ : ℤ_[2])) (hneg3_mod8 g₂ h2))) =
          (sn3⁻¹) ^ 2 * (toEL (sq1 (-3 * (y g₁ : ℤ_[2])) (hneg3_mod8 g₁ h1)) *
            toEL (sq1 (-3 * (y g₂ : ℤ_[2])) (hneg3_mod8 g₂ h2))) := by ring
      rw [hrew, hsn3_inv_sq, ← map_mul, ← map_mul]
      congr 1
      refine (hsq1_eq _ h12 _ ?_ ?_).symm
      · rw [mul_pow, mul_pow, (hsq1 _ (hneg3_mod8 g₁ h1)).1, (hsq1 _ (hneg3_mod8 g₂ h2)).1,
          map_mul, Units.val_mul]
        linear_combination ((-3 : ℤ_[2]) * inv3 + 1) * (y g₁ : ℤ_[2]) * (y g₂ : ℤ_[2]) * hinv3_mul
      · rw [map_mul, map_mul, hinv3_mod4, (hsq1 _ (hneg3_mod8 g₁ h1)).2,
          (hsq1 _ (hneg3_mod8 g₂ h2)).2, one_mul, one_mul]
  let κ : GalQ →* ELˣ :=
    { toFun := fun g => ⟨kv g, kv g⁻¹,
        by rw [← hkv_mul, mul_inv_cancel, hkv_one],
        by rw [← hkv_mul, inv_mul_cancel, hkv_one]⟩
      map_one' := Units.ext hkv_one
      map_mul' := fun g₁ g₂ => Units.ext (hkv_mul g₁ g₂) }
  have hkv_sq : ∀ g : GalQ, (κ g : EL) ^ 2 = toEL (y g : ℤ_[2]) := fun g => by
    change kv g ^ 2 = toEL (y g : ℤ_[2])
    by_cases h : u8 g = 1
    · simp only [kv, dif_pos h, ← map_pow, (hsq1 _ h).1]
    · simp only [kv, dif_neg h, mul_pow, hsn3_inv_sq, ← map_pow,
        (hsq1 _ (hneg3_mod8 g h)).1, ← map_mul]
      congr 1
      linear_combination (y g : ℤ_[2]) * hinv3_mul
  have hω_inv_cont : Continuous (fun g => (((ω g)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) := by
    rw [continuous_iff_continuousAt]
    intro g₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 2 := by norm_num
    filter_upwards [(Metric.continuousAt_iff'.mp (hχ_cont.continuousAt (x := g₀))) _ hr]
      with g hg
    rw [dist_eq_norm] at hg
    have heq : toZ4 (χ g) = toZ4 (χ g₀) :=
      Units.ext (padicInt_toZModPow_locally_const 2 _ _ hg)
    have hωeq : ω g = ω g₀ := congrArg sgn4 heq
    simp [hωeq, hε]
  have hy_cont : Continuous (fun g => (y g : ℤ_[2])) := hχ_cont.mul hω_inv_cont
  have htoEL_cont : Continuous toEL := hcont_alg.comp continuous_subtype_val
  have hsq1_lip : ∀ (a b : ℤ_[2]) (ha : PadicInt.toZModPow 3 a = 1)
      (hb : PadicInt.toZModPow 3 b = 1), ‖sq1 a ha - sq1 b hb‖ ≤ 4 * ‖a - b‖ := by
    intro a b ha hb
    have hsum_ge : (2 : ℝ)⁻¹ ^ 2 ≤ ‖sq1 a ha + sq1 b hb‖ := not_lt.mp fun hlt => by
      have h0 : PadicInt.toZModPow 2 (sq1 a ha + sq1 b hb) = 0 := by
        simpa using padicInt_toZModPow_locally_const 2 (sq1 a ha + sq1 b hb) 0 (by simpa using hlt)
      rw [RingHom.map_add, (hsq1 a ha).2, (hsq1 b hb).2] at h0
      have hv := congrArg ZMod.val h0
      change (1 + 1) % 4 = 0 at hv; omega
    have hprod : ‖a - b‖ = ‖sq1 a ha - sq1 b hb‖ * ‖sq1 a ha + sq1 b hb‖ := by
      rw [← norm_mul]
      congr 1
      linear_combination -(hsq1 a ha).1 + (hsq1 b hb).1
    have hle := mul_le_mul_of_nonneg_left hsum_ge (norm_nonneg (sq1 a ha - sq1 b hb))
    linarith
  have hkv_cont : Continuous kv := by
    rw [continuous_iff_continuousAt]
    intro g₀
    have hr8 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ 3 := by norm_num
    have hsame : ∀ᶠ g in 𝓝 g₀, u8 g = u8 g₀ := by
      filter_upwards [(Metric.continuousAt_iff'.mp (hy_cont.continuousAt (x := g₀))) _ hr8]
        with g hg
      exact padicInt_toZModPow_locally_const 3 _ _ (by simpa [dist_eq_norm] using hg)
    by_cases h0 : u8 g₀ = 1
    · have hsub : ContinuousAt (fun g =>
          if h : u8 g = 1 then sq1 (y g : ℤ_[2]) h else 0) g₀ := by
        rw [Metric.continuousAt_iff']
        intro ε hε
        filter_upwards [hsame,
          (Metric.continuousAt_iff'.mp (hy_cont.continuousAt (x := g₀))) (ε / 4) (by linarith)]
          with g hgu hgd
        have hg1 : u8 g = 1 := hgu.trans h0
        simp only [dif_pos hg1, dif_pos h0, dist_eq_norm]
        rw [dist_eq_norm] at hgd
        linarith [hsq1_lip _ _ hg1 h0]
      refine (htoEL_cont.continuousAt.comp hsub).congr ?_
      filter_upwards [hsame] with g hgu
      have hg1 : u8 g = 1 := hgu.trans h0
      simp [Function.comp, kv, dif_pos hg1]
    · have hsub : ContinuousAt (fun g =>
          if h : u8 g = 1 then 0
          else sq1 (-3 * (y g : ℤ_[2])) (hneg3_mod8 g h)) g₀ := by
        rw [Metric.continuousAt_iff']
        intro ε hε
        filter_upwards [hsame,
          (Metric.continuousAt_iff'.mp (hy_cont.continuousAt (x := g₀))) (ε / 4) (by linarith)]
          with g hgu hgd
        have hgn : u8 g ≠ 1 := fun h1 => h0 (hgu.symm.trans h1)
        simp only [dif_neg hgn, dif_neg h0, dist_eq_norm]
        rw [dist_eq_norm] at hgd
        have hlip := hsq1_lip _ _ (hneg3_mod8 g hgn) (hneg3_mod8 g₀ h0)
        have hmul_le : ‖(-3 : ℤ_[2]) * (y g : ℤ_[2]) - (-3 : ℤ_[2]) * (y g₀ : ℤ_[2])‖ ≤
            ‖(y g : ℤ_[2]) - (y g₀ : ℤ_[2])‖ := by
          rw [← mul_sub, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
        linarith
      refine ((continuousAt_const (y := sn3⁻¹)).mul (htoEL_cont.continuousAt.comp hsub)).congr ?_
      filter_upwards [hsame] with g hgu
      have hgn : u8 g ≠ 1 := fun h1 => h0 (hgu.symm.trans h1)
      simp [Function.comp, kv, dif_neg hgn]
  exact ⟨ω, κ, hω_fix, hkv_cont, hkv_sq⟩

/-! ### Section 12: Corestricted Kummer `1`-cocycles and `ℚ_[p]`-linear independence -/

private lemma exists_infinite_kummer_cocycles (p : ℕ) [hp : Fact p.Prime]
    (ζ : ℕ → QBar) (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n))
    (hζ_pow : ∀ n, ζ (n + 1) ^ p = ζ n)
    (χ : GalQ →* ℤ_[p]ˣ)
    (hχ : ∀ g n, g (ζ n) = ζ n ^ (PadicInt.toZModPow n (χ g : ℤ_[p])).val)
    (ω : GalQ →* ℤ_[p]ˣ)
    (hω_fix : ∀ g : GalQ, g (if p = 2 then ζ 2 else ζ 1) = (if p = 2 then ζ 2 else ζ 1) →
      ω g = 1)
    (exists_roots : ∀ a : QBar, ∃ r : ℕ → QBar, r 0 = a ∧ ∀ n, r (n + 1) ^ p = r n)
    (cont_zmod : ∀ f : GalQ → ℤ_[p],
      (∀ n g₀, ∃ U : Set GalQ, IsOpen U ∧ g₀ ∈ U ∧
        ∀ g ∈ U, PadicInt.toZModPow n (f g) = PadicInt.toZModPow n (f g₀)) → Continuous f)
    (kummer : ∀ (α : QBar), α ≠ 0 → ∀ (r : ℕ → QBar), r 0 = α → (∀ n, r (n + 1) ^ p = r n) →
      ∃ b : GalQ → ℤ_[p],
        (∀ n g₀, g₀ α = α → ∃ U : Set GalQ, IsOpen U ∧ g₀ ∈ U ∧
          ∀ g ∈ U, g α = α → PadicInt.toZModPow n (b g) = PadicInt.toZModPow n (b g₀)) ∧
        (∀ h n, h α = α → h (r n) = r n * ζ n ^ (PadicInt.toZModPow n (b h)).val) ∧
        (∀ h₁ h₂, h₁ α = α → h₂ α = α → b (h₁ * h₂) = b h₁ + (χ h₁ : ℤ_[p]) * b h₂))
    (exact_exp : ∀ {R : Type} [CommRing R] [IsDedekindDomain R] (𝔏 : Ideal R), 𝔏.IsMaximal →
      ∀ I : Ideal R, I ≠ ⊥ → ∃ e : ℕ, ∃ J : Ideal R, I = 𝔏 ^ e * J ∧ ¬ (J ≤ 𝔏))
    (unram : ∀ {N ℓ : ℕ}, ℓ.Prime → ℓ ≠ p →
      ∀ {E : IntermediateField ℚ QBar}, E = IntermediateField.adjoin ℚ {ζ N} →
        ∀ [NumberField E] (𝔓 : Ideal (NumberField.RingOfIntegers E)), 𝔓.IsMaximal →
          (ℓ : NumberField.RingOfIntegers E) ∉ 𝔓 ^ 2)
    (dvd_val : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (𝔏 : Ideal (NumberField.RingOfIntegers F)), 𝔏.IsMaximal →
        ∀ {ℓ : ℕ}, (ℓ : NumberField.RingOfIntegers F) ∈ 𝔏 →
        (∀ 𝔓 : Ideal (NumberField.RingOfIntegers E), 𝔓.IsMaximal →
          (ℓ : NumberField.RingOfIntegers E) ∉ 𝔓 ^ 2) →
        ∀ {x : NumberField.RingOfIntegers F}, x ≠ 0 →
        ∀ {e : ℕ} {J : Ideal (NumberField.RingOfIntegers F)},
          Ideal.span {x} = 𝔏 ^ e * J → ¬ (J ≤ 𝔏) →
        ∀ {y : NumberField.RingOfIntegers E} {m : ℕ}, m ≠ 0 →
          algebraMap F E (x : F) = (y : E) ^ m → m ∣ e)
    (tri_elem : ∀ (z : QBar), IsPrimitiveRoot z (if p = 2 then 4 else p) →
      ∀ (F : IntermediateField ℚ QBar), F = IntermediateField.adjoin ℚ {z} →
      ∀ [NumberField F] (S : Finset ℕ),
      ∃ (α : NumberField.RingOfIntegers F) (𝔏 : Ideal (NumberField.RingOfIntegers F))
        (ℓ Nval : ℕ),
        α ≠ 0 ∧ 0 < Nval ∧ 𝔏.IsMaximal ∧ ℓ.Prime ∧ ℓ ∉ S ∧ ℓ ∣ Nval ∧
        (ℓ : NumberField.RingOfIntegers F) ∈ 𝔏 ∧
        (Nval : NumberField.RingOfIntegers F) ∈ Ideal.span {α} ∧
        α ∈ 𝔏 ∧
        (∀ g : GalQ, g z ≠ z →
          ∀ β : NumberField.RingOfIntegers F, (β : QBar) = g (α : QBar) → β ∉ 𝔏) ∧
        (∀ (g : GalQ) (β : NumberField.RingOfIntegers F),
          (β : QBar) = g (α : QBar) → (Nval : NumberField.RingOfIntegers F) ∈ Ideal.span {β})) :
    ∃ c : ℕ → GalQ → ℚ_[p],
      (∀ k, Continuous (c k)) ∧
      (∀ k g₁ g₂,
        c k (g₁ * g₂) = c k g₁ + (((χ g₁ * (ω g₁)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * c k g₂) ∧
      LinearIndependent ℚ_[p] c := by
  classical
  have : Algebra.IsAlgebraic ℚ QBar := AlgebraicClosure.isAlgebraic ℚ
  let z : QBar := if p = 2 then ζ 2 else ζ 1
  let q : ℕ := if p = 2 then 4 else p
  have hq_pos : 0 < q := by dsimp [q]; split_ifs <;> [norm_num; exact hp.out.pos]
  have hz : IsPrimitiveRoot z q := by
    dsimp [z, q]; split_ifs with hp2
    · subst hp2; simpa using hζ 2
    · simpa using hζ 1
  let F : IntermediateField ℚ QBar := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := ℚ) z)
  have : NumberField F := ⟨⟩
  have hpow_fix : ∀ (σ : GalQ) (a : QBar), σ a = a → ∀ m : ℤ, (σ ^ m) a = a := by
    intro σ a hσa m
    cases m with
    | ofNat n =>
      induction n with
      | zero => rfl
      | succ n ih =>
        have ih' : (σ ^ n) a = a := by simpa using ih
        change (σ ^ (n + 1)) a = a
        rw [pow_succ']; change σ ((σ ^ n) a) = a; rw [ih', hσa]
    | negSucc n =>
      have hinv : σ⁻¹ a = a := σ.injective (by change (σ * σ⁻¹) a = σ a; simp [hσa])
      change ((σ ^ (n + 1))⁻¹) a = a
      induction n with
      | zero => simpa using hinv
      | succ n ih =>
        rw [pow_succ', _root_.mul_inv_rev]; change (σ ^ (n + 1))⁻¹ (σ⁻¹ a) = a; rw [hinv, ih]
  have hF_fix : ∀ (h : GalQ), h z = z → ∀ x ∈ F, h x = x := fun h hhz x hx => by
    have hle : F ≤ IntermediateField.fixedField (Subgroup.zpowers h) := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      intro ⟨σ, hσ⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
      exact hpow_fix h z hhz m
    exact hle hx ⟨h, Subgroup.mem_zpowers h⟩
  have hF_map : ∀ (g : GalQ) (x : QBar), x ∈ F → g x ∈ F := fun g x hx => by
    have hgz : g z ∈ F := by
      have h1 : (g z) ^ q = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
      obtain ⟨m, _, hmz⟩ := hz.eq_pow_of_pow_eq_one h1
      rw [← hmz]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ z) m
    have hle : F ≤ F.comap g.toAlgHom := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact hgz
    exact hle hx
  -- Build recursive triangular sequence `(S_k, α_k, 𝔏_k, ℓ_k, Nval_k)`.
  let mkStep : ∀ (S : Finset ℕ),
      { t : (NumberField.RingOfIntegers F) × Ideal (NumberField.RingOfIntegers F) × ℕ × ℕ //
        t.1 ≠ 0 ∧ 0 < t.2.2.2 ∧ t.2.1.IsMaximal ∧ t.2.2.1.Prime ∧ t.2.2.1 ∉ S ∧
        (t.2.2.1 : NumberField.RingOfIntegers F) ∈ t.2.1 ∧ t.1 ∈ t.2.1 ∧
        (∀ g : GalQ, g z ≠ z →
          ∀ β : NumberField.RingOfIntegers F, (β : QBar) = g (t.1 : QBar) → β ∉ t.2.1) ∧
        (∀ (g : GalQ) (β : NumberField.RingOfIntegers F),
          (β : QBar) = g (t.1 : QBar) →
          (t.2.2.2 : NumberField.RingOfIntegers F) ∈ Ideal.span {β}) } := fun S => by
    have hex := tri_elem z hz F rfl S
    let α := hex.choose
    let h1 := hex.choose_spec
    let 𝔏 := h1.choose
    let h2 := h1.choose_spec
    let ℓ := h2.choose
    let h3 := h2.choose_spec
    let Nv := h3.choose
    obtain ⟨ha0, hNp, hLm, hlp, hlS, _, hlm, _, ham, hcj, hnm⟩ := h3.choose_spec
    exact ⟨(α, 𝔏, ℓ, Nv), ha0, hNp, hLm, hlp, hlS, hlm, ham, hcj, hnm⟩
  let Sseq : ℕ → Finset ℕ := fun k =>
    Nat.rec ({p} : Finset ℕ) (fun _ Sprev => Sprev ∪ (mkStep Sprev).1.2.2.2.primeFactors) k
  have hS_mono : ∀ {j k : ℕ}, j ≤ k → Sseq j ⊆ Sseq k := by
    intro j k hjk
    induction hjk with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact Finset.Subset.trans ih Finset.subset_union_left
  let αseq : ℕ → NumberField.RingOfIntegers F := fun k => (mkStep (Sseq k)).1.1
  let 𝔏seq : ℕ → Ideal (NumberField.RingOfIntegers F) := fun k => (mkStep (Sseq k)).1.2.1
  let ℓseq : ℕ → ℕ := fun k => (mkStep (Sseq k)).1.2.2.1
  let Nseq : ℕ → ℕ := fun k => (mkStep (Sseq k)).1.2.2.2
  have hspec : ∀ k, αseq k ≠ 0 ∧ 0 < Nseq k ∧ (𝔏seq k).IsMaximal ∧ (ℓseq k).Prime ∧
      ℓseq k ∉ Sseq k ∧ ((ℓseq k : ℕ) : NumberField.RingOfIntegers F) ∈ 𝔏seq k ∧
      αseq k ∈ 𝔏seq k ∧
      (∀ g : GalQ, g z ≠ z →
        ∀ β : NumberField.RingOfIntegers F, (β : QBar) = g (αseq k : QBar) → β ∉ 𝔏seq k) ∧
      (∀ (g : GalQ) (β : NumberField.RingOfIntegers F),
        (β : QBar) = g (αseq k : QBar) →
        ((Nseq k : ℕ) : NumberField.RingOfIntegers F) ∈ Ideal.span {β}) :=
    fun k => (mkStep (Sseq k)).2
  have hαQ_ne : ∀ k, ((αseq k : F) : QBar) ≠ 0 := fun k h0 =>
    (hspec k).1 (Subtype.ext (Subtype.ext h0))
  -- Compatible `p^n`-th roots and Kummer cocycles `bseq k`.
  let rseq : ℕ → ℕ → QBar := fun k => (exists_roots (αseq k : QBar)).choose
  have hr0 : ∀ k, rseq k 0 = (αseq k : QBar) :=
    fun k => (exists_roots (αseq k : QBar)).choose_spec.1
  have hr_pow : ∀ k n, rseq k (n + 1) ^ p = rseq k n :=
    fun k => (exists_roots (αseq k : QBar)).choose_spec.2
  have hr_pown : ∀ k n, rseq k n ^ (p ^ n) = (αseq k : QBar) := fun k n => by
    induction n with
    | zero => simpa using hr0 k
    | succ n ih => rw [pow_succ', pow_mul, hr_pow k n, ih]
  let bseq : ℕ → GalQ → ℤ_[p] := fun k =>
    (kummer (αseq k : QBar) (hαQ_ne k) (rseq k) (hr0 k) (hr_pow k)).choose
  have hb_spec : ∀ k,
      (∀ n g₀, g₀ (αseq k : QBar) = (αseq k : QBar) → ∃ U : Set GalQ, IsOpen U ∧ g₀ ∈ U ∧
        ∀ g ∈ U, g (αseq k : QBar) = (αseq k : QBar) →
          PadicInt.toZModPow n (bseq k g) = PadicInt.toZModPow n (bseq k g₀)) ∧
      (∀ h n, h (αseq k : QBar) = (αseq k : QBar) →
        h (rseq k n) = rseq k n * ζ n ^ (PadicInt.toZModPow n (bseq k h)).val) ∧
      (∀ h₁ h₂, h₁ (αseq k : QBar) = (αseq k : QBar) →
        h₂ (αseq k : QBar) = (αseq k : QBar) →
        bseq k (h₁ * h₂) = bseq k h₁ + (χ h₁ : ℤ_[p]) * bseq k h₂) :=
    fun k => (kummer (αseq k : QBar) (hαQ_ne k) (rseq k) (hr0 k) (hr_pow k)).choose_spec
  -- Finite system of coset representatives `srep` for `Gal(ℚ̄/F)` in `Gal(ℚ̄/ℚ)`.
  have horb_fin : (Set.range (fun g : GalQ => g z)).Finite := by
    refine ((Finset.range q).finite_toSet.image (fun m : ℕ => z ^ m)).subset ?_
    rintro _ ⟨g, rfl⟩
    have h1 : (g z) ^ q = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
    obtain ⟨m, hm, hmz⟩ := hz.eq_pow_of_pow_eq_one h1
    exact ⟨m, Finset.mem_range.mpr hm, hmz⟩
  let orb : Finset QBar := horb_fin.toFinset
  have hz_orb : z ∈ orb := horb_fin.mem_toFinset.mpr ⟨1, rfl⟩
  let srep : orb → GalQ := fun x =>
    if x.1 = z then 1 else (horb_fin.mem_toFinset.mp x.2).choose
  have hsrep_z : ∀ x : orb, srep x z = x.1 := fun x => by
    dsimp only [srep]
    split_ifs with hx
    · exact hx.symm
    · exact (horb_fin.mem_toFinset.mp x.2).choose_spec
  let x₀ : orb := ⟨z, hz_orb⟩
  have hsrep_x₀ : srep x₀ = 1 := dif_pos rfl
  let idx : orb → GalQ → orb := fun x g =>
    ⟨g⁻¹ x.1, horb_fin.mem_toFinset.mpr ⟨g⁻¹ * srep x, by change g⁻¹ (srep x z) = _; rw [hsrep_z]⟩⟩
  let hpart : orb → GalQ → GalQ := fun x g => (srep x)⁻¹ * g * srep (idx x g)
  have hhpart_z : ∀ x g, hpart x g z = z := fun x g => by
    change (srep x)⁻¹ (g (srep (idx x g) z)) = z
    rw [hsrep_z]
    change (srep x)⁻¹ (g (g⁻¹ x.1)) = z
    have hgg : g (g⁻¹ x.1) = x.1 := by change (g * g⁻¹) x.1 = x.1; simp
    rw [hgg, ← hsrep_z x]
    change ((srep x)⁻¹ * srep x) z = z
    simp
  have hhpart_α : ∀ k x g, hpart x g (αseq k : QBar) = (αseq k : QBar) := fun k x g =>
    hF_fix (hpart x g) (hhpart_z x g) (αseq k : QBar) (αseq k : F).2
  have hidx_mul : ∀ x g₁ g₂, idx x (g₁ * g₂) = idx (idx x g₁) g₂ := fun x g₁ g₂ =>
    Subtype.ext (by change (g₁ * g₂)⁻¹ x.1 = g₂⁻¹ (g₁⁻¹ x.1); rw [_root_.mul_inv_rev]; rfl)
  have hhpart_mul : ∀ x g₁ g₂, hpart x (g₁ * g₂) = hpart x g₁ * hpart (idx x g₁) g₂ :=
    fun x g₁ g₂ => by
      simp only [hpart, hidx_mul]
      group
  let μ : GalQ →* ℤ_[p]ˣ :=
    { toFun := fun g => χ g * (ω g)⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm] }
  have hμ_fix : ∀ h : GalQ, h z = z → μ h = χ h := fun h hhz => by
    change χ h * (ω h)⁻¹ = χ h
    rw [hω_fix h hhz, inv_one, mul_one]
  -- Corestricted integral Kummer `1`-cocycles `cInt k : GalQ → ℤ_[p]`.
  let cInt : ℕ → GalQ → ℤ_[p] := fun k g =>
    ∑ x : orb, (μ (srep x) : ℤ_[p]) * bseq k (hpart x g)
  have hcInt_cocyc : ∀ k g₁ g₂,
      cInt k (g₁ * g₂) = cInt k g₁ + (μ g₁ : ℤ_[p]) * cInt k g₂ := by
    intro k g₁ g₂
    have hstep : ∀ x : orb, (μ (srep x) : ℤ_[p]) * bseq k (hpart x (g₁ * g₂)) =
        (μ (srep x) : ℤ_[p]) * bseq k (hpart x g₁) +
        (μ g₁ : ℤ_[p]) * ((μ (srep (idx x g₁)) : ℤ_[p]) * bseq k (hpart (idx x g₁) g₂)) := by
      intro x
      rw [hhpart_mul, (hb_spec k).2.2 _ _ (hhpart_α k x g₁) (hhpart_α k (idx x g₁) g₂),
        mul_add, ← hμ_fix (hpart x g₁) (hhpart_z x g₁)]
      have hμ_eq : μ (srep x) * μ (hpart x g₁) = μ g₁ * μ (srep (idx x g₁)) := by
        simp only [hpart, map_mul, map_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      have hμ_val : (μ (srep x) : ℤ_[p]) * (μ (hpart x g₁) : ℤ_[p]) =
          (μ g₁ : ℤ_[p]) * (μ (srep (idx x g₁)) : ℤ_[p]) := by
        simpa only [Units.val_mul] using congrArg Units.val hμ_eq
      rw [← mul_assoc, hμ_val, mul_assoc]
    simp only [cInt, hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    let bij : orb ≃ orb :=
      { toFun := fun x => idx x g₁
        invFun := fun y => idx y g₁⁻¹
        left_inv := fun x => (hidx_mul x g₁ g₁⁻¹).symm.trans
          (Subtype.ext (by rw [mul_inv_cancel]; rfl))
        right_inv := fun y => (hidx_mul y g₁⁻¹ g₁).symm.trans
          (Subtype.ext (by rw [inv_mul_cancel]; rfl)) }
    exact Fintype.sum_equiv bij _ _ fun _ => rfl
  have hstab_open : ∀ a : QBar, IsOpen {g : GalQ | g a = a} := fun a => by
    let K : IntermediateField ℚ QBar := IntermediateField.adjoin ℚ {a}
    have : FiniteDimensional ℚ K :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (R := ℚ) a)
    have hKopen : IsOpen (K.fixingSubgroup : Set GalQ) :=
      IntermediateField.fixingSubgroup_isOpen K
    have heq : {g : GalQ | g a = a} = (K.fixingSubgroup : Set GalQ) := by
      ext g
      constructor
      · intro hga y
        have hle : K ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
          rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          intro ⟨σ, hσ⟩
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
          exact hpow_fix g a hga m
        exact hle y.2 ⟨g, Subgroup.mem_zpowers g⟩
      · intro hg
        exact hg ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
    rwa [heq]
  have hcInt_cont : ∀ k, Continuous (cInt k) := fun k => by
    refine continuous_finsetSum Finset.univ fun x _ => continuous_const.mul ?_
    refine cont_zmod (fun g => bseq k (hpart x g)) fun n g₀ => ?_
    obtain ⟨V, hVopen, hh0V, hVeq⟩ := (hb_spec k).1 n (hpart x g₀) (hhpart_α k x g₀)
    have hsame_open : IsOpen {g : GalQ | idx x g = idx x g₀} := by
      have hpre : {g : GalQ | idx x g = idx x g₀} =
          (fun g : GalQ => g₀⁻¹ * g) ⁻¹' {σ : GalQ | σ (g₀⁻¹ x.1) = g₀⁻¹ x.1} := by
        ext g
        change (idx x g = idx x g₀) ↔ (g₀⁻¹ * g) (g₀⁻¹ x.1) = g₀⁻¹ x.1
        simp only [idx, Subtype.mk.injEq]
        constructor
        · intro (heq : g⁻¹ x.1 = g₀⁻¹ x.1)
          change g₀⁻¹ (g (g₀⁻¹ x.1)) = g₀⁻¹ x.1
          have hg1 : g (g₀⁻¹ x.1) = x.1 := by
            rw [← heq]; change (g * g⁻¹) x.1 = x.1; simp
          rw [hg1]
        · intro heq
          apply g.injective
          have h1 : g (g⁻¹ x.1) = x.1 := by change (g * g⁻¹) x.1 = x.1; simp
          rw [h1]
          exact g₀⁻¹.injective (show g₀⁻¹ (g (g₀⁻¹ x.1)) = g₀⁻¹ x.1 from heq).symm
      rw [hpre]
      exact (hstab_open _).preimage (continuous_const.mul continuous_id)
    have hmap_cont : Continuous (fun g : GalQ => (srep x)⁻¹ * g * srep (idx x g₀)) :=
      (continuous_const.mul continuous_id).mul continuous_const
    let U : Set GalQ := {g : GalQ | idx x g = idx x g₀} ∩
      (fun g : GalQ => (srep x)⁻¹ * g * srep (idx x g₀)) ⁻¹' V
    refine ⟨U, hsame_open.inter (hVopen.preimage hmap_cont), ⟨rfl, hh0V⟩, fun g hg => ?_⟩
    have hidx_eq : idx x g = idx x g₀ := hg.1
    have hheq : hpart x g = (srep x)⁻¹ * g * srep (idx x g₀) := by simp only [hpart, hidx_eq]
    exact hVeq (hpart x g) (hheq ▸ hg.2) (hhpart_α k x g)
  let c : ℕ → GalQ → ℚ_[p] := fun k g => (cInt k g : ℚ_[p])
  have hc_cont : ∀ k, Continuous (c k) := fun k => continuous_subtype_val.comp (hcInt_cont k)
  have hc_cocyc : ∀ k g₁ g₂, c k (g₁ * g₂) = c k g₁ + ((μ g₁ : ℤ_[p]) : ℚ_[p]) * c k g₂ :=
    fun k g₁ g₂ => by
      simp only [c, hcInt_cocyc, PadicInt.coe_add, PadicInt.coe_mul]
  -- Finally prove `LinearIndependent ℚ_[p] c`.
  refine ⟨c, hc_cont, hc_cocyc, linearIndependent_iff'.mpr fun T qcoef hrel => ?_⟩
  by_contra hnotall
  push Not at hnotall
  obtain ⟨kw, hkwT, hkw0⟩ := hnotall
  let T' : Finset ℕ := T.filter (fun k => qcoef k ≠ 0)
  have hT'ne : T'.Nonempty := ⟨kw, Finset.mem_filter.mpr ⟨hkwT, hkw0⟩⟩
  let k₀ : ℕ := T'.max' hT'ne
  have hk₀_mem : k₀ ∈ T' := Finset.max'_mem T' hT'ne
  have hk₀_ne : qcoef k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_ge : ∀ k ∈ T', k ≤ k₀ := fun k hk => Finset.le_max' T' k hk
  -- Clear `p`-adic denominators across the finite set `T'`.
  have hex_scale : ∀ q₀ : ℚ_[p], ∃ d : ℕ, ‖((p : ℚ_[p]) ^ d) * q₀‖ ≤ 1 := fun q₀ => by
    have hp_lt : ‖(p : ℚ_[p])‖ < 1 := by
      have hnp : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p (p := p)
      rw [hnp]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
    have hlim : Tendsto (fun d : ℕ => ‖(p : ℚ_[p])‖ ^ d * ‖q₀‖) atTop (𝓝 (0 * ‖q₀‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp_lt).mul tendsto_const_nhds
    rw [zero_mul] at hlim
    obtain ⟨d, hd⟩ := ((tendsto_order.mp hlim).2 1 one_pos).exists
    exact ⟨d, by rw [norm_mul, norm_pow]; exact hd.le⟩
  let D : ℕ := T'.sup fun k => (hex_scale (qcoef k)).choose
  have hD_le : ∀ k ∈ T', ‖((p : ℚ_[p]) ^ D) * qcoef k‖ ≤ 1 := fun k hk => by
    let dk := (hex_scale (qcoef k)).choose
    have hdk : dk ≤ D := Finset.le_sup (f := fun k => (hex_scale (qcoef k)).choose) hk
    have hp_le : ‖(p : ℚ_[p])‖ ≤ 1 := by
      have hnp : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p (p := p)
      rw [hnp]; exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.out.one_le)
    rw [show D = (D - dk) + dk by omega, pow_add, mul_assoc, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hp_le) (norm_nonneg _)
      (hex_scale (qcoef k)).choose_spec
  let acoef : ℕ → ℤ_[p] := fun k =>
    if hk : k ∈ T' then ⟨(p : ℚ_[p]) ^ D * qcoef k, hD_le k hk⟩ else 0
  have ha_k₀ : acoef k₀ ≠ 0 := fun h0 => by
    have hak0 : acoef k₀ = ⟨(p : ℚ_[p]) ^ D * qcoef k₀, hD_le k₀ hk₀_mem⟩ := dif_pos hk₀_mem
    have hak : (acoef k₀ : ℚ_[p]) = (p : ℚ_[p]) ^ D * qcoef k₀ := congrArg Subtype.val hak0
    have hv : (p : ℚ_[p]) ^ D * qcoef k₀ = 0 := hak ▸ congrArg Subtype.val h0
    exact mul_ne_zero (pow_ne_zero D (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hk₀_ne hv
  have ha_rel : ∀ g : GalQ, ∑ k ∈ T', acoef k * cInt k g = 0 := fun g => by
    apply Subtype.ext
    have h0 : ∑ k ∈ T, qcoef k * c k g = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hrel g
    have hT'sum : ∑ k ∈ T', qcoef k * c k g = 0 := by
      rw [← h0]
      refine Finset.sum_subset (Finset.filter_subset _ T) fun k hkT hknot => ?_
      have hqk : qcoef k = 0 := not_not.mp fun hne => hknot (Finset.mem_filter.mpr ⟨hkT, hne⟩)
      simp [hqk]
    have hcoe_sum : (((∑ k ∈ T', acoef k * cInt k g : ℤ_[p]) : ℚ_[p])) =
        (p : ℚ_[p]) ^ D * ∑ k ∈ T', qcoef k * c k g := by
      let coeR : ℤ_[p] →+* ℚ_[p] :=
        { toFun := fun x => (x : ℚ_[p])
          map_one' := rfl
          map_mul' := fun _ _ => PadicInt.coe_mul _ _
          map_zero' := rfl
          map_add' := fun _ _ => PadicInt.coe_add _ _ }
      change coeR (∑ k ∈ T', acoef k * cInt k g) = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [map_mul]
      have hak0 : acoef k = ⟨(p : ℚ_[p]) ^ D * qcoef k, hD_le k hk⟩ := dif_pos hk
      have hak : (acoef k : ℚ_[p]) = (p : ℚ_[p]) ^ D * qcoef k := congrArg Subtype.val hak0
      change (acoef k : ℚ_[p]) * c k g = (p : ℚ_[p]) ^ D * (qcoef k * c k g)
      rw [hak, mul_assoc]
    change (((∑ k ∈ T', acoef k * cInt k g : ℤ_[p]) : ℚ_[p])) = 0
    rw [hcoe_sum, hT'sum, mul_zero]
  -- Exact `𝔏_{k₀}`-exponent `e₀ ≥ 1` of `α_{k₀}` and `p`-adic valuation `t` of `a_{k₀}`.
  have h𝔏₀ : (𝔏seq k₀).IsMaximal := (hspec k₀).2.2.1
  obtain ⟨e₀, J₀, hJ₀, hJ₀_nle⟩ := exact_exp (𝔏seq k₀) h𝔏₀ (Ideal.span {αseq k₀})
    (fun hb => (hspec k₀).1 (Ideal.mem_bot.mp (hb ▸ Ideal.mem_span_singleton_self _)))
  have he₀_pos : 0 < e₀ := Nat.pos_of_ne_zero fun h0 => hJ₀_nle (by
    rw [h0, pow_zero, one_mul] at hJ₀
    rw [← hJ₀, Ideal.span_singleton_le_iff_mem]
    exact (hspec k₀).2.2.2.2.2.2.1)
  let t : ℕ := (acoef k₀).valuation
  let u₀ : ℤ_[p]ˣ := PadicInt.unitCoeff ha_k₀
  have ha_fac : acoef k₀ = (u₀ : ℤ_[p]) * (p : ℤ_[p]) ^ t :=
    PadicInt.unitCoeff_spec ha_k₀
  let N : ℕ := t + e₀ + 2
  have hN_ge2 : 2 ≤ N := by omega
  have ht_lt : t < N := by omega
  have he₀_lt : e₀ < p ^ (N - t) := by
    have hNt : N - t = e₀ + 2 := by omega
    rw [hNt]
    have h2 : e₀ < 2 ^ (e₀ + 2) := by
      calc e₀ < 2 ^ e₀ := Nat.lt_two_pow_self
        _ ≤ 2 ^ (e₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp.out.two_le _)
  -- Compute `m k x = (toZModPow N (a_k * ω(s_x)⁻¹)).val` and prove `¬ (p ^ N ∣ m k₀ x₀ * e₀)`.
  let mexp : ℕ → orb → ℕ := fun k x =>
    (PadicInt.toZModPow N (acoef k * (((ω (srep x))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))).val
  have hnot_dvd : ¬ (p ^ N ∣ mexp k₀ x₀ * e₀) := by
    have hm0 : mexp k₀ x₀ = (PadicInt.toZModPow N (acoef k₀)).val := by
      simp [mexp, hsrep_x₀]
    let uv : ℕ := (PadicInt.toZModPow (N - t) (u₀ : ℤ_[p])).val
    have huv_lt : uv < p ^ (N - t) := (PadicInt.toZModPow (N - t) (u₀ : ℤ_[p])).val_lt
    have huv_cop : Nat.Coprime uv p := by
      rw [Nat.coprime_comm]
      refine (Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun hdvd => ?_
      have hdiff_ker : (u₀ : ℤ_[p]) - (uv : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (N - t)) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hdiff_ker
      have hp_dvd_diff : (p : ℤ_[p]) ∣ (u₀ : ℤ_[p]) - (uv : ℤ_[p]) :=
        dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega : N - t ≠ 0)) hdiff_ker
      have hp_dvd_uv : (p : ℤ_[p]) ∣ (uv : ℤ_[p]) := by
        obtain ⟨c₀, hc₀⟩ := hdvd; exact ⟨c₀, by rw [hc₀, Nat.cast_mul]⟩
      have hp_dvd_u : (p : ℤ_[p]) ∣ (u₀ : ℤ_[p]) := by
        have := dvd_add hp_dvd_diff hp_dvd_uv; rwa [sub_add_cancel] at this
      have hnorm_le : ‖(u₀ : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        obtain ⟨c₀, hc₀⟩ := hp_dvd_u
        rw [hc₀, norm_mul, PadicInt.norm_p]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p)) (PadicInt.norm_le_one c₀)
      have hnorm_u : ‖(u₀ : ℤ_[p])‖ = 1 := by
        have h1 : (1 : ℝ) = ‖(u₀ : ℤ_[p])‖ * ‖((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ := by
          rw [← norm_mul, Units.mul_inv, norm_one]
        have hle1 : ‖(u₀ : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
        have hle2 : ‖((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
        have hge : 1 ≤ ‖(u₀ : ℤ_[p])‖ := by
          calc (1 : ℝ) = ‖(u₀ : ℤ_[p])‖ * ‖((u₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ := h1
            _ ≤ ‖(u₀ : ℤ_[p])‖ * 1 := mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
            _ = ‖(u₀ : ℤ_[p])‖ := mul_one _
        exact le_antisymm hle1 hge
      have hlt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)
      linarith
    have hm_eq : mexp k₀ x₀ = p ^ t * uv := by
      have hdiff_ker : (u₀ : ℤ_[p]) - (uv : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (N - t)) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hdiff_ker
      obtain ⟨c₀, hc₀⟩ := hdiff_ker
      have ha_ker : acoef k₀ - ((p ^ t * uv : ℕ) : ℤ_[p]) ∈
          RingHom.ker (PadicInt.toZModPow N) := by
        rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
        refine ⟨c₀, ?_⟩
        have hNsplit : (p : ℤ_[p]) ^ N = (p : ℤ_[p]) ^ t * (p : ℤ_[p]) ^ (N - t) := by
          rw [← pow_add, show t + (N - t) = N by omega]
        rw [ha_fac, hNsplit]
        push_cast
        linear_combination (p : ℤ_[p]) ^ t * hc₀
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_natCast] at ha_ker
      have hprod_lt : p ^ t * uv < p ^ N := by
        calc p ^ t * uv < p ^ t * p ^ (N - t) :=
              Nat.mul_lt_mul_of_pos_left huv_lt (pow_pos hp.out.pos t)
          _ = p ^ N := by rw [← pow_add, show t + (N - t) = N by omega]
      have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
      rw [hm0, ha_ker, ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt]
    intro hdvd
    rw [hm_eq, show p ^ N = p ^ t * p ^ (N - t) by rw [← pow_add, show t + (N - t) = N by omega],
      mul_assoc] at hdvd
    have hdvd' : p ^ (N - t) ∣ uv * e₀ :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos t)).mp hdvd
    have hcop_pow : Nat.Coprime (p ^ (N - t)) uv := (huv_cop.pow_right (N - t)).symm
    have hdvd_e : p ^ (N - t) ∣ e₀ := hcop_pow.dvd_of_dvd_mul_left hdvd'
    exact not_le_of_gt he₀_lt (Nat.le_of_dvd he₀_pos hdvd_e)
  -- Construct conjugates `β k x ∈ 𝒪_F` of `α_k` and the product `w ∈ 𝒪_F`.
  let β : ℕ → orb → NumberField.RingOfIntegers F := fun k x =>
    ⟨⟨srep x (αseq k : QBar), hF_map (srep x) (αseq k : QBar) (αseq k : F).2⟩, by
      let σF : F →+* F :=
        { toFun := fun y => ⟨srep x y.1, hF_map (srep x) y.1 y.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
      exact (αseq k).2.map (σF.toIntAlgHom)⟩
  have hβ_coe : ∀ k x, ((β k x : F) : QBar) = srep x (αseq k : QBar) := fun _ _ => rfl
  have hβ_ne : ∀ k x, β k x ≠ 0 := fun k x h0 =>
    hαQ_ne k ((srep x).injective (by rw [map_zero, ← hβ_coe k x, h0]; rfl))
  have hβ_x₀ : β k₀ x₀ = αseq k₀ := Subtype.ext (Subtype.ext (by
    change srep x₀ (αseq k₀ : QBar) = (αseq k₀ : QBar); rw [hsrep_x₀]; rfl))
  have hβ_nmem : ∀ k ∈ T', ∀ x : orb, (k, x) ≠ (k₀, x₀) → β k x ∉ 𝔏seq k₀ := by
    intro k hk x hne hmem
    by_cases hkk : k = k₀
    · subst hkk
      have hxx : x ≠ x₀ := fun hx => hne (by rw [hx])
      have hgz : srep x z ≠ z := by
        rw [hsrep_z]; exact fun hz' => hxx (Subtype.ext hz')
      exact (hspec k₀).2.2.2.2.2.2.2.1 (srep x) hgz (β k₀ x) (hβ_coe k₀ x) hmem
    · have hlt : k < k₀ := lt_of_le_of_ne (hk₀_ge k hk) hkk
      have hNmem : ((Nseq k : ℕ) : NumberField.RingOfIntegers F) ∈ 𝔏seq k₀ :=
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
          ((hspec k).2.2.2.2.2.2.2.2 (srep x) (β k x) (hβ_coe k x))
      have hℓ_not_pf : ℓseq k₀ ∉ (Nseq k).primeFactors := fun hpf =>
        (hspec k₀).2.2.2.2.1
          (hS_mono (Nat.succ_le_of_lt hlt) (Finset.mem_union_right _ hpf))
      have hℓ_ndvd : ¬ (ℓseq k₀ ∣ Nseq k) := fun hd =>
        hℓ_not_pf (Nat.mem_primeFactors.mpr ⟨(hspec k₀).2.2.2.1, hd, (hspec k).2.1.ne'⟩)
      obtain ⟨u, v, huv⟩ : IsCoprime (ℓseq k₀ : ℤ) (Nseq k : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (((hspec k₀).2.2.2.1.coprime_iff_not_dvd).mpr hℓ_ndvd)
      have h1 : (1 : NumberField.RingOfIntegers F) ∈ 𝔏seq k₀ := by
        have hsum := (𝔏seq k₀).add_mem
          ((𝔏seq k₀).mul_mem_left (u : NumberField.RingOfIntegers F) (hspec k₀).2.2.2.2.2.1)
          ((𝔏seq k₀).mul_mem_left (v : NumberField.RingOfIntegers F) hNmem)
        have heq : (u : NumberField.RingOfIntegers F) * (ℓseq k₀ : ℕ) + v * (Nseq k : ℕ) = 1 := by
          exact_mod_cast huv
        rwa [heq] at hsum
      exact h𝔏₀.ne_top (Ideal.eq_top_of_isUnit_mem (𝔏seq k₀) h1 isUnit_one)
  let idxSet : Finset (ℕ × orb) := T' ×ˢ Finset.univ
  have hp0_mem : (k₀, x₀) ∈ idxSet := Finset.mem_product.mpr ⟨hk₀_mem, Finset.mem_univ x₀⟩
  let w : NumberField.RingOfIntegers F := ∏ p₀ ∈ idxSet, β p₀.1 p₀.2 ^ mexp p₀.1 p₀.2
  have hw_ne : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p₀ _ => pow_ne_zero _ (hβ_ne p₀.1 p₀.2)
  let Jrest : Ideal (NumberField.RingOfIntegers F) :=
    ∏ p₀ ∈ idxSet.erase (k₀, x₀), Ideal.span {β p₀.1 p₀.2 ^ mexp p₀.1 p₀.2}
  have hw_span : Ideal.span {w} = (𝔏seq k₀) ^ (mexp k₀ x₀ * e₀) * (J₀ ^ mexp k₀ x₀ * Jrest) := by
    have hprod_span : ∀ S : Finset (ℕ × orb),
        Ideal.span {∏ p₀ ∈ S, β p₀.1 p₀.2 ^ mexp p₀.1 p₀.2} =
          ∏ p₀ ∈ S, Ideal.span {β p₀.1 p₀.2 ^ mexp p₀.1 p₀.2} := by
      intro S
      refine Finset.induction_on S (by simp [Ideal.one_eq_top]) fun a S ha ih => ?_
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← Ideal.span_singleton_mul_span_singleton,
        ih]
    have hmain : Ideal.span {β k₀ x₀ ^ mexp k₀ x₀} =
        (𝔏seq k₀) ^ (mexp k₀ x₀ * e₀) * J₀ ^ mexp k₀ x₀ := by
      rw [hβ_x₀, ← Ideal.span_singleton_pow, hJ₀, mul_pow, ← pow_mul, mul_comm e₀]
    change Ideal.span {∏ p₀ ∈ idxSet, β p₀.1 p₀.2 ^ mexp p₀.1 p₀.2} = _
    rw [hprod_span, ← Finset.mul_prod_erase _ _ hp0_mem, hmain, mul_assoc]
  have hJtot_nle : ¬ (J₀ ^ mexp k₀ x₀ * Jrest ≤ 𝔏seq k₀) := by
    intro hle
    rcases h𝔏₀.isPrime.mul_le.mp hle with hJ0le | hJrle
    · exact hJ₀_nle (h𝔏₀.isPrime.le_of_pow_le hJ0le)
    · have hex : ∀ S : Finset (ℕ × orb),
          (∏ p₀ ∈ S, Ideal.span {β p₀.1 p₀.2 ^ mexp p₀.1 p₀.2}) ≤ 𝔏seq k₀ →
          ∃ p₀ ∈ S, β p₀.1 p₀.2 ∈ 𝔏seq k₀ := by
        intro S
        refine Finset.induction_on S (fun h => False.elim (h𝔏₀.ne_top
          (top_le_iff.mp (by simpa [Ideal.one_eq_top] using h)))) fun a S ha ih h => ?_
        rw [Finset.prod_insert ha] at h
        rcases h𝔏₀.isPrime.mul_le.mp h with hale | hSle
        · exact ⟨a, Finset.mem_insert_self a S,
            h𝔏₀.isPrime.mem_of_pow_mem _ (hale (Ideal.mem_span_singleton_self _))⟩
        · obtain ⟨b, hb, hbm⟩ := ih hSle
          exact ⟨b, Finset.mem_insert_of_mem hb, hbm⟩
      obtain ⟨p₀, hp₀, hbm⟩ := hex _ hJrle
      obtain ⟨hne, hmemS⟩ := Finset.mem_erase.mp hp₀
      exact hβ_nmem p₀.1 (Finset.mem_product.mp hmemS).1 p₀.2 hne hbm
  -- Show the `p^N`-th root `R` lies in `E = ℚ(ζ_{p^N})` using Galois descent + `ha_rel = 0`.
  let E : IntermediateField ℚ QBar := IntermediateField.adjoin ℚ {ζ N}
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := ℚ) (ζ N))
  have : NumberField E := ⟨⟩
  have hζ_iter : ∀ m d : ℕ, ζ (m + d) ^ (p ^ d) = ζ m := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hζ_pow (m + d), ih]
  have hz_mem_E : z ∈ E := by
    dsimp [z]
    split_ifs with hp2
    · have heq : ζ N ^ (p ^ (N - 2)) = ζ 2 := by
        simpa [show 2 + (N - 2) = N by omega] using hζ_iter 2 (N - 2)
      rw [← heq]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζ N)) _
    · have heq : ζ N ^ (p ^ (N - 1)) = ζ 1 := by
        simpa [show 1 + (N - 1) = N by omega] using hζ_iter 1 (N - 1)
      rw [← heq]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζ N)) _
  have hFE : F ≤ E := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hz_mem_E
  have : Normal ℚ QBar :=
    ⟨fun x => IsAlgClosed.splits ((minpoly ℚ x).map (algebraMap ℚ QBar))⟩
  have : IsGalois ℚ QBar := ⟨⟩
  have hζN_mod : ∀ (n₁ : ℕ) (u : ZMod (p ^ N)), ((n₁ : ℕ) : ZMod (p ^ N)) = u →
      ζ N ^ n₁ = ζ N ^ u.val := by
    intro n₁ u hu
    have : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
    have hv : n₁ % p ^ N = u.val := by
      have := congrArg ZMod.val hu; rwa [ZMod.val_natCast] at this
    conv_lhs => rw [← Nat.div_add_mod n₁ (p ^ N)]
    rw [pow_add, pow_mul, (hζ N).pow_eq_one, one_pow, one_mul, hv]
  let R : QBar := ∏ p₀ ∈ idxSet, (srep p₀.2 (rseq p₀.1 N)) ^ mexp p₀.1 p₀.2
  have hR_mem : R ∈ E := by
    have hfix_eq : IntermediateField.fixedField E.fixingSubgroup = E :=
      InfiniteGalois.fixedField_fixingSubgroup E
    rw [← hfix_eq]
    intro ⟨g, hg⟩
    change g R = R
    have hgz : g z = z := hg ⟨z, hz_mem_E⟩
    have hidx_fix : ∀ x : orb, idx x g = x := fun x => by
      apply Subtype.ext
      change g⁻¹ x.1 = x.1
      have hxE : x.1 ∈ E := hFE (by rw [← hsrep_z x]; exact hF_map (srep x) z (hFE |> fun _ =>
        IntermediateField.mem_adjoin_simple_self ℚ z))
      have hgx : g x.1 = x.1 := hg ⟨x.1, hxE⟩
      exact g.injective (by change (g * g⁻¹) x.1 = g x.1; simp [hgx])
    have hterm : ∀ p₀ ∈ idxSet, g ((srep p₀.2 (rseq p₀.1 N)) ^ mexp p₀.1 p₀.2) =
        (srep p₀.2 (rseq p₀.1 N)) ^ mexp p₀.1 p₀.2 *
        ζ N ^ (PadicInt.toZModPow N
          (acoef p₀.1 * (μ (srep p₀.2) : ℤ_[p]) * bseq p₀.1 (hpart p₀.2 g))).val := by
      intro p₀ _
      let k := p₀.1
      let x := p₀.2
      have hcomm : g (srep x (rseq k N)) = srep x (hpart x g (rseq k N)) := by
        have hgs : srep x * hpart x g = g * srep x := by
          simp only [hpart, hidx_fix x]; group
        exact (DFunLike.congr_fun hgs (rseq k N)).symm
      rw [map_pow, hcomm, (hb_spec k).2.1 _ N (hhpart_α k x g), map_mul, map_pow, hχ (srep x) N,
        ← pow_mul, mul_pow, ← pow_mul]
      congr 1
      refine hζN_mod _ _ ?_
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val, mexp, map_mul]
      have hμ_val : (μ (srep x) : ℤ_[p]) =
          (χ (srep x) : ℤ_[p]) * (((ω (srep x))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := rfl
      rw [hμ_val, map_mul]
      ring
    calc g R = ∏ p₀ ∈ idxSet, g ((srep p₀.2 (rseq p₀.1 N)) ^ mexp p₀.1 p₀.2) := map_prod g _ _
      _ = ∏ p₀ ∈ idxSet, ((srep p₀.2 (rseq p₀.1 N)) ^ mexp p₀.1 p₀.2 *
            ζ N ^ (PadicInt.toZModPow N
              (acoef p₀.1 * (μ (srep p₀.2) : ℤ_[p]) * bseq p₀.1 (hpart p₀.2 g))).val) :=
          Finset.prod_congr rfl hterm
      _ = R * ∏ p₀ ∈ idxSet, ζ N ^ (PadicInt.toZModPow N
            (acoef p₀.1 * (μ (srep p₀.2) : ℤ_[p]) * bseq p₀.1 (hpart p₀.2 g))).val :=
          Finset.prod_mul_distrib
      _ = R * ζ N ^ (∑ p₀ ∈ idxSet, (PadicInt.toZModPow N
            (acoef p₀.1 * (μ (srep p₀.2) : ℤ_[p]) * bseq p₀.1 (hpart p₀.2 g))).val) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = R * 1 := by
          congr 1
          have hzero : PadicInt.toZModPow N (∑ k ∈ T', acoef k * cInt k g) = 0 := by
            rw [ha_rel g, map_zero]
          have hmod0 := hζN_mod
            (∑ p₀ ∈ idxSet, (PadicInt.toZModPow N
              (acoef p₀.1 * (μ (srep p₀.2) : ℤ_[p]) * bseq p₀.1 (hpart p₀.2 g))).val) 0 (by
              rw [← hzero, Nat.cast_sum]
              simp only [ZMod.natCast_zmod_val, ← map_sum, idxSet, Finset.sum_product, cInt,
                Finset.mul_sum, mul_assoc])
          simpa using hmod0
      _ = R := mul_one R
  let algFE : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  let RE : E := ⟨R, hR_mem⟩
  have hRE_pow : RE ^ (p ^ N) = @algebraMap F E _ _ algFE (w : F) := by
    apply Subtype.ext
    change R ^ (p ^ N) = ((w : F) : QBar)
    have hRpow : R ^ (p ^ N) = ∏ p₀ ∈ idxSet, (srep p₀.2 (αseq p₀.1 : QBar)) ^ mexp p₀.1 p₀.2 := by
      simp only [R, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p₀ _ => ?_
      rw [pow_right_comm, ← map_pow, hr_pown]
    have hwcoe : ((w : F) : QBar) =
        ∏ p₀ ∈ idxSet, ((β p₀.1 p₀.2 : F) : QBar) ^ mexp p₀.1 p₀.2 := by
      let coeOF : NumberField.RingOfIntegers F →+* QBar :=
        F.val.toRingHom.comp (algebraMap (NumberField.RingOfIntegers F) F)
      change coeOF (∏ p₀ ∈ idxSet, β p₀.1 p₀.2 ^ mexp p₀.1 p₀.2) = _
      simp only [map_prod, map_pow]
      rfl
    rw [hRpow, hwcoe]
    rfl
  have hRE_int : IsIntegral ℤ RE := by
    refine IsIntegral.of_pow (pow_pos hp.out.pos N) ?_
    rw [hRE_pow]
    exact (w.2).map (IntermediateField.inclusion hFE).toRingHom.toIntAlgHom
  let yE : NumberField.RingOfIntegers E := ⟨RE, hRE_int⟩
  have hℓ_ne_p : ℓseq k₀ ≠ p := fun heq =>
    (hspec k₀).2.2.2.2.1 (heq ▸ hS_mono (Nat.zero_le k₀) (Finset.mem_singleton_self p))
  have hdvd : p ^ N ∣ mexp k₀ x₀ * e₀ :=
    @dvd_val F E _ _ _ _ algFE (𝔏seq k₀) h𝔏₀ (ℓseq k₀) (hspec k₀).2.2.2.2.2.1
      (fun 𝔓 h𝔓 => unram (hspec k₀).2.2.2.1 hℓ_ne_p rfl 𝔓 h𝔓)
      w hw_ne (mexp k₀ x₀ * e₀) (J₀ ^ mexp k₀ x₀ * Jrest) hw_span hJtot_nle
      yE (p ^ N) (pow_ne_zero N hp.out.ne_zero) hRE_pow.symm
  exact hnot_dvd hdvd
private lemma ultrametricExtQuadTwo : UltrametricExt 2 QuadTwo := by
  let coord : QuadTwo ≃ₗ[ℚ_[2]] (Fin 2 → ℚ_[2]) :=
    { toFun := fun x i => if i = 0 then x.re else x.im
      invFun := fun f => ⟨f 0, f 1⟩
      left_inv := fun x => QuadTwo.ext_of_re_im rfl rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> simp
      map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun a x => funext fun i => by
        fin_cases i
        · exact QuadTwo.re_smul a x
        · exact QuadTwo.im_smul a x }
  have hcont_re : Continuous QuadTwo.re :=
    Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun {y} h => by
      rw [dist_eq_norm, QuadTwo.norm_def] at h
      exact lt_of_le_of_lt (le_max_left _ _) h⟩
  have hcont_im : Continuous QuadTwo.im :=
    Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun {y} h => by
      rw [dist_eq_norm, QuadTwo.norm_def] at h
      exact lt_of_le_of_lt (le_max_right _ _) h⟩
  have hcont : Continuous coord := continuous_pi fun i => by
    change Continuous (fun x : QuadTwo => if i = 0 then x.re else x.im)
    by_cases hi : i = 0
    · simpa only [if_pos hi] using hcont_re
    · simpa only [if_neg hi] using hcont_im
  have hcont_symm : Continuous coord.symm :=
    Metric.continuous_iff.mpr fun f ε hε => ⟨ε, hε, fun {g} h => by
      rw [dist_eq_norm, pi_norm_lt_iff hε] at h
      rw [dist_eq_norm, QuadTwo.norm_def]
      exact max_lt (h 0) (h 1)⟩
  have htriple := isAffinoidAlgebra_triple_of_coords QuadTwo
    (fun m => ⟨tateSubalg 2 m, mem_tateSubalg 2 m⟩) coord hcont hcont_symm
    (fun j => by
      fin_cases j
      · change ‖(1 : ℚ_[2])‖ ≤ 1; simp
      · change ‖(0 : ℚ_[2])‖ ≤ 1; simp)
    (fun a b r₁ r₂ hr₁ _ ha hb j => by
      have ha' : ‖a‖ ≤ r₁ := max_le (ha 0) (ha 1)
      have hb' : ‖b‖ ≤ r₂ := max_le (hb 0) (hb 1)
      have hab : ‖a * b‖ ≤ r₁ * r₂ :=
        (norm_mul a b).le.trans (mul_le_mul ha' hb' (norm_nonneg b) hr₁)
      fin_cases j
      · exact (le_max_left ‖(a * b).re‖ ‖(a * b).im‖).trans hab
      · exact (le_max_right ‖(a * b).re‖ ‖(a * b).im‖).trans hab)
  exact
    { finDim := inferInstance
      norm_algMap := QuadTwo.norm_algMap
      nonarch := QuadTwo.nonarch
      quad_ann := QuadTwo.quad_ann
      isAff := htriple.1
      isAffDual := htriple.2.1
      isAffDual2 := htriple.2.2 }

end Mo437932

theorem OMA.solution : type_of% @OMA.S_mo_437932.main := by
  intro p hp
  obtain ⟨ζ, hζ, hζ_pow⟩ := Mo437932.exists_compatible_p_pow_roots_of_unity p
  obtain ⟨χ, hχ_cont, hχ⟩ := Mo437932.exists_cyclotomic_char p ζ hζ hζ_pow
  by_cases hp2 : p = 2
  · subst hp2
    have hE : Mo437932.UltrametricExt 2 Mo437932.QuadTwo := Mo437932.ultrametricExtQuadTwo
    obtain ⟨ω, κ, hω_fix, hκ_cont, hκ_sq⟩ := Mo437932.exists_two_kappa_omega
      (Mo437932.ext_cont_algMap hE) Mo437932.QuadTwo.sqrtNeg3
      Mo437932.QuadTwo.sqrtNeg3_sq Mo437932.two_padic_sqrt1 ζ hζ χ hχ_cont hχ
    obtain ⟨c, hc_cont, hc_cocyc, hc_indep⟩ :=
      Mo437932.exists_infinite_kummer_cocycles 2 ζ hζ hζ_pow χ hχ ω
        (fun g hg => hω_fix g (by simpa using hg))
        (Mo437932.exists_compatible_p_pow_roots 2)
        Mo437932.continuous_to_padicInt_of_toZModPow
        (Mo437932.kummer_cocycle ζ hζ hζ_pow χ hχ)
        (fun 𝔏 h𝔏 I hI => @Mo437932.exists_exact_ideal_exp _ _ _ 𝔏 h𝔏 I hI)
        (fun {N ℓ} hℓ hℓp {E'} hE' hNF 𝔓 h𝔓 =>
          @Mo437932.prime_not_mem_sq_in_cyclotomic 2 N ℓ _ hℓ hℓp (ζ N) (hζ N) E' hE' hNF 𝔓 h𝔓)
        (fun {F' E'} _ _ _ _ _ 𝔏 h𝔏 {ℓ} hℓm hun {x} hx {e J} hJ hJn {y m} hm0 hpw =>
          @Mo437932.dvd_valuation_of_pow_in_unramified F' E' _ _ _ _ _ 𝔏 h𝔏 ℓ hℓm hun x hx e J
            hJ hJn y m hm0 hpw)
        (fun z hz F hF _ S => Mo437932.exists_triangular_cyclotomic_elem 2 z hz F hF S)
    refine Mo437932.not_isRepresentable_of_infinite_cocycles hE κ hκ_cont c hc_cont
      (fun k g₁ g₂ => ?_) hc_indep
    rw [hc_cocyc, add_smul, hκ_sq, Algebra.algebraMap_eq_smul_one,
      Algebra.smul_mul_assoc, one_mul, mul_smul]
  · have hE : Mo437932.UltrametricExt p ℚ_[p] :=
      Mo437932.ultrametricExtQp p (fun m => ⟨Mo437932.tateSubalg p m, Mo437932.mem_tateSubalg p m⟩)
    obtain ⟨ω, κ, hω_fix, hκ_cont, hκ_sq⟩ := Mo437932.exists_odd_kappa_omega hp2
      (Mo437932.odd_padic_sqrt1 hp2) Mo437932.odd_teichmuller ζ hζ χ hχ_cont hχ
    obtain ⟨c, hc_cont, hc_cocyc, hc_indep⟩ :=
      Mo437932.exists_infinite_kummer_cocycles p ζ hζ hζ_pow χ hχ ω
        (fun g hg => hω_fix g (by simpa [hp2] using hg))
        (Mo437932.exists_compatible_p_pow_roots p)
        Mo437932.continuous_to_padicInt_of_toZModPow
        (Mo437932.kummer_cocycle ζ hζ hζ_pow χ hχ)
        (fun 𝔏 h𝔏 I hI => @Mo437932.exists_exact_ideal_exp _ _ _ 𝔏 h𝔏 I hI)
        (fun {N ℓ} hℓ hℓp {E'} hE' hNF 𝔓 h𝔓 =>
          @Mo437932.prime_not_mem_sq_in_cyclotomic p N ℓ _ hℓ hℓp (ζ N) (hζ N) E' hE' hNF 𝔓 h𝔓)
        (fun {F' E'} _ _ _ _ _ 𝔏 h𝔏 {ℓ} hℓm hun {x} hx {e J} hJ hJn {y m} hm0 hpw =>
          @Mo437932.dvd_valuation_of_pow_in_unramified F' E' _ _ _ _ _ 𝔏 h𝔏 ℓ hℓm hun x hx e J
            hJ hJn y m hm0 hpw)
        (fun z hz F hF _ S => Mo437932.exists_triangular_cyclotomic_elem p z hz F hF S)
    refine Mo437932.not_isRepresentable_of_infinite_cocycles hE κ hκ_cont c hc_cont
      (fun k g₁ g₂ => ?_) hc_indep
    simp only [smul_eq_mul, mul_one, hc_cocyc, hκ_sq]
