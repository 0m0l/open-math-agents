import OMAStatements.S_mo_34692
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Order.Zorn
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Real.Cardinality

/- Maximal abelian subalgebras and ultraweak matrix coefficients -/

section
open scoped InnerProductSpace Topology
open Filter OMA.S_mo_34692

namespace Masa
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {B C : NonUnitalStarSubalgebra ℂ (Operators H)}

theorem adjoin_comm {s : Set (Operators H)}
    (h : ∀ x ∈ s, ∀ y ∈ s, Commute x y) (hs : ∀ x ∈ s, star x ∈ s) :
    ∀ x ∈ NonUnitalStarAlgebra.adjoin ℂ s, ∀ y ∈ NonUnitalStarAlgebra.adjoin ℂ s,
      Commute x y := by
  have hm := NonUnitalStarAlgebra.isMulCommutative_adjoin ℂ
    (s := s) (fun x hx y hy => h x hx y hy) (fun x hx y hy => h x hx _ (hs y hy))
  intro x hx y hy
  exact congrArg Subtype.val (isMulCommutative_iff.mp hm ⟨x, hx⟩ ⟨y, hy⟩)

theorem mem_of_commute (hm : isMaximalAbelian B C) {x : Operators H}
    (hx : x ∈ B) (hs : IsSelfAdjoint x) (hc : ∀ y ∈ C, Commute x y) : x ∈ C := by
  let s := insert x (C : Set (Operators H))
  have h : ∀ a ∈ s, ∀ b ∈ s, Commute a b := by
    rintro a (rfl | ha) b (rfl | hb)
    · exact Commute.refl _
    · exact hc b hb
    · exact (hc a ha).symm
    · exact hm.2.1 a ha b hb
  have hstar : ∀ a ∈ s, star a ∈ s := by
    rintro a (ha | ha)
    · exact Or.inl (ha ▸ hs.star_eq)
    · exact Or.inr (star_mem ha)
  have he := hm.2.2 (NonUnitalStarAlgebra.adjoin ℂ s)
    (fun _ ha => NonUnitalStarAlgebra.subset_adjoin ℂ s (Or.inr ha))
    (NonUnitalStarAlgebra.adjoin_le (Set.insert_subset hx hm.1)) (adjoin_comm h hstar)
  exact he ▸ (NonUnitalStarAlgebra.subset_adjoin ℂ s (Set.mem_insert x _))

omit [CompleteSpace H] in
theorem uw_tendsto {ι : Type*} {l : Filter ι} {T : ι → Operators H} {p : Operators H}
    {r : ℝ} (h : ∀ᶠ i in l, ‖T i‖ ≤ r) (ht : ∀ x, Tendsto (fun i => T i x) l (𝓝 (p x))) :
    Tendsto T l (@nhds _ (ultraweak H) p) := by
  unfold ultraweak
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro xy
  have hs : Summable (fun n => ‖xy.1 n‖ * ‖xy.2 n‖) := by
    refine lp.summable_mul ?_ xy.1 xy.2
    rw [Real.holderConjugate_iff]
    norm_num
  apply tendsto_tsum_of_dominated_convergence (hs.mul_right r)
    (fun n => tendsto_const_nhds.inner (ht (xy.2 n)))
  filter_upwards [h] with i hi n
  calc
    _ ≤ ‖xy.1 n‖ * ‖T i (xy.2 n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖xy.1 n‖ * (r * ‖xy.2 n‖) :=
      mul_le_mul_of_nonneg_left ((T i).le_of_opNorm_le hi _) (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace H] in
theorem uw_mem {ι : Type*} {l : Filter ι} [l.NeBot] {T : ι → Operators H}
    {p : Operators H} {s : Set (Operators H)} (hc : @IsClosed _ (ultraweak H) s)
    (ht : Tendsto T l (@nhds _ (ultraweak H) p)) (hm : ∀ᶠ i in l, T i ∈ s) : p ∈ s := by
  let _ : TopologicalSpace (Operators H) := ultraweak H
  exact hc.mem_of_tendsto ht hm

omit [CompleteSpace H] in
theorem uw_matrix (x y : H) :
    @Continuous _ _ (ultraweak H) _ (fun t : Operators H => ⟪x, t y⟫_ℂ) := by
  let _ : TopologicalSpace (Operators H) := ultraweak H
  let g := fun (t : Operators H) (z : SquareSummable H × SquareSummable H) =>
    ∑' n : ℕ, ⟪z.1 n, t (z.2 n)⟫_ℂ
  have hg : Continuous g := continuous_induced_dom
  let xy : SquareSummable H × SquareSummable H := (lp.single 2 0 x, lp.single 2 0 y)
  have h : @Continuous _ _ (ultraweak H) _
      (fun t : Operators H => ∑' n : ℕ, ⟪xy.1 n, t (xy.2 n)⟫_ℂ) :=
    (continuous_apply xy).comp hg
  convert h using 1
  funext t
  rw [tsum_eq_single 0]
  · simp [xy]
  · intro n hn
    simp [xy, Pi.single_eq_of_ne hn]

end Masa
end

/- The normalized Hilbert-Schmidt norm -/

section
open scoped Matrix.Norms.L2Operator Matrix
open Matrix WithLp

noncomputable section
namespace Masa

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def column (a : Mat n) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 fun i => a i j

def hs (a : Mat n) : ℝ :=
  ‖toLp 2 (column a)‖ / Real.sqrt n

theorem hs_nonneg (a : Mat n) : 0 ≤ hs a := by unfold hs; positivity

theorem hs_zero : hs (0 : Mat n) = 0 := by
  have h : column (0 : Mat n) = 0 := rfl
  simp [hs, h]

theorem hs_add (a b : Mat n) : hs (a + b) ≤ hs a + hs b := by
  unfold hs
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le (toLp 2 (column a)) (toLp 2 (column b)))
    (Real.sqrt_nonneg _)

theorem hs_sub (a b : Mat n) : hs (a - b) ≤ hs a + hs b := by
  unfold hs
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_sub_le (toLp 2 (column a)) (toLp 2 (column b)))
    (Real.sqrt_nonneg _)

theorem hs_sub_comm (a b : Mat n) : hs (a - b) = hs (b - a) := by
  exact congrArg (· / Real.sqrt n) (norm_sub_rev (toLp 2 (column a)) (toLp 2 (column b)))

theorem hs_smul (z : ℂ) (a : Mat n) : hs (z • a) = ‖z‖ * hs a := by
  unfold hs
  rw [← mul_div_assoc, ← norm_smul]
  rfl

theorem hs_sq (a : Mat n) : hs a ^ 2 = (∑ j, ‖column a j‖ ^ 2) / n := by
  rw [hs, div_pow, Real.sq_sqrt (by positivity), PiLp.norm_sq_eq_of_L2]

theorem trace_sq (a : Mat n) :
    (star a * a).trace = ((∑ j, ‖column a j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [trace, diag_apply, mul_apply, star_apply, Complex.ofReal_sum, column,
    PiLp.norm_sq_eq_of_L2, Complex.star_def, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj]
  simp [mul_comm]

theorem hs_trace (a : Mat n) : hs a ^ 2 = (star a * a).trace.re / n := by
  rw [hs_sq, trace_sq, Complex.ofReal_re]

theorem hs_star (a : Mat n) : hs (star a) = hs a := by
  rw [← sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _), hs_trace, hs_trace, star_star, trace_mul_comm]

theorem hs_mul (a b : Mat n) : hs (a * b) ≤ ‖a‖ * hs b := by
  rw [← sq_le_sq₀ (hs_nonneg _) (mul_nonneg (norm_nonneg _) (hs_nonneg _)),
    mul_pow, hs_sq, hs_sq, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec a (column b j)) 2

theorem hs_mul_right (a b : Mat n) : hs (a * b) ≤ hs a * ‖b‖ := by
  simpa only [← star_mul, hs_star, norm_star, mul_comm ‖b‖] using hs_mul (star b) (star a)

theorem hs_one [NeZero n] : hs (1 : Mat n) = 1 := by
  rw [← sq_eq_sq₀ (hs_nonneg _) zero_le_one, hs_trace]
  simp [NeZero.ne n]

theorem hs_le [NeZero n] (a : Mat n) : hs a ≤ ‖a‖ := by
  simpa only [mul_one, hs_one] using hs_mul a 1

end Masa
end
end

/- Packing by disjoint balls in a finite-dimensional real normed space -/

section
open Metric MeasureTheory Module Set

namespace Masa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pack_bound {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R) (hd : (s : Set E).Pairwise fun x y => η < dist x y) :
    (s.card : ℝ) ≤ (1 + 2 * R / η) ^ finrank ℝ E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  let f := fun x : E => closedBall x (η / 2)
  have disj : (s : Set E).PairwiseDisjoint f := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hz hw => ?_
    have h1 := mem_closedBall.mp hz
    have h2 := mem_closedBall.mp hw
    linarith [hd hx hy hxy, dist_triangle_left x y z]
  have sub : (⋃ x ∈ s, f x) ⊆ closedBall 0 (R + η / 2) := by
    intro z hz
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp hz
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_sub_add z x).trans (by
      rw [add_comm R]
      exact add_le_add (by rw [← dist_eq_norm]; exact mem_closedBall.mp hz) (hs x hx))
  have h := measureReal_mono (μ := μ) sub (measure_closedBall_lt_top.ne)
  rw [measureReal_biUnion_finset disj (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne)] at h
  have hu : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  have hh : 0 < η / 2 := half_pos hη
  simp only [f, μ.addHaar_real_closedBall' _ hh.le,
    μ.addHaar_real_closedBall' _ (add_nonneg hR hh.le), Finset.sum_const, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hh (finrank ℝ E)) hu)
  rw [← mul_assoc ((1 + _) ^ _), ← mul_pow,
    show (1 + 2 * R / η) * (η / 2) = R + η / 2 by field_simp; ring]
  exact h

theorem finite_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (1 + 2 * R / η) ^ finrank ℝ E ∧
      (∀ y ∈ s, ‖y‖ ≤ R) ∧ ∀ x : E, ‖x‖ ≤ R → ∃ y ∈ s, ‖x - y‖ ≤ η := by
  classical
  let P := fun s : Finset E => (∀ x ∈ s, ‖x‖ ≤ R) ∧
    (s : Set E).Pairwise fun x y => η < dist x y
  let t := {k : ℕ | ∃ s, P s ∧ s.card = k}
  have hn : t.Nonempty := ⟨0, ∅, by simp [P], rfl⟩
  have hb : BddAbove t := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / η) ^ finrank ℝ E)
    refine ⟨n, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact_mod_cast (pack_bound hR hη s hs.1 hs.2).trans hn.le
  obtain ⟨s, hs, he⟩ := Nat.sSup_mem hn hb
  refine ⟨s, pack_bound hR hη s hs.1 hs.2, hs.1, ?_⟩
  intro x hx
  by_contra! h
  have hxs : x ∉ s := fun hx' => by simpa [hη.le.not_gt] using h x hx'
  have hp : P (insert x s) := by
    refine ⟨by simpa only [Finset.forall_mem_insert] using And.intro hx hs.1, ?_⟩
    rw [Finset.coe_insert]
    rintro a (rfl | ha) b (rfl | hb') hab
    · exact (hab rfl).elim
    · rw [dist_eq_norm]; exact h b hb'
    · rw [dist_comm, dist_eq_norm]; exact h a ha
    · exact hs.2 ha hb' hab
  have hle : (insert x s).card ≤ sSup t := le_csSup hb ⟨_, hp, rfl⟩
  rw [Finset.card_insert_of_notMem hxs, he] at hle
  exact Nat.not_succ_le_self _ hle

end Masa
end

section
open scoped Matrix.Norms.L2Operator Matrix
open Matrix Module

namespace Masa

theorem matrix_net (n r : ℕ) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ s : Finset (Matrix (Fin n) (Fin r) ℂ),
      (s.card : ℝ) ≤ (1 + 2 * R / η) ^ (2 * n * r) ∧
      (∀ a ∈ s, ‖a‖ ≤ R) ∧
      ∀ a : Matrix (Fin n) (Fin r) ℂ, ‖a‖ ≤ R → ∃ b ∈ s, ‖a - b‖ ≤ η := by
  have he : finrank ℝ (Matrix (Fin n) (Fin r) ℂ) = 2 * n * r := by
    rw [finrank_matrix, Fintype.card_fin, Fintype.card_fin, Complex.finrank_real_complex]
    ring
  rw [← he]
  exact finite_net _ hR hη

def Factors (n r : ℕ) (R : ℝ) (a : Mat n) : Prop :=
  ∃ b : Matrix (Fin n) (Fin r) ℂ, ∃ c : Matrix (Fin r) (Fin n) ℂ,
    ‖b‖ ≤ R ∧ ‖c‖ ≤ 1 ∧ a = b * c

theorem factor_net (n r : ℕ) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ s : Finset (Mat n), (s.card : ℝ) ≤ (1 + 4 * R / η) ^ (4 * n * r) ∧
      (∀ a ∈ s, ‖a‖ ≤ R) ∧
      ∀ a : Mat n, Factors n r R a → ∃ b ∈ s, ‖a - b‖ ≤ η := by
  classical
  obtain ⟨s, hs, hsR, hsn⟩ := matrix_net n r hR.le (half_pos hη)
  obtain ⟨t, ht, htR, htn⟩ := matrix_net r n (R := 1) (η := η / (2 * R))
    zero_le_one (by positivity)
  let f := fun p : Matrix (Fin n) (Fin r) ℂ × Matrix (Fin r) (Fin n) ℂ => p.1 * p.2
  refine ⟨(s ×ˢ t).image f, ?_, ?_, ?_⟩
  · have hcard : (((s ×ˢ t).image f).card : ℝ) ≤ (s.card : ℝ) * t.card := by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_product s t)
    refine hcard.trans ((mul_le_mul hs ht (by positivity) (by positivity)).trans_eq ?_)
    rw [show 2 * R / (η / 2) = 4 * R / η by ring,
      show 2 * 1 / (η / (2 * R)) = 4 * R / η by field_simp; ring,
      ← pow_add, show 2 * n * r + 2 * r * n = 4 * n * r by ring]
  · intro a ha
    obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc
    exact (l2_opNorm_mul b c).trans
      ((mul_le_mul (hsR b hb) (htR c hc) (norm_nonneg _) hR.le).trans_eq (mul_one R))
  · rintro _ ⟨b, c, hb, hc, rfl⟩
    obtain ⟨x, hx, hbx⟩ := hsn b hb
    obtain ⟨y, hy, hcy⟩ := htn c hc
    refine ⟨x * y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩, ?_⟩
    rw [show b * c - x * y = (b - x) * c + x * (c - y) by rw [Matrix.sub_mul,
      Matrix.mul_sub, sub_add_sub_cancel]]
    refine (norm_add_le _ _).trans ((add_le_add (l2_opNorm_mul _ _)
      (l2_opNorm_mul _ _)).trans ?_)
    calc
      _ ≤ η / 2 * 1 + R * (η / (2 * R)) := by
        gcongr
        exact hsR x hx
      _ = η := by field_simp; ring

theorem subspace_net {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] {d : ℕ} (hd : finrank ℝ V ≤ d)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (1 + 4 * R / ε) ^ d ∧
      ∀ a ∈ V, ‖a‖ ≤ R → ∃ b ∈ s, ‖a - b‖ ≤ ε / 2 := by
  classical
  obtain ⟨s, hs, _, hc⟩ := finite_net V hR (half_pos hε)
  rw [show 2 * R / (ε / 2) = 4 * R / ε by ring] at hs
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · exact (Nat.cast_le.mpr Finset.card_image_le).trans (hs.trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hd))
  · intro a ha har
    obtain ⟨b, hb, he⟩ := hc ⟨a, ha⟩ har
    exact ⟨b, Finset.mem_image_of_mem _ hb, he⟩

end Masa
end

/- Truncating singular directions using the Gram matrix -/

section
open scoped Matrix.Norms.L2Operator Matrix
open scoped ComplexOrder
open Matrix

noncomputable section
namespace Masa
variable {n r : ℕ}

def mask (s : Finset (Fin n)) : Mat n := diagonal fun i => if i ∈ s then 1 else 0

theorem mask_star (s : Finset (Fin n)) : star (mask s) = mask s := by
  ext i j
  by_cases h : i = j
  · subst j; simp [mask]
  · simp [mask, h, Ne.symm h]

theorem mask_norm (s : Finset (Fin n)) : ‖mask s‖ ≤ 1 := by
  rw [mask, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split <;> simp

theorem mask_factor (s : Finset (Fin n)) (hr : s.card = r) :
    ∃ e : Matrix (Fin n) (Fin r) ℂ, e * eᴴ = mask s ∧ ‖e‖ ≤ 1 := by
  let f := (Finset.equivFinOfCardEq hr).symm
  let e : Matrix (Fin n) (Fin r) ℂ := of fun i j => if i = (f j).val then 1 else 0
  have he : e * eᴴ = mask s := by
    ext i j
    simp only [mul_apply, conjTranspose_apply, e, of_apply, mask, diagonal_apply]
    by_cases hi : i ∈ s
    · let k := f.symm ⟨i, hi⟩
      have hk : f k = ⟨i, hi⟩ := f.apply_symm_apply _
      rw [Finset.sum_eq_single k]
      · simp [hk, hi, eq_comm]
      · intro l _ hl
        have hn : i ≠ (f l).val := fun h => hl (f.injective (hk.symm ▸
          (show f l = (⟨i, hi⟩ : s) from Subtype.ext h.symm)))
        simp [hn]
      · simp
    · have hn (l : Fin r) : i ≠ (f l).val := fun h => hi (h.symm ▸ (f l).property)
      simp [hn, hi]
  refine ⟨e, he, ?_⟩
  have h := l2_opNorm_conjTranspose_mul_self eᴴ
  rw [conjTranspose_conjTranspose, he, l2_opNorm_conjTranspose] at h
  nlinarith [mask_norm s]

theorem cut_gram {b : Mat n} {d : Fin n → ℝ}
    (hg : star b * b = diagonal (fun i => (d i : ℂ)))
    (s : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hn : ∀ i, 0 ≤ d i) (hs : ∀ i ∉ s, d i ≤ ε) :
    ‖b - b * mask s‖ ≤ Real.sqrt ε := by
  let p := (1 : Mat n) - mask s
  have hp : star p = p := by simp [p, mask_star]
  have hm : b - b * mask s = b * p := by rw [show p = 1 - mask s from rfl, mul_sub, mul_one]
  rw [hm, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hε,
    pow_two, ← CStarRing.norm_star_mul_self, star_mul, hp, ← mul_assoc, mul_assoc p, hg]
  change ‖(diagonal (fun _ : Fin n => (1 : ℂ)) - mask s) * _ *
    (diagonal (fun _ : Fin n => (1 : ℂ)) - mask s)‖ ≤ ε
  rw [mask, diagonal_sub, diagonal_mul_diagonal, diagonal_mul_diagonal, l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hε]
  intro i
  by_cases h : i ∈ s
  · simp [h, hε]
  · simpa [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn i)] using hs i h

theorem gram_diagonal (a : Mat n) :
    ∃ u : unitary (Mat n), ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
      star (a * u.val) * (a * u.val) = diagonal (fun i => (d i : ℂ)) ∧
      (∑ i, d i) = (star a * a).trace.re := by
  have h := posSemidef_conjTranspose_mul_self a
  refine ⟨h.1.eigenvectorUnitary, h.1.eigenvalues, h.eigenvalues_nonneg, ?_, ?_⟩
  · rw [star_mul, ← mul_assoc, mul_assoc (star _), star_eq_conjTranspose a]
    have hd := h.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hd
    exact hd
  · rw [star_eq_conjTranspose, h.1.trace_eq_sum_eigenvalues]
    simp

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator Matrix
open Matrix

namespace Masa
variable {n : ℕ} [NeZero n] {ε : ℝ}

theorem few_large (hε : 0 < ε) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hl : (∑ i, d i) / n ≤ (2 * ε) ^ 2) :
    ∃ s : Finset (Fin n), s.card = min n ⌊4 * ε * n⌋₊ ∧ ∀ i ∉ s, d i ≤ ε := by
  let t := Finset.univ.filter fun i => ε < d i
  have hc : (t.card : ℝ) * ε ≤ ∑ i, d i := by
    calc
      _ = ∑ _i ∈ t, ε := by simp
      _ ≤ ∑ i ∈ t, d i := Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg t.subset_univ fun i _ _ => hd i
  have h : (t.card : ℝ) ≤ 4 * ε * n := by
    apply le_of_mul_le_mul_right _ hε
    exact hc.trans (((div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0 : ℝ) < n)).mp hl).trans_eq (by ring))
  have hn : t.card ≤ n := by simpa using t.card_le_univ
  obtain ⟨s, hs, he⟩ := Finset.exists_superset_card_eq (le_min hn (Nat.le_floor h))
    (by simp)
  refine ⟨s, he, fun i hi => le_of_not_gt fun hh => hi (hs ?_)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩

theorem truncate (hε : 0 < ε) {a : Mat n} (ha : ‖a‖ ≤ 2) (hh : hs a ≤ 2 * ε) :
    ∃ x, Factors n (min n ⌊4 * ε * n⌋₊) 2 x ∧ ‖a - x‖ ≤ Real.sqrt ε := by
  obtain ⟨u, d, hd, hg, ht⟩ := gram_diagonal a
  have hl := pow_le_pow_left₀ (hs_nonneg _) hh 2
  rw [hs_trace, ← ht] at hl
  obtain ⟨s, he, hs⟩ := few_large hε d hd hl
  obtain ⟨e, hmask, he1⟩ := mask_factor s he
  let b := a * u.val
  let v := star u.val
  have hbu : b * v = a := by
    unfold b v
    rw [mul_assoc, u.property.2, mul_one]
  have hb : ‖b‖ ≤ 2 := (CStarRing.norm_mul_coe_unitary a u).trans_le ha
  have hv : ‖v‖ = 1 := (norm_star _).trans (CStarRing.norm_coe_unitary u)
  refine ⟨(b * e) * (eᴴ * v), ⟨b * e, eᴴ * v, ?_, ?_, rfl⟩, ?_⟩
  · exact (l2_opNorm_mul _ _).trans
      ((mul_le_mul hb he1 (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
  · rw [← l2_opNorm_conjTranspose e] at he1
    exact (l2_opNorm_mul _ _).trans
      ((mul_le_mul he1 hv.le (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
  · have hsub : a - b * e * (eᴴ * v) = (b - b * mask s) * v := by
      rw [Matrix.sub_mul, hbu, ← hmask, ← Matrix.mul_assoc b e, Matrix.mul_assoc (b * e)]
    rw [hsub]
    exact (l2_opNorm_mul _ _).trans (by rw [hv, mul_one]; exact cut_gram hg s hε.le hd hs)

theorem small_diff_net (n : ℕ) [NeZero n] (hε : 0 < ε) :
    ∃ s : Finset (Mat n), (s.card : ℝ) ≤
      (1 + 8 / Real.sqrt ε) ^ (4 * n * min n ⌊4 * ε * n⌋₊) ∧
      ∀ a : Mat n, ‖a‖ ≤ 2 → hs a ≤ 2 * ε → ∃ b ∈ s, ‖a - b‖ ≤ 2 * Real.sqrt ε := by
  obtain ⟨s, h, _, hc⟩ := factor_net n (min n ⌊4 * ε * n⌋₊)
    (R := 2) (by norm_num) (Real.sqrt_pos.mpr hε)
  rw [show (4 : ℝ) * 2 = 8 by norm_num] at h
  refine ⟨s, h, fun a ha hh => ?_⟩
  obtain ⟨x, hx, hax⟩ := truncate hε ha hh
  obtain ⟨b, hb, hxb⟩ := hc x hx
  exact ⟨b, hb, (norm_sub_le_norm_sub_add_norm_sub a x b).trans
    ((add_le_add hax hxb).trans_eq (two_mul _).symm)⟩

end Masa
end

section
namespace Masa
variable {ε : ℝ}

theorem base_le_inv (h : 0 < ε) (hsmall : ε ≤ 1 / 65536) :
    1 + 8 / Real.sqrt ε ≤ ε⁻¹ := by
  have hs := Real.sqrt_pos.mpr h
  have he := Real.sq_sqrt h.le
  have hl : Real.sqrt ε ≤ 1 / 256 := by nlinarith
  rw [← one_div, le_div_iff₀ h, add_mul, div_mul_eq_mul_div, one_mul,
    show 8 * ε / Real.sqrt ε = 8 * Real.sqrt ε by
      rw [div_eq_iff hs.ne']; nlinarith]
  linarith

theorem four_mul_le (h : 0 < ε) (hsmall : ε ≤ 1 / 65536) :
    4 * ε ≤ ε ^ (3 / 4 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast h.le, show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
    Real.rpow_natCast, mul_pow, pow_succ ε 3]
  calc
    _ = ε ^ 3 * (4 ^ 4 * ε) := by ring
    _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := mul_one _

theorem volume_arithmetic (n : ℕ) (h : 0 < ε) (hsmall : ε ≤ 1 / 65536) :
    (1 + 8 / Real.sqrt ε) ^ (4 * n * min n ⌊4 * ε * n⌋₊) *
      (2 * Real.sqrt ε) ^ (2 * n * n) ≤ ε ^ ((n : ℝ) ^ 2 / 2) := by
  let k := 4 * n * min n ⌊4 * ε * n⌋₊
  have hk : (k : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have hr : ((min n ⌊4 * ε * n⌋₊ : ℕ) : ℝ) ≤ 4 * ε * n :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    unfold k
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 4 * n * (4 * ε * n) := by gcongr
      _ = (16 * ε) * (n : ℝ) ^ 2 := by ring
      _ ≤ 1 / 4 * (n : ℝ) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h1 : (1 + 8 / Real.sqrt ε) ^ k ≤ ε ^ (-((n : ℝ) ^ 2 / 4)) := by
    refine (pow_le_pow_left₀ (by positivity) (base_le_inv h hsmall) k).trans ?_
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg h.le]
    exact Real.rpow_le_rpow_of_exponent_ge h (by linarith) (neg_le_neg hk)
  have h2 : (2 * Real.sqrt ε) ^ (2 * n * n) ≤ ε ^ (3 / 4 * (n : ℝ) ^ 2) := by
    rw [mul_assoc, pow_mul, mul_pow, Real.sq_sqrt h.le, show (2 : ℝ) ^ 2 = 4 by norm_num,
      sq (n : ℝ), ← Nat.cast_mul, Real.rpow_mul_natCast h.le]
    exact pow_le_pow_left₀ (by positivity) (four_mul_le h hsmall) _
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add h]
  congr 1
  ring

end Masa
end

/- Normalized outer volume in the operator unit ball -/

section
open Metric MeasureTheory Set Module

noncomputable section
namespace Masa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def mass (s : Set E) : ℝ :=
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  μ.real (s ∩ closedBall 0 1) / μ.real (closedBall 0 1)

theorem mass_nonneg (s : Set E) : 0 ≤ mass s := by
  unfold mass
  exact div_nonneg measureReal_nonneg measureReal_nonneg

theorem mass_empty : mass (∅ : Set E) = 0 := by simp [mass]

theorem mass_full : mass (closedBall (0 : E) 1) = 1 := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  have h : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  unfold mass
  rw [inter_self]
  exact div_self h.ne'

theorem mass_mono {s t : Set E} (h : s ⊆ t) : mass s ≤ mass t := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  exact div_le_div_of_nonneg_right (measureReal_mono (μ := μ)
    (inter_subset_inter h (Subset.refl (closedBall 0 1))) ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top |>.ne)) measureReal_nonneg

theorem mass_union (s t : Set E) : mass (s ∪ t) ≤ mass s + mass t := by
  unfold mass
  rw [union_inter_distrib_right, ← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) measureReal_nonneg

theorem mass_cover {ι : Type*} (s : Set E) (t : Finset ι) (f : ι → Set E)
    (h : ∀ x ∈ s, ‖x‖ ≤ 1 → ∃ i ∈ t, x ∈ f i)
    {v : ℝ} (hv : ∀ i ∈ t, mass (f i) ≤ v) :
    mass s ≤ t.card * v := by
  have hsub : mass s ≤ mass (⋃ i ∈ t, f i) := by
    have he : mass s = mass (s ∩ closedBall 0 1) := by simp [mass, inter_assoc]
    rw [he]
    apply mass_mono
    intro x hx
    obtain ⟨i, hi, hxi⟩ := h x hx.1 (by simpa using mem_closedBall.mp hx.2)
    exact mem_iUnion₂.mpr ⟨i, hi, hxi⟩
  refine hsub.trans ?_
  classical
  clear h hsub
  induction t using Finset.induction_on with
  | empty => simp [mass_empty]
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (mass_union _ _).trans (add_le_add (hv a (Finset.mem_insert_self _ _))
      (ih fun i hi => hv i (Finset.mem_insert_of_mem hi)))

theorem mass_ball (x : E) {r : ℝ} (hr : 0 ≤ r) :
    mass (closedBall x r) ≤ r ^ finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let μ : Measure E := Measure.addHaar
  have h : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  apply (div_le_iff₀ h).mpr
  rw [← μ.addHaar_real_closedBall' x hr]
  exact measureReal_mono inter_subset_left measure_closedBall_lt_top.ne

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator
open Matrix Module Metric

namespace Masa
variable {n : ℕ} [NeZero n] {ε : ℝ}

omit [NeZero n] in
theorem hs_triangle (a b c : Mat n) : hs (a - c) ≤ hs (a - b) + hs (b - c) := by
  simpa only [sub_add_sub_cancel] using hs_add (a - b) (b - c)

theorem small_ball (c : Mat n) (h : 0 < ε) (hsmall : ε ≤ 1 / 65536) :
    mass {x : Mat n | hs (x - c) ≤ ε} ≤ ε ^ ((n : ℝ) ^ 2 / 2) := by
  by_cases hne : ∃ x : Mat n, hs (x - c) ≤ ε ∧ ‖x‖ ≤ 1
  · obtain ⟨z, hz, hz1⟩ := hne
    obtain ⟨s, hs', ht⟩ := small_diff_net n h
    refine le_trans (mass_cover _ s (fun a => closedBall (a + z) (2 * Real.sqrt ε))
      ?_ (v := (2 * Real.sqrt ε) ^ (2 * n * n)) ?_) ?_
    · intro x hx hx1
      change hs (x - c) ≤ ε at hx
      have hdiff := (norm_sub_le x z).trans (add_le_add hx1 hz1)
      have hh := (hs_triangle x c z).trans
        (add_le_add hx ((hs_sub_comm c z).trans_le hz))
      obtain ⟨a, ha, he⟩ := ht (x - z) (by linarith) (by linarith)
      exact ⟨a, ha, by rw [mem_closedBall, dist_eq_norm, add_comm, ← sub_sub]; exact he⟩
    · intro i _
      have hd : finrank ℝ (Mat n) = 2 * n * n := by
        rw [finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex]
        ring
      rw [← hd]
      exact mass_ball _ (by positivity)
    · exact (mul_le_mul_of_nonneg_right hs' (by positivity)).trans (volume_arithmetic n h hsmall)
  · have he : mass {x : Mat n | hs (x - c) ≤ ε} ≤ mass (∅ : Set (Mat n)) := by
      unfold mass
      have hz : {x : Mat n | hs (x - c) ≤ ε} ∩ closedBall 0 1 = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun x hx =>
          hne ⟨x, hx.1, by simpa using mem_closedBall.mp hx.2⟩
      rw [hz, Set.empty_inter]
    rw [mass_empty] at he
    exact he.trans (by positivity)

theorem small_list (s : Finset (Mat n)) (h : 0 < ε) (hsmall : ε ≤ 1 / 65536)
    (hs' : (s.card : ℝ) ≤ ε ^ (-(1 / 4 : ℝ) * (n : ℝ) ^ 2)) :
    mass {x : Mat n | ∃ c ∈ s, hs (x - c) ≤ ε} ≤ ε ^ ((n : ℝ) ^ 2 / 4) := by
  refine (mass_cover _ s (fun c => {x | hs (x - c) ≤ ε}) (fun _ hx _ => hx)
    (fun c _ => small_ball c h hsmall)).trans ?_
  refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans_eq ?_
  rw [← Real.rpow_add h]
  congr 1
  ring

end Masa
end

/- The ultrafilter on matrix balls of increasing dimension -/

section
open scoped Matrix.Norms.L2Operator Topology
open Filter Metric

noncomputable section
namespace Masa

abbrev Index := Σ k : ℕ, {y : Mat (k + 1) // ‖y‖ ≤ 1}
abbrev dim (i : Index) := i.1 + 1
abbrev Family := (i : Index) → Mat (dim i)
abbrev coord : Family := fun i => i.2.val

def bad (s : Set Index) (k : ℕ) : Set (Mat (k + 1)) :=
  {y | ∃ h : ‖y‖ ≤ 1, (⟨k, y, h⟩ : Index) ∉ s}

def fullSections : Filter Index where
  sets := {s | ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, mass (bad s k) < δ}
  univ_sets := by
    intro δ hδ
    exact Eventually.of_forall fun k => by simp [bad, mass_empty, hδ]
  sets_of_superset := by
    intro s t hs hst δ hδ
    filter_upwards [hs δ hδ] with k hk
    exact lt_of_le_of_lt (mass_mono fun y hy => by
      obtain ⟨h, hn⟩ := hy
      exact ⟨h, fun hmem => hn (hst hmem)⟩) hk
  inter_sets := by
    intro s t hs ht δ hδ
    filter_upwards [hs _ (half_pos hδ), ht _ (half_pos hδ)] with k h1 h2
    have hsub : bad (s ∩ t) k ⊆ bad s k ∪ bad t k := by
      rintro y ⟨hy, hn⟩
      by_cases h : (⟨k, y, hy⟩ : Index) ∈ s
      · exact Or.inr ⟨hy, fun ht' => hn ⟨h, ht'⟩⟩
      · exact Or.inl ⟨hy, h⟩
    exact lt_of_le_of_lt ((mass_mono hsub).trans (mass_union _ _)) (by linarith)

theorem sections_neBot : fullSections.NeBot := by
  rw [Filter.neBot_iff]
  intro he
  have hem : (∅ : Set Index) ∈ fullSections := he.symm ▸ (show (∅ : Set Index) ∈ ⊥ by simp)
  change ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, mass (bad ∅ k) < δ at hem
  obtain ⟨k, hk⟩ := (hem 1 one_pos).exists
  have hb : bad ∅ k = closedBall 0 1 := by
    ext x
    simp [bad, mem_closedBall]
  rw [hb, mass_full] at hk
  exact lt_irrefl _ hk

def U : Ultrafilter Index :=
  let _ := sections_neBot
  Ultrafilter.of fullSections

abbrev L : Filter Index := U.toFilter

theorem U_le : L ≤ fullSections := by
  let _ := sections_neBot
  exact Ultrafilter.of_le _

theorem dim_tendsto : Tendsto dim L atTop := by
  refine tendsto_atTop.2 fun n => U_le ?_
  intro δ hδ
  filter_upwards [eventually_ge_atTop n] with k hk
  have he : bad {i | n ≤ dim i} k = ∅ := by
    ext x
    simp [bad, dim, hk.trans (Nat.le_succ k)]
  rw [he, mass_empty]
  exact hδ

theorem avoid {s : (k : ℕ) → Set (Mat (k + 1))}
    (h : Tendsto (fun k => mass (s k)) atTop (𝓝 0)) :
    ∀ᶠ i in L, coord i ∉ s i.1 := by
  apply U_le
  intro δ hδ
  filter_upwards [h.eventually_lt_const hδ] with k hk
  refine lt_of_le_of_lt (mass_mono ?_) hk
  rintro y ⟨_, hy⟩
  exact not_not.mp hy

end Masa
end
end

/- Covering lists depend on the dimension and the tolerance alone -/

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section
namespace Masa

abbrev Lists := (n : ℕ) → Finset (Mat n)

def budget (s ε : ℝ) (n : ℕ) : ℝ := ε ^ (-s * (n : ℝ) ^ 2)

def Covers (x : Family) (s ε r : ℝ) : Prop :=
  ∃ f : Lists, (∀ n, ((f n).card : ℝ) ≤ budget s ε n) ∧
    ∀ᶠ i in L, ∃ a ∈ f (dim i), hs (x i - a) ≤ r

def Thin (x : Family) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Covers x s ε ε

def Bounded (x : Family) : Prop := ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ‖x i‖ ≤ R

def Null (x : Family) : Prop := Tendsto (fun i => hs (x i)) L (𝓝 0)

theorem coord_bounded : Bounded coord := ⟨1, zero_le_one, fun i => i.2.property⟩

theorem coord_fails {ε : ℝ} (h : 0 < ε) (hsmall : ε ≤ 1 / 65536) :
    ¬ Covers coord (1 / 4) ε ε := by
  rintro ⟨f, hf, hc⟩
  let s := fun k : ℕ => {x : Mat (k + 1) | ∃ a ∈ f (k + 1), hs (x - a) ≤ ε}
  have ht : Tendsto (fun k => mass (s k)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ => ((↑(k + 1) : ℝ) ^ 2 / 4)) atTop atTop := by
      have hcast : Tendsto (fun k : ℕ => (↑(k + 1) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact ((tendsto_pow_atTop (n := 2) (by decide)).comp hcast).atTop_div_const (by norm_num)
    exact squeeze_zero (fun k => mass_nonneg (s k))
      (fun k => small_list _ h hsmall (hf (k + 1)))
      ((tendsto_rpow_atTop_of_base_lt_one ε (by linarith) (by linarith)).comp hpow)
  obtain ⟨i, hi, hn⟩ := (hc.and (avoid ht)).exists
  exact hn hi

theorem coord_not_thin : ¬ Thin coord := by
  intro ht
  suffices ∀ᶠ ε in 𝓝[>] (0 : ℝ), False from this.exists.elim fun _ h => h
  filter_upwards [ht (1 / 4) (by norm_num), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds
      (show (0 : ℝ) < 1 / 65536 by norm_num))] with ε hc hp he
  exact coord_fails hp (le_of_lt he) hc

theorem budget_add (s t : ℝ) {ε : ℝ} (h : 0 < ε) (n : ℕ) :
    budget s ε n * budget t ε n = budget (s + t) ε n := by
  unfold budget
  rw [← Real.rpow_add h]
  congr 1
  ring

theorem Thin.fine {x : Family} (hx : Thin x) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Covers x s ε (c * ε) := by
  have ht : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_const.mul continuous_id |>.tendsto (0 : ℝ)) (s := Set.Ioi 0) (f := fun a => c * a)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he using mul_pos hc he
  filter_upwards [ht.eventually (hx _ (half_pos hs)), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)] with ε h hε hlt
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨f, fun n => (hf n).trans ?_, hf'⟩
  change 0 < ε at hε
  unfold budget
  calc
    _ ≤ (ε * ε) ^ (-(s / 2) * (n : ℝ) ^ 2) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right (le_of_lt hlt) hε.le)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    _ = _ := by
      rw [← pow_two, ← Real.rpow_natCast_mul hε.le]
      congr 1
      push_cast
      ring

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

namespace Masa

variable {x y : Family} {s t ε r u R : ℝ}

theorem Covers.bound (hx : Covers x s ε r) (hR : 0 ≤ R) (hb : ∀ i, ‖x i‖ ≤ R) :
    ∃ f : Lists, (∀ n, ((f n).card : ℝ) ≤ budget s ε n) ∧ (∀ n, ∀ a ∈ f n, ‖a‖ ≤ R) ∧
      ∀ᶠ i in L, ∃ a ∈ f (dim i), hs (x i - a) ≤ 2 * r := by
  classical
  obtain ⟨f, hf, hc⟩ := hx
  have hor (n : ℕ) (a : Mat n) :
      ∃ b : Mat n, ‖b‖ ≤ R ∧ ∀ z : Mat n, ‖z‖ ≤ R → hs (z - a) ≤ r → hs (z - b) ≤ 2 * r := by
    by_cases h : ∃ z : Mat n, ‖z‖ ≤ R ∧ hs (z - a) ≤ r
    · obtain ⟨b, hb, ha⟩ := h
      exact ⟨b, hb, fun z _ hz => (hs_triangle z a b).trans
        ((add_le_add hz ((hs_sub_comm a b).trans_le ha)).trans_eq (two_mul _).symm)⟩
    · exact ⟨0, (norm_zero).trans_le hR, fun z hz ha => (h ⟨z, hz, ha⟩).elim⟩
  choose g hg hg' using hor
  refine ⟨fun n => (f n).image (g n), fun n => (Nat.cast_le.mpr
    Finset.card_image_le).trans (hf n), ?_, ?_⟩
  · intro n a ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact hg n b
  · filter_upwards [hc] with i hi
    obtain ⟨a, ha, he⟩ := hi
    exact ⟨_, Finset.mem_image_of_mem _ ha, hg' _ _ _ (hb i) he⟩

theorem Covers.map (hx : Covers x s ε r) (f : ∀ n, Mat n → Mat n)
    (h : ∀ i, ∀ a : Mat (dim i), hs (x i - a) ≤ r → hs (y i - f _ a) ≤ u) :
    Covers y s ε u := by
  classical
  obtain ⟨g, hg, hc⟩ := hx
  refine ⟨fun n => (g n).image (f n), fun n => (Nat.cast_le.mpr
    Finset.card_image_le).trans (hg n), ?_⟩
  filter_upwards [hc] with i hi
  obtain ⟨a, ha, he⟩ := hi
  exact ⟨_, Finset.mem_image_of_mem _ ha, h i a he⟩

theorem Covers.pair {z : Family} {v : ℝ} (hx : Covers x s ε r) (hy : Covers y t ε u)
    (hε : 0 < ε) (hR : 0 ≤ R) (hb : ∀ i, ‖y i‖ ≤ R)
    (f : ∀ n, Mat n → Mat n → Mat n)
    (h : ∀ i, ∀ a b : Mat (dim i), hs (x i - a) ≤ r → hs (y i - b) ≤ 2 * u →
      ‖b‖ ≤ R → hs (z i - f _ a b) ≤ v) :
    Covers z (s + t) ε v := by
  classical
  obtain ⟨p, hp, hc⟩ := hx
  obtain ⟨q, hq, hqR, hd⟩ := hy.bound hR hb
  let g := fun (n : ℕ) (a : Mat n × Mat n) => f n a.1 a.2
  refine ⟨fun n => (p n ×ˢ q n).image (g n), ?_, ?_⟩
  · intro n
    rw [← budget_add s t hε]
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_le_mul (hp n) (hq n) (by positivity) ((Nat.cast_nonneg _).trans (hp n))
  · filter_upwards [hc, hd] with i hi hj
    obtain ⟨a, ha, he⟩ := hi
    obtain ⟨b, hb', he'⟩ := hj
    exact ⟨g _ (a, b), Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨ha, hb'⟩),
      h i a b he he' (hqR _ b hb')⟩

theorem Thin.congr (hx : Thin x) (hn : Null (y - x)) : Thin y := by
  intro s hs
  filter_upwards [hx.fine hs (show (0 : ℝ) < 1 / 2 by norm_num), self_mem_nhdsWithin]
    with ε hc hε
  obtain ⟨f, hf, ht⟩ := hc
  refine ⟨f, hf, ?_⟩
  unfold Null at hn
  filter_upwards [ht, hn.eventually_le_const (half_pos (show 0 < ε from hε))] with i hi he
  obtain ⟨a, ha, hia⟩ := hi
  exact ⟨a, ha, (hs_triangle _ (x i) _).trans
    ((add_le_add he hia).trans_eq (by ring))⟩

end Masa
end

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

namespace Masa
variable {x y : Family}

theorem Thin.add (hx : Thin x) (hy : Thin y) (hb : Bounded y) : Thin (x + y) := by
  obtain ⟨R, hR, hb⟩ := hb
  intro s hs
  have h : (0 : ℝ) < 1 / 3 := by norm_num
  filter_upwards [hx.fine (half_pos hs) h, hy.fine (half_pos hs) h, self_mem_nhdsWithin]
    with ε ha hc hε
  have ht := ha.pair (z := x + y) (v := ε) hc hε hR hb (fun _ => (· + ·))
  rw [add_halves] at ht
  apply ht
  intro i a b he hf _
  rw [Pi.add_apply, add_sub_add_comm]
  exact (hs_add _ _).trans ((add_le_add he hf).trans_eq (by ring))

theorem Thin.mul (hx : Thin x) (hy : Thin y) (hbx : Bounded x) (hby : Bounded y) :
    Thin (x * y) := by
  obtain ⟨R, hR, hb⟩ := hbx
  obtain ⟨S, hS, hb'⟩ := hby
  intro s hs
  let c := (2 * R + S + 1)⁻¹
  have h : 0 < c := by unfold c; positivity
  filter_upwards [hx.fine (half_pos hs) h, hy.fine (half_pos hs) h, self_mem_nhdsWithin]
    with ε ha hc hε
  have ht := ha.pair (z := x * y) (v := ε) hc hε hS hb' (fun _ => (· * ·))
  rw [add_halves] at ht
  apply ht
  intro i a b he hf hbn
  rw [Pi.mul_apply, show x i * y i - a * b = x i * (y i - b) + (x i - a) * b by
    rw [mul_sub, sub_mul, sub_add_sub_cancel]]
  refine (hs_add _ _).trans ((add_le_add (hs_mul _ _) (hs_mul_right _ _)).trans ?_)
  calc
    _ ≤ R * (2 * (c * ε)) + c * ε * S := add_le_add
      (mul_le_mul (hb i) hf (hs_nonneg _) hR) (mul_le_mul he hbn (norm_nonneg _)
        (mul_nonneg h.le (le_of_lt hε)))
    _ ≤ (2 * R + S + 1) * c * ε := by nlinarith [mul_pos h (show 0 < ε from hε)]
    _ = ε := by rw [show (2 * R + S + 1) * c = 1 from mul_inv_cancel₀ (by positivity), one_mul]

theorem Thin.star (hx : Thin x) : Thin (star x) := by
  intro s hs
  filter_upwards [hx s hs] with ε he
  apply he.map (fun _ => Star.star)
  intro i a ha
  change Masa.hs (Star.star (x i) - Star.star a) ≤ ε
  rwa [← star_sub, hs_star]

theorem Thin.smul (hx : Thin x) (z : ℂ) : Thin (z • x) := by
  intro s hs
  have h : 0 < (‖z‖ + 1)⁻¹ := by positivity
  filter_upwards [hx.fine hs h, self_mem_nhdsWithin] with ε he hε
  apply he.map (fun _ a => z • a)
  intro i a ha
  change Masa.hs (z • x i - z • a) ≤ ε
  rw [← smul_sub, hs_smul]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) ha (hs_nonneg _)
    (by positivity : 0 ≤ ‖z‖ + 1)).trans_eq (by rw [← mul_assoc, mul_inv_cancel₀
      (by positivity), one_mul])

theorem finite_lists {f : Lists} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n, ((f n).card : ℝ) ≤ C ^ (n ^ 2))
    (hm : ∀ᶠ i in L, x i ∈ f (dim i)) : Thin x := by
  intro s hs
  filter_upwards [(tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hs)).eventually
    (eventually_ge_atTop C), self_mem_nhdsWithin] with ε hε he
  refine ⟨f, ?_, ?_⟩
  · intro n
    exact (hf n).trans ((pow_le_pow_left₀ hC hε _).trans_eq (by
      unfold budget
      rw [← Nat.cast_pow, Real.rpow_mul_natCast (le_of_lt he)]))
  · filter_upwards [hm] with i hi
    exact ⟨x i, hi, by rw [sub_self, hs_zero]; exact le_of_lt he⟩

theorem thin_const (f : (n : ℕ) → Mat n) : Thin (fun i => f (dim i)) := by
  classical
  exact finite_lists (f := fun n => {f n}) (C := 1) zero_le_one (by simp)
    (Eventually.of_forall fun _ => Finset.mem_singleton_self _)

end Masa
end

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section
namespace Masa

variable {x y : Family}

theorem Bounded.add (hx : Bounded x) (hy : Bounded y) : Bounded (x + y) := by
  obtain ⟨R, hR, ha⟩ := hx
  obtain ⟨S, hS, hb⟩ := hy
  exact ⟨R + S, add_nonneg hR hS, fun i =>
    (norm_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

theorem Bounded.mul (hx : Bounded x) (hy : Bounded y) : Bounded (x * y) := by
  obtain ⟨R, hR, ha⟩ := hx
  obtain ⟨S, hS, hb⟩ := hy
  exact ⟨R * S, mul_nonneg hR hS, fun i =>
    (norm_mul_le _ _).trans (mul_le_mul (ha i) (hb i) (norm_nonneg _) hR)⟩

theorem Bounded.smul (hx : Bounded x) (z : ℂ) : Bounded (z • x) := by
  obtain ⟨R, hR, ha⟩ := hx
  exact ⟨‖z‖ * R, mul_nonneg (norm_nonneg _) hR, fun i =>
    (norm_smul z (x i)).trans_le (mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _))⟩

theorem Bounded.star (hx : Bounded x) : Bounded (star x) := by
  obtain ⟨R, hR, ha⟩ := hx
  exact ⟨R, hR, fun i => (norm_star _).trans_le (ha i)⟩

theorem bounded_one : Bounded 1 := by
  refine ⟨1, zero_le_one, fun i => ?_⟩
  change ‖(1 : Mat (i.1 + 1))‖ ≤ 1
  exact norm_one.le

def lifts : StarSubalgebra ℂ Family where
  carrier := {x | Bounded x}
  mul_mem' := fun hx hy => Bounded.mul hx hy
  add_mem' := fun hx hy => Bounded.add hx hy
  algebraMap_mem' z := by rw [Algebra.algebraMap_eq_smul_one]; exact bounded_one.smul z
  star_mem' := fun hx => Bounded.star hx

def thinLifts : StarSubalgebra ℂ Family where
  carrier := {x | Bounded x ∧ Thin x}
  mul_mem' := fun hx hy => ⟨hx.1.mul hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
  add_mem' := fun hx hy => ⟨hx.1.add hy.1, hx.2.add hy.2 hy.1⟩
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨bounded_one.smul z, (thin_const fun _ => 1).smul z⟩
  star_mem' := fun hx => ⟨hx.1.star, hx.2.star⟩

theorem proper_lifts : thinLifts < lifts :=
  lt_of_le_not_ge (fun _ h => h.1) fun h => coord_not_thin (h coord_bounded).2

theorem approx_lift (hx : Bounded x) {η : ℝ} (hη : 0 < η) :
    ∃ y ∈ thinLifts, ∀ i, ‖x i - y i‖ ≤ η := by
  obtain ⟨R, hR, hb⟩ := hx
  choose f hf hR' hn using fun n => matrix_net n n hR hη
  choose y hy he using fun i => hn (dim i) (x i) (hb i)
  refine ⟨y, ⟨⟨R, hR, fun i => hR' _ _ (hy i)⟩, ?_⟩, he⟩
  refine finite_lists (f := f) (C := (1 + 2 * R / η) ^ 2) (by positivity)
    (fun n => (hf n).trans_eq ?_) (Eventually.of_forall hy)
  rw [← pow_mul, mul_assoc, sq n]

end Masa
end
end

/- The ultralimit trace and the Hilbert space of the representation -/

section
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate
open Filter Matrix

noncomputable section
namespace Masa

abbrev Lift := ↥lifts

theorem lift_bounded (x : Lift) : Bounded x.val := x.property

def ntr {n : ℕ} (x : Mat n) : ℂ := x.trace / n

theorem entry_le {n : ℕ} (a : Mat n) (i j : Fin n) : ‖a i j‖ ≤ ‖a‖ := by
  have h : ‖column (a * 1) j‖ ≤ ‖a‖ * ‖column 1 j‖ :=
    l2_opNorm_mulVec a (column 1 j)
  have he : ‖column (1 : Mat n) j‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simp [column, Matrix.one_apply, apply_ite (fun x : ℂ => ‖x‖ ^ 2)]
  rw [he, mul_one, mul_one] at h
  exact (PiLp.norm_apply_le (column a j) i).trans h

theorem ntr_bound {n : ℕ} [NeZero n] (a : Mat n) : ‖ntr a‖ ≤ ‖a‖ := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [ntr, norm_div, Complex.norm_natCast, div_le_iff₀ hn, trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => entry_le a i i).trans_eq ?_)
  simp [mul_comm]

theorem ntr_sq {n : ℕ} (a : Mat n) : (ntr (star a * a)).re = hs a ^ 2 := by
  rw [ntr, hs_trace]
  simp

def tau (a : Lift) := limUnder L (fun i => ntr (a.val i))

theorem tau_lim (a : Lift) : Tendsto (fun i => ntr (a.val i)) L (𝓝 (tau a)) := by
  obtain ⟨R, _, hR⟩ := lift_bounded a
  apply tendsto_nhds_limUnder
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds'
    (U.map fun i => ntr (a.val i)) (by
      change ∀ᶠ i in L, ntr (a.val i) ∈ Metric.closedBall 0 R
      exact Eventually.of_forall fun i => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (ntr_bound _).trans (hR i))
  exact ⟨z, hz⟩

theorem tau_add (a b : Lift) : tau (a + b) = tau a + tau b := by
  refine tendsto_nhds_unique (tau_lim _) (((tau_lim a).add (tau_lim b)).congr ?_)
  intro i
  change ntr (a.val i) + ntr (b.val i) = ntr (a.val i + b.val i)
  rw [ntr, ntr, ntr, trace_add, add_div]

theorem tau_smul (z : ℂ) (a : Lift) : tau (z • a) = z * tau a := by
  refine tendsto_nhds_unique (tau_lim _) ((tendsto_const_nhds.mul (tau_lim a)).congr ?_)
  intro i
  change z * ntr (a.val i) = ntr (z • a.val i)
  rw [ntr, ntr, trace_smul, smul_eq_mul, mul_div_assoc]

theorem tau_star (a : Lift) : tau (star a) = conj (tau a) := by
  refine tendsto_nhds_unique (tau_lim _) (((continuous_star.tendsto _).comp (tau_lim a)).congr ?_)
  intro i
  change conj (ntr (a.val i)) = ntr (star (a.val i))
  simp [ntr, star_eq_conjTranspose, trace_conjTranspose]

theorem tau_comm (a b : Lift) : tau (a * b) = tau (b * a) := by
  refine tendsto_nhds_unique (tau_lim _) ((tau_lim (b * a)).congr ?_)
  intro i
  change ntr (b.val i * a.val i) = ntr (a.val i * b.val i)
  rw [ntr, ntr, trace_mul_comm]

theorem hs_lim (a : Lift) :
    Tendsto (fun i => hs (a.val i)) L (𝓝 (Real.sqrt (tau (star a * a)).re)) := by
  refine ((Complex.continuous_re.tendsto _ |>.comp (tau_lim (star a * a))).sqrt).congr ?_
  intro i
  change Real.sqrt (ntr (star (a.val i) * a.val i)).re = hs (a.val i)
  rw [ntr_sq, Real.sqrt_sq (hs_nonneg _)]

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology
open Filter UniformSpace OMA.S_mo_34692

noncomputable section
namespace Masa

def Pre := Lift
instance : AddCommGroup Pre := inferInstanceAs (AddCommGroup Lift)
instance : Module ℂ Pre := inferInstanceAs (Module ℂ Lift)
def pre : Lift ≃ₗ[ℂ] Pre := LinearEquiv.refl ℂ Lift

abbrev core : PreInnerProductSpace.Core ℂ Pre where
  inner x y := tau (star (pre.symm x) * pre.symm y)
  conj_inner_symm x y := by rw [← tau_star, star_mul, star_star]
  re_inner_nonneg a := by
    let x := pre.symm a
    have hl := (Complex.continuous_re.tendsto _).comp (tau_lim (star x * x))
    refine ge_of_tendsto hl (Eventually.of_forall fun i => ?_)
    change 0 ≤ (ntr (star (x.val i) * x.val i)).re
    rw [ntr_sq]; exact sq_nonneg _
  add_left x y z := by rw [map_add, star_add, add_mul, tau_add]
  smul_left x y r := by rw [map_smul, star_smul, smul_mul_assoc, tau_smul]; rfl

scoped instance liftSemi : SeminormedAddCommGroup Pre :=
  let _ := core
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

scoped instance liftInner : InnerProductSpace ℂ Pre := InnerProductSpace.ofCore core

abbrev Hilb := Completion Pre
abbrev Op := Operators Hilb
def vec (a : Lift) : Hilb := ↑(pre a)

theorem vec_inner (a b : Lift) : ⟪vec a, vec b⟫_ℂ = tau (star a * b) :=
  Completion.inner_coe (𝕜 := ℂ) (pre a) (pre b)

theorem norm_lim (a : Lift) : Tendsto (fun i => hs (a.val i)) L (𝓝 ‖pre a‖) := hs_lim a

theorem vec_norm (a : Lift) : ‖vec a‖ = ‖pre a‖ := Completion.norm_coe (pre a)

theorem vec_sub (a b : Lift) : vec (a - b) = vec a - vec b := Completion.coe_sub (pre a) (pre b)

theorem vec_null (a : Lift) : vec a = 0 ↔ Null a.val := by
  rw [← norm_eq_zero, vec_norm]
  exact ⟨fun h => by unfold Null; rw [← h]; exact norm_lim a,
    fun h => tendsto_nhds_unique (norm_lim a) h⟩

theorem lift_left_le {a : Lift} {R : ℝ} (ha : ∀ i, ‖a.val i‖ ≤ R) (b : Lift) :
    ‖pre (a * b)‖ ≤ R * ‖pre b‖ := by
  refine le_of_tendsto_of_tendsto (norm_lim _) ((norm_lim b).const_mul R) ?_
  exact Eventually.of_forall fun i =>
    (hs_mul _ _).trans (mul_le_mul_of_nonneg_right (ha i) (hs_nonneg _))

theorem lift_right_le {a : Lift} {R : ℝ} (ha : ∀ i, ‖a.val i‖ ≤ R) (b : Lift) :
    ‖pre (b * a)‖ ≤ R * ‖pre b‖ := by
  refine le_of_tendsto_of_tendsto (norm_lim _) ((norm_lim b).const_mul R) ?_
  exact Eventually.of_forall fun i =>
    (hs_mul_right _ _).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right (ha i) (hs_nonneg _)))

def leftMap (a : Lift) : Pre →L[ℂ] Pre :=
  let h := (lift_bounded a).choose_spec.2
  (pre.toLinearMap.comp ((LinearMap.mul ℂ Lift a).comp pre.symm.toLinearMap)).mkContinuous _
    (fun b => lift_left_le h (pre.symm b))

def rightMap (a : Lift) : Pre →L[ℂ] Pre :=
  let h := (lift_bounded a).choose_spec.2
  (pre.toLinearMap.comp (((LinearMap.mul ℂ Lift).flip a).comp pre.symm.toLinearMap)).mkContinuous _
    (fun b => lift_right_le h (pre.symm b))

def left (a : Lift) : Op := (leftMap a).completion
def right (a : Lift) : Op := (rightMap a).completion

theorem left_vec (a b : Lift) : left a (vec b) = vec (a * b) :=
  (leftMap a).completion_apply_coe (pre b)

theorem right_vec (a b : Lift) : right a (vec b) = vec (b * a) :=
  (rightMap a).completion_apply_coe (pre b)

theorem op_ext {T S : Op} (h : ∀ b, T (vec b) = S (vec b)) : T = S := by
  ext x
  exact Completion.induction_on x (isClosed_eq T.continuous S.continuous) (fun x => h (pre.symm x))

theorem left_le {a : Lift} {R : ℝ} (hR : 0 ≤ R) (ha : ∀ i, ‖a.val i‖ ≤ R) :
    ‖left a‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro x
  refine Completion.induction_on x (isClosed_le (left a).continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro w
  let b := pre.symm w
  change ‖left a (vec b)‖ ≤ R * ‖vec b‖
  rw [left_vec, vec_norm, vec_norm]
  exact lift_left_le ha b

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology
open Filter UniformSpace OMA.S_mo_34692 ContinuousLinearMap

noncomputable section
namespace Masa

theorem vec_add (a b : Lift) : vec (a + b) = vec a + vec b :=
  Completion.coe_add (pre a) (pre b)

theorem vec_smul (z : ℂ) (a : Lift) : vec (z • a) = z • vec a :=
  Completion.coe_smul z (pre a)

theorem vec_dense : DenseRange vec := by
  intro x
  exact closure_mono (show Set.range ((↑) : Pre → Hilb) ⊆ Set.range vec from by
    rintro _ ⟨y, rfl⟩
    exact ⟨pre.symm y, rfl⟩) (Completion.denseRange_coe x)

theorem vec_ext {x y : Hilb} (h : ∀ a, ⟪x, vec a⟫_ℂ = ⟪y, vec a⟫_ℂ) : x = y := by
  apply ext_inner_right ℂ
  intro z
  exact Completion.induction_on z (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) (fun a => h (pre.symm a))

theorem left_star (a : Lift) : left (star a) = star (left a) := by
  refine op_ext fun b => vec_ext fun c => ?_
  rw [star_eq_adjoint, adjoint_inner_left, left_vec, left_vec, vec_inner, vec_inner, star_mul,
    star_star, mul_assoc]

theorem right_star (a : Lift) : right (star a) = star (right a) := by
  refine op_ext fun b => vec_ext fun c => ?_
  rw [star_eq_adjoint, adjoint_inner_left, right_vec, right_vec, vec_inner, vec_inner, star_mul,
    star_star, mul_assoc, tau_comm, mul_assoc]

theorem lr (a b : Lift) : Commute (left a) (right b) := by
  refine op_ext fun c => ?_
  change left a (right b (vec c)) = right b (left a (vec c))
  rw [left_vec, right_vec, left_vec, right_vec, mul_assoc]

theorem left_add (a b : Lift) : left (a + b) = left a + left b := by
  refine op_ext fun c => ?_
  rw [add_apply, left_vec, left_vec, left_vec, add_mul, vec_add]

theorem left_sub (a b : Lift) : left (a - b) = left a - left b := by
  refine op_ext fun c => ?_
  rw [sub_apply, left_vec, left_vec, left_vec, sub_mul, vec_sub]

theorem left_mul (a b : Lift) : left (a * b) = left a * left b := by
  refine op_ext fun c => ?_
  change left (a * b) (vec c) = left a (left b (vec c))
  rw [left_vec, left_vec, left_vec, mul_assoc]

theorem left_smul (z : ℂ) (a : Lift) : left (z • a) = z • left a := by
  refine op_ext fun c => ?_
  rw [smul_apply, left_vec, left_vec, smul_mul_assoc, vec_smul]

theorem left_one : left 1 = 1 := by
  refine op_ext fun c => ?_
  rw [left_vec, one_mul]
  rfl

theorem left_origin (a : Lift) : left a (vec 1) = vec a := by rw [left_vec, mul_one]

theorem right_origin (a : Lift) : right a (vec 1) = vec a := by rw [right_vec, one_mul]

theorem comm_ext {T S : Op} (ht : ∀ b, Commute T (right b)) (hs : ∀ b, Commute S (right b))
    (h : T (vec 1) = S (vec 1)) : T = S := by
  refine op_ext fun b => ?_
  rw [← right_origin b, ← mul_apply_eq_comp, ← mul_apply_eq_comp, (ht b).eq, (hs b).eq,
    mul_apply_eq_comp, mul_apply_eq_comp, h]

theorem left_eq (a b : Lift) : left a = left b ↔ Null (a.val - b.val) := by
  change _ ↔ Null (a - b).val
  rw [← vec_null, vec_sub, sub_eq_zero, ← left_origin a, ← left_origin b]
  exact ⟨fun h => by rw [h], comm_ext (lr a) (lr b)⟩

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section
namespace Masa

theorem vec_dist_lim (a b : Lift) :
    Tendsto (fun i => hs (a.val i - b.val i)) L (𝓝 (dist (vec a) (vec b))) := by
  rw [dist_eq_norm, ← vec_sub, vec_norm]
  exact norm_lim (a - b)

theorem choose_stage (p : ℕ → Index → Prop) (h : ∀ n, ∀ᶠ i in L, p n i) :
    ∃ f : Index → ℕ, ∀ n, ∀ᶠ i in L, n ≤ f i ∧ p (f i) i := by
  classical
  let f := fun i => Nat.findGreatest (fun j => p j i) (dim i)
  refine ⟨f, fun n => ?_⟩
  filter_upwards [h n, dim_tendsto.eventually (eventually_ge_atTop n)] with i hi hn
  exact ⟨le_of_not_gt fun he => Nat.findGreatest_is_greatest he hn hi,
    Nat.findGreatest_spec (P := fun j => p j i) hn hi⟩

def rate (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)

theorem rate_pos (j : ℕ) : 0 < rate j := by unfold rate; positivity

theorem rate_anti : Antitone rate := by
  intro j k h
  unfold rate
  gcongr

theorem diagonal_lift {R : ℝ} (hR : 0 ≤ R) (ξ : Hilb)
    (h : ∀ ε : ℝ, 0 < ε → ∃ a : Lift, (∀ i, ‖a.val i‖ ≤ R) ∧ dist (vec a) ξ < ε) :
    ∃ a : Lift, (∀ i, ‖a.val i‖ ≤ R) ∧ vec a = ξ := by
  choose a ha hd using fun j => h _ (rate_pos j)
  let P := fun j i => ∀ k ∈ Finset.range (j + 1),
    hs ((a j).val i - (a k).val i) ≤ 2 * rate k
  have hp (j : ℕ) : ∀ᶠ i in L, P j i := by
    refine (eventually_all_finset _).mpr fun k hk => (vec_dist_lim (a j) (a k)).eventually_le_const ?_
    have hkj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact (dist_triangle_right _ _ ξ).trans_lt
      ((add_lt_add ((hd j).trans_le (rate_anti hkj)) (hd k)).trans_eq (two_mul _).symm)
  obtain ⟨f, hf⟩ := choose_stage P hp
  let b : Lift := ⟨fun i => (a (f i)).val i, R, hR, fun i => ha _ i⟩
  refine ⟨b, fun i => ha _ i, ?_⟩
  have hb (k : ℕ) : dist (vec b) (vec (a k)) ≤ 2 * rate k := by
    refine le_of_tendsto (vec_dist_lim b (a k)) ?_
    filter_upwards [hf k] with i hi
    exact hi.2 k (Finset.mem_range.mpr (Nat.lt_succ_of_le hi.1))
  apply dist_le_zero.mp
  by_contra! hpos
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < dist (vec b) ξ / 3 by positivity)
  change rate k < _ at hk
  linarith [dist_triangle (vec b) (vec (a k)) ξ, hb k, hd k]

theorem ball_closed {R : ℝ} (hR : 0 ≤ R) :
    IsClosed {ξ : Hilb | ∃ a : Lift, (∀ i, ‖a.val i‖ ≤ R) ∧ vec a = ξ} := by
  apply isClosed_of_closure_subset
  intro ξ hξ
  apply diagonal_lift hR
  intro ε hε
  obtain ⟨y, ⟨a, ha, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp hξ ε hε
  exact ⟨a, ha, (dist_comm _ _).trans_lt hy⟩

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator Matrix
open Matrix

namespace Masa
variable {n : ℕ}

theorem hs_unitary_left (u : unitary (Mat n)) (a : Mat n) : hs (u.val * a) = hs a := by
  rw [← sq_eq_sq₀ (hs_nonneg _) (hs_nonneg _), hs_trace, hs_trace, star_mul,
    ← mul_assoc, mul_assoc (star a), u.property.1, mul_one]

theorem hs_unitary_right (u : unitary (Mat n)) (a : Mat n) : hs (a * u.val) = hs a := by
  rw [← hs_star, star_mul, ← Unitary.coe_star, hs_unitary_left, hs_star]

theorem mask_sq (s : Finset (Fin n)) : hs (mask s) ^ 2 = s.card / (n : ℝ) := by
  rw [hs_trace, mask_star, mask, diagonal_mul_diagonal, trace_diagonal]
  simp [Finset.sum_ite_mem]

theorem hs_cut_sq {b : Mat n} {d : Fin n → ℝ}
    (hg : star b * b = diagonal (fun i => (d i : ℂ))) (s : Finset (Fin n)) :
    hs (b * mask s) ^ 2 = (∑ i ∈ s, d i) / (n : ℝ) := by
  rw [hs_trace, star_mul, mask_star, ← mul_assoc, mul_assoc (mask s), hg,
    mask, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal]
  simp [ite_mul, mul_ite, Finset.sum_ite_mem]

theorem hard_cut (a : Mat n) {R : ℝ} (hR : 0 ≤ R) :
    ∃ p : Mat n, ‖p‖ ≤ 1 ∧ ‖a - a * p‖ ≤ R ∧ R * hs p ≤ hs (a * p) := by
  obtain ⟨u, d, hd, hg, _⟩ := gram_diagonal a
  let s := Finset.univ.filter fun i => R ^ 2 < d i
  let v := (star u).val
  let p := u.val * mask s * v
  have hp : a * p = (a * u.val * mask s) * v := by
    unfold p
    rw [← mul_assoc, ← mul_assoc]
  have hu (x : Mat n) : ‖x * v‖ = ‖x‖ := CStarRing.norm_mul_coe_unitary x (star u)
  have hv (x : Mat n) : hs (x * v) = hs x := hs_unitary_right (star u) x
  refine ⟨p, ?_, ?_, ?_⟩
  · unfold p
    rw [hu, CStarRing.norm_coe_unitary_mul]
    exact mask_norm s
  · have h := cut_gram hg s (sq_nonneg R) hd (fun i hi => le_of_not_gt
      fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    rw [Real.sqrt_sq hR] at h
    have he : a * u.val * v = a := by rw [mul_assoc, show u.val * v = 1 from u.property.2, mul_one]
    rw [hp]
    rw [← hu (a * u.val - a * u.val * mask s), sub_mul, he] at h
    exact h
  · rw [hp, hv, hv, hs_unitary_left,
      ← sq_le_sq₀ (mul_nonneg hR (hs_nonneg _)) (hs_nonneg _), mul_pow, mask_sq,
      hs_cut_sq hg, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ = ∑ _i ∈ s, R ^ 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le

end Masa
end

/- The operator image realizes the quotient by 2-null families -/

section
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology
open Filter OMA.S_mo_34692

noncomputable section
namespace Masa

def A : StarSubalgebra ℂ Op where
  carrier := Set.range left
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, left_mul _ _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, left_add _ _⟩
  algebraMap_mem' z := ⟨z • 1, by rw [left_smul, left_one, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨star a, left_star _⟩

def B : NonUnitalStarSubalgebra ℂ Op where
  carrier := {T | ∃ a : Lift, Thin a.val ∧ left a = T}
  zero_mem' := by
    refine ⟨0, thin_const (fun _ => 0), ?_⟩
    simpa only [sub_self] using left_sub 1 1
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb (lift_bounded b), left_add _ _⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, ha.mul hb (lift_bounded a) (lift_bounded b), left_mul _ _⟩
  smul_mem' := by
    rintro z _ ⟨a, ha, rfl⟩
    exact ⟨z • a, ha.smul z, left_smul _ _⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, ha.star, left_star _⟩

theorem left_B (a : Lift) : left a ∈ B ↔ Thin a.val := by
  constructor
  · rintro ⟨b, hb, he⟩
    exact hb.congr ((left_eq _ _).mp he.symm)
  · exact fun h => ⟨a, h, rfl⟩

theorem B_one : (1 : Op) ∈ B := ⟨1, thin_const (fun _ => 1), left_one⟩

theorem B_sub : (B : Set Op) ⊆ (A : Set Op) := by
  rintro _ ⟨a, _, rfl⟩
  exact ⟨a, rfl⟩

def Y : Op := left ⟨coord, coord_bounded⟩

theorem Y_mem : Y ∈ A := ⟨_, rfl⟩

theorem Y_not_mem : Y ∉ B := fun h => coord_not_thin ((left_B ⟨coord, coord_bounded⟩).mp h)

theorem proper : (B : Set Op) ≠ (A : Set Op) := by
  intro he
  exact Y_not_mem (show Y ∈ (B : Set Op) by rw [he]; exact Y_mem)

set_option maxHeartbeats 800000 in
theorem norm_approx {T : Op} (ht : T ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ B, dist T S < ε := by
  obtain ⟨a, rfl⟩ := ht
  obtain ⟨y, hy, he⟩ := approx_lift (lift_bounded a) (half_pos hε)
  let b : Lift := ⟨y, hy.1⟩
  refine ⟨left b, (left_B b).mpr hy.2, ?_⟩
  rw [dist_eq_norm, ← left_sub]
  exact (left_le (a := a - b) (half_pos hε).le he).trans_lt (half_lt_self hε)

theorem dense_given_closed (hc : @IsClosed _ (ultraweak Hilb) (A : Set Op)) :
    @closure _ (ultraweak Hilb) (B : Set Op) = (A : Set Op) := by
  refine Set.Subset.antisymm (@closure_minimal _ (ultraweak Hilb) _ _ B_sub hc) ?_
  let C := @closure _ (ultraweak Hilb) (B : Set Op)
  have hclosed : IsClosed C := by
    apply isClosed_iff_forall_filter.mpr
    intro p F hF hsub hlim
    have ht : Tendsto (id : Op → Op) F (𝓝 p) := tendsto_id.mono_left hlim
    apply uw_mem (@isClosed_closure _ (ultraweak Hilb) _)
      (uw_tendsto (r := ‖p‖ + 1) (ht.norm.eventually_le_const (lt_add_one _)) ?_)
    · exact le_principal_iff.mp hsub
    · intro x
      exact ((ContinuousLinearMap.apply ℂ Hilb x).continuous.tendsto p).comp ht
  intro T ht
  exact closure_minimal (@subset_closure _ (ultraweak Hilb) (B : Set Op))
    hclosed (Metric.mem_closure_iff.mpr fun _ h => norm_approx ht h)

end Masa
end
end

/- Bounded lifts of operators commuting with right multiplication -/

section
open scoped Matrix.Norms.L2Operator Topology
open Filter UniformSpace

noncomputable section
namespace Masa

theorem right_le {a : Lift} {R : ℝ} (hR : 0 ≤ R) (ha : ∀ i, ‖a.val i‖ ≤ R) :
    ‖right a‖ ≤ R := by
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro x
  refine Completion.induction_on x (isClosed_le (right a).continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro w
  let b := pre.symm w
  change ‖right a (vec b)‖ ≤ R * ‖vec b‖
  rw [right_vec, vec_norm, vec_norm]
  exact lift_right_le ha b

theorem lift_cut (a : Lift) {R : ℝ} (hR : 0 ≤ R) :
    ∃ p : Lift, ‖right p‖ ≤ 1 ∧ (∀ i, ‖(a - a * p).val i‖ ≤ R) ∧
      R * ‖vec p‖ ≤ ‖vec (a * p)‖ := by
  choose f hf he hl using fun i => hard_cut (a.val i) hR
  let p : Lift := ⟨f, 1, zero_le_one, hf⟩
  refine ⟨p, right_le (a := p) zero_le_one hf, he, ?_⟩
  rw [vec_norm, vec_norm]
  exact le_of_tendsto_of_tendsto ((norm_lim p).const_mul R) (norm_lim (a * p))
    (Eventually.of_forall hl)

theorem comm_eval {T : Op} (h : ∀ p, Commute T (right p)) (p : Lift) :
    right p (T (vec 1)) = T (vec p) := by
  rw [← mul_apply_eq_comp, ← (h p).eq, mul_apply_eq_comp, right_origin]

theorem cut_error {T : Op} (h : ∀ p, Commute T (right p)) (a p : Lift)
    (hp : ‖right p‖ ≤ 1) :
    ‖vec (a * p)‖ ≤ dist (vec a) (T (vec 1)) + ‖T‖ * ‖vec p‖ := by
  have h1 := (right p).le_of_opNorm_le hp (vec a - T (vec 1))
  rw [map_sub, right_vec, comm_eval h, one_mul, ← dist_eq_norm, ← dist_eq_norm] at h1
  exact (norm_le_norm_sub_add (vec (a * p)) (T (vec p))).trans
    (add_le_add (by rwa [← dist_eq_norm]) (T.le_opNorm _))

theorem comm_lift {T : Op} (h : ∀ p, Commute T (right p)) {R : ℝ} (hR : ‖T‖ < R) :
    ∃ a : Lift, (∀ i, ‖a.val i‖ ≤ R) ∧ left a = T := by
  have hr := (norm_nonneg _).trans hR.le
  suffices ∃ a : Lift, (∀ i, ‖a.val i‖ ≤ R) ∧ vec a = T (vec 1) by
    obtain ⟨a, ha, he⟩ := this
    exact ⟨a, ha, comm_ext (lr a) h ((left_origin a).trans he)⟩
  apply diagonal_lift hr
  intro ε hε
  have hd : 0 < R - ‖T‖ := sub_pos.mpr hR
  let η := min (ε / 2) (ε / 2 * (R - ‖T‖) / R)
  have hr' : 0 < R := (norm_nonneg _).trans_lt hR
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a, ha⟩ := vec_dense.exists_dist_lt (T (vec 1)) hη
  rw [dist_comm] at ha
  obtain ⟨p, hp, he, hl⟩ := lift_cut a hr
  have h1 := cut_error h a p hp
  have h2 : ‖vec (a * p)‖ < ε / 2 := by
    have hh := (lt_div_iff₀ hr').mp (ha.trans_le (min_le_right _ _))
    apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith [mul_le_mul_of_nonneg_left h1 hr, mul_le_mul_of_nonneg_left hl (norm_nonneg T)]
  refine ⟨a - a * p, he, ?_⟩
  rw [vec_sub]
  refine (dist_triangle _ (vec a) _).trans_lt ?_
  rw [dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact (add_lt_add h2 (ha.trans_le (min_le_left _ _))).trans_eq (add_halves ε)

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology
open Filter OMA.S_mo_34692 ContinuousLinearMap

noncomputable section
namespace Masa

theorem closure_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {s : Set (Operators H)} {T S : Operators H}
    (h : T ∈ @closure _ (ultraweak H) s) (hc : ∀ a ∈ s, Commute a S) :
    Commute T S := by
  change T * S = S * T
  ext x
  apply ext_inner_left ℂ
  intro y
  let _ : TopologicalSpace (Operators H) := ultraweak H
  have he : @IsClosed _ (ultraweak H) {a : Operators H |
      ⟪y, a (S x)⟫_ℂ = ⟪adjoint S y, a x⟫_ℂ} :=
    isClosed_eq (uw_matrix y (S x)) (uw_matrix (adjoint S y) x)
  have hsub : s ⊆ {a : Operators H | ⟪y, a (S x)⟫_ℂ = ⟪adjoint S y, a x⟫_ℂ} := by
    intro a ha
    change ⟪y, a (S x)⟫_ℂ = ⟪adjoint S y, a x⟫_ℂ
    rw [adjoint_inner_left, ← mul_apply_eq_comp, ← mul_apply_eq_comp, (hc a ha).eq]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← adjoint_inner_left S]
  exact @closure_minimal _ (ultraweak H) _ _ hsub he T h

theorem mem_A (T : Op) : T ∈ A ↔ ∀ p, Commute T (right p) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact lr a
  · intro h
    obtain ⟨a, _, ha⟩ := comm_lift h (lt_add_one ‖T‖)
    exact ⟨a, ha⟩

theorem A_closed : @IsClosed _ (ultraweak Hilb) (A : Set Op) := by
  apply @isClosed_of_closure_subset _ (ultraweak Hilb)
  exact fun T h => (mem_A T).mpr fun p => closure_comm h fun a ha => (mem_A a).mp ha p

theorem B_dense : @closure _ (ultraweak Hilb) (B : Set Op) = (A : Set Op) :=
  dense_given_closed A_closed

theorem contractive_lift {T : Op} (ht : T ∈ A) (h : ‖T‖ ≤ 1) :
    ∃ a : Lift, (∀ i, ‖a.val i‖ ≤ 1) ∧ left a = T := by
  have hc := (mem_A T).mp ht
  let ξ := T (vec 1)
  have hl : Tendsto (fun t : ℝ => ((↑(1 + t : ℝ) : ℂ)⁻¹) • ξ) (𝓝[>] 0) (𝓝 ξ) := by
    have hh : ContinuousAt (fun t : ℝ => ((↑(1 + t : ℝ) : ℂ)⁻¹) • ξ) 0 := by
      fun_prop (disch := norm_num)
    simpa using hh.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ a : Lift, (∀ i, ‖a.val i‖ ≤ 1) ∧
      vec a = ((↑(1 + t : ℝ) : ℂ)⁻¹) • ξ := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hp : 0 < t := ht'
    obtain ⟨a, ha, he⟩ := comm_lift hc (h.trans_lt (lt_add_of_pos_right 1 hp))
    refine ⟨((↑(1 + t : ℝ) : ℂ)⁻¹) • a, ?_, ?_⟩
    · intro i
      change ‖((↑(1 + t : ℝ) : ℂ)⁻¹) • a.val i‖ ≤ 1
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact ha i
    · rw [vec_smul, ← left_origin a, he]
  obtain ⟨a, ha, he⟩ := (ball_closed zero_le_one).mem_of_tendsto hl hb
  exact ⟨a, ha, comm_ext (lr a) hc ((left_origin _).trans he)⟩

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

namespace Masa

def Cost (x : Family) (s : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Covers x s ε (c * ε)

theorem Cost.add {x y : Family} {s t : ℝ} (hx : Cost x s) (hy : Cost y t) (hb : Bounded y) :
    Cost (x + y) (s + t) := by
  obtain ⟨R, hR, hb⟩ := hb
  intro c hc
  have h : 0 < c / 3 := by positivity
  filter_upwards [hx _ h, hy _ h, self_mem_nhdsWithin] with ε ha hd hε
  refine ha.pair hd hε hR hb (fun _ => (· + ·)) ?_
  intro i a b he hf _
  rw [Pi.add_apply, add_sub_add_comm]
  exact (hs_add _ _).trans ((add_le_add he hf).trans_eq (by ring))

theorem Cost.congr {x y : Family} {s : ℝ} (hx : Cost x s) (hn : Null (y - x)) : Cost y s := by
  intro c hc
  filter_upwards [hx _ (half_pos hc), self_mem_nhdsWithin] with ε ha hε
  obtain ⟨f, hf, ht⟩ := ha
  refine ⟨f, hf, ?_⟩
  unfold Null at hn
  filter_upwards [ht, hn.eventually_le_const (mul_pos (half_pos hc) (show 0 < ε from hε))]
    with i hi he
  obtain ⟨a, ha, hia⟩ := hi
  exact ⟨a, ha, (hs_triangle _ (x i) _).trans ((add_le_add he hia).trans_eq (by ring))⟩

theorem cost_base {R c : ℝ}  :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 + 4 * R / (c * ε) ≤ ε ^ (-(5 / 4) : ℝ) := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    (tendsto_rpow_neg_nhdsGT_zero (show (-(1 / 4) : ℝ) < 0 by norm_num)).eventually
      (eventually_ge_atTop (1 + 4 * R / c))] with ε hε he hh
  have h : 0 < ε := hε
  rw [show (-(5 / 4) : ℝ) = -(1 / 4) - 1 by norm_num, Real.rpow_sub_one h.ne',
    le_div_iff₀ h]
  refine le_trans ?_ hh
  rw [add_mul, one_mul, ← div_div, div_mul_cancel₀ _ h.ne']
  exact add_le_add (le_of_lt he) le_rfl

theorem factor_cost {x : Family} {δ R : ℝ} (hR : 0 < R) (r : ℕ → ℕ)
    (hr : ∀ n, (r n : ℝ) ≤ δ * n)
    (hx : ∀ᶠ i in L, Factors (dim i) (r (dim i)) R (x i)) :
    Cost x (5 * δ) := by
  intro c hc
  filter_upwards [cost_base (R := R) (c := c), self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε he hp h1
  have h : 0 < ε := hp
  choose f hf _ hg using fun n => factor_net n (r n) hR (mul_pos hc h)
  refine ⟨f, fun n => (hf n).trans ?_, hx.mono fun i hi => ?_⟩
  swap
  · obtain ⟨b, hb, he⟩ := hg _ _ hi
    exact ⟨b, hb, (hs_le _).trans he⟩
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.rpow_mul_natCast h.le, budget]
  apply Real.rpow_le_rpow_of_exponent_ge h (le_of_lt h1)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (hr n) (Nat.cast_nonneg (α := ℝ) n)]

theorem recover {T : Op} (ht : T ∈ A)
    (h : ∀ δ : ℝ, 0 < δ → ∃ a b : Lift, Thin a.val ∧ Cost b.val (5 * δ) ∧
      T = left a + left b) : T ∈ B := by
  obtain ⟨x, rfl⟩ := ht
  apply (left_B x).mpr
  intro s hs
  obtain ⟨a, b, ha, hb, he⟩ := h (s / 10) (by positivity)
  have hca : Cost a.val (s / 2) := fun _ hc => ha.fine (half_pos hs) hc
  rw [← left_add, left_eq] at he
  have hcx := (hca.add hb (lift_bounded b)).congr (y := x.val) he
  rw [show s / 2 + 5 * (s / 10) = s by ring] at hcx
  simpa only [one_mul] using hcx 1 one_pos

end Masa
end

/- Transport of ultraweak closure and maximality through a unitary -/

section
open scoped InnerProductSpace
open OMA.S_mo_34692

noncomputable section
namespace Masa
universe u

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

scoped instance upInner : InnerProductSpace ℂ (ULift.{u} H) where
  inner x y := ⟪x.down, y.down⟫_ℂ
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

def upIso (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H ≃ₗᵢ[ℂ] ULift.{u} H where
  toLinearEquiv := ULift.moduleEquiv.symm
  norm_map' _ := rfl

def upTest (e : H ≃ₗᵢ[ℂ] K) (x : SquareSummable H) : SquareSummable K :=
  ⟨fun n => e (x n), by
    apply memℓp_gen
    simpa only [LinearIsometryEquiv.norm_map] using x.property.summable (by norm_num)⟩

variable [CompleteSpace H] [CompleteSpace K]

theorem conj_uw (e : H ≃ₗᵢ[ℂ] K) :
    @Continuous _ _ (ultraweak H) (ultraweak K) e.conjStarAlgEquiv := by
  let _ : TopologicalSpace (Operators H) := ultraweak H
  let g := fun (t : Operators H) (z : SquareSummable H × SquareSummable H) =>
    ∑' n : ℕ, ⟪z.1 n, t (z.2 n)⟫_ℂ
  have hg : Continuous g := continuous_induced_dom
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro z
  let w := (upTest e.symm z.1, upTest e.symm z.2)
  have hw : Continuous fun t => g t w := (continuous_apply w).comp hg
  convert hw using 1
  funext t
  apply tsum_congr
  intro n
  change ⟪z.1 n, e (t (e.symm (z.2 n)))⟫_ℂ = ⟪e.symm (z.1 n), t (e.symm (z.2 n))⟫_ℂ
  rw [← e.inner_map_map (e.symm (z.1 n)), e.apply_symm_apply]

def uwHomeo (e : H ≃ₗᵢ[ℂ] K) :
    @Homeomorph (Operators H) (Operators K) (ultraweak H) (ultraweak K) := by
  let _ : TopologicalSpace (Operators H) := ultraweak H
  let _ : TopologicalSpace (Operators K) := ultraweak K
  exact { toEquiv := e.conjStarAlgEquiv.toEquiv
          continuous_toFun := conj_uw e
          continuous_invFun := conj_uw e.symm }

theorem unitary_masa (e : H ≃ₗᵢ[ℂ] K) (D : NonUnitalStarSubalgebra ℂ (Operators H))
    {C : NonUnitalStarSubalgebra ℂ (Operators K)}
    (h : isMaximalAbelian (D.map e.conjStarAlgEquiv) C) :
    isMaximalAbelian D (C.comap e.conjStarAlgEquiv) := by
  let f := e.conjStarAlgEquiv
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, he⟩ := h.1 hx
    exact (f.injective he) ▸ hy
  · intro x hx y hy
    apply f.injective
    rw [map_mul, map_mul]
    exact (h.2.1 (f x) hx (f y) hy).eq
  · intro E hce hed he
    have hsub : C ≤ E.map f := by
      intro y hy
      exact ⟨f.symm y, hce (show f (f.symm y) ∈ C by rwa [f.apply_symm_apply]),
        f.apply_symm_apply y⟩
    have hm := h.2.2 (E.map f) hsub (NonUnitalStarSubalgebra.map_mono hed) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (he x hx y hy).map f)
    refine le_antisymm (fun x hx => ?_) hce
    change f x ∈ C
    rw [← hm]
    exact ⟨x, hx, rfl⟩

end Masa
end
end

section
open OMA.S_mo_34692

namespace Masa

def ClosedMasas : Prop :=
  ∀ C, isMaximalAbelian B C → @IsClosed _ (ultraweak Hilb) (C : Set Op)

theorem eliminate {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : Hilb ≃ₗᵢ[ℂ] K) (hc : ClosedMasas)
    (h : ∀ (P : StarSubalgebra ℂ (Operators K)) (Q : NonUnitalStarSubalgebra ℂ (Operators K)),
      @IsClosed _ (ultraweak K) (P : Set (Operators K)) →
      @closure _ (ultraweak K) (Q : Set (Operators K)) = (P : Set (Operators K)) →
      (∀ D, isMaximalAbelian Q D → @IsClosed _ (ultraweak K) (D : Set (Operators K))) →
      (Q : Set (Operators K)) = (P : Set (Operators K))) : False := by
  let f := e.conjStarAlgEquiv
  let P := A.map f.toStarAlgHom
  let Q := B.map f
  let _ : TopologicalSpace Op := ultraweak Hilb
  let _ : TopologicalSpace (Operators K) := ultraweak K
  let g := uwHomeo e
  have hp : IsClosed (P : Set (Operators K)) := g.isClosed_image.mpr A_closed
  have hq : closure (Q : Set (Operators K)) = (P : Set (Operators K)) := by
    change closure (g '' (B : Set Op)) = g '' (A : Set Op)
    rw [← g.image_closure, B_dense]
  have hd (D) (hD : isMaximalAbelian Q D) : IsClosed (D : Set (Operators K)) := by
    have he : IsClosed (g ⁻¹' (D : Set (Operators K))) :=
      hc _ (unitary_masa e B hD)
    exact g.isClosed_preimage.mp he
  exact proper (Set.image_injective.mpr g.injective (h P Q hp hq hd))

theorem reduce_to_masas (hc : ClosedMasas) : ¬ (type_of% @OMA.S_mo_34692.main) := by
  intro h
  exact eliminate (upIso Hilb) hc (h _)

end Masa
end

/- Reducing closedness to the self-adjoint elements of the bicommutant -/

section
open scoped InnerProductSpace Topology
open OMA.S_mo_34692 ContinuousLinearMap

noncomputable section
namespace Masa

abbrev Sub := NonUnitalStarSubalgebra ℂ Op

def D (C : Sub) : StarSubalgebra ℂ Op :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (C : Set Op) : Set Op)

variable {C : Sub} {T : Op}

theorem in_D : T ∈ D C ↔ ∀ S : Op, (∀ c ∈ C, Commute c S) → Commute T S := by
  rw [D, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h S hs
    exact (h S ((StarSubalgebra.mem_centralizer_iff ℂ).mpr fun c hc =>
      ⟨(hs c hc).eq, (hs _ (star_mem hc)).eq⟩)).1.symm
  · intro h S hs
    have hk := star_mem (show S ∈ StarSubalgebra.centralizer ℂ (C : Set Op) from hs)
    exact ⟨(h S fun c hc => ((StarSubalgebra.mem_centralizer_iff ℂ).mp hs c hc).1).eq.symm,
      (h _ fun c hc => ((StarSubalgebra.mem_centralizer_iff ℂ).mp hk c hc).1).eq.symm⟩

theorem closure_D (h : T ∈ @closure _ (ultraweak Hilb) (C : Set Op)) : T ∈ D C :=
  in_D.mpr fun _ hc => closure_comm h hc

theorem D_mem_A (hm : isMaximalAbelian B C) (ht : T ∈ D C) : T ∈ A :=
  (mem_A T).mpr fun p => in_D.mp ht _ fun a ha => (mem_A a).mp (B_sub (hm.1 ha)) p

theorem D_commutes (hm : isMaximalAbelian B C) (ht : T ∈ D C) (c : Op) (hc : c ∈ C) :
    Commute T c := in_D.mp ht c fun a ha => hm.2.1 a ha c hc

theorem D_abelian (hm : isMaximalAbelian B C) (ht : T ∈ D C) {S : Op} (hs : S ∈ D C) :
    Commute T S := in_D.mp ht S fun c hc => (D_commutes hm hs c hc).symm

theorem finish (h : ∀ C, isMaximalAbelian B C → ∀ T ∈ D C, IsSelfAdjoint T → T ∈ B) :
    ClosedMasas := by
  intro C hm
  apply @isClosed_of_closure_subset _ (ultraweak Hilb)
  intro T ht
  have hd := closure_D ht
  have mem (x : Op) (hx : x ∈ D C) (hs : IsSelfAdjoint x) : x ∈ C :=
    mem_of_commute hm (h C hm x hx hs) hs (D_commutes hm hx)
  have hr : (realPart T : Op) ∈ D C := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact (D C).smul_mem (add_mem hd (star_mem hd)) _
  have hi : (imaginaryPart T : Op) ∈ D C := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact (D C).smul_mem ((D C).smul_mem (sub_mem hd (star_mem hd)) _) _
  rw [← realPart_add_I_smul_imaginaryPart T]
  exact add_mem (mem _ hr (realPart T).property)
    (C.smul_mem _ (mem _ hi (imaginaryPart T).property))

def orbit (C : Sub) : Submodule ℂ Hilb where
  carrier := {x | ∃ a ∈ C, a (vec 1) = x}
  zero_mem' := ⟨0, zero_mem _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, add_mem ha hb, rfl⟩
  smul_mem' := by
    rintro z _ ⟨a, ha, rfl⟩
    exact ⟨_, C.smul_mem z ha, rfl⟩

theorem D_approx (hm : isMaximalAbelian B C) (ht : T ∈ D C) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ C, dist (T (vec 1)) (a (vec 1)) < ε := by
  let K := (orbit C).topologicalClosure
  have : CompleteSpace K := (orbit C).isClosed_topologicalClosure.completeSpace_coe
  have inv (a : Op) (ha : a ∈ C) {x : Hilb} (hx : x ∈ K) : a x ∈ K := by
    have h : Set.MapsTo a (orbit C : Set Hilb) (orbit C : Set Hilb) := by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨a * b, mul_mem ha hb, rfl⟩
    exact h.closure a.continuous hx
  have hc (a : Op) (ha : a ∈ C) : Commute a K.starProjection := by
    apply Eq.symm
    ext x
    refine Submodule.eq_starProjection_of_mem_orthogonal
      (inv a ha (K.starProjection_apply_mem x)) ?_
    change a x - a (K.starProjection x) ∈ Kᗮ
    rw [← map_sub]
    intro y hy
    rw [← adjoint_inner_left]
    exact Submodule.sub_starProjection_mem_orthogonal x _ (inv (star a) (star_mem ha) hy)
  have h1 : vec 1 ∈ K := (orbit C).le_topologicalClosure
    (show vec 1 ∈ orbit C from ⟨1, mem_of_commute hm B_one (IsSelfAdjoint.one _)
      (fun _ _ => Commute.one_left _), rfl⟩)
  have hx : T (vec 1) ∈ K := by
    rw [← Submodule.starProjection_eq_self_iff, ← mul_apply_eq_comp, ← (in_D.mp ht _ hc).eq,
      mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr h1]
  obtain ⟨y, ⟨a, ha, rfl⟩, he⟩ := Metric.mem_closure_iff.mp
    (show T (vec 1) ∈ closure (orbit C : Set Hilb) from hx) ε hε
  exact ⟨a, ha, he⟩

end Masa
end
end

/- Spectral projections and small supports -/

section
open scoped Matrix.Norms.L2Operator Matrix
open Matrix Unitary

noncomputable section
namespace Masa
variable {n : ℕ}

def spec (u : unitary (Mat n)) (d : Fin n → ℝ) : Mat n :=
  conjStarAlgAut ℂ _ u (diagonal fun j => (d j : ℂ))

theorem spec_exists {a : Mat n} (ha : IsSelfAdjoint a) :
    ∃ u : unitary (Mat n), ∃ d : Fin n → ℝ, a = spec u d := by
  have h : a.IsHermitian := ha
  exact ⟨h.eigenvectorUnitary, h.eigenvalues, h.spectral_theorem⟩

theorem spec_sa (u : unitary (Mat n)) (d : Fin n → ℝ) : IsSelfAdjoint (spec u d) := by
  rw [IsSelfAdjoint, spec, ← map_star]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

theorem spec_sub (u : unitary (Mat n)) (d f : Fin n → ℝ) :
    spec u d - spec u f = spec u (fun j => d j - f j) := by
  simp only [spec, ← map_sub, diagonal_sub, Complex.ofReal_sub]

theorem spec_mul (u : unitary (Mat n)) (d f : Fin n → ℝ) :
    spec u d * spec u f = spec u (fun j => d j * f j) := by
  simp only [spec, ← map_mul, diagonal_mul_diagonal, Complex.ofReal_mul]

theorem spec_norm (u : unitary (Mat n)) (d : Fin n → ℝ) :
    ‖spec u d‖ = ‖d‖ := by
  rw [spec, conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.norm_real _).trans_le (norm_le_pi_norm d i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (Complex.norm_real _).symm.trans_le (norm_le_pi_norm (fun j => (d j : ℂ)) i))

theorem spec_sq (u : unitary (Mat n)) (d : Fin n → ℝ) :
    hs (spec u d) ^ 2 = (∑ j, (d j) ^ 2) / (n : ℝ) := by
  rw [hs_trace, (spec_sa u d).star_eq, spec_mul, spec, conjStarAlgAut_apply,
    trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  simp [pow_two]

def band (u : unitary (Mat n)) (s : Finset (Fin n)) : Mat n :=
  spec u fun j => if j ∈ s then 1 else 0

theorem band_eq (u : unitary (Mat n)) (s : Finset (Fin n)) :
    band u s = u.val * mask s * (star u).val := by
  simp [band, spec, mask, apply_ite Complex.ofReal]

theorem band_norm (u : unitary (Mat n)) (s : Finset (Fin n)) :
    ‖band u s‖ ≤ 1 := by
  rw [band_eq, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  exact mask_norm _

theorem band_sq (u : unitary (Mat n)) (s : Finset (Fin n)) :
    hs (band u s) ^ 2 = s.card / (n : ℝ) := by
  rw [band_eq, hs_unitary_right, hs_unitary_left, mask_sq]

theorem band_idem (u : unitary (Mat n)) (s : Finset (Fin n)) :
    band u s * band u s = band u s := by
  rw [band, spec_mul]
  congr 1
  funext j
  split <;> simp

theorem band_error (u : unitary (Mat n)) (d : Fin n → ℝ) :
    hs (spec u d - band u (Finset.univ.filter fun i => 1 / 2 ≤ d i)) ≤
      2 * hs (spec u d * spec u d - spec u d) := by
  rw [← sq_le_sq₀ (hs_nonneg _) (mul_nonneg (by norm_num) (hs_nonneg _)),
    mul_pow, band, spec_mul, spec_sub, spec_sub, spec_sq, spec_sq, ← mul_div_assoc,
    Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split
  · nlinarith [mul_nonneg (show 0 ≤ 4 * d i ^ 2 - 1 by nlinarith) (sq_nonneg (d i - 1))]
  · nlinarith [mul_nonneg (show 0 ≤ 4 * (d i - 1) ^ 2 - 1 by nlinarith) (sq_nonneg (d i))]

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator Topology Matrix
open Filter Matrix

noncomputable section
namespace Masa

abbrev Frames := (i : Index) → unitary (Mat (dim i))
abbrev Slots := (i : Index) → Finset (Fin (dim i))
abbrev Values := (i : Index) → Fin (dim i) → ℝ

def piece (u : Frames) (s : Slots) : Lift :=
  ⟨fun i => band (u i) (s i), 1, zero_le_one, fun _ => band_norm _ _⟩

theorem piece_proj (u : Frames) (s : Slots) : IsStarProjection (left (piece u s)) := by
  rw [isStarProjection_iff', ← left_mul, ← left_star]
  constructor
  · apply congrArg left
    exact Subtype.ext (funext fun _ => band_idem _ _)
  · apply congrArg left
    exact Subtype.ext (funext fun _ => (spec_sa _ _).star_eq)

def sym (a : Lift) : Lift := (2 : ℂ)⁻¹ • (a + star a)

theorem sym_sa (a : Lift) (i : Index) : IsSelfAdjoint ((sym a).val i) := by
  change star ((2 : ℂ)⁻¹ • (a.val i + star (a.val i))) = _
  rw [star_smul, star_add, star_star, add_comm (star _)]
  simp only [star_inv₀, star_ofNat]
  rfl

theorem sym_left {a : Lift} (h : IsSelfAdjoint (left a)) : left (sym a) = left a := by
  rw [sym, left_smul, left_add, left_star, h.star_eq, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

theorem spectral_lift {T : Op} (h : T ∈ A) (ht : IsSelfAdjoint T) :
    ∃ (a : Lift) (u : Frames) (d : Values), left a = T ∧ ∀ i, a.val i = spec (u i) (d i) := by
  obtain ⟨a, rfl⟩ := h
  choose u d hd using fun i => spec_exists (sym_sa a i)
  exact ⟨sym a, u, d, sym_left ht, hd⟩

theorem projection_lift {T : Op} (h : T ∈ A) (ht : IsStarProjection T) :
    ∃ (u : Frames) (s : Slots), left (piece u s) = T := by
  obtain ⟨a, u, d, rfl, hd⟩ := spectral_lift h ht.isSelfAdjoint
  let s : Slots := fun i => Finset.univ.filter fun j => 1 / 2 ≤ d i j
  refine ⟨u, s, Eq.symm ((left_eq _ _).mpr ?_)⟩
  have hn : Null ((a * a).val - a.val) :=
    (left_eq _ _).mp ((left_mul a a).trans ht.isIdempotentElem.eq)
  unfold Null at hn ⊢
  refine squeeze_zero (fun i => hs_nonneg _) (fun i => ?_)
    (show Tendsto _ L (𝓝 0) from by simpa only [mul_zero] using hn.const_mul 2)
  change hs (a.val i - band (u i) (s i)) ≤ 2 * hs (a.val i * a.val i - a.val i)
  rw [hd i]
  exact band_error _ _

theorem piece_rank (u : Frames) (s : Slots) :
    Tendsto (fun i => ((s i).card : ℝ) / dim i) L (𝓝 (‖vec (piece u s)‖ ^ 2)) := by
  rw [vec_norm]
  exact ((norm_lim (piece u s)).pow 2).congr fun i => band_sq (u i) (s i)

theorem piece_factor {n r : ℕ} (u : unitary (Mat n)) (s : Finset (Fin n))
    {R : ℝ} (a : Mat n) (ha : ‖a‖ ≤ R) (hs : s.card ≤ r) (hr : r ≤ n) :
    Factors n r R (a * band u s) := by
  obtain ⟨t, hst, het⟩ := Finset.exists_superset_card_eq hs (by simpa using hr)
  obtain ⟨e, he, he1⟩ := mask_factor t het
  have hmask : mask s * mask t = mask s := by
    rw [mask, mask, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : j ∈ s
    · simp [h, hst h]
    · simp [h]
  refine ⟨a * u.val * mask s * e, eᴴ * (star u).val, ?_, ?_, ?_⟩
  · have hl := (Matrix.l2_opNorm_mul (a * u.val) (mask s)).trans
      ((mul_le_mul_of_nonneg_left (mask_norm s) (norm_nonneg _)).trans_eq (mul_one _))
    rw [CStarRing.norm_mul_coe_unitary] at hl
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_left he1 (norm_nonneg _)).trans_eq (mul_one _)) |>.trans (hl.trans ha)
  · by_cases hn : n = 0
    · subst n
      have hz : eᴴ * (star u).val = 0 := Subsingleton.elim _ _
      rw [hz, norm_zero]; exact zero_le_one
    · let _ : NeZero n := ⟨hn⟩
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose, CStarRing.norm_coe_unitary, mul_one]
      exact he1
  · rw [band_eq, ← Matrix.mul_assoc _ eᴴ, Matrix.mul_assoc _ e eᴴ, he,
      Matrix.mul_assoc _ (mask s) (mask t), hmask, ← Matrix.mul_assoc a, ← Matrix.mul_assoc a]

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology
open Filter ContinuousLinearMap

namespace Masa

theorem supported_cost {a : Lift} {P : Op} (hp : P ∈ A) (hpr : IsStarProjection P)
    (he : left a * P = left a) {δ : ℝ} (hd : 0 < δ) (hs : ‖P (vec 1)‖ ^ 2 < δ) :
    Cost a.val (5 * δ) := by
  obtain ⟨u, s, rfl⟩ := projection_lift hp hpr
  rw [left_origin] at hs
  have ht := (piece_rank u s).eventually_lt_const hs
  obtain ⟨R, hR, ha⟩ := lift_bounded a
  let r := fun n : ℕ => min n ⌊δ * n⌋₊
  have hr (n : ℕ) : (r n : ℝ) ≤ δ * n :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  rw [← left_mul] at he
  apply Cost.congr _ ((left_eq _ _).mp he.symm)
  apply factor_cost (lt_of_le_of_lt hR (lt_add_one R)) r hr
  filter_upwards [ht] with i hi
  have hn : (0 : ℝ) < dim i := by unfold dim; positivity
  have hk : (s i).card ≤ dim i := by simpa using (s i).card_le_univ
  exact piece_factor (u i) (s i) (a.val i) ((ha i).trans (lt_add_one R).le)
    (le_min hk (Nat.le_floor ((div_lt_iff₀ hn).mp hi).le)) (min_le_left _ _)

theorem cube_sub {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hc : Commute p q) : (p - q) * ((p - q) * (p - q)) = p - q := by
  have hp' := hp.isIdempotentElem.eq
  have hq' := hq.isIdempotentElem.eq
  have h1 : p * (q * p) = p * q := by rw [← hc.eq, ← mul_assoc, hp']
  have h2 : q * (p * q) = p * q := by rw [← mul_assoc, ← hc.eq, mul_assoc, hq']
  simp only [mul_sub, sub_mul, hp', hq', h1, h2, ← mul_assoc p p, ← mul_assoc q q]
  rw [hc.eq]
  abel

theorem support_proj {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hc : Commute p q) : IsStarProjection ((p - q) * (p - q)) := by
  rw [isStarProjection_iff']
  exact ⟨by rw [mul_assoc, cube_sub hp hq hc],
    by rw [star_mul, star_sub, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]⟩

theorem support_norm {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hc : Commute p q) (x : Hilb) :
    ‖((p - q) * (p - q)) x‖ ^ 2 = dist (p x) (q x) ^ 2 := by
  have h := support_proj hp hq hc
  have he : star (p - q) = p - q := by rw [star_sub, hp.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq]
  rw [dist_eq_norm, ← sub_apply, apply_norm_sq_eq_inner_adjoint_left,
    apply_norm_sq_eq_inner_adjoint_left, ← star_eq_adjoint, ← star_eq_adjoint,
    h.isSelfAdjoint.star_eq, he, ← ContinuousLinearMap.mul_def, h.isIdempotentElem.eq]
  rfl

theorem proj_recover {p : Op} (hp : p ∈ A) (hpr : IsStarProjection p)
    (h : ∀ δ : ℝ, 0 < δ → ∃ q ∈ B, IsStarProjection q ∧ Commute p q ∧
      dist (p (vec 1)) (q (vec 1)) ^ 2 < δ) : p ∈ B := by
  apply recover hp
  intro δ hd
  obtain ⟨q, hq, hqr, hc, he⟩ := h δ hd
  have hr : p - q ∈ A := sub_mem hp (B_sub hq)
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨b, hb⟩ := hr
  refine ⟨a, b, ha, ?_, by rw [hb, add_sub_cancel]⟩
  have hr' : p - left a ∈ A := ⟨b, hb⟩
  apply supported_cost (mul_mem hr' hr') (support_proj hpr hqr hc) _ hd
  · rw [support_norm hpr hqr hc]
    exact he
  · rw [hb, cube_sub hpr hqr hc]

end Masa
end

/- Comparing functions in two different eigenbases -/

section
open scoped Matrix.Norms.L2Operator Matrix Topology
open Matrix Filter

namespace Masa
variable {n : ℕ}

theorem hs_entries (a : Mat n) :
    hs a ^ 2 = (∑ j, ∑ i, ‖a i j‖ ^ 2) / n := by
  simp only [hs_sq, column, PiLp.norm_sq_eq_of_L2]

theorem mix_spec (u v : unitary (Mat n)) (d e : Fin n → ℝ) :
    hs (spec u d - spec v e) ^ 2 =
      (∑ j, ∑ i, (|d i - e j| * ‖((star u).val * v.val) i j‖) ^ 2) / n := by
  rw [← hs_unitary_left (star u), ← hs_unitary_right v, hs_entries]
  let w := (star u).val * v.val
  have he : (star u).val * (spec u d - spec v e) * v.val =
      diagonal (fun i => (d i : ℂ)) * w - w * diagonal (fun j => (e j : ℂ)) := by
    have hu : (star u).val * u.val = 1 := u.property.1
    have hv : (star v).val * v.val = 1 := v.property.1
    simp only [spec, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, Matrix.mul_sub,
      Matrix.sub_mul]
    rw [← Matrix.mul_assoc (star u).val _ (star u).val, ← Matrix.mul_assoc (star u).val u.val,
      hu, Matrix.one_mul, Matrix.mul_assoc _ (star u).val, Matrix.mul_assoc (star u).val _ v.val,
      Matrix.mul_assoc _ (star v).val, hv, Matrix.mul_one, ← Matrix.mul_assoc (star u).val v.val]
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (w i j), ← sub_mul, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem hs_function (u v : unitary (Mat n)) (d e : Fin n → ℝ)
    {f : ℝ → ℝ} {K : ℝ} (hk : 0 < K) (hf : ∀ a b, |f a - f b| ≤ K * |a - b|) :
    hs (spec u (f ∘ d) - spec v (f ∘ e)) ≤ K * hs (spec u d - spec v e) := by
  rw [← sq_le_sq₀ (hs_nonneg _) (mul_nonneg hk.le (hs_nonneg _)), mul_pow,
    mix_spec, mix_spec, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hf _ _) (norm_nonneg _)) _

theorem Thin.spectral {x y : Family} (hx : Thin x) (u : Frames) (d : Values)
    (hd : ∀ i, x i = spec (u i) (d i)) {f : ℝ → ℝ} {K : ℝ} (hk : 0 < K)
    (hf : ∀ a b, |f a - f b| ≤ K * |a - b|)
    (hy : ∀ i, y i = spec (u i) (f ∘ d i)) : Thin y := by
  classical
  intro s hs
  filter_upwards [hx.fine hs (show 0 < (2 * K)⁻¹ by positivity)] with ε he
  let r := (2 * K)⁻¹ * ε
  have hc (n : ℕ) (a : Mat n) :
      ∃ b : Mat n, ∀ (v : unitary (Mat n)) (e : Fin n → ℝ), Masa.hs (spec v e - a) ≤ r →
        Masa.hs (spec v (f ∘ e) - b) ≤ ε := by
    by_cases h : ∃ (v : unitary (Mat n)) (e : Fin n → ℝ), Masa.hs (spec v e - a) ≤ r
    · obtain ⟨v, e, hv⟩ := h
      refine ⟨spec v (f ∘ e), fun w g hg => (hs_function w v g e hk hf).trans ?_⟩
      have hl := (hs_triangle (spec w g) a (spec v e)).trans
        (add_le_add hg ((hs_sub_comm _ _).trans_le hv))
      exact (mul_le_mul_of_nonneg_left hl hk.le).trans_eq (by unfold r; field_simp; ring)
    · exact ⟨0, fun v e h' => (h ⟨v, e, h'⟩).elim⟩
  choose g hg using hc
  apply he.map g
  intro i a ha
  rw [hd] at ha
  rw [hy]
  exact hg _ _ _ _ ha

end Masa
end

section
open scoped Matrix.Norms.L2Operator
open Matrix

namespace Masa
variable {n : ℕ} {u : Frames} {d : Values} {C : Sub} {a : Lift}

theorem spec_add (v : unitary (Mat n)) (x y : Fin n → ℝ) :
    spec v x + spec v y = spec v (fun j => x j + y j) := by
  simp only [spec, ← map_add, diagonal_add, Complex.ofReal_add]

theorem spec_const (v : unitary (Mat n)) (x : ℝ) :
    spec v (fun _ => x) = (x : ℂ) • 1 := by
  have h : diagonal (fun _ : Fin n => (x : ℂ)) = (x : ℂ) • (1 : Mat n) := by
    ext i j
    by_cases he : i = j
    · subst j; simp
    · simp [he]
  rw [spec, h, map_smul, map_one]

theorem spec_bound (ha : ∀ i, a.val i = spec (u i) (d i)) :
    ∃ R : ℝ, ∀ i j, d i j ∈ Set.Icc (-R) R := by
  obtain ⟨R, _, hR⟩ := lift_bounded a
  refine ⟨R, fun i j => abs_le.mp ?_⟩
  have h := hR i
  rw [ha, spec_norm] at h
  exact (norm_le_pi_norm (d i) j).trans h

theorem polynomial_lift (ha : ∀ i, a.val i = spec (u i) (d i)) (hc : left a ∈ D C)
    (p : Polynomial ℝ) :
    ∃ b : Lift, left b ∈ D C ∧ ∀ i, b.val i = spec (u i) (fun j => p.eval (d i j)) := by
  induction p using Polynomial.induction_on with
  | C z =>
    refine ⟨(z : ℂ) • 1, ?_, fun i => ?_⟩
    · rw [left_smul, left_one]
      exact (D C).smul_mem (one_mem _) _
    · simp only [Polynomial.eval_C, spec_const]
      rfl
  | add p q hp hq =>
    obtain ⟨x, hx, he⟩ := hp
    obtain ⟨y, hy, hf⟩ := hq
    refine ⟨x + y, by rw [left_add]; exact add_mem hx hy, fun i => ?_⟩
    change x.val i + y.val i = _
    simp only [he, hf, spec_add, Polynomial.eval_add]
  | monomial k z hk =>
    obtain ⟨x, hx, he⟩ := hk
    refine ⟨x * a, by rw [left_mul]; exact mul_mem hx hc, fun i => ?_⟩
    change x.val i * a.val i = _
    simp only [he, ha, spec_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      pow_succ, mul_assoc]

theorem D_closed (C : Sub) : IsClosed (D C : Set Op) := by
  rw [D, StarSubalgebra.coe_centralizer]
  exact Set.isClosed_centralizer _

theorem continuous_lift (ha : ∀ i, a.val i = spec (u i) (d i)) (hc : left a ∈ D C)
    {f : ℝ → ℝ} (hf : Continuous f) {b : Lift}
    (hb : ∀ i, b.val i = spec (u i) (f ∘ d i)) : left b ∈ D C := by
  apply closure_subset_iff_isClosed.mpr (D_closed C)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨R, hr⟩ := spec_bound ha
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn _
    (half_pos hε)
  obtain ⟨x, hx, he⟩ := polynomial_lift ha hc p
  refine ⟨left x, hx, ?_⟩
  rw [dist_comm, dist_eq_norm, ← left_sub]
  refine (left_le (a := x - b) (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  intro i
  change ‖x.val i - b.val i‖ ≤ _
  rw [he, hb, spec_sub, spec_norm, pi_norm_le_iff_of_nonneg (half_pos hε).le]
  exact fun j => (hp _ (hr i j)).le

end Masa
end

/- The spectral distribution and its continuity points -/

section
open scoped Matrix.Norms.L2Operator Topology
open Filter OMA.S_mo_34692

noncomputable section
namespace Masa

def before (d : Values) (t : ℝ) : Slots :=
  fun i => Finset.univ.filter fun j => d i j ≤ t

def weight (u : Frames) (s : Slots) := ‖vec (piece u s)‖ ^ 2
def law (u : Frames) (d : Values) (t : ℝ) := weight u (before d t)

theorem weight_mono (u : Frames) {s t : Slots} (h : ∀ i, s i ⊆ t i) :
    weight u s ≤ weight u t := by
  refine le_of_tendsto_of_tendsto (piece_rank u s) (piece_rank u t) ?_
  exact Eventually.of_forall fun i =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (h i))) (by positivity)

theorem weight_diff (u : Frames) {s t : Slots} (h : ∀ i, s i ⊆ t i) :
    weight u (fun i => t i \ s i) = weight u t - weight u s := by
  refine tendsto_nhds_unique (piece_rank _ _) (((piece_rank u t).sub (piece_rank u s)).congr ?_)
  intro i
  simp only [Finset.card_sdiff_of_subset (h i), Nat.cast_sub (Finset.card_le_card (h i)), sub_div]

theorem before_mono (d : Values) {a b : ℝ} (h : a ≤ b) (i : Index) :
    before d a i ⊆ before d b i := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans h⟩

theorem law_mono (u : Frames) (d : Values) : Monotone (law u d) :=
  fun _ _ h => weight_mono u (before_mono d h)

theorem regular_between (u : Frames) (d : Values) {a b : ℝ} (h : a < b) :
    ∃ t ∈ Set.Ioo a b, ContinuousAt (law u d) t := by
  by_contra! hn
  have hc := (law_mono u d).countable_not_continuousAt.mono
    (show Set.Ioo a b ⊆ {t | ¬ ContinuousAt (law u d) t} from fun t ht => hn t ht)
  exact h.not_ge (Cardinal.Real.Ioo_countable_iff.mp hc)

theorem D_limit {C : Sub} {T : Op} (hm : isMaximalAbelian B C) (ht : T ∈ A) (R : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ S ∈ D C, ‖S‖ ≤ R ∧ dist (S (vec 1)) (T (vec 1)) < ε) :
    T ∈ D C := by
  choose S hs hR he using fun j => h _ (rate_pos j)
  have hl : Tendsto (fun j => S j (vec 1)) atTop (𝓝 (T (vec 1))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (he j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : UniformEquicontinuous (fun j => ⇑(S j)) := by
    have hr : 0 ≤ R := (norm_nonneg _).trans (hR 0)
    exact LipschitzWith.uniformEquicontinuous _ ⟨R, hr⟩
      fun j => (S j).lipschitz.weaken (show ‖S j‖₊ ≤ ⟨R, hr⟩ from hR j)
  have hcl : IsClosed {x : Hilb | Tendsto (fun j => S j x) atTop (𝓝 (T x))} :=
    heq.equicontinuous.isClosed_setOfPred_tendsto T.continuous
  have hs' (x : Hilb) : Tendsto (fun j => S j x) atTop (𝓝 (T x)) := by
    refine closure_minimal (s := Set.range vec) ?_ hcl (vec_dense x)
    rintro _ ⟨b, rfl⟩
    have hh := ((right b).continuous.tendsto _).comp hl
    rw [comm_eval ((mem_A _).mp ht)] at hh
    exact hh.congr fun j => comm_eval ((mem_A _).mp (D_mem_A hm (hs j))) b
  apply in_D.mpr
  intro a ha
  change T * a = a * T
  ext x
  refine tendsto_nhds_unique (hs' (a x)) (((a.continuous.tendsto _).comp (hs' x)).congr ?_)
  intro j
  exact congrArg (fun t : Op => t x) (in_D.mp (hs j) a ha).eq.symm

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section
namespace Masa

def ramp (t r x : ℝ) : ℝ := max (min (1 - (x - t) / r) 1) 0

theorem ramp_bound (t r x : ℝ) : |ramp t r x| ≤ 1 := by
  rw [ramp, abs_of_nonneg (le_max_right _ _)]
  exact max_le (min_le_right _ _) zero_le_one

theorem ramp_lip (t : ℝ) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |ramp t r x - ramp t r y| ≤ r⁻¹ * |x - y| := by
  unfold ramp
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left,
    ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hr, abs_sub_comm, div_eq_inv_mul]

def slope (u : Frames) (d : Values) (t r : ℝ) : Lift :=
  ⟨fun i => spec (u i) (ramp t r ∘ d i), 1, zero_le_one, fun i => by
    rw [spec_norm, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => ramp_bound _ _ _⟩

theorem slope_le (u : Frames) (d : Values) (t r : ℝ) : ‖left (slope u d t r)‖ ≤ 1 := by
  apply left_le zero_le_one
  intro i
  change ‖spec (u i) (ramp t r ∘ d i)‖ ≤ 1
  rw [spec_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun j => ramp_bound _ _ _

theorem ramp_support (u : Frames) (d : Values) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    let p := piece u (before d t)
    let q := piece u (fun i => before d (t + r) i \ before d t i)
    (p - slope u d t r) * q = p - slope u d t r := by
  apply Subtype.ext
  funext i
  change (band (u i) (before d t i) - spec (u i) (ramp t r ∘ d i)) *
    band (u i) (before d (t + r) i \ before d t i) =
    band (u i) (before d t i) - spec (u i) (ramp t r ∘ d i)
  rw [band, band, spec_sub, spec_mul]
  change _ = spec (u i) (fun j => (if j ∈ before d t i then 1 else 0) - ramp t r (d i j))
  congr 1
  funext j
  simp only [before, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.comp_apply]
  by_cases h : d i j ≤ t
  · have hl : 1 ≤ 1 - (d i j - t) / r := by
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr.le]
    simp [h, ramp, min_eq_right hl]
  by_cases h' : d i j ≤ t + r
  · simp [h, h']
  have hl : 1 - (d i j - t) / r ≤ 0 := sub_nonpos.mpr
    ((le_div_iff₀ hr).mpr (by linarith))
  simp [h, h', ramp, max_eq_right ((min_le_left _ _).trans hl)]

theorem small_window (u : Frames) (d : Values) {t : ℝ} (ht : ContinuousAt (law u d) t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ weight u (fun i => before d (t + r) i \ before d t i) < δ := by
  have h : Tendsto (fun r : ℝ => law u d (t + r)) (𝓝[>] 0) (𝓝 (law u d t)) := by
    apply ht.tendsto.comp
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (f := fun r : ℝ => t + r) (a := 0) (l := 𝓝 (t + 0))
      (tendsto_const_nhds.add tendsto_id))
  obtain ⟨r, hr, he⟩ := ((eventually_mem_nhdsWithin).and
    (h.eventually_lt_const (lt_add_of_pos_right _ hδ))).exists
  refine ⟨r, hr, ?_⟩
  rw [weight_diff u (before_mono d (le_add_of_nonneg_right (le_of_lt hr)))]
  exact sub_lt_iff_lt_add'.mpr he

end Masa
end
end

section
open scoped Matrix.Norms.L2Operator
open OMA.S_mo_34692

namespace Masa
variable {u : Frames} {d : Values} {t : ℝ} {C : Sub} {a : Lift}

theorem cut_B (ha : ∀ i, a.val i = spec (u i) (d i)) (hb : left a ∈ B)
    (ht : ContinuousAt (law u d) t) : left (piece u (before d t)) ∈ B := by
  let p := piece u (before d t)
  apply recover (show left p ∈ A from ⟨p, rfl⟩)
  intro δ hδ
  obtain ⟨r, hr, he⟩ := small_window u d ht hδ
  let b := slope u d t r
  let s : Slots := fun i => before d (t + r) i \ before d t i
  have hb' : Thin b.val := ((left_B _).mp hb).spectral u d ha (inv_pos.mpr hr)
    (ramp_lip t hr) (fun _ => rfl)
  refine ⟨b, p - b, hb', ?_, by rw [left_sub, add_sub_cancel]⟩
  apply supported_cost (P := left (piece u s)) ⟨_, rfl⟩ (piece_proj u s) _ hδ
  · rw [left_origin]; exact he
  · rw [← left_mul, show (p - b) * piece u s = p - b from ramp_support u d t hr]

theorem cut_D (hm : isMaximalAbelian B C) (ha : ∀ i, a.val i = spec (u i) (d i))
    (hc : left a ∈ D C) (ht : ContinuousAt (law u d) t) :
    left (piece u (before d t)) ∈ D C := by
  let p := piece u (before d t)
  apply D_limit hm (show left p ∈ A from ⟨p, rfl⟩) 1
  intro ε hε
  obtain ⟨r, hr, he⟩ := small_window u d ht (show 0 < (ε / 2) ^ 2 by positivity)
  let b := slope u d t r
  let s : Slots := fun i => before d (t + r) i \ before d t i
  have hb : left b ∈ D C := continuous_lift ha hc (f := ramp t r)
    (by unfold ramp; fun_prop) (fun _ => rfl)
  refine ⟨left b, hb, slope_le _ _ _ _, ?_⟩
  have hn : ‖left (p - b)‖ ≤ 2 := by
    rw [left_sub]
    refine (norm_sub_le _ _).trans ((add_le_add ?_ (slope_le u d t r)).trans_eq
      (show (1 : ℝ) + 1 = 2 by norm_num))
    exact left_le (a := p) zero_le_one (fun _ => band_norm _ _)
  have hsmall : ‖vec (piece u s)‖ < ε / 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp he
  rw [dist_comm, dist_eq_norm, left_origin, left_origin, ← vec_sub,
    ← show (p - b) * piece u s = p - b from ramp_support u d t hr, ← left_vec]
  exact ((left (p - b)).le_of_opNorm_le hn _).trans_lt (by linarith)

end Masa
end

/- Approximating projections by regular spectral cuts -/

section
open scoped Matrix.Norms.L2Operator Topology
open OMA.S_mo_34692

namespace Masa

theorem adjoint_origin {T : Op} (h : T ∈ A) :
    ‖star T (vec 1)‖ = ‖T (vec 1)‖ := by
  obtain ⟨a, rfl⟩ := h
  rw [← left_star, left_origin, left_origin, vec_norm, vec_norm]
  exact tendsto_nhds_unique (norm_lim (star a))
    ((norm_lim a).congr fun i => (hs_star (a.val i)).symm)

theorem self_approx {C : Sub} (hm : isMaximalAbelian B C) {T : Op} (ht : T ∈ D C)
    (hsa : IsSelfAdjoint T) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ C, IsSelfAdjoint y ∧ ‖(y - T) (vec 1)‖ < ε := by
  obtain ⟨x, hx, he⟩ := D_approx hm ht hε
  rw [dist_comm, dist_eq_norm, ← sub_apply] at he
  have h1 := adjoint_origin (show x - T ∈ A from sub_mem (B_sub (hm.1 hx)) (D_mem_A hm ht))
  rw [star_sub, hsa.star_eq] at h1
  refine ⟨(2 : ℂ)⁻¹ • (x + star x), C.smul_mem _ (show x + star x ∈ C from add_mem hx (star_mem hx)), ?_, ?_⟩
  · simp [IsSelfAdjoint, star_smul, add_comm]
  · have h2 : (2 : ℂ)⁻¹ • (x + star x) - T = (2 : ℂ)⁻¹ • ((x - T) + (star x - T)) := by
      rw [sub_add_sub_comm, smul_sub, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
    rw [h2, smul_apply, add_apply, norm_smul,
      norm_inv, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_lt ?_
    linarith

theorem compress_bound {T p : Op} (ht : T ∈ A) (hp : p ∈ A) (hpr : IsStarProjection p) :
    ‖(T * p) (vec 1)‖ ≤ ‖T (vec 1)‖ := by
  obtain ⟨u, s, rfl⟩ := projection_lift hp hpr
  have h := right_le (a := piece u s) zero_le_one (fun _ => band_norm _ _)
  rw [mul_apply_eq_comp, left_origin, ← comm_eval ((mem_A _).mp ht)]
  exact ((right _).le_of_opNorm_le h _).trans_eq (one_mul _)

theorem round_bound {T p q g k : Op} (ht : T ∈ A) (hp : p ∈ A) (hpr : IsStarProjection p)
    (hg : ‖g‖ ≤ 3) (hk : ‖k‖ ≤ 3) (h1 : g * (T - 1) = q) (h2 : k * T = 1 - q) :
    dist (p (vec 1)) ((1 - q) (vec 1)) ≤ 6 * ‖(T - p) (vec 1)‖ := by
  have hp' := hpr.isIdempotentElem.eq
  have he : p - (1 - q) = g * ((T - p) * p) - k * ((T - p) * (1 - p)) := by
    rw [sub_mul, hp', show T * p - p = (T - 1) * p by rw [sub_mul, one_mul],
      ← mul_assoc, h1, sub_mul, hpr.mul_one_sub_self, sub_zero, ← mul_assoc, h2,
      mul_sub, mul_one, sub_mul, one_mul]
    abel
  have hx : T - p ∈ A := sub_mem ht hp
  rw [dist_eq_norm, ← sub_apply, he, sub_apply,
    mul_apply_eq_comp g, mul_apply_eq_comp k]
  refine (norm_sub_le _ _).trans ((add_le_add (g.le_of_opNorm_le hg _)
    (k.le_of_opNorm_le hk _)).trans ?_)
  linarith [compress_bound hx hp hpr, compress_bound hx (sub_mem (one_mem _) hp) hpr.one_sub]

end Masa
end

section
open scoped Matrix.Norms.L2Operator Topology
open OMA.S_mo_34692

namespace Masa

theorem multiplier {u : Frames} {d : Values} (h : ∀ i j, |d i j| ≤ 3) :
    ∃ a : Lift, ‖left a‖ ≤ 3 ∧ ∀ i, a.val i = spec (u i) (d i) := by
  have hb (i) : ‖spec (u i) (d i)‖ ≤ 3 := by
    rw [spec_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact h i
  let a : Lift := ⟨fun i => spec (u i) (d i), 3, by norm_num, hb⟩
  exact ⟨a, left_le (a := a) (by norm_num) hb, fun _ => rfl⟩

theorem reciprocal {x : ℝ} (h : 1 / 3 ≤ |x|) : |x⁻¹| ≤ 3 := by
  rw [abs_inv, inv_le_iff_one_le_mul₀ (by linarith : 0 < |x|)]
  linarith

theorem round_spec {u : Frames} {d : Values} {a : Lift}
    (ha : ∀ i, a.val i = spec (u i) (d i)) {t : ℝ} (ht : t ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    {p : Op} (hp : p ∈ A) (hpr : IsStarProjection p) :
    dist (p (vec 1)) ((1 - left (piece u (before d t))) (vec 1)) ≤
      6 * ‖(left a - p) (vec 1)‖ := by
  let f := fun x : ℝ => if x ≤ t then (x - 1)⁻¹ else 0
  let g := fun x : ℝ => if x ≤ t then 0 else x⁻¹
  have hf (x : ℝ) : |f x| ≤ 3 := by
    unfold f
    split
    · exact reciprocal (by linarith [ht.2, neg_le_abs (x - 1)])
    · norm_num
  have hg (x : ℝ) : |g x| ≤ 3 := by
    unfold g
    split
    · norm_num
    · exact reciprocal (by linarith [ht.1, le_abs_self x])
  obtain ⟨b, hb, he⟩ := multiplier (u := u) (d := fun i => f ∘ d i) (fun i j => hf _)
  obtain ⟨c, hc, he'⟩ := multiplier (u := u) (d := fun i => g ∘ d i) (fun i j => hg _)
  have hone (i : Index) : (1 : Lift).val i = spec (u i) (fun _ => 1) := by
    rw [spec_const, Complex.ofReal_one, one_smul]; rfl
  apply round_bound (show left a ∈ A from ⟨a, rfl⟩) hp hpr hb hc
  · rw [← left_one, ← left_sub, ← left_mul]
    apply congrArg left
    apply Subtype.ext
    funext i
    change b.val i * (a.val i - (1 : Lift).val i) = band (u i) (before d t i)
    rw [he, ha, hone, spec_sub, spec_mul, band]
    congr 1
    funext j
    simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, f]
    split
    · exact inv_mul_cancel₀ (by linarith [ht.2])
    · exact zero_mul _
  · rw [← left_one, ← left_sub, ← left_mul]
    apply congrArg left
    apply Subtype.ext
    funext i
    change c.val i * a.val i = (1 : Lift).val i - band (u i) (before d t i)
    rw [he', ha, hone, spec_mul, band, spec_sub]
    congr 1
    funext j
    simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, g]
    split
    · simp
    · rw [sub_zero, inv_mul_cancel₀ (by linarith [ht.1])]

theorem projection_D {C : Sub} (hm : isMaximalAbelian B C) {p : Op}
    (hp : p ∈ D C) (hpr : IsStarProjection p) : p ∈ B := by
  have hpA := D_mem_A hm hp
  apply proj_recover hpA hpr
  intro δ hd
  have hδ := Real.sqrt_pos.mpr hd
  obtain ⟨y, hy, hys, he⟩ := self_approx hm hp hpr.isSelfAdjoint
    (show 0 < Real.sqrt δ / 6 by positivity)
  obtain ⟨a, u, d, rfl, ha⟩ := spectral_lift (B_sub (hm.1 hy)) hys
  obtain ⟨t, ht, hc⟩ := regular_between u d (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
  have hyD : left a ∈ D C := in_D.mpr fun _ h => h _ hy
  have hqD := cut_D hm ha hyD hc
  refine ⟨1 - left (piece u (before d t)), sub_mem B_one (cut_B ha (hm.1 hy) hc),
    (piece_proj _ _).one_sub, D_abelian hm hp (sub_mem (one_mem _) hqD), ?_⟩
  have hl := (round_spec ha ht hpA hpr).trans_lt
    (show 6 * ‖(left a - p) (vec 1)‖ < Real.sqrt δ by linarith)
  exact ((sq_lt_sq₀ dist_nonneg hδ.le).mpr hl).trans_eq (Real.sq_sqrt hd.le)

end Masa
end

/- Covering a compression through its range -/

section
open scoped Matrix.Norms.L2Operator Matrix
open Matrix

namespace Masa
variable {n : ℕ}

theorem frame_factor (u : unitary (Mat n)) (s : Finset (Fin n)) :
    ∃ w : Matrix (Fin n) (Fin s.card) ℂ, w * wᴴ = band u s ∧ ‖w‖ ≤ 1 := by
  obtain ⟨e, he, he'⟩ := mask_factor s rfl
  refine ⟨u.val * e, ?_, ?_⟩
  · rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc u.val e, he, band_eq]
    rfl
  · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, pow_two,
      ← l2_opNorm_conjTranspose_mul_self, conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc eᴴ, ← star_eq_conjTranspose, u.property.1, Matrix.mul_one,
      l2_opNorm_conjTranspose_mul_self]
    exact mul_le_one₀ he' (norm_nonneg _) he'

theorem squeeze_mat {m : ℕ} {w : Matrix (Fin n) (Fin m) ℂ} (hw : ‖w‖ ≤ 1)
    (a : Mat m) : ‖w * a * wᴴ‖ ≤ ‖a‖ := by
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hw))

theorem block_net (u : unitary (Mat n)) (s : Finset (Fin n)) {η R : ℝ}
    (hη : 0 < η) (hR : 0 ≤ R) :
    ∃ f : Finset (Mat n), (f.card : ℝ) ≤ (1 + 2 * R / η) ^ (2 * s.card * s.card) ∧
      ∀ x : Mat n, ‖x‖ ≤ R → ∃ y ∈ f, hs (band u s * x * band u s - y) ≤ η := by
  classical
  obtain ⟨w, hw, he⟩ := frame_factor u s
  obtain ⟨f, hf, _, hg⟩ := matrix_net s.card s.card hR hη
  refine ⟨f.image (fun z => w * z * wᴴ), (Nat.cast_le.mpr Finset.card_image_le).trans hf, ?_⟩
  intro x hx
  have hn := squeeze_mat (w := wᴴ) (by rw [l2_opNorm_conjTranspose]; exact he) x
  rw [conjTranspose_conjTranspose] at hn
  obtain ⟨z, hz, ha⟩ := hg _ (hn.trans hx)
  refine ⟨w * z * wᴴ, Finset.mem_image_of_mem _ hz, ?_⟩
  have hid : band u s * x * band u s - w * z * wᴴ = w * (wᴴ * x * w - z) * wᴴ := by
    rw [← hw, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hid]
  by_cases h : n = 0
  · subst n
    rw [show w * (wᴴ * x * w - z) * wᴴ = 0 from Subsingleton.elim _ _, hs_zero]
    exact hη.le
  · let _ : NeZero n := ⟨h⟩
    exact (hs_le _).trans ((squeeze_mat he _).trans ha)

theorem change_block {p q x : Mat n} {R r : ℝ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hx : ‖x‖ ≤ R) (he : hs (p - q) ≤ r) :
    hs (p * x * p - q * x * q) ≤ 2 * R * r := by
  have hr := (hs_nonneg _).trans he
  have hR := (norm_nonneg _).trans hx
  have h1 : ‖x * p‖ ≤ R := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hp).trans hx)
  have h2 : ‖q * x‖ ≤ R := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hq).trans hx)
  rw [show p * x * p - q * x * q = (p - q) * (x * p) + q * x * (p - q) by
    rw [sub_mul, mul_sub, ← mul_assoc p, ← mul_assoc q, sub_add_sub_cancel]]
  exact (hs_add _ _).trans ((add_le_add ((hs_mul_right _ _).trans
    (mul_le_mul he h1 (norm_nonneg _) hr)) ((hs_mul _ _).trans
    (mul_le_mul h2 he (hs_nonneg _) hR))).trans_eq (by ring))

end Masa
end

section
open scoped Matrix.Norms.L2Operator Topology
open Filter

namespace Masa

theorem local_blocks {n : ℕ} {q R ε c : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hb : 1 + 4 * R / (c * ε) ≤ ε ^ (-(5 / 4) : ℝ)) (z : Mat n) :
    ∃ f : Finset (Mat n), (f.card : ℝ) ≤ budget (5 / 2 * q ^ 2) ε n ∧
      ∀ (u : unitary (Mat n)) (s : Finset (Fin n)), s.card ≤ q * (n : ℝ) →
        hs (band u s - z) ≤ c / (8 * R) * ε →
        ∀ x : Mat n, ‖x‖ ≤ R → ∃ y ∈ f, hs (band u s * x * band u s - y) ≤ c * ε := by
  let r := c / (8 * R) * ε
  by_cases h : ∃ (v : unitary (Mat n)) (t : Finset (Fin n)),
      t.card ≤ q * (n : ℝ) ∧ hs (band v t - z) ≤ r
  · obtain ⟨v, t, ht, he⟩ := h
    obtain ⟨f, hf, hg⟩ := block_net v t (half_pos (mul_pos hc hε)) hR.le
    refine ⟨f, hf.trans ?_, ?_⟩
    · rw [show 2 * R / (c * ε / 2) = 4 * R / (c * ε) by ring]
      refine (pow_le_pow_left₀ (by positivity) hb _).trans ?_
      rw [← Real.rpow_mul_natCast hε.le, budget]
      apply Real.rpow_le_rpow_of_exponent_ge hε h1
      push_cast
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2]
    · intro u s _ hs x hx
      obtain ⟨y, hy, ha⟩ := hg x hx
      have hd := (hs_triangle (band u s) z (band v t)).trans
        (add_le_add hs ((hs_sub_comm _ _).trans_le he))
      refine ⟨y, hy, (hs_triangle _ _ _).trans ((add_le_add (change_block
        (band_norm _ _) (band_norm _ _) hx hd) ha).trans_eq ?_)⟩
      unfold r
      field_simp
      ring
  · refine ⟨∅, ?_, fun u s hs he => (h ⟨u, s, hs, he⟩).elim⟩
    simp only [Finset.card_empty, Nat.cast_zero, budget]
    positivity

theorem block_cost (u : Frames) (s : Slots) (x : Lift) (ht : Thin (piece u s).val)
    {q : ℝ} (hq : weight u s < q) : Cost (piece u s * x * piece u s).val (3 * q ^ 2) := by
  classical
  have hp : 0 < q := lt_of_le_of_lt (sq_nonneg _) hq
  obtain ⟨R, hR, hx⟩ := lift_bounded x
  have hr := lt_of_le_of_lt hR (lt_add_one R)
  intro c hc
  filter_upwards [ht.fine (show 0 < q ^ 2 / 2 by positivity)
    (show 0 < c / (8 * (R + 1)) by positivity), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    cost_base (R := R + 1) (c := c)] with ε he hε h1 hb
  obtain ⟨f, hf, hg⟩ := he
  choose g hcard hn using fun (n : ℕ) (z : Mat n) =>
    local_blocks hr hc hε (le_of_lt h1) hb z
  refine ⟨fun n => (f n).biUnion (g n), ?_, ?_⟩
  · intro n
    rw [show 3 * q ^ 2 = q ^ 2 / 2 + 5 / 2 * q ^ 2 by ring, ← budget_add _ _ hε]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (fun z _ => hcard n z)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hf n) ((Nat.cast_nonneg _).trans (hcard n 0))
  · filter_upwards [hg, (piece_rank u s).eventually_lt_const hq] with i hi hi'
    obtain ⟨z, hz, hdz⟩ := hi
    have hlt := (div_lt_iff₀ (show (0 : ℝ) < dim i by unfold dim; positivity)).mp hi'
    obtain ⟨y, hy, hh⟩ := hn _ z (u i) (s i) hlt.le hdz (x.val i) ((hx i).trans (lt_add_one R).le)
    exact ⟨y, Finset.mem_biUnion.mpr ⟨z, hz, hy⟩, hh⟩

end Masa
end

section
open scoped InnerProductSpace
open OMA.S_mo_34692 ContinuousLinearMap

noncomputable section
namespace Masa

def wt (p : Op) : ℝ := ‖p (vec 1)‖ ^ 2

theorem wt_nn (p : Op) : 0 ≤ wt p := sq_nonneg _

theorem wt_inner {p : Op} (h : IsStarProjection p) :
    wt p = (⟪p (vec 1), vec 1⟫_ℂ).re := by
  rw [wt, apply_norm_sq_eq_inner_adjoint_left, ← star_eq_adjoint, h.isSelfAdjoint.star_eq,
    ← ContinuousLinearMap.mul_def, h.isIdempotentElem.eq]
  rfl

theorem wt_sub {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : p * q = p) : wt (q - p) = wt q - wt p := by
  rw [wt_inner (hp.sub_of_mul_eq_left hq he), sub_apply, inner_sub_left,
    Complex.sub_re, wt_inner hp, wt_inner hq]

theorem wt_mono {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : p * q = p) : wt p ≤ wt q :=
  sub_nonneg.mp (by rw [← wt_sub hp hq he]; exact wt_nn _)

theorem wt_pos {p : Op} (hp : p ∈ A) (hne : p ≠ 0) : 0 < wt p := by
  have hn : p (vec 1) ≠ 0 := by
    intro h
    exact hne (comm_ext ((mem_A _).mp hp) (fun _ => Commute.zero_left _) h)
  exact pow_pos (norm_pos_iff.mpr hn) _

theorem ortho_add {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : p * q = 0) : IsStarProjection (p + q) := by
  have h : q * p = 0 := by simpa only [star_mul, hp.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq, star_zero] using congrArg star he
  refine ⟨?_, hp.isSelfAdjoint.add hq.isSelfAdjoint⟩
  rw [IsIdempotentElem, add_mul, mul_add, mul_add, hp.isIdempotentElem.eq,
    hq.isIdempotentElem.eq, he, h, add_zero, zero_add]

theorem wt_plus {p q : Op} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (he : p * q = 0) : wt (p + q) = wt p + wt q := by
  rw [wt_inner (ortho_add hp hq he), add_apply, inner_add_left, Complex.add_re,
    wt_inner hp, wt_inner hq]

theorem proj_bound {p : Op} (hp : p ∈ A) (hpr : IsStarProjection p) : ‖p‖ ≤ 1 := by
  obtain ⟨u, s, rfl⟩ := projection_lift hp hpr
  exact left_le zero_le_one (fun _ => band_norm _ _)

theorem wt_close {p q : Op} (hp : p ∈ A) (hpr : IsStarProjection p)
    (hq : IsStarProjection q) (he : q * p = p) {x : Hilb} (hx : p x = x) :
    ‖(q - p) (vec 1)‖ ≤ 2 * dist (q (vec 1)) x := by
  have h : p * q = p := by simpa only [star_mul, hpr.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq] using congrArg star he
  have hl := p.le_of_opNorm_le (proj_bound hp hpr) (q (vec 1) - x)
  rw [map_sub, hx, ← mul_apply_eq_comp, h, one_mul] at hl
  rw [sub_apply, dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (by rw [norm_sub_rev x]; linarith)

end Masa
end
end

/- A covering exponent proportional to the trace of a projection -/

section
open OMA.S_mo_34692

namespace Masa

def Low (T : Op) (s : ℝ) := ∃ a : Lift, left a = T ∧ Cost a.val s

def Cheap (x p : Op) (k : ℝ) := ∀ s : ℝ, k * wt p < s → Low (x * p) s

variable {p q x y : Op} {k s t : ℝ} {C : Sub}

theorem Low.add (hx : Low x s) (hy : Low y t) : Low (x + y) (s + t) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact ⟨a + b, left_add _ _, ha.add hb (lift_bounded b)⟩

theorem cheap_mem (hk : 0 < k) (hx : x * p ∈ B) : Cheap x p k := by
  intro s hs
  obtain ⟨a, ha, he⟩ := hx
  have h := lt_of_le_of_lt (mul_nonneg hk.le (wt_nn p)) hs
  exact ⟨a, he, fun _ hc => ha.fine h hc⟩

theorem Cheap.add (hp : Cheap x p k) (hq : Cheap x q k)
    (hpr : IsStarProjection p) (hqr : IsStarProjection q) (he : p * q = 0) :
    Cheap x (p + q) k := by
  intro s hs
  rw [wt_plus hpr hqr he] at hs
  let t := (s + k * wt p - k * wt q) / 2
  rw [mul_add]
  have hsum : t + (s - t) = s := by ring
  rw [← hsum]
  exact (hp t (by unfold t; linarith)).add (hq (s - t) (by unfold t; linarith))

theorem cheap_small (hm : isMaximalAbelian B C) (hx : x ∈ D C) (hp : p ∈ D C)
    (hpr : IsStarProjection p) (hk : 0 < k) (hl : wt p ≤ k / 3) : Cheap x p k := by
  intro s hs
  have hs0 := lt_of_le_of_lt (mul_nonneg hk.le (wt_nn p)) hs
  have hq : wt p < Real.sqrt (s / 3) := by
    rw [Real.lt_sqrt (wt_nn _)]
    nlinarith [mul_le_mul_of_nonneg_right hl (wt_nn p)]
  obtain ⟨u, r, rfl⟩ := projection_lift (D_mem_A hm hp) hpr
  obtain ⟨a, rfl⟩ := D_mem_A hm hx
  have hb := (left_B _).mp (projection_D hm hp hpr)
  rw [wt, left_origin] at hq
  have hcost := block_cost u r a hb hq
  rw [Real.sq_sqrt (by positivity), show 3 * (s / 3) = s by ring] at hcost
  refine ⟨_, ?_, hcost⟩
  rw [left_mul, left_mul, (D_abelian hm hp hx).eq, mul_assoc, hpr.isIdempotentElem.eq]

theorem cheap_limit (hm : isMaximalAbelian B C) (hx : x ∈ D C) (hq : q ∈ D C)
    (hqr : IsStarProjection q) (hk : 0 < k)
    (h : ∀ δ : ℝ, 0 < δ → ∃ p, p ∈ D C ∧ IsStarProjection p ∧ p * q = p ∧
      Cheap x p k ∧ wt (q - p) < δ) : Cheap x q k := by
  intro s hs
  let δ := (s - k * wt q) / 10
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨p, hp, hpr, he, hcheap, hl⟩ := h δ hd
  have hsub : q - p ∈ A := D_mem_A hm (sub_mem hq hp)
  have hproj := hpr.sub_of_mul_eq_left hqr he
  have hsmall : Low (x * (q - p)) (5 * δ) := by
    obtain ⟨a, ha⟩ := (show x * (q - p) ∈ A from mul_mem (D_mem_A hm hx) hsub)
    refine ⟨a, ha, supported_cost hsub hproj ?_ hd hl⟩
    rw [ha, mul_assoc, hproj.isIdempotentElem.eq]
  have hgap : k * wt p < s - 5 * δ := by
    unfold δ
    linarith [mul_le_mul_of_nonneg_left (wt_mono hpr hqr he) hk.le]
  have hout := (hcheap _ hgap).add hsmall
  rw [sub_add_cancel, ← mul_add, add_sub_cancel] at hout
  exact hout

end Masa
end

/- Passing the covering bound to the join of an increasing family -/

section
open OMA.S_mo_34692 ContinuousLinearMap

namespace Masa

variable {C : Sub} {k : ℝ} {x : Op}

theorem directed_join {ι : Type*} [Nonempty ι] (p : ι → Op)
    (hd : ∀ i j, ∃ l, p l * p i = p i ∧ p l * p j = p j)
    (hp : ∀ i, p i ∈ D C) (hpr : ∀ i, IsStarProjection (p i)) :
    ∃ q ∈ D C, IsStarProjection q ∧ (∀ i, q * p i = p i) ∧
      ∀ ε : ℝ, 0 < ε → ∃ i y, p i y = y ∧ dist (q (vec 1)) y < ε := by
  let V : Submodule ℂ Hilb :=
    { carrier := {y | ∃ i, p i y = y}
      zero_mem' := ⟨Classical.arbitrary ι, map_zero _⟩
      add_mem' := by
        rintro y z ⟨i, hi⟩ ⟨j, hj⟩
        obtain ⟨l, hl, hl'⟩ := hd i j
        have h1 : p l y = y := by rw [← hi, ← mul_apply_eq_comp, hl]
        have h2 : p l z = z := by rw [← hj, ← mul_apply_eq_comp, hl']
        exact ⟨l, by rw [map_add, h1, h2]⟩
      smul_mem' := by
        rintro z y ⟨i, hi⟩
        exact ⟨i, by rw [map_smul, hi]⟩ }
  let K := V.topologicalClosure
  have : CompleteSpace K := V.isClosed_topologicalClosure.completeSpace_coe
  let q := K.starProjection
  have inv (a : Op) (ha : ∀ c ∈ C, Commute c a) {y : Hilb} (hy : y ∈ K) : a y ∈ K := by
    have hm : Set.MapsTo a (V : Set Hilb) (V : Set Hilb) := by
      rintro z ⟨i, hi⟩
      exact ⟨i, by rw [← mul_apply_eq_comp, (in_D.mp (hp i) a ha).eq, mul_apply_eq_comp, hi]⟩
    exact hm.closure a.continuous hy
  refine ⟨q, in_D.mpr ?_, isStarProjection_starProjection, ?_, ?_⟩
  · intro a ha
    change q * a = a * q
    ext y
    apply Submodule.eq_starProjection_of_mem_orthogonal (inv a ha (K.starProjection_apply_mem y))
    change a y - a (K.starProjection y) ∈ Kᗮ
    rw [← map_sub]
    intro z hz
    rw [← adjoint_inner_left]
    have hstar : ∀ c ∈ C, Commute c (star a) := fun c hc =>
      commute_star_comm.mp (ha _ (star_mem hc))
    exact Submodule.sub_starProjection_mem_orthogonal y _ (inv _ hstar hz)
  · intro i
    ext y
    apply Submodule.starProjection_eq_self_iff.mpr
    apply V.le_topologicalClosure
    exact ⟨i, congrArg (fun t : Op => t y) (hpr i).isIdempotentElem.eq⟩
  · intro ε hε
    have hm : q (vec 1) ∈ closure (V : Set Hilb) := K.starProjection_apply_mem _
    obtain ⟨y, ⟨i, hi⟩, he⟩ := Metric.mem_closure_iff.mp hm ε hε
    exact ⟨i, y, hi, he⟩

theorem maximal_cheap (hm : isMaximalAbelian B C) (hx : x ∈ D C) (hk : 0 < k) :
    ∃ p ∈ D C, IsStarProjection p ∧ Cheap x p k ∧
      ∀ q ∈ D C, IsStarProjection q → Cheap x q k → q * p = p → p * q = q := by
  let E := {p : Op // p ∈ D C ∧ IsStarProjection p ∧ Cheap x p k}
  have : Nonempty E := ⟨⟨0, zero_mem _, .zero _, cheap_mem hk (by rw [mul_zero]; exact zero_mem B)⟩⟩
  let r := fun p q : E => q.val * p.val = p.val
  have trans : ∀ {p q t : E}, r p q → r q t → r p t := by
    intro p q t h1 h2
    unfold r at *
    rw [← h1, ← mul_assoc, h2]
  have ub (c : Set E) (hc : IsChain r c) (hn : c.Nonempty) : ∃ q : E, ∀ a ∈ c, r a q := by
    have : Nonempty c := hn.to_subtype
    let p := fun i : c => i.val.val
    have hd (i j : c) : ∃ l, p l * p i = p i ∧ p l * p j = p j := by
      by_cases h : i.val = j.val
      · have he : i = j := Subtype.ext h
        subst j
        exact ⟨i, i.val.property.2.1.isIdempotentElem.eq, i.val.property.2.1.isIdempotentElem.eq⟩
      rcases hc i.property j.property h with hij | hji
      · exact ⟨j, hij, j.val.property.2.1.isIdempotentElem.eq⟩
      · exact ⟨i, i.val.property.2.1.isIdempotentElem.eq, hji⟩
    obtain ⟨q, hq, hqr, he, ha⟩ := directed_join p hd (fun i => i.val.property.1)
      (fun i => i.val.property.2.1)
    refine ⟨⟨q, hq, hqr, cheap_limit hm hx hq hqr hk ?_⟩, fun a h => he ⟨a, h⟩⟩
    intro δ hδ
    have hs := Real.sqrt_pos.mpr hδ
    obtain ⟨i, y, hy, hi⟩ := ha _ (half_pos hs)
    obtain ⟨hp, hpr, hpc⟩ := i.val.property
    refine ⟨p i, hp, hpr, (D_abelian hm hp hq).eq.trans (he i), hpc, ?_⟩
    have hl := (wt_close (D_mem_A hm hp) hpr hqr (he i) hy).trans_lt
      (show 2 * dist (q (vec 1)) y < Real.sqrt δ by linarith)
    exact ((sq_lt_sq₀ (norm_nonneg _) hs.le).mpr hl).trans_eq (Real.sq_sqrt hδ.le)
  obtain ⟨p, hp⟩ := exists_maximal_of_nonempty_chains_bounded ub trans
  exact ⟨p.val, p.property.1, p.property.2.1, p.property.2.2,
    fun q hq hr hl he => hp ⟨q, hq, hr, hl⟩ he⟩

end Masa
end

/- A minimal projection carries a scalar value -/

section
open scoped Matrix.Norms.L2Operator
open OMA.S_mo_34692

namespace Masa

variable {a : Lift} {u : Frames} {d : Values}

theorem between_bound (ha : ∀ i, a.val i = spec (u i) (d i)) {t l r ε : ℝ} (he : 0 < ε)
    (hl : t - ε < l) (hr : r < t + ε) (hlr : l < r) :
    ‖(left a - (t : ℂ) • (1 : Op)) *
      (left (piece u (before d r)) - left (piece u (before d l)))‖ ≤ ε := by
  rw [← left_one, ← left_smul, ← left_sub, ← left_sub, ← left_mul]
  apply left_le he.le
  intro i
  change ‖(a.val i - (t : ℂ) • (1 : Mat (dim i))) *
    (band (u i) (before d r i) - band (u i) (before d l i))‖ ≤ ε
  rw [ha, ← spec_const (u i) t, band, band, spec_sub, spec_sub, spec_mul, spec_norm,
    pi_norm_le_iff_of_nonneg he.le]
  intro j
  simp only [before, Finset.mem_filter, Finset.mem_univ, true_and, Real.norm_eq_abs]
  by_cases h : d i j ≤ l
  · simp [h, h.trans hlr.le, he.le]
  by_cases h' : d i j ≤ r
  · simp only [h, h', if_true, if_false, sub_zero, mul_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [h, h', he.le]

theorem extreme_cuts {R : ℝ} (h : ∀ i j, d i j ∈ Set.Icc (-R) R) {t : ℝ} (u : Frames) :
    (R ≤ t → left (piece u (before d t)) = 1) ∧
    (t < -R → left (piece u (before d t)) = 0) := by
  constructor
  · intro ht
    have hp : piece u (before d t) = 1 := by
      apply Subtype.ext
      funext i
      change band (u i) (before d t i) = 1
      have hh (j) : d i j ≤ t := (h i j).2.trans ht
      simp [band, before, hh, spec]
    rw [hp, left_one]
  · intro ht
    have hp : piece u (before d t) = 0 := by
      apply Subtype.ext
      funext i
      change band (u i) (before d t i) = 0
      have hh (j) : ¬ d i j ≤ t := (ht.trans_le (h i j).1).not_ge
      simp [band, before, hh, spec]
    rw [hp]
    simpa only [sub_self] using left_sub 1 1

theorem atom_scalar {C : Sub} (hm : isMaximalAbelian B C) {x p : Op}
    (hx : x ∈ D C) (hsa : IsSelfAdjoint x) (hp : p ∈ D C) (hpr : IsStarProjection p)
    (hne : p ≠ 0)
    (hmin : ∀ q ∈ D C, IsStarProjection q → q * p = q → q = 0 ∨ q = p) :
    ∃ t : ℝ, x * p = (t : ℂ) • p := by
  obtain ⟨a, u, d, rfl, ha⟩ := spectral_lift (D_mem_A hm hx) hsa
  let F := fun t => left (piece u (before d t))
  let S := {t | ContinuousAt (law u d) t ∧ F t * p = p}
  obtain ⟨R, hR⟩ := spec_bound ha
  have hn : S.Nonempty := by
    obtain ⟨t, ht, hc⟩ := regular_between u d (lt_add_one R)
    exact ⟨t, hc, by rw [show F t = 1 from (extreme_cuts hR u).1 ht.1.le, one_mul]⟩
  have hb : BddBelow S := by
    refine ⟨-R, fun t ht => le_of_not_gt fun hlt => hne ?_⟩
    exact ht.2.symm.trans (by rw [show F t = 0 from (extreme_cuts hR u).2 hlt, zero_mul])
  let t := sInf S
  refine ⟨t, sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))⟩
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨l, hl, hcl⟩ := regular_between u d (sub_lt_self t he)
  obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right t he)
  have hlD : F l ∈ D C := cut_D hm ha hx hcl
  have hl0 : F l * p = 0 := by
    refine (hmin _ (mul_mem hlD hp) ((piece_proj _ _).mul hpr (D_abelian hm hlD hp))
      (by rw [mul_assoc, hpr.isIdempotentElem.eq])).resolve_right ?_
    exact fun h => hl.2.not_ge (csInf_le hb (show l ∈ S from ⟨hcl, h⟩))
  have hr1 : F r * p = p := hr.2
  have hlr : l < r := hl.2.trans_le (csInf_le hb hr)
  have hh := between_bound ha he hl.1 hrt hlr
  have heq : left a * p - (t : ℂ) • p =
      ((left a - (t : ℂ) • (1 : Op)) * (F r - F l)) * p := by
    rw [mul_assoc, sub_mul (F r), hr1, hl0, sub_zero, sub_mul, smul_mul_assoc, one_mul]
  rw [heq, zero_add]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (proj_bound (D_mem_A hm hp) hpr)).trans hh)

end Masa
end

/- Extending the covering bound to the identity -/

section
open OMA.S_mo_34692

namespace Masa

theorem cheap_piece {C : Sub} (hm : isMaximalAbelian B C) {x p : Op}
    (hx : x ∈ D C) (hsa : IsSelfAdjoint x) (hp : p ∈ D C) (hpr : IsStarProjection p)
    (hne : p ≠ 0) {k : ℝ} (hk : 0 < k) :
    ∃ q ∈ D C, IsStarProjection q ∧ q ≠ 0 ∧ q * p = q ∧ Cheap x q k := by
  let S := {s : ℝ | ∃ q ∈ D C, IsStarProjection q ∧ q ≠ 0 ∧ q * p = q ∧ wt q = s}
  have hn : S.Nonempty := ⟨_, p, hp, hpr, hne, hpr.isIdempotentElem.eq, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, _, _, _, _, rfl⟩
    exact wt_nn q
  obtain ⟨_, ⟨q, hq, hqr, hqn, he, rfl⟩, hw⟩ :=
    exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf S) (show 0 < k / 3 by positivity))
  by_cases h : ∀ z ∈ D C, IsStarProjection z → z * q = z → z = 0 ∨ z = q
  · obtain ⟨t, ht⟩ := atom_scalar hm hx hsa hq hqr hqn h
    refine ⟨q, hq, hqr, hqn, he, cheap_mem hk ?_⟩
    rw [ht]
    exact B.smul_mem _ (projection_D hm hq hqr)
  push Not at h
  obtain ⟨z, hz, hzr, hze, hzn, hzq⟩ := h
  have hep : z * p = z := by rw [← hze, mul_assoc, he]
  have hl := csInf_le hb (show wt z ∈ S from ⟨z, hz, hzr, hzn, hep, rfl⟩)
  have hdiff := hzr.sub_of_mul_eq_left hqr hze
  refine ⟨q - z, sub_mem hq hz, hdiff, sub_ne_zero.mpr (Ne.symm hzq),
    by rw [sub_mul, he, hep], cheap_small hm hx (sub_mem hq hz) hdiff hk ?_⟩
  rw [wt_sub hzr hqr hze]
  linarith

theorem cheap_all {C : Sub} (hm : isMaximalAbelian B C) {x : Op} (hx : x ∈ D C)
    (hsa : IsSelfAdjoint x) {k : ℝ} (hk : 0 < k) : Cheap x 1 k := by
  obtain ⟨p, hp, hpr, hpc, hmax⟩ := maximal_cheap hm hx hk
  by_cases he : 1 - p = 0
  · rwa [sub_eq_zero.mp he]
  obtain ⟨q, hq, hqr, hqn, hqp, hqc⟩ :=
    cheap_piece hm hx hsa (sub_mem (one_mem _) hp) hpr.one_sub he hk
  have hz : q * p = 0 := by
    rw [mul_sub, mul_one] at hqp
    exact sub_eq_self.mp hqp
  have hzero := (D_abelian hm hp hq).eq.trans hz
  have hh := hmax _ (add_mem hp hq) (ortho_add hpr hqr hzero)
    (hpc.add hqc hpr hqr hzero) (by rw [add_mul, hz, add_zero, hpr.isIdempotentElem.eq])
  rw [mul_add, hzero, add_zero, hpr.isIdempotentElem.eq] at hh
  exact (hqn (left_eq_add.mp hh)).elim

theorem selfadjoint_in_B (C : Sub) (hm : isMaximalAbelian B C) (x : Op)
    (hx : x ∈ D C) (hsa : IsSelfAdjoint x) : x ∈ B := by
  obtain ⟨a, rfl⟩ := D_mem_A hm hx
  apply (left_B a).mpr
  intro s hs
  have hn := wt_nn 1
  have hk : 0 < s / (wt 1 + 1) := by positivity
  have hlt : s / (wt 1 + 1) * wt 1 < s := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨b, hb, hc⟩ := cheap_all hm hx hsa hk _ hlt
  rw [mul_one] at hb
  have ha := hc.congr ((left_eq _ _).mp hb.symm)
  simpa only [one_mul] using ha 1 one_pos

theorem closed_masas : ClosedMasas := finish selfadjoint_in_B

end Masa
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_34692.main) :=
  Masa.reduce_to_masas Masa.closed_masas
