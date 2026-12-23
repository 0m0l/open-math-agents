import OMAStatements.S_mo_439122
import Mathlib

open Filter Topology BigOperators
open scoped ENNReal
open OMA.S_mo_439122

namespace OMA_Helpers

noncomputable section

abbrev Seq (p : ℝ≥0∞) := lp (fun _ : ℕ ↦ ℂ) p

universe v

abbrev Space := ULift.{v} (Seq 4 × Seq 2)

instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def basis (p : ℝ≥0∞) (n : ℕ) : Seq p := lp.single p n 1

def x (n : ℕ) : Space.{v} := ULift.up (basis 4 n, 0)
def y (n : ℕ) : Space.{v} := ULift.up (0, basis 2 n)

def coord {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) : Dual (Seq p) :=
  (show Seq p →ₗ[ℂ] ℂ from
    { toFun := fun v ↦ v n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).mkContinuous 1 fun v ↦ by
    change ‖v n‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using lp.norm_apply_le_norm
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' v n

@[simp] lemma coord_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (n : ℕ) (v : Seq p) :
    coord n v = v n := rfl

def down : Space.{v} →L[ℂ] Seq 4 × Seq 2 :=
  (LinearIsometryEquiv.ulift ℂ (Seq 4 × Seq 2)).toLinearIsometry.toContinuousLinearMap

def leftProj : Space.{v} →L[ℂ] Seq 4 :=
  (ContinuousLinearMap.fst ℂ (Seq 4) (Seq 2)).comp down

def rightProj : Space.{v} →L[ℂ] Seq 2 :=
  (ContinuousLinearMap.snd ℂ (Seq 4) (Seq 2)).comp down

lemma leftProj_norm : ‖leftProj.{v}‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  change ‖w.down.1‖ ≤ 1 * ‖w‖
  simpa only [one_mul, ULift.norm_down] using norm_fst_le w.down

lemma rightProj_norm : ‖rightProj.{v}‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  change ‖w.down.2‖ ≤ 1 * ‖w‖
  simpa only [one_mul, ULift.norm_down] using norm_snd_le w.down

def f (n : ℕ) : Dual Space.{v} := (coord n).comp rightProj
def h (n : ℕ) : Dual Space.{v} := (coord n).comp leftProj

@[simp] lemma f_apply (n : ℕ) (w : Space.{v}) : f n w = w.down.2 n := rfl
@[simp] lemma h_apply (n : ℕ) (w : Space.{v}) : h n w = w.down.1 n := rfl

@[simp] lemma fx (n : ℕ) : f n (y.{v} n) = 1 := by simp [y, basis]
@[simp] lemma hx (n : ℕ) : h n (x.{v} n) = 1 := by simp [x, basis]

lemma norm_y (n : ℕ) : ‖y.{v} n‖ = 1 := by
  simp [y, ULift.norm_up, basis, Prod.norm_def, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

lemma norm_h (n : ℕ) : ‖h.{v} n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [h_apply, one_mul] using
    (lp.norm_apply_le_norm (by norm_num : (4 : ℝ≥0∞) ≠ 0) v.down.1 n).trans
      ((norm_fst_le v.down).trans_eq (ULift.norm_down v))

lemma sum_basis_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i • basis p i‖ ≤ (s.card : ℝ) ^ (1 / p.toReal) := by
  have heq : (∑ i ∈ s, a i • basis p i) = ∑ i ∈ s, lp.single p i (a i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [basis, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [heq, ← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp,
    lp.norm_sum_single hp, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne',
    Real.rpow_one]
  calc
    ∑ i ∈ s, ‖a i‖ ^ p.toReal ≤ ∑ _i ∈ s, (1 : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ by
        simpa using Real.rpow_le_rpow (norm_nonneg _) (ha i hi) hp.le
    _ = _ := by simp

lemma coord_sum_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ}
    (hpq : p.toReal.HolderConjugate q) (s : Finset ℕ) (a : ℕ → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (v : Seq p) :
    ‖∑ i ∈ s, a i * v i‖ ≤ ‖v‖ * (s.card : ℝ) ^ (1 / q) := by
  have hs : ∑ i ∈ s, ‖a i‖ ^ q ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i hi ↦ by
        simpa using Real.rpow_le_rpow (norm_nonneg _) (ha i hi) hpq.symm.nonneg
      _ = _ := by simp
  calc
    _ ≤ ∑ i ∈ s, ‖v i‖ * ‖a i‖ := by
      simpa only [norm_mul, mul_comm] using norm_sum_le s (fun i ↦ a i * v i)
    _ ≤ (∑ i ∈ s, ‖v i‖ ^ p.toReal) ^ (1 / p.toReal) *
        (∑ i ∈ s, ‖a i‖ ^ q) ^ (1 / q) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg s hpq (fun _ _ ↦ norm_nonneg _)
        (fun _ _ ↦ norm_nonneg _)
    _ ≤ (‖v‖ ^ p.toReal) ^ (1 / p.toReal) * (s.card : ℝ) ^ (1 / q) := by
      have hq := hpq.symm.pos
      gcongr
      exact lp.sum_rpow_le_norm_rpow hpq.pos v s
    _ = _ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hpq.pos.ne', Real.rpow_one]

lemma card_rpow {s : Finset ℕ} {m : ℕ} (hs : s.card = m ^ 4) (r : ℝ) :
    (s.card : ℝ) ^ r = (m : ℝ) ^ (4 * r) := by
  rw [hs, Nat.cast_pow]
  exact (Real.rpow_natCast_mul (Nat.cast_nonneg m) 4 r).symm

lemma sum_x (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    {m : ℕ} (hs : s.card = m ^ 4) :
    ‖∑ i ∈ s, a i • x.{v} i‖ ≤ (m : ℝ) := by
  change ‖down (∑ i ∈ s, a i • x.{v} i)‖ ≤ _
  have heq : down (∑ i ∈ s, a i • x.{v} i) = (∑ i ∈ s, a i • basis 4 i, 0) := by
    simp only [map_sum, map_smul]
    change (∑ i ∈ s, a i • (x.{v} i).down) = _
    ext : 1 <;> simp [x, Prod.fst_sum, Prod.snd_sum]
  rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  refine (sum_basis_le (by norm_num) s a ha).trans_eq ?_
  rw [card_rpow hs]
  norm_num

lemma sum_y (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    {m : ℕ} (hs : s.card = m ^ 4) :
    ‖∑ i ∈ s, a i • y.{v} i‖ ≤ (m : ℝ) ^ 2 := by
  change ‖down (∑ i ∈ s, a i • y.{v} i)‖ ≤ _
  have heq : down (∑ i ∈ s, a i • y.{v} i) = (0, ∑ i ∈ s, a i • basis 2 i) := by
    simp only [map_sum, map_smul]
    change (∑ i ∈ s, a i • (y.{v} i).down) = _
    ext : 1 <;> simp [y, Prod.fst_sum, Prod.snd_sum]
  rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine (sum_basis_le (by norm_num) s a ha).trans_eq ?_
  rw [card_rpow hs]
  norm_num [Real.rpow_two]

lemma sum_coord {q : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpq : p.toReal.HolderConjugate q) (P : Space.{v} →L[ℂ] Seq p) (hP : ‖P‖ ≤ 1)
    (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ s, a i • (coord i).comp P‖ ≤ (s.card : ℝ) ^ (1 / q) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, coord_apply, smul_eq_mul]
  rw [mul_comm]
  exact (coord_sum_bound hpq s a ha (P v)).trans
    (mul_le_mul_of_nonneg_right (P.le_of_opNorm_le hP v |>.trans_eq (one_mul _))
      (by positivity))

lemma sum_f (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    {m : ℕ} (hs : s.card = m ^ 4) :
    ‖∑ i ∈ s, a i • f.{v} i‖ ≤ (m : ℝ) ^ 2 := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  refine (sum_coord hpq rightProj.{v} rightProj_norm s a ha).trans_eq ?_
  rw [card_rpow hs]
  norm_num [Real.rpow_two]

lemma sum_h (s : Finset ℕ) (a : ℕ → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    {m : ℕ} (hs : s.card = m ^ 4) :
    ‖∑ i ∈ s, a i • h.{v} i‖ ≤ (m : ℝ) ^ 3 := by
  have hpq : (4 : ℝ≥0∞).toReal.HolderConjugate (4 / 3) := by
    rw [Real.holderConjugate_iff]
    norm_num
  refine (sum_coord hpq leftProj.{v} leftProj_norm s a ha).trans_eq ?_
  rw [card_rpow hs]
  rw [show (4 : ℝ) * (1 / (4 / 3)) = (3 : ℝ) by norm_num]
  exact Real.rpow_natCast _ 3

lemma normalized (z : ℂ) : ‖star z / (‖z‖ : ℂ)‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp [Complex.norm_real, div_self hn]

lemma normalized_mul (z : ℂ) : star z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    apply (div_mul_eq_mul_div (star z) (‖z‖ : ℂ) z).trans
    apply (div_eq_iff hn).2
    rw [mul_comm (star z) z]
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj']
    ring

lemma scalar_null (v : ℕ → ℂ) (C : ℝ)
    (H : ∀ (m : ℕ), 0 < m → ∀ (s : Finset ℕ), s.card = m ^ 4 →
      ∀ a : ℕ → ℂ, (∀ i ∈ s, ‖a i‖ ≤ 1) →
        ‖∑ i ∈ s, a i * v i‖ ≤ C * (m : ℝ) ^ 3) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right, ← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
  by_contra hb
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (C / ε))
  have hmpos : (0 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hbig : C < ε * m := by
    have := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hm)
    linarith
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hb (m ^ 4)
  have hlo : (m : ℝ) ^ 4 * ε ≤ ∑ i ∈ s, ‖v i‖ := by
    rw [← Nat.cast_pow, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    exact le_of_not_gt (hs hi)
  have hhi := H m (by exact_mod_cast hmpos) s hcard (fun i ↦ star (v i) / (‖v i‖ : ℂ))
    (fun i _ ↦ normalized (v i))
  have heq : ‖∑ i ∈ s, star (v i) / (‖v i‖ : ℂ) * v i‖ = ∑ i ∈ s, ‖v i‖ := by
    simp only [normalized_mul, ← Complex.ofReal_sum, Complex.norm_real]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [heq] at hhi
  have hh := mul_lt_mul_of_pos_right hbig (pow_pos hmpos 3)
  linarith only [hlo.trans hhi, show (m : ℝ) ^ 4 * ε > C * (m : ℝ) ^ 3 by
    simpa only [show (m : ℝ) ^ 4 * ε = ε * m * (m : ℝ) ^ 3 by ring] using hh]

lemma weak_y (φ : Dual Space.{v}) : Tendsto (fun n ↦ φ (y n)) atTop (𝓝 0) := by
  apply scalar_null _ ‖φ‖
  intro m hm s hs a ha
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    ‖∑ i ∈ s, a i * φ (y i)‖ = ‖φ (∑ i ∈ s, a i • y i)‖ := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ‖φ‖ * ‖∑ i ∈ s, a i • y i‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (m : ℝ) ^ 3 := by
      gcongr
      exact (sum_y s a ha hs).trans (pow_le_pow_right₀ hm' (by norm_num))

lemma weak_h (φ : Dual (Dual Space.{v})) : Tendsto (fun n ↦ φ (h n)) atTop (𝓝 0) := by
  apply scalar_null _ ‖φ‖
  intro m hm s hs a ha
  calc
    ‖∑ i ∈ s, a i * φ (h i)‖ = ‖φ (∑ i ∈ s, a i • h i)‖ := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ‖φ‖ * ‖∑ i ∈ s, a i • h i‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (m : ℝ) ^ 3 := by gcongr; exact sum_h s a ha hs

def sign {ι : Type*} (r : ι → Bool) (i : ι) : ℂ := if r i then 1 else -1

@[simp] lemma norm_sign {ι : Type*} (r : ι → Bool) (i : ι) : ‖sign r i‖ = 1 := by
  simp [sign, apply_ite]

lemma sum_sign_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∑ r : ι → Bool, sign r i * sign r j =
      if i = j then (Fintype.card (ι → Bool) : ℂ) else 0 := by
  split_ifs with hij
  · subst j
    calc
      _ = ∑ _r : ι → Bool, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : r i <;> simp [sign, hr]
      _ = _ := by simp
  · let τ (r : ι → Bool) (k : ι) := if k = i then !(r k) else r k
    have hτ : Function.Involutive τ := by
      intro r
      funext k
      by_cases hk : k = i <;> simp [τ, hk]
    have hneg (r : ι → Bool) :
        sign (τ r) i * sign (τ r) j = -(sign r i * sign r j) := by
      cases hi : r i <;> cases hj : r j <;> simp [sign, τ, hi, hj, Ne.symm hij]
    have he := hτ.bijective.sum_comp (fun r ↦ sign r i * sign r j)
    simp only [hneg, Finset.sum_neg_distrib] at he
    linear_combination -he / 2

lemma diagonal_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℂ) (C : ℝ)
    (H : ∀ r : ι → Bool, ‖∑ i, ∑ j, sign r i * sign r j * M i j‖ ≤ C) :
    ‖∑ i, M i i‖ ≤ C := by
  have he : (∑ r : ι → Bool, ∑ i, ∑ j, sign r i * sign r j * M i j) =
      (Fintype.card (ι → Bool) : ℂ) * ∑ i, M i i := by
    calc
      _ = ∑ i, ∑ j, (∑ r : ι → Bool, sign r i * sign r j) * M i j := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · simp [sum_sign_mul]
        · intro j _ hj
          simp [sum_sign_mul, Ne.symm hj]
        · simp
  have hineq := (norm_sum_le Finset.univ
    (fun r : ι → Bool ↦ ∑ i, ∑ j, sign r i * sign r j * M i j)).trans
    (Finset.sum_le_sum (fun r _ ↦ H r))
  rw [he, norm_mul] at hineq
  simp only [Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hineq
  exact le_of_mul_le_mul_left hineq (by exact_mod_cast Fintype.card_pos (α := ι → Bool))

def signOn (s : Finset ℕ) (r : s → Bool) (i : ℕ) : ℂ :=
  if hi : i ∈ s then sign r ⟨i, hi⟩ else 1

@[simp] lemma signOn_of_mem (s : Finset ℕ) (r : s → Bool) {i : ℕ} (hi : i ∈ s) :
    signOn s r i = sign r ⟨i, hi⟩ := dif_pos hi

@[simp] lemma norm_signOn (s : Finset ℕ) (r : s → Bool) (i : ℕ) :
    ‖signOn s r i‖ = 1 := by
  unfold signOn
  split <;> simp

def elementary (v : Space.{v}) (F : Dual Space.{v}) : predual Space.{v} :=
  ⟨elementaryEval v F, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, F, rfl⟩)⟩

def tensor : Space.{v} →ₗ[ℂ] Dual Space.{v} →ₗ[ℂ] predual Space.{v} := by
  refine LinearMap.mk₂ ℂ elementary ?_ ?_ ?_ ?_
  · intro v w F
    apply Subtype.ext
    ext L : 1
    change L F (v + w) = L F v + L F w
    exact map_add (L F) v w
  · intro c v F
    apply Subtype.ext
    ext L : 1
    change L F (c • v) = c • L F v
    exact map_smul (L F) c v
  · intro v F G
    apply Subtype.ext
    ext L : 1
    change L (F + G) v = L F v + L G v
    simp only [map_add, add_apply]
  · intro c v F
    apply Subtype.ext
    ext L : 1
    change L (c • F) v = c • L F v
    simp only [map_smul, smul_apply]

lemma tensor_bound (v : Space.{v}) (F : Dual Space.{v}) : ‖tensor v F‖ ≤ ‖v‖ * ‖F‖ := by
  change ‖elementaryEval v F‖ ≤ ‖v‖ * ‖F‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L ↦ ?_
  change ‖L F v‖ ≤ ‖v‖ * ‖F‖ * ‖L‖
  calc
    ‖L F v‖ ≤ ‖L F‖ * ‖v‖ := (L F).le_opNorm v
    _ ≤ (‖L‖ * ‖F‖) * ‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm F) (norm_nonneg _)
    _ = _ := by ring

def u (n : ℕ) : predual Space.{v} := tensor (x n) (f n)

lemma sum_on {A : Type*} [AddCommMonoid A] (s : Finset ℕ) (k : ℕ → A) :
    (∑ i : s, k i) = ∑ i ∈ s, k i := by
  rw [Finset.univ_eq_attach, Finset.sum_attach]

set_option maxHeartbeats 800000 in
lemma weak_u (φ : Dual (predual Space.{v})) : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0) := by
  apply scalar_null _ ‖φ‖
  intro m hm s hs a ha
  let B := tensor.compr₂ φ.toLinearMap
  have B_bound (v : Space.{v}) (F : Dual Space.{v}) : ‖B v F‖ ≤ ‖φ‖ * (‖v‖ * ‖F‖) :=
    (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (tensor_bound v F) (norm_nonneg _))
  let M (i j : s) := a i * B (x i) (f j)
  rw [← sum_on s (fun i ↦ a i * φ (u i))]
  change ‖∑ i, M i i‖ ≤ ‖φ‖ * (m : ℝ) ^ 3
  apply diagonal_bound
  intro r
  let b (i : ℕ) := signOn s r i * a i
  have hb (i : ℕ) (hi : i ∈ s) : ‖b i‖ ≤ 1 := by
    simpa [b, norm_mul] using ha i hi
  have hx' : (∑ i : s, (sign r i * a i) • x i) = ∑ i ∈ s, b i • x i := by
    rw [← sum_on s (fun i ↦ b i • x i)]
    simp [b]
  have hf' : (∑ i : s, sign r i • f i) = ∑ i ∈ s, signOn s r i • f i := by
    rw [← sum_on s (fun i ↦ signOn s r i • f i)]
    simp
  have he : B (∑ i : s, (sign r i * a i) • x i) (∑ j : s, sign r j • f j) =
      ∑ i : s, ∑ j : s, sign r i * sign r j * M i j := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [M]
    ring
  rw [← he, hx', hf']
  calc
    _ ≤ ‖φ‖ * (‖∑ i ∈ s, b i • x i‖ * ‖∑ j ∈ s, signOn s r j • f j‖) := B_bound _ _
    _ ≤ ‖φ‖ * ((m : ℝ) * (m : ℝ) ^ 2) := by
      gcongr
      · exact sum_x s b hb hs
      · exact sum_f s _ (fun j _ ↦ (norm_signOn s r j).le) hs
    _ = _ := by ring

def T (n : ℕ) : Operators Space.{v} :=
  (ContinuousLinearMap.apply ℂ ℂ (y n)).smulRight (h n)

lemma T_bound (n : ℕ) : ‖T n‖ ≤ 1 := by
  rw [T, ContinuousLinearMap.norm_smulRight_apply]
  have he : ‖ContinuousLinearMap.apply ℂ ℂ (y n)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    simpa only [ContinuousLinearMap.apply_apply, norm_y, mul_one, one_mul] using F.le_opNorm (y n)
  exact mul_le_one₀ he (norm_nonneg _) (norm_h n)

lemma strong_T (F : Dual Space.{v}) : Tendsto (fun n ↦ T n F) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n ↦ ‖F (y n)‖)
  · intro n
    change ‖F (y n) • h n‖ ≤ _
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_h n)
  · exact tendsto_zero_iff_norm_tendsto_zero.mp (weak_y F)

lemma strong_comp_T (G : Dual (Dual Space.{v})) : Tendsto (fun n ↦ G.comp (T n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (f := fun n ↦ G.comp (T n)) (a := fun n ↦ ‖G (h n)‖)
  · intro n
    have he : G.comp (T n) = (ContinuousLinearMap.apply ℂ ℂ (y n)).smulRight (G (h n)) := by
      ext F : 1
      change G (F (y n) • h n) = F (y n) • G (h n)
      exact map_smul G _ _
    rw [he, ContinuousLinearMap.norm_smulRight_apply]
    have hn : ‖ContinuousLinearMap.apply ℂ ℂ (y n)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro F
      simpa only [ContinuousLinearMap.apply_apply, norm_y, mul_one, one_mul] using F.le_opNorm (y n)
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  · exact tendsto_zero_iff_norm_tendsto_zero.mp (weak_h G)

lemma pairing (n : ℕ) : (u.{v} n : Dual (Operators Space.{v})) (T n) = 1 := by
  change (f.{v} n (y n) • h.{v} n) (x n) = 1
  rw [fx, one_smul, hx]

end

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439122.main) := by
  intro H
  open OMA_Helpers in
  have ht := H Space u T weak_u ⟨1, T_bound⟩ strong_T strong_comp_T
  have hzero : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 0) := by
    simpa only [OMA_Helpers.pairing] using ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hzero)
