import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R2
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #188847 by irreg.

-- Step Erdos1154.erdos_1154.parts.i.R2.H1: additive subgroups of R of every Hausdorff dimension
-- (Erdos-Volkmann). For 0 < s < 1: G = sums of c_i / 2^(i^2) with |c_i| <= C * 2^(f_i),
-- f_i = floor(s(2i-3)); covering bound from above, Holder map onto [0,1) from below.

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace EV

noncomputable def fd (s : ℝ) (i : ℕ) : ℕ := ⌊s * (2 * (i : ℝ) - 3)⌋₊

lemma fd_le (s : ℝ) (hs0 : 0 < s) (i : ℕ) : (fd s i : ℝ) ≤ 2 * s * i := by
  unfold fd
  rcases le_or_gt 0 (s * (2 * (i : ℝ) - 3)) with h | h
  · have := Nat.floor_le h
    nlinarith
  · rw [Nat.floor_eq_zero.2 (by linarith)]
    simp only [Nat.cast_zero]
    positivity

lemma fd_le_two (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (i : ℕ) : fd s i ≤ 2 * i := by
  have h := fd_le s hs0 i
  have h2 : (fd s i : ℝ) ≤ 2 * i := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  exact_mod_cast h2

lemma fd_le_four (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (i : ℕ) (hi : 2 ≤ i) :
    fd s i + 4 ≤ 2 * i := by
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : (fd s i : ℝ) ≤ s * (2 * (i : ℝ) - 3) := Nat.floor_le (by nlinarith)
  have h2 : s * (2 * (i : ℝ) - 3) < 2 * i - 3 := by nlinarith
  have h3 : (fd s i : ℝ) + 4 < 2 * i + 1 := by linarith
  have h4 : fd s i + 4 < 2 * i + 1 := by exact_mod_cast h3
  omega

lemma fd_ge (s : ℝ) (i : ℕ) : s * (2 * (i : ℝ) - 3) - 1 ≤ (fd s i : ℝ) := by
  unfold fd
  have := Nat.lt_floor_add_one (s * (2 * (i : ℝ) - 3))
  linarith

lemma tail_bound {u : ℕ → ℝ} {a K : ℝ} (hu : HasSum u a) (hb : ∀ j, |u j| ≤ K * (1 / 2) ^ j) :
    |a| ≤ 2 * K := by
  have hg : HasSum (fun j => K * (1 / 2 : ℝ) ^ j) (K * 2) := hasSum_geometric_two.mul_left K
  have := hu.norm_le_of_bounded hg (fun j => by simpa [Real.norm_eq_abs] using hb j)
  simpa [Real.norm_eq_abs, mul_comm] using this

/-- the pieces of the subgroup -/
def Gs (s : ℝ) (C : ℕ) : Set ℝ :=
  {x | ∃ c : ℕ → ℤ, (∀ i, |c i| ≤ ((C : ℤ) + 1) * 2 ^ (fd s i)) ∧
    HasSum (fun i => (c i : ℝ) / 2 ^ (i ^ 2)) x}

def Gsub (s : ℝ) : AddSubgroup ℝ where
  carrier := ⋃ C, Gs s C
  zero_mem' := by
    refine mem_iUnion.2 ⟨0, fun _ => 0, fun i => by positivity, ?_⟩
    simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  add_mem' := by
    intro a b ha hb
    obtain ⟨C, c, hc, hca⟩ := mem_iUnion.1 ha
    obtain ⟨D, d, hd, hdb⟩ := mem_iUnion.1 hb
    refine mem_iUnion.2 ⟨C + D + 1, fun i => c i + d i, fun i => ?_, ?_⟩
    · have h1 := hc i
      have h2 := hd i
      calc |c i + d i| ≤ |c i| + |d i| := abs_add_le _ _
        _ ≤ ((C : ℤ) + 1) * 2 ^ (fd s i) + ((D : ℤ) + 1) * 2 ^ (fd s i) := add_le_add h1 h2
        _ = (((C + D + 1 : ℕ) : ℤ) + 1) * 2 ^ (fd s i) := by push_cast; ring
    · have h2 : (fun i => ((c i + d i : ℤ) : ℝ) / 2 ^ (i ^ 2)) =
          fun i => (c i : ℝ) / 2 ^ (i ^ 2) + (d i : ℝ) / 2 ^ (i ^ 2) := by
        funext i
        push_cast
        ring
      rw [h2]
      exact hca.add hdb
  neg_mem' := by
    intro a ha
    obtain ⟨C, c, hc, hca⟩ := mem_iUnion.1 ha
    refine mem_iUnion.2 ⟨C, fun i => -c i, fun i => by rw [abs_neg]; exact hc i, ?_⟩
    have h2 : (fun i => ((-c i : ℤ) : ℝ) / 2 ^ (i ^ 2)) = fun i => -((c i : ℝ) / 2 ^ (i ^ 2)) := by
      funext i
      push_cast
      ring
    rw [h2]
    exact hca.neg


noncomputable def δ (C n : ℕ) : ℝ := 2 * (((C : ℝ) + 1) * 2 ^ (2 * n) / 2 ^ (n ^ 2))

noncomputable def ctr (n : ℕ) (c : Fin n → ℤ) : ℝ := ∑ i : Fin n, (c i : ℝ) / 2 ^ ((i : ℕ) ^ 2)

lemma term_bound (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (n j : ℕ) (hn : 1 ≤ n) (C : ℕ) (z : ℤ)
    (hz : |z| ≤ ((C : ℤ) + 1) * 2 ^ (fd s (j + n))) :
    |(z : ℝ) / 2 ^ ((j + n) ^ 2)| ≤ (((C : ℝ) + 1) * 2 ^ (2 * n) / 2 ^ (n ^ 2)) * (1 / 2) ^ j := by
  have hz' : |(z : ℝ)| ≤ ((C : ℝ) + 1) * 2 ^ (fd s (j + n)) := by exact_mod_cast hz
  have he : fd s (j + n) + (n ^ 2 + j) ≤ 2 * n + (j + n) ^ 2 := by
    have := fd_le_two s hs0 hs1 (j + n)
    nlinarith [Nat.le_mul_self j, Nat.mul_le_mul_left j hn]
  have hpow : (2 : ℝ) ^ (fd s (j + n)) * (2 ^ (n ^ 2) * 2 ^ j) ≤ 2 ^ (2 * n) * 2 ^ ((j + n) ^ 2) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((j + n) ^ 2)), div_le_iff₀ (by positivity)]
  have heq : (((C : ℝ) + 1) * 2 ^ (2 * n) / 2 ^ (n ^ 2)) * (1 / 2) ^ j * 2 ^ ((j + n) ^ 2) =
      ((C : ℝ) + 1) * (2 ^ (2 * n) * 2 ^ ((j + n) ^ 2)) / (2 ^ (n ^ 2) * 2 ^ j) := by
    rw [one_div_pow]
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  calc |(z : ℝ)| * (2 ^ (n ^ 2) * 2 ^ j)
      ≤ ((C : ℝ) + 1) * 2 ^ (fd s (j + n)) * (2 ^ (n ^ 2) * 2 ^ j) :=
        mul_le_mul_of_nonneg_right hz' (by positivity)
    _ = ((C : ℝ) + 1) * (2 ^ (fd s (j + n)) * (2 ^ (n ^ 2) * 2 ^ j)) := by ring
    _ ≤ ((C : ℝ) + 1) * (2 ^ (2 * n) * 2 ^ ((j + n) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

lemma cover (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (C n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ∈ Gs s C) :
    ∃ c : Fin n → ℤ, c ∈ Fintype.piFinset (fun i : Fin n =>
        Finset.Icc (-(((C : ℤ) + 1) * 2 ^ (fd s i))) (((C : ℤ) + 1) * 2 ^ (fd s i))) ∧
      x ∈ Icc (ctr n c - δ C n) (ctr n c + δ C n) := by
  obtain ⟨c, hc, hsum⟩ := hx
  refine ⟨fun i => c i, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact abs_le.1 (hc i)
  · have h1 := (hasSum_nat_add_iff' n).2 hsum
    have h2 := tail_bound h1 (fun j => term_bound s hs0 hs1 n j hn C (c (j + n)) (hc (j + n)))
    have h3 : ctr n (fun i => c i) = ∑ i ∈ Finset.range n, (c i : ℝ) / 2 ^ (i ^ 2) := by
      unfold ctr
      exact Fin.sum_univ_eq_sum_range (fun i => (c i : ℝ) / 2 ^ (i ^ 2)) n
    rw [h3]
    have h4 := abs_le.1 h2
    unfold δ
    constructor <;> linarith [h4.1, h4.2]

lemma delta_tendsto (C : ℕ) : Tendsto (fun n => 2 * δ C n) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => 32 * ((C : ℝ) + 1) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (32 * ((C : ℝ) + 1))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
  · intro n
    unfold δ
    positivity
  · intro n
    unfold δ
    have hp : (2 : ℝ) ^ (2 * n) * 2 ^ n ≤ 2 ^ 3 * 2 ^ (n ^ 2) := by
      rw [← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      rcases Nat.lt_or_ge n 3 with h | h
      · interval_cases n <;> simp
      · nlinarith
    dsimp only
    rw [one_div_pow]
    rw [show 2 * (2 * (((C : ℝ) + 1) * 2 ^ (2 * n) / 2 ^ (n ^ 2))) =
      4 * ((C : ℝ) + 1) * (2 ^ (2 * n) / 2 ^ (n ^ 2)) by ring]
    rw [show 32 * ((C : ℝ) + 1) * (1 / 2 ^ n) = 4 * ((C : ℝ) + 1) * (2 ^ 3 / 2 ^ n) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact hp


lemma sum_fd_le (s : ℝ) (hs0 : 0 < s) (n : ℕ) :
    ((∑ i : Fin n, fd s i : ℕ) : ℝ) ≤ s * (n : ℝ) ^ 2 := by
  push_cast
  have h1 : ∑ i : Fin n, (fd s i : ℝ) ≤ ∑ i : Fin n, 2 * s * ((i : ℕ) : ℝ) :=
    Finset.sum_le_sum (fun i _ => fd_le s hs0 i)
  have h2 : ∑ i : Fin n, 2 * s * ((i : ℕ) : ℝ) = 2 * s * ∑ i ∈ Finset.range n, (i : ℝ) := by
    rw [← Finset.mul_sum]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n
  have h3 : (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    have := Finset.sum_range_id_mul_two n
    have hc : ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) * 2 = ((n * (n - 1) : ℕ) : ℝ) := by
      rw [← this]; push_cast; ring
    rw [Nat.cast_sum, Nat.cast_mul] at hc
    rw [hc]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · rw [Nat.cast_sub h]; simp
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

lemma card_bound (s : ℝ) (hs0 : 0 < s) (C n : ℕ) :
    ((Fintype.piFinset (fun i : Fin n => Finset.Icc (-(((C : ℤ) + 1) * 2 ^ (fd s i)))
      (((C : ℤ) + 1) * 2 ^ (fd s i)))).card : ℝ) ≤
      (2 : ℝ) ^ ((((4 * C + 4) * n : ℕ) : ℝ) + s * (n : ℝ) ^ 2) := by
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin n, (Finset.Icc (-(((C : ℤ) + 1) * 2 ^ (fd s i)))
      (((C : ℤ) + 1) * 2 ^ (fd s i))).card ≤ 2 ^ ((4 * C + 4) + fd s i) := by
    intro i
    rw [Int.card_Icc]
    have hm : 4 * C + 4 < 2 ^ (4 * C + 4) := Nat.lt_two_pow_self
    rw [pow_add]
    have : (((C : ℤ) + 1) * 2 ^ (fd s i) + 1 - -(((C : ℤ) + 1) * 2 ^ (fd s i))) =
        ((2 * (C + 1) * 2 ^ (fd s i) + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
    have h2 : 1 ≤ 2 ^ (fd s i) := Nat.one_le_two_pow
    nlinarith
  have h2 : ∏ i : Fin n, (Finset.Icc (-(((C : ℤ) + 1) * 2 ^ (fd s i)))
      (((C : ℤ) + 1) * 2 ^ (fd s i))).card ≤ 2 ^ ((4 * C + 4) * n + ∑ i : Fin n, fd s i) := by
    calc _ ≤ ∏ i : Fin n, 2 ^ ((4 * C + 4) + fd s i) :=
          Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => h1 i)
      _ = 2 ^ ((4 * C + 4) * n + ∑ i : Fin n, fd s i) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n]
  have h3 : ((∏ i : Fin n, (Finset.Icc (-(((C : ℤ) + 1) * 2 ^ (fd s i)))
      (((C : ℤ) + 1) * 2 ^ (fd s i))).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (((4 * C + 4) * n + ∑ i : Fin n, fd s i : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast h2
  refine h3.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have := sum_fd_le s hs0 n
  push_cast at this ⊢
  linarith

lemma real_ineq (s t : ℝ) (hs0 : 0 < s) (hst : s < t) (ht1 : t ≤ 1) (C n : ℕ)
    (hn : ⌈(2 * ((4 * C + 4 : ℕ) : ℝ) + 2) / (t - s)⌉₊ + 1 ≤ n)
    (card : ℝ) (hcard0 : 0 ≤ card)
    (hcard : card ≤ (2 : ℝ) ^ ((((4 * C + 4) * n : ℕ) : ℝ) + s * (n : ℝ) ^ 2)) :
    card * (2 * δ C n) ^ t ≤ 1 := by
  set m0 : ℕ := 4 * C + 4 with hm0
  have ht0 : 0 ≤ t := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (Nat.le_add_left 1 _) hn)
  have hn2 : (2 * (m0 : ℝ) + 2) / (t - s) ≤ n := by
    have := Nat.le_ceil ((2 * (m0 : ℝ) + 2) / (t - s))
    have h' : ((⌈(2 * (m0 : ℝ) + 2) / (t - s)⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have hn3 : 2 * (m0 : ℝ) + 2 ≤ (t - s) * n := by
    rw [div_le_iff₀ (by linarith)] at hn2
    linarith
  have hm : (4 * ((C : ℝ) + 1)) ≤ 2 ^ m0 := by
    have : 4 * C + 4 < 2 ^ (4 * C + 4) := Nat.lt_two_pow_self
    have h' : ((4 * C + 4 : ℕ) : ℝ) ≤ ((2 ^ (4 * C + 4) : ℕ) : ℝ) := by exact_mod_cast this.le
    push_cast at h'
    linarith
  have hδ : 2 * δ C n ≤ (2 : ℝ) ^ ((m0 : ℝ) + 2 * n - (n : ℝ) ^ 2) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num)]
    have e1 : (2 : ℝ) ^ (m0 : ℝ) = 2 ^ m0 := Real.rpow_natCast 2 m0
    have e2 : (2 : ℝ) ^ (2 * (n : ℝ)) = 2 ^ (2 * n) := by
      rw [show 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have e3 : (2 : ℝ) ^ ((n : ℝ) ^ 2) = 2 ^ (n ^ 2) := by
      rw [show (n : ℝ) ^ 2 = ((n ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [e1, e2, e3]
    unfold δ
    have : 2 * (2 * (((C : ℝ) + 1) * 2 ^ (2 * n) / 2 ^ (n ^ 2))) =
      (4 * ((C : ℝ) + 1)) * 2 ^ (2 * n) / 2 ^ (n ^ 2) := by ring
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have hδ0 : 0 ≤ 2 * δ C n := by unfold δ; positivity
  have hpow : (2 * δ C n) ^ t ≤ (2 : ℝ) ^ (((m0 : ℝ) + 2 * n - (n : ℝ) ^ 2) * t) := by
    rw [Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow hδ0 hδ ht0
  calc card * (2 * δ C n) ^ t
      ≤ (2 : ℝ) ^ ((((4 * C + 4) * n : ℕ) : ℝ) + s * (n : ℝ) ^ 2) *
          (2 : ℝ) ^ (((m0 : ℝ) + 2 * n - (n : ℝ) ^ 2) * t) :=
        mul_le_mul hcard hpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((((4 * C + 4) * n : ℕ) : ℝ) + s * (n : ℝ) ^ 2 +
          ((m0 : ℝ) + 2 * n - (n : ℝ) ^ 2) * t) := by
        rw [← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ (0 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        have hm0' : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
        have k1 : (2 * (m0 : ℝ) + 2) * n ≤ (t - s) * n * n :=
          mul_le_mul_of_nonneg_right hn3 (by linarith)
        have k2 : (m0 : ℝ) * t ≤ m0 := by nlinarith
        have k3 : 2 * (n : ℝ) * t ≤ 2 * n := by nlinarith
        have k4 : (m0 : ℝ) ≤ m0 * n := by nlinarith
        rw [hm0] at k1 k2 k4
        push_cast at k1 k2 k4
        nlinarith
    _ = 1 := by simp

lemma meas (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (C : ℕ) (t : ℝ) (hst : s < t) (ht1 : t ≤ 1) :
    μH[t] (Gs s C) ≤ 1 := by
  have key := Measure.hausdorffMeasure_le_liminf_sum (X := ℝ) (β := ℕ)
    (ι := fun n => ↥(Fintype.piFinset (fun i : Fin n => Finset.Icc (-(((C : ℤ) + 1) * 2 ^ (fd s i)))
      (((C : ℤ) + 1) * 2 ^ (fd s i)))))
    t (Gs s C) (l := atTop) (fun n => ENNReal.ofReal (2 * δ C n))
    (by
      have := ENNReal.tendsto_ofReal (delta_tendsto C)
      simpa using this)
    (fun n c => Icc (ctr n c.1 - δ C n) (ctr n c.1 + δ C n))
    (Eventually.of_forall fun n c => by
      rw [Real.ediam_Icc]
      apply le_of_eq
      congr 1
      ring)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn x hx
      obtain ⟨c, hc, hxc⟩ := cover s hs0 hs1 C n hn x hx
      exact mem_iUnion.2 ⟨⟨c, hc⟩, hxc⟩)
  refine key.trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
  filter_upwards [eventually_ge_atTop (⌈(2 * ((4 * C + 4 : ℕ) : ℝ) + 2) / (t - s)⌉₊ + 1)] with n hn
  have hδ0 : 0 ≤ 2 * δ C n := by unfold δ; positivity
  have e1 : ∀ c : ↥(Fintype.piFinset (fun i : Fin n => Finset.Icc (-(((C : ℤ) + 1) * 2 ^ (fd s i)))
      (((C : ℤ) + 1) * 2 ^ (fd s i)))),
      Metric.ediam (Icc (ctr n c.1 - δ C n) (ctr n c.1 + δ C n)) ^ t =
        ENNReal.ofReal ((2 * δ C n) ^ t) := by
    intro c
    rw [Real.ediam_Icc, show ctr n c.1 + δ C n - (ctr n c.1 - δ C n) = 2 * δ C n by ring,
      ENNReal.ofReal_rpow_of_nonneg hδ0 (by linarith)]
  rw [Finset.sum_congr rfl (fun c _ => e1 c), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_one.2
  exact real_ineq s t hs0 hst ht1 C n hn _ (Nat.cast_nonneg _) (card_bound s hs0 C n)

lemma upper (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (C : ℕ) : dimH (Gs s C) ≤ ENNReal.ofReal s := by
  by_contra h
  push Not at h
  have h1 : ENNReal.ofReal s < min (dimH (Gs s C)) 1 :=
    lt_min h (by rw [ENNReal.ofReal_lt_one]; exact hs1)
  obtain ⟨t, hst, htd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
  have hs_t : s < (t : ℝ) := by
    by_contra hh
    push Not at hh
    rw [← ENNReal.ofReal_coe_nnreal] at hst
    exact absurd hst (not_lt.2 (ENNReal.ofReal_le_ofReal hh))
  have ht1 : (t : ℝ) ≤ 1 := by
    have : (t : ℝ≥0∞) < 1 := lt_of_lt_of_le htd (min_le_right _ _)
    have : t < 1 := by exact_mod_cast this
    exact_mod_cast this.le
  have hμ := meas s hs0 hs1 C t hs_t ht1
  have hd := dimH_le_of_hausdorffMeasure_ne_top (d := t) (ne_top_of_le_ne_top ENNReal.one_ne_top hμ)
  exact absurd (lt_of_lt_of_le htd (min_le_left _ _)) (not_lt.2 hd)


def Es (s : ℝ) : Set ℝ :=
  {x | ∃ c : ℕ → ℕ, (∀ i, c i < 2 ^ (fd s i)) ∧ HasSum (fun i => (c i : ℝ) / 2 ^ (i ^ 2)) x}

lemma Es_sub (s : ℝ) : Es s ⊆ Gs s 0 := by
  intro x ⟨c, hc, hx⟩
  refine ⟨fun i => (c i : ℤ), fun i => ?_, by simpa using hx⟩
  rw [abs_of_nonneg (by positivity)]
  have := hc i
  push_cast
  have h' : ((c i : ℕ) : ℤ) < ((2 ^ (fd s i) : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h'
  linarith

noncomputable def Pp (s : ℝ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range i, fd s l

lemma Pp_succ (s : ℝ) (i : ℕ) : Pp s (i + 1) = Pp s i + fd s i := by
  unfold Pp; rw [Finset.sum_range_succ]

lemma Pp_ge (s : ℝ) (i : ℕ) : s * ((i : ℝ) ^ 2 - 4 * i) - i ≤ (Pp s i : ℝ) := by
  induction i with
  | zero => simp [Pp]
  | succ i ih =>
    rw [Pp_succ]
    push_cast
    have := fd_ge s i
    nlinarith

lemma partial_y (s : ℝ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2 ^ (fd s i)) (i N : ℕ) :
    ∑ k ∈ Finset.range N, (c (k + i) : ℝ) / 2 ^ (Pp s (k + i + 1)) ≤
      1 / 2 ^ (Pp s i) - 1 / 2 ^ (Pp s (N + i)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 : (c (N + i) : ℝ) ≤ 2 ^ (fd s (N + i)) - 1 := by
      have := hc (N + i)
      have h' : c (N + i) + 1 ≤ 2 ^ (fd s (N + i)) := this
      have h'' : ((c (N + i) + 1 : ℕ) : ℝ) ≤ ((2 ^ (fd s (N + i)) : ℕ) : ℝ) := by exact_mod_cast h'
      push_cast at h''
      linarith
    have h2 : (c (N + i) : ℝ) / 2 ^ (Pp s (N + i + 1)) ≤
        1 / 2 ^ (Pp s (N + i)) - 1 / 2 ^ (Pp s (N + 1 + i)) := by
      rw [show N + 1 + i = N + i + 1 by ring, Pp_succ, pow_add]
      rw [div_le_iff₀ (by positivity)]
      have hpos : (0 : ℝ) < 2 ^ (Pp s (N + i)) := by positivity
      have hpos2 : (0 : ℝ) < 2 ^ (fd s (N + i)) := by positivity
      field_simp
      nlinarith
    linarith

lemma y_summable (s : ℝ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2 ^ (fd s i)) (i : ℕ) :
    Summable (fun k => (c (k + i) : ℝ) / 2 ^ (Pp s (k + i + 1))) ∧
    ∑' k, (c (k + i) : ℝ) / 2 ^ (Pp s (k + i + 1)) ≤ 1 / 2 ^ (Pp s i) := by
  have hb : ∀ N, ∑ k ∈ Finset.range N, (c (k + i) : ℝ) / 2 ^ (Pp s (k + i + 1)) ≤
      1 / 2 ^ (Pp s i) := by
    intro N
    have := partial_y s c hc i N
    have h0 : (0 : ℝ) ≤ 1 / 2 ^ (Pp s (N + i)) := by positivity
    linarith
  refine ⟨summable_of_sum_range_le (fun k => by positivity) hb,
    Real.tsum_le_of_sum_range_le (fun k => by positivity) hb⟩

noncomputable def yv (s : ℝ) (c : ℕ → ℕ) : ℝ := ∑' i, (c i : ℝ) / 2 ^ (Pp s (i + 1))

lemma y_close (s : ℝ) (c c' : ℕ → ℕ) (hc : ∀ i, c i < 2 ^ (fd s i))
    (hc' : ∀ i, c' i < 2 ^ (fd s i)) (i : ℕ) (heq : ∀ k < i, c k = c' k) :
    |yv s c - yv s c'| ≤ 1 / 2 ^ (Pp s i) := by
  obtain ⟨hs1, ht1⟩ := y_summable s c hc i
  obtain ⟨hs2, ht2⟩ := y_summable s c' hc' i
  have e1 := (hs1.sum_add_tsum_nat_add' (f := fun k => (c k : ℝ) / 2 ^ (Pp s (k + 1))) (k := i))
  have hsum1 : Summable (fun k => (c k : ℝ) / 2 ^ (Pp s (k + 1))) :=
    (summable_nat_add_iff i).1 hs1
  have hsum2 : Summable (fun k => (c' k : ℝ) / 2 ^ (Pp s (k + 1))) :=
    (summable_nat_add_iff i).1 hs2
  have E1 := hsum1.sum_add_tsum_nat_add i
  have E2 := hsum2.sum_add_tsum_nat_add i
  have hhead : ∑ k ∈ Finset.range i, (c k : ℝ) / 2 ^ (Pp s (k + 1)) =
      ∑ k ∈ Finset.range i, (c' k : ℝ) / 2 ^ (Pp s (k + 1)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [heq k (Finset.mem_range.1 hk)]
  unfold yv
  rw [← E1, ← E2, hhead]
  have p1 : 0 ≤ ∑' k, (c (k + i) : ℝ) / 2 ^ (Pp s (k + i + 1)) := tsum_nonneg (fun k => by positivity)
  have p2 : 0 ≤ ∑' k, (c' (k + i) : ℝ) / 2 ^ (Pp s (k + i + 1)) := tsum_nonneg (fun k => by positivity)
  rw [abs_le]
  constructor <;> linarith

lemma fd_zero (s : ℝ) (hs0 : 0 < s) : fd s 0 = 0 := by
  unfold fd; apply Nat.floor_eq_zero.2; push_cast; nlinarith

lemma fd_one (s : ℝ) (hs0 : 0 < s) : fd s 1 = 0 := by
  unfold fd; apply Nat.floor_eq_zero.2; push_cast; nlinarith

lemma x_sep (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (c c' : ℕ → ℕ) (hc : ∀ i, c i < 2 ^ (fd s i))
    (hc' : ∀ i, c' i < 2 ^ (fd s i)) (x x' : ℝ)
    (hx : HasSum (fun i => (c i : ℝ) / 2 ^ (i ^ 2)) x)
    (hx' : HasSum (fun i => (c' i : ℝ) / 2 ^ (i ^ 2)) x')
    (i : ℕ) (heq : ∀ k < i, c k = c' k) (hne : c i ≠ c' i) :
    1 / 2 ^ (i ^ 2 + 1) ≤ |x - x'| := by
  have hi2 : 2 ≤ i := by
    by_contra h
    push Not at h
    interval_cases i
    · have a1 := hc 0; have a2 := hc' 0
      rw [fd_zero s hs0] at a1 a2
      omega
    · have a1 := hc 1; have a2 := hc' 1
      rw [fd_one s hs0] at a1 a2
      omega
  set d : ℕ → ℝ := fun k => ((c k : ℝ) - c' k) / 2 ^ (k ^ 2) with hd
  have hdsum : HasSum d (x - x') := by
    have h2 : d = fun k => (c k : ℝ) / 2 ^ (k ^ 2) - (c' k : ℝ) / 2 ^ (k ^ 2) := by
      funext k
      rw [hd]
      ring
    rw [h2]
    exact hx.sub hx'
  have htail := (hasSum_nat_add_iff' (i + 1)).2 hdsum
  have hb : ∀ j, |d (j + (i + 1))| ≤ (1 / 2 ^ (i ^ 2 + 3)) * (1 / 2) ^ j := by
    intro j
    set m := j + (i + 1) with hm
    have hm2 : 2 ≤ m := by omega
    have hf := fd_le_four s hs0 hs1 m hm2
    have hcm : |(c m : ℝ) - c' m| ≤ 2 ^ (fd s m) := by
      have a1 := hc m; have a2 := hc' m
      have b1 : (c m : ℝ) < 2 ^ (fd s m) := by exact_mod_cast a1
      have b2 : (c' m : ℝ) < 2 ^ (fd s m) := by exact_mod_cast a2
      have b3 : (0 : ℝ) ≤ c m := Nat.cast_nonneg _
      have b4 : (0 : ℝ) ≤ c' m := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hexp : fd s m + (i ^ 2 + 3 + j) ≤ m ^ 2 := by
      rw [hm]
      nlinarith
    rw [hd]
    simp only
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (m ^ 2)), one_div_pow,
      div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    calc |(c m : ℝ) - c' m| * (2 ^ (i ^ 2 + 3) * 2 ^ j) ≤ 2 ^ (fd s m) * (2 ^ (i ^ 2 + 3) * 2 ^ j) :=
          mul_le_mul_of_nonneg_right hcm (by positivity)
      _ ≤ 1 * 2 ^ (m ^ 2) := by
          rw [one_mul, ← pow_add, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hT := tail_bound htail hb
  have hhead : ∑ k ∈ Finset.range (i + 1), d k = ((c i : ℝ) - c' i) / 2 ^ (i ^ 2) := by
    rw [Finset.sum_range_succ]
    have : ∑ k ∈ Finset.range i, d k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hd]
      simp only
      rw [heq k (Finset.mem_range.1 hk), sub_self, zero_div]
    rw [this, zero_add]
  rw [hhead] at hT
  have hci : 1 ≤ |(c i : ℝ) - c' i| := by
    have : (c i : ℤ) ≠ c' i := by exact_mod_cast hne
    have h1 : (1 : ℤ) ≤ |(c i : ℤ) - c' i| := Int.one_le_abs (sub_ne_zero.2 this)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|(c i : ℤ) - c' i| : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2
  have hp : (0 : ℝ) < 2 ^ (i ^ 2) := by positivity
  have hq : 1 / 2 ^ (i ^ 2) ≤ |((c i : ℝ) - c' i) / 2 ^ (i ^ 2)| := by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hci hp.le
  have e3 : (2 : ℝ) ^ (i ^ 2 + 3) = 2 ^ (i ^ 2) * 8 := by rw [pow_add]; norm_num
  have e1 : (2 : ℝ) ^ (i ^ 2 + 1) = 2 ^ (i ^ 2) * 2 := by rw [pow_add]; norm_num
  rw [e3] at hT
  rw [e1]
  have habs := abs_sub_abs_le_abs_sub (((c i : ℝ) - c' i) / 2 ^ (i ^ 2)) (x - x')
  have hT' : |x - x' - ((c i : ℝ) - c' i) / 2 ^ (i ^ 2)| ≤ 2 * (1 / (2 ^ (i ^ 2) * 8)) := hT
  rw [abs_sub_comm] at hT'
  have key : 1 / 2 ^ (i ^ 2) - 2 * (1 / (2 ^ (i ^ 2) * 8)) ≤ |x - x'| := by linarith
  generalize (2 : ℝ) ^ (i ^ 2) = a at key hp ⊢
  have h5 : 1 / a - 2 * (1 / (a * 8)) - 1 / (a * 2) = 1 / (4 * a) := by
    field_simp
    ring
  have h6 : 0 ≤ 1 / (4 * a) := by positivity
  linarith


noncomputable def Φ (s x : ℝ) : ℝ :=
  @dite _ (x ∈ Es s) (Classical.propDecidable _) (fun h => yv s (Classical.choose h)) (fun _ => 0)

lemma Φ_spec (s x : ℝ) (hx : x ∈ Es s) : ∃ c : ℕ → ℕ, (∀ i, c i < 2 ^ (fd s i)) ∧
    HasSum (fun i => (c i : ℝ) / 2 ^ (i ^ 2)) x ∧ Φ s x = yv s c :=
  ⟨Classical.choose hx, (Classical.choose_spec hx).1, (Classical.choose_spec hx).2, by
    unfold Φ; rw [dif_pos hx]⟩

lemma first_diff (c c' : ℕ → ℕ) (h : c ≠ c') :
    ∃ i, (∀ k < i, c k = c' k) ∧ c i ≠ c' i := by
  classical
  have hex : ∃ i, c i ≠ c' i := by
    by_contra hh
    push Not at hh
    exact h (funext hh)
  refine ⟨Nat.find hex, fun k hk => ?_, Nat.find_spec hex⟩
  have := Nat.find_min hex hk
  push Not at this
  exact this

lemma uniq (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (c c' : ℕ → ℕ) (hc : ∀ i, c i < 2 ^ (fd s i))
    (hc' : ∀ i, c' i < 2 ^ (fd s i)) (x : ℝ)
    (hx : HasSum (fun i => (c i : ℝ) / 2 ^ (i ^ 2)) x)
    (hx' : HasSum (fun i => (c' i : ℝ) / 2 ^ (i ^ 2)) x) : c = c' := by
  by_contra h
  obtain ⟨i, heq, hne⟩ := first_diff c c' h
  have := x_sep s hs0 hs1 c c' hc hc' x x hx hx' i heq hne
  rw [sub_self, abs_zero] at this
  have : (0 : ℝ) < 1 / 2 ^ (i ^ 2 + 1) := by positivity
  linarith

lemma numeric (s t : ℝ) (hs0 : 0 < s) (ht0 : 0 < t) (hts : t < s) (i : ℕ) :
    1 / (2 : ℝ) ^ (Pp s i) ≤
      (2 : ℝ) ^ (⌈t + (4 * s + 1) ^ 2 / (4 * (s - t))⌉₊) * (1 / 2 ^ (i ^ 2 + 1)) ^ t := by
  set L := ⌈t + (4 * s + 1) ^ 2 / (4 * (s - t))⌉₊ with hL
  have hP := Pp_ge s i
  have hLge : t + (4 * s + 1) ^ 2 / (4 * (s - t)) ≤ L := Nat.le_ceil _
  have hag : (4 * s + 1) * (i : ℝ) ≤ (s - t) * (i : ℝ) ^ 2 + (4 * s + 1) ^ 2 / (4 * (s - t)) := by
    have hst : 0 < s - t := by linarith
    have e : (s - t) * (i : ℝ) ^ 2 + (4 * s + 1) ^ 2 / (4 * (s - t)) - (4 * s + 1) * (i : ℝ) =
        (2 * (s - t) * i - (4 * s + 1)) ^ 2 / (4 * (s - t)) := by
      field_simp
      ring
    have : 0 ≤ (2 * (s - t) * i - (4 * s + 1)) ^ 2 / (4 * (s - t)) := by positivity
    linarith
  have hexp : ((i ^ 2 + 1 : ℕ) : ℝ) * t ≤ (L : ℝ) + (Pp s i : ℝ) := by
    push_cast
    nlinarith
  have e1 : (1 / (2 : ℝ) ^ (i ^ 2 + 1)) ^ t = 1 / (2 : ℝ) ^ (((i ^ 2 + 1 : ℕ) : ℝ) * t) := by
    rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  rw [e1, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have e2 : (2 : ℝ) ^ L * 2 ^ (Pp s i) = (2 : ℝ) ^ ((L : ℝ) + (Pp s i : ℝ)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  rw [e2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

lemma holder (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (t : ℝ≥0) (ht0 : 0 < t) (hts : (t : ℝ) < s) :
    ∃ K : ℝ≥0, HolderOnWith K t (Φ s) (Es s) := by
  refine ⟨(2 : ℝ≥0) ^ (⌈(t : ℝ) + (4 * s + 1) ^ 2 / (4 * (s - t))⌉₊), ?_⟩
  intro x hx x' hx'
  obtain ⟨c, hc, hxc, hΦ⟩ := Φ_spec s x hx
  obtain ⟨c', hc', hxc', hΦ'⟩ := Φ_spec s x' hx'
  by_cases hcc : c = c'
  · subst hcc
    rw [hΦ, hΦ', edist_self]
    simp
  obtain ⟨i, heq, hne⟩ := first_diff c c' hcc
  have hy := y_close s c c' hc hc' i heq
  have hxs := x_sep s hs0 hs1 c c' hc hc' x x' hxc hxc' i heq hne
  rw [hΦ, hΦ', edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x - x')) (NNReal.coe_nonneg t), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  calc |yv s c - yv s c'| ≤ 1 / 2 ^ (Pp s i) := hy
    _ ≤ (2 : ℝ) ^ (⌈(t : ℝ) + (4 * s + 1) ^ 2 / (4 * (s - t))⌉₊) * (1 / 2 ^ (i ^ 2 + 1)) ^ (t : ℝ) :=
        numeric s t hs0 ht0' hts i
    _ ≤ (((2 : ℝ≥0) ^ (⌈(t : ℝ) + (4 * s + 1) ^ 2 / (4 * (s - t))⌉₊) : ℝ≥0) : ℝ) *
          |x - x'| ^ (t : ℝ) := by
        push_cast
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by positivity) hxs (NNReal.coe_nonneg t)

lemma Pp_tendsto (s : ℝ) (hs0 : 0 < s) : Tendsto (Pp s) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⌈((b : ℝ) + 4 * s + 1) / s⌉₊ + 1, fun n hn => ?_⟩
  have h1 : ((b : ℝ) + 4 * s + 1) / s ≤ n := by
    have := Nat.le_ceil (((b : ℝ) + 4 * s + 1) / s)
    have h' : ((⌈((b : ℝ) + 4 * s + 1) / s⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  have h2 : (b : ℝ) + 4 * s + 1 ≤ s * n := by
    rw [div_le_iff₀ hs0] at h1; linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    exact_mod_cast this
  have hP := Pp_ge s n
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have : (b : ℝ) ≤ Pp s n := by nlinarith
  exact_mod_cast this

lemma surj (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : Ico (0 : ℝ) 1 ⊆ Φ s '' Es s := by
  intro z hz
  set a : ℕ → ℕ := fun i => ⌊(2 : ℝ) ^ (Pp s i) * z⌋₊ with ha
  have hz0 : 0 ≤ z := hz.1
  have hlo : ∀ i, 2 ^ (fd s i) * a i ≤ a (i + 1) := by
    intro i
    rw [ha]
    simp only
    apply Nat.le_floor
    push_cast
    rw [Pp_succ, pow_add]
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 ^ (Pp s i) * z)
    have hp : (0 : ℝ) < 2 ^ (fd s i) := by positivity
    nlinarith
  have hhi : ∀ i, a (i + 1) < 2 ^ (fd s i) * (a i + 1) := by
    intro i
    rw [ha]
    simp only
    have h1 := Nat.lt_floor_add_one ((2 : ℝ) ^ (Pp s i) * z)
    have h2 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 ^ (Pp s (i + 1)) * z)
    have hp : (0 : ℝ) < 2 ^ (fd s i) := by positivity
    have h3 : (⌊(2 : ℝ) ^ (Pp s (i + 1)) * z⌋₊ : ℝ) <
        ((2 ^ (fd s i) * (⌊(2 : ℝ) ^ (Pp s i) * z⌋₊ + 1) : ℕ) : ℝ) := by
      push_cast
      rw [Pp_succ, pow_add] at h2 ⊢
      nlinarith
    exact_mod_cast h3
  set c : ℕ → ℕ := fun i => a (i + 1) - 2 ^ (fd s i) * a i with hcdef
  have hc : ∀ i, c i < 2 ^ (fd s i) := by
    intro i
    have h1 := hlo i
    have h2 := hhi i
    rw [hcdef]
    simp only
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have ha0 : a 0 = 0 := by
    rw [ha]
    simp only [Pp, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
    exact Nat.floor_eq_zero.2 hz.2
  have hpart : ∀ n, ∑ i ∈ Finset.range n, (c i : ℝ) / 2 ^ (Pp s (i + 1)) =
      (a n : ℝ) / 2 ^ (Pp s n) := by
    intro n
    induction n with
    | zero => simp [ha0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hcn : (c n : ℝ) = (a (n + 1) : ℝ) - 2 ^ (fd s n) * a n := by
        rw [hcdef]
        simp only
        rw [Nat.cast_sub (hlo n)]
        push_cast
        ring
      rw [hcn, Pp_succ, pow_add]
      field_simp
      ring
  have hlim : Tendsto (fun n => (a n : ℝ) / 2 ^ (Pp s n)) atTop (𝓝 z) := by
    have hq : Tendsto (fun n => (1 / 2 : ℝ) ^ (Pp s n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (Pp_tendsto s hs0)
    have hl : Tendsto (fun n => z - (1 / 2 : ℝ) ^ (Pp s n)) atTop (𝓝 z) := by
      simpa using (tendsto_const_nhds (x := z)).sub hq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    · intro n
      simp only
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ (Pp s n) * z)
      have hp : (0 : ℝ) < 2 ^ (Pp s n) := by positivity
      rw [one_div_pow, le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
      rw [ha]
      simp only
      linarith
    · intro n
      simp only
      have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 ^ (Pp s n) * z)
      have hp : (0 : ℝ) < 2 ^ (Pp s n) := by positivity
      rw [div_le_iff₀ hp]
      rw [ha]
      simp only
      linarith
  have hsumy : HasSum (fun i => (c i : ℝ) / 2 ^ (Pp s (i + 1))) z := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
    simpa [hpart] using hlim
  have hsx : Summable (fun i => (c i : ℝ) / 2 ^ (i ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((summable_geometric_two).mul_left 4)
    have h1 : (c i : ℝ) ≤ 2 ^ (fd s i) := by exact_mod_cast (hc i).le
    have h2 := fd_le_two s hs0 hs1 i
    have h3 : (2 : ℝ) ^ (fd s i) * 2 ^ i ≤ 4 * 2 ^ (i ^ 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      rcases Nat.lt_or_ge i 3 with h | h
      · interval_cases i <;> omega
      · nlinarith
    have h4 : (c i : ℝ) * 2 ^ i ≤ 4 * 2 ^ (i ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h3
    rw [one_div_pow, div_le_iff₀ (by positivity)]
    rw [show (4 : ℝ) * (1 / 2 ^ i) * 2 ^ (i ^ 2) = 4 * 2 ^ (i ^ 2) / 2 ^ i by ring,
      le_div_iff₀ (by positivity)]
    exact h4
  have hxE : (∑' i, (c i : ℝ) / 2 ^ (i ^ 2)) ∈ Es s := ⟨c, hc, hsx.hasSum⟩
  refine ⟨_, hxE, ?_⟩
  obtain ⟨c'', hc'', hx'', hΦ⟩ := Φ_spec s _ hxE
  have := uniq s hs0 hs1 c'' c hc'' hc _ hx'' hsx.hasSum
  rw [hΦ, this]
  exact hsumy.tsum_eq

lemma lower (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) : ENNReal.ofReal s ≤ dimH (Es s) := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  rcases eq_or_ne r 0 with h0 | h0
  · rw [h0]; simp
  have hrpos : 0 < r := pos_iff_ne_zero.2 h0
  have hrs : (r : ℝ) < s := by
    rw [← ENNReal.ofReal_coe_nnreal] at hr
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).1 hr
  obtain ⟨K, hK⟩ := holder s hs0 hs1 r hrpos hrs
  have h1 := hK.dimH_image_le hrpos
  have h2 : dimH (Ico (0 : ℝ) 1) ≤ dimH (Φ s '' Es s) := dimH_mono (surj s hs0 hs1)
  have h3 : dimH (Ico (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Ico]
      exact ⟨1 / 2, by norm_num, by norm_num⟩
  rw [h3] at h2
  have h4 := h2.trans h1
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast h0)) (Or.inl ENNReal.coe_ne_top),
    one_mul] at h4
  exact h4

theorem dim_eq (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    dimH ((Gsub s : AddSubgroup ℝ) : Set ℝ) = ENNReal.ofReal s := by
  have e : ((Gsub s : AddSubgroup ℝ) : Set ℝ) = ⋃ C, Gs s C := rfl
  rw [e]
  apply le_antisymm
  · rw [dimH_iUnion]
    exact iSup_le (fun C => upper s hs0 hs1 C)
  · exact (lower s hs0 hs1).trans (dimH_mono ((Es_sub s).trans (subset_iUnion _ 0)))

theorem all_dims : ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ G : AddSubgroup ℝ, dimH (G : Set ℝ) = a := by
  intro a ha
  rcases eq_or_ne a 0 with h0 | h0
  · refine ⟨⊥, ?_⟩
    rw [h0, AddSubgroup.coe_bot]
    exact dimH_singleton 0
  rcases eq_or_ne a 1 with h1 | h1
  · refine ⟨⊤, ?_⟩
    rw [h1, AddSubgroup.coe_top]
    exact Real.dimH_univ
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha.2
  have hs0 : 0 < a.toReal := ENNReal.toReal_pos h0 hat
  have hs1 : a.toReal < 1 := by
    have : a < 1 := lt_of_le_of_ne ha.2 h1
    exact (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 this |>.trans_eq (by simp)
  refine ⟨Gsub a.toReal, ?_⟩
  rw [dim_eq _ hs0 hs1, ENNReal.ofReal_toReal hat]

end EV

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R2.H1 := by
  exact EV.all_dims
