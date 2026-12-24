import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1

/-!
Step `H4` of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1`: the mid-range census
of primitive characters of conductor at most `Z` with a zero of `L(s, χ)` in `[σ, 1] × [-ν, ν]`, by
Turán power sums, the large sieve and a zero detector.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `CensusMid.midCensusHyp` and its
dependencies), used with the author permission; flattened into one file by the submitter.
-/
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section RealLemmas
lemma rpow_mvt {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 1 ≤ x) :
    σ * (x + 1) ^ (-σ - 1) ≤ x ^ (-σ) - (x + 1) ^ (-σ) := by
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hderiv : ∀ y ∈ Ioo x (x + 1),
      HasDerivAt (fun y : ℝ => -(y ^ (-σ))) (σ * y ^ (-σ - 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    have h0 := (Real.hasDerivAt_rpow_const (p := -σ) (x := y) (Or.inl hy0)).neg
    rw [show -(-σ * y ^ (-σ - 1)) = σ * y ^ (-σ - 1) from by ring] at h0
    exact h0
  have hcont : ContinuousOn (fun y : ℝ => -(y ^ (-σ))) (Icc x (x + 1)) := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    exact ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hy0)).neg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => -(y ^ (-σ)))
    (fun y => σ * y ^ (-σ - 1)) (by linarith : x < x + 1) hcont hderiv
  have hcx : 0 < c := lt_trans hx0 hc.1
  have hmono : (x + 1) ^ (-σ - 1) ≤ c ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_nonpos hcx hc.2.le (by linarith)
  have heq : σ * c ^ (-σ - 1) = x ^ (-σ) - (x + 1) ^ (-σ) := by
    rw [hc']
    have : x + 1 - x = 1 := by ring
    rw [this, div_one]
    ring
  nlinarith [hmono, hσ.le]
private lemma sum_range_rpow_aux {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 - ((K : ℝ) + 1) ^ (-σ) := by
  induction K with
  | zero =>
      have h0 : ((0:ℕ) : ℝ) ^ (-σ - 1) = 0 := by
        rw [Nat.cast_zero]; exact Real.zero_rpow (ne_of_lt (by linarith))
      have h1 : ((1:ℕ) : ℝ) ^ (-σ - 1) = 1 := by rw [Nat.cast_one]; exact Real.one_rpow _
      rw [show (0:ℕ) + 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
      norm_num [Real.one_rpow]
  | succ K ih =>
      rw [show K + 1 + 2 = (K + 2) + 1 from rfl, Finset.sum_range_succ, mul_add]
      have hmvt := rpow_mvt hσ (x := (K : ℝ) + 1)
        (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
      have hcast : ((K + 2 : ℕ) : ℝ) = ((K : ℝ) + 1) + 1 := by push_cast; ring
      have hcast2 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcast2]
      linarith
lemma sum_range_rpow_le {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ 1 + 1 / σ := by
  have hmono : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤
      ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) := by
    have hsub : range K ⊆ range (K + 2) := fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have haux := sum_range_rpow_aux hσ K
  have hpow : (0:ℝ) ≤ ((K : ℝ) + 1) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have h2 : σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 := by linarith
  have h3 : σ * ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ σ + 1 :=
    le_trans (mul_le_mul_of_nonneg_left hmono hσ.le) h2
  have h4 : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ :=
    (le_div_iff₀' hσ).mpr h3
  calc ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ := h4
    _ = 1 + 1 / σ := by rw [add_div, div_self hσ.ne']
lemma norm_cpow_sub_cpow_le {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  have hk0 : (0:ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hsne : -s ≠ 0 := by
    simp only [ne_eq, neg_eq_zero]
    intro h; rw [h] at hs; simp at hs
  have hIcc : Convex ℝ (Icc (k:ℝ) ((k:ℝ) + 1)) := convex_Icc _ _
  have hderiv : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
        ((-s) * ((y : ℝ) : ℂ) ^ (-s - 1)) (Icc (k:ℝ) ((k:ℝ) + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; nlinarith
    exact (hasDerivAt_ofReal_cpow_const hy0 hsne).hasDerivWithinAt
  have hbound : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      ‖(-s) * ((y : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hk0 hy.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    gcongr ‖s‖ * ?_
    exact Real.rpow_le_rpow_of_nonpos hk0 hy.1 (by linarith)
  have hx : (k:ℝ) ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨le_refl _, by linarith⟩
  have hy : (k:ℝ) + 1 ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨by linarith, le_refl _⟩
  have key := hIcc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx hy
  have hcast : (((k:ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have hcast2 : (((k:ℝ) : ℝ) : ℂ) = ((k : ℕ) : ℂ) := by push_cast; ring
  calc ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
      = ‖(((k:ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((k:ℝ) : ℝ) : ℂ) ^ (-s)‖ := by
        rw [hcast, hcast2, norm_sub_rev]
    _ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) * ‖((k:ℝ) + 1) - (k:ℝ)‖ := key
    _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by norm_num
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
noncomputable def charSum (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, χ (k : ZMod N)
private lemma sum_range_zmod (φ : ZMod N → ℂ) :
    ∑ j ∈ range N, φ ((j : ℕ) : ZMod N) = ∑ x : ZMod N, φ x := by
  refine Finset.sum_nbij' (i := fun j => ((j : ℕ) : ZMod N)) (j := fun x => x.val)
    (fun a _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => rfl)
  have := Finset.mem_range.mp ha
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt this]
private lemma charSum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ (n + N) = charSum χ n := by
  unfold charSum
  have hcast : ∀ j : ℕ, ((n + j : ℕ) : ZMod N) = ((n : ℕ) : ZMod N) + ((j : ℕ) : ZMod N) := by
    intro j; push_cast; ring
  have htail : ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) = 0 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h1 : ∑ j ∈ range N, χ ((n + j : ℕ) : ZMod N)
        = ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) := by
      rw [← sum_range_zmod (fun x => χ (((n : ℕ) : ZMod N) + x))]
      exact Finset.sum_congr rfl fun j _ => by rw [hcast]
    have h2 : ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) = ∑ x : ZMod N, χ x :=
      Fintype.sum_equiv (Equiv.addLeft ((n : ℕ) : ZMod N)) _ _ fun x => rfl
    rw [h1, h2, χ.sum_eq_zero_of_ne_one hχ]
  have hsplit : ∑ k ∈ range (n + N), χ ((k : ℕ) : ZMod N)
      = (∑ k ∈ range n, χ ((k : ℕ) : ZMod N))
        + ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le n) (Nat.le_add_right n N)).symm
  rw [hsplit, htail, add_zero]
private lemma charSum_mod (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ n = charSum χ (n % N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      rw [charSum_add_period χ hχ, ih m (by omega), Nat.add_mod_right]
lemma norm_charSum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ‖charSum χ n‖ ≤ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [charSum_mod χ hχ]
  calc ‖∑ k ∈ range (n % N), χ ((k : ℕ) : ZMod N)‖
      ≤ ∑ k ∈ range (n % N), ‖χ ((k : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n % N), (1:ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = (n % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt n hN).le
private lemma char_zero_val (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ ((0 : ℕ) : ZMod N) = 0 := by
  have hN1 : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hN : 1 < N := by
    have := NeZero.ne N; omega
  have : Fact (1 < N) := ⟨hN⟩
  have : ¬IsUnit ((0 : ℕ) : ZMod N) := by
    rw [Nat.cast_zero]
    exact not_isUnit_zero
  exact χ.map_nonunit this
end CharSum
section Abel
variable {N : ℕ} [NeZero N]
noncomputable def Aterm (χ : DirichletCharacter ℂ N) (s : ℂ) (k : ℕ) : ℂ :=
  charSum χ (k + 1) * (((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))
noncomputable def Afun (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k, Aterm χ s k
omit [NeZero N] in
private lemma abel_identity (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, Aterm χ s k) + charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp [Aterm, charSum]
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := Aterm χ s)]
      have hcs : charSum χ (M + 2) = charSum χ (M + 1) + χ ((M + 1 : ℕ) : ZMod N) := by
        unfold charSum; rw [Finset.sum_range_succ]
      rw [Aterm, hcs]
      ring
private lemma norm_Aterm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (k : ℕ) :
    ‖Aterm χ s k‖ ≤ (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : charSum χ 1 = 0 := by
      unfold charSum; rw [Finset.sum_range_one, char_zero_val χ hχ]
    rw [Aterm, h0, zero_mul, norm_zero, Nat.cast_zero,
      Real.zero_rpow (ne_of_lt (by linarith) : -s.re - 1 ≠ 0), mul_zero]
  · rw [Aterm, norm_mul]
    have h1 := norm_charSum_le χ hχ (k + 1)
    have h2 := norm_cpow_sub_cpow_le hs hk
    calc ‖charSum χ (k + 1)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg N)
      _ = (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_majorant {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    Summable fun k : ℕ => c * (k : ℝ) ^ (-s.re - 1) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left c
private lemma summable_norm_Aterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : Summable fun k => ‖Aterm χ s k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Aterm_le χ hχ hs)
    (summable_majorant hs _)
private lemma norm_Afun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖Afun χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_Aterm χ hχ hs
  calc ‖Afun χ s‖ ≤ ∑' k, ‖Aterm χ s k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_Aterm_le χ hχ hs) (summable_majorant hs _)
    _ = (N : ℝ) * ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (N:ℝ) * ‖s‖)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
private lemma LSeries_eq_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeries (χ ·) s = Afun χ s := by
  have hs0 : 0 < s.re := lt_trans one_pos hs
  have hsne : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs
  have hterm : ∀ k : ℕ, LSeries.term (χ ·) s k = χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [LSeries.term_zero]
      have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
      rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero]
    · rw [LSeries.term_of_ne_zero hk, Complex.cpow_neg, div_eq_mul_inv]
  have h1 : Tendsto (fun M => ∑ k ∈ range M, LSeries.term (χ ·) s k) atTop
      (𝓝 (LSeries (χ ·) s)) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun M => ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (χ ·) s)) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr h1
    refine this.congr fun M => Finset.sum_congr rfl fun k _ => hterm k
  have h3 : Tendsto (fun M => (∑ k ∈ range M, Aterm χ s k) +
      charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (χ ·) s)) := by
    refine h2.congr fun M => ?_
    exact abel_identity χ s M
  have h4 : Tendsto (fun M => ∑ k ∈ range M, Aterm χ s k) atTop (𝓝 (Afun χ s)) :=
    ((summable_norm_Aterm χ hχ hs0).of_norm).hasSum.tendsto_sum_nat
  have h5 : Tendsto (fun M => charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
        rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero, norm_zero,
          Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re ≠ 0), mul_zero]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0, Complex.neg_re]
        rw [hnn]
        exact mul_le_mul_of_nonneg_right (norm_charSum_le χ hχ (M + 1))
          (Real.rpow_nonneg hM0.le _)
    have htend : Tendsto (fun M : ℕ => (N : ℝ) * (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      have := (hbase.comp tendsto_natCast_atTop_atTop).const_mul (N : ℝ)
      simpa using this
    exact squeeze_zero_norm hb htend
  have := h4.add h5
  rw [add_zero] at this
  exact tendsto_nhds_unique h3 this
private lemma differentiableOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (Afun χ) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (Afun χ) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    have := h2.1
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => Aterm χ s 0) = fun _ => 0 := by
        funext w
        have : charSum χ 1 = 0 := by
          unfold charSum; rw [Finset.sum_range_one, char_zero_val χ hχ]
        rw [Aterm, this, zero_mul]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => Aterm χ s k) := by
        unfold Aterm
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖Aterm χ w k‖ ≤ (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_Aterm_le χ hχ hwre k
      _ ≤ (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0),
              Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h1 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            have h2 : ‖w‖ ≤ ‖s₀‖ + r := hnorm w hw
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            calc (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1)
                = (N : ℝ) * (‖w‖ * (k : ℝ) ^ (-w.re - 1)) := by ring
              _ ≤ (N : ℝ) * ((‖s₀‖ + r) * (k : ℝ) ^ (-r - 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h2 hrw h3 h4) h1
              _ = (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by ring
private lemma LFunction_eqOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Set.EqOn (DirichletCharacter.LFunction χ) (Afun χ) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := by
    have : {s : ℂ | 0 < s.re} = Complex.re ⁻¹' (Set.Ioi 0) := rfl
    rw [this]
    exact isOpen_Ioi.preimage Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := DirichletCharacter.LFunction χ) (g := Afun χ) (z₀ := (2 : ℂ)) ?_ ?_ ?_ ?_ ?_
  · exact ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  · exact (differentiableOn_Afun χ hχ).analyticOnNhd hopen
  · exact (convex_halfSpace_re_gt 0).isPreconnected
  · show (0:ℝ) < (2:ℂ).re
    norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := by
      have : IsOpen {s : ℂ | 1 < s.re} := by
        have : {s : ℂ | 1 < s.re} = Complex.re ⁻¹' (Set.Ioi 1) := rfl
        rw [this]
        exact isOpen_Ioi.preimage Complex.continuous_re
      refine this.mem_nhds ?_
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_Afun χ hχ hz]
theorem norm_LFunction_le_of_re_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  rw [LFunction_eqOn_Afun χ hχ (by exact hs : s ∈ {s : ℂ | 0 < s.re})]
  exact norm_Afun_le χ hχ hs
theorem norm_LFunction_le_of_one_quarter_le_re (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N : ℝ) * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by
      rw [div_le_iff₀ hs0]; linarith
    linarith
  have hN0 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) :=
        norm_LFunction_le_of_re_pos χ hχ hs0
    _ ≤ (N : ℝ) * (2 + ‖s‖) * 5 := by
        have hb : (0:ℝ) ≤ 1 + 1 / s.re := by positivity
        have hs2 : ‖s‖ ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
        nlinarith [norm_nonneg s, mul_nonneg hN0 (norm_nonneg s)]
    _ = 5 * (N : ℝ) * (2 + ‖s‖) := by ring
end Abel
section TwoLine
variable {N : ℕ} [NeZero N]
private lemma sum_inv_sq_tail_le (K : ℕ) :
    ∑ j ∈ range K, (((j : ℝ) + 2) ^ 2)⁻¹ ≤ 2/3 - ((K : ℝ) + 3/2)⁻¹ := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0:ℝ) < (K : ℝ) + 3/2 := by positivity
      have h2 : (0:ℝ) < (K : ℝ) + 5/2 := by positivity
      have h3 : (0:ℝ) < ((K : ℝ) + 2) ^ 2 := by positivity
      have key : (((K : ℝ) + 2) ^ 2)⁻¹ ≤ ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹ := by
        have heq : ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹
            = (((K : ℝ) + 3/2) * ((K : ℝ) + 5/2))⁻¹ := by
          field_simp
          ring
        rw [heq]
        gcongr
        nlinarith
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have : ((K : ℝ) + 1) + 3/2 = (K : ℝ) + 5/2 := by ring
      rw [this]
      linarith
private lemma summable_inv_sq_shift :
    Summable fun j : ℕ => (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have h := (Real.summable_nat_rpow (p := (-2:ℝ))).mpr (by norm_num)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ ((-2):ℝ)) 2).mpr h
  refine h2.congr fun j => ?_
  have hj : (0:ℝ) < (j : ℝ) + 2 := by positivity
  have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.rpow_neg hj.le, Real.rpow_two]
theorem one_third_le_norm_LFunction_of_two_le_re (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 2 ≤ s.re) : 1/3 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs1
  have hsum1 : Summable fun n => LSeries.term (χ ·) s (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable fun n => LSeries.term (χ ·) s (n + 2) := by
    have := (summable_nat_add_iff 2).mpr hsum
    exact this
  have hsplit : LSeries (χ ·) s = LSeries.term (χ ·) s 0 + (LSeries.term (χ ·) s 1 +
      ∑' n, LSeries.term (χ ·) s (n + 2)) := by
    rw [LSeries, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hterm0 : LSeries.term (χ ·) s 0 = 0 := LSeries.term_zero _ _
  have hterm1 : LSeries.term (χ ·) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    norm_num
  have htail : ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ 2/3 := by
    have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) s (n + 2)‖ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ := by
      intro n
      rw [LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0), norm_div]
      have hpos : (0:ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hnorm : ‖((n + 2 : ℕ) : ℂ) ^ s‖ = ((n + 2 : ℕ) : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      rw [hnorm]
      have hchi : ‖χ (((n + 2 : ℕ)) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
      have hden : (((n : ℝ) + 2) ^ 2) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re := by
        have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        calc ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ ((2:ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
          _ ≤ ((n : ℝ) + 2) ^ s.re := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact_mod_cast hs
      have hden0 : (0:ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
      calc ‖χ (((n + 2 : ℕ)) : ZMod N)‖ / ((n + 2 : ℕ) : ℝ) ^ s.re
          ≤ 1 / (((n : ℝ) + 2) ^ 2) := div_le_div₀ zero_le_one hchi hden0 hden
        _ = (((n : ℝ) + 2) ^ 2)⁻¹ := one_div _
    have hsumnorm : Summable fun n => ‖LSeries.term (χ ·) s (n + 2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound summable_inv_sq_shift
    calc ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ ∑' n, ‖LSeries.term (χ ·) s (n + 2)‖ :=
          norm_tsum_le_tsum_norm hsumnorm
      _ ≤ ∑' n : ℕ, (((n : ℝ) + 2) ^ 2)⁻¹ :=
          hsumnorm.tsum_le_tsum hbound summable_inv_sq_shift
      _ ≤ 2/3 := by
          apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
          intro K
          have := sum_inv_sq_tail_le K
          have h0 : (0:ℝ) < ((K : ℝ) + 3/2)⁻¹ := by positivity
          linarith
  rw [hsplit, hterm0, hterm1, zero_add]
  set R := ∑' n, LSeries.term (χ ·) s (n + 2)
  have := norm_add_le (1 + R) (-R)
  simp only [add_neg_cancel_right, norm_neg] at this
  have h1 : ‖(1:ℂ)‖ = 1 := norm_one
  rw [h1] at this
  linarith
end TwoLine
section PLStrip
end PLStrip
section LeftStrip
variable {N : ℕ} [NeZero N]
end LeftStrip
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp
lemma log_ninety_mul_le {X : ℝ} (hX : 2 ≤ X) : Real.log (90 * X) ≤ 8 * Real.log X := by
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : Real.log (90 * X) = Real.log 90 + Real.log X :=
    Real.log_mul (by norm_num) (ne_of_gt hX0)
  have h27 : (90 : ℝ) ≤ X ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hX 7
    nlinarith
  have h2 : Real.log 90 ≤ Real.log (X ^ 7) := Real.log_le_log (by norm_num) h27
  rw [Real.log_pow] at h2
  have := Real.log_nonneg (by linarith : (1:ℝ) ≤ X)
  push_cast at h2
  linarith
lemma one_div_fourteen_le_log : (1 / 14 : ℝ) ≤ Real.log (14 / 13) := by
  have h := Real.log_le_sub_one_of_pos (x := 13 / 14) (by norm_num)
  have h2 : Real.log (14 / 13 : ℝ) = -Real.log (13 / 14) := by
    rw [← Real.log_inv]; norm_num
  linarith
end Helpers
section Generic
theorem finite_zeros_inter_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) {S : Set ℂ} (hS : IsCompact S) : {s ∈ S | f s = 0}.Finite := by
  have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hcod : f ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ := hA.preimage_zero_mem_codiscrete hw
  obtain ⟨hopen, hdiscrete⟩ := mem_codiscrete'.mp hcod
  rw [Set.preimage_compl, compl_compl] at hdiscrete
  rw [Set.preimage_compl] at hopen
  have hzc : IsClosed (f ⁻¹' {0}) := by
    rw [← compl_compl (f ⁻¹' {0})]
    exact hopen.isClosed_compl
  have hset : {s ∈ S | f s = 0} = S ∩ f ⁻¹' {0} := by
    ext s; simp
  rw [hset]
  exact (hS.inter_right hzc).finite (hdiscrete.mono Set.inter_subset_right)
theorem sum_analyticOrderNatAt_le {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hA : AnalyticOnNhd ℂ f (closedBall c (7/4))) (hM : 1 ≤ M)
    (hc : 1/6 ≤ ‖f c‖) (hbd : ∀ z ∈ sphere c (7/4 : ℝ), ‖f z‖ ≤ M)
    {F : Finset ℂ} (hF : ∀ ρ ∈ F, ρ ∈ closedBall c (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ) ≤ 14 * Real.log (6 * M) := by
  have habs74 : |(7/4 : ℝ)| = 7/4 := by norm_num
  have habs138 : |(13/8 : ℝ)| = 13/8 := by norm_num
  have hfc : f c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; linarith
  have hfc0 : (0:ℝ) < ‖f c‖ := lt_of_lt_of_le (by norm_num) hc
  have hsub : closedBall c (13/8 : ℝ) ⊆ closedBall c (7/4 : ℝ) :=
    closedBall_subset_closedBall (by norm_num)
  have hne_top : ∀ ρ ∈ closedBall c (7/4 : ℝ), analyticOrderAt f ρ ≠ ⊤ := by
    intro ρ hρ htop
    have hev : f =ᶠ[𝓝 ρ] 0 := by
      filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
    have hEq : Set.EqOn f 0 (closedBall c (7/4 : ℝ)) :=
      hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall c (7/4 : ℝ)).isPreconnected hρ hev
    exact hfc (hEq (mem_closedBall_self (by norm_num)))
  have hA74 : AnalyticOnNhd ℂ f (closedBall c |(7/4 : ℝ)|) := by rwa [habs74]
  have hbd' : ∀ z ∈ sphere c |(7/4 : ℝ)|, ‖f z‖ ≤ M := by rwa [habs74]
  have J := hA74.sum_divisor_le (r := 13/8) (R := 7/4)
    (by norm_num) (by norm_num) hM hfc hbd'
  rw [habs138] at J
  have hA138 : AnalyticOnNhd ℂ f (closedBall c (13/8 : ℝ)) := hA.mono hsub
  set D := MeromorphicOn.divisor f (closedBall c (13/8 : ℝ)) with hD
  have hDapply : ∀ ρ ∈ closedBall c (13/8 : ℝ), D ρ = (analyticOrderNatAt f ρ : ℤ) := by
    intro ρ hρ
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA138 hρ,
      ← Nat.cast_analyticOrderNatAt (hne_top ρ (hsub hρ))]
    rfl
  have hDnn : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ closedBall c (13/8 : ℝ)
    · rw [hDapply u hu]; positivity
    · rw [hD, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hsupp := D.finiteSupport (isCompact_closedBall c (13/8 : ℝ))
  have hkey : (∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) ≤ ∑ᶠ u, D u := by
    have h1 : ∑ᶠ u, D u = ∑ u ∈ F ∪ hsupp.toFinset, D u := by
      apply finsum_eq_sum_of_support_subset
      intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inr (hsupp.mem_toFinset.mpr hx)
    have h2 : (∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) = ∑ ρ ∈ F, D ρ :=
      Finset.sum_congr rfl fun ρ hρ => (hDapply ρ (hF ρ hρ)).symm
    have h3 : ∑ ρ ∈ F, D ρ ≤ ∑ u ∈ F ∪ hsupp.toFinset, D u :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun u _ _ => hDnn u
    rw [h2, h1]; exact h3
  have hcast : (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ)
      = ((∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) : ℝ) := by push_cast; rfl
  have hlogpos : (0:ℝ) < Real.log ((7/4) / (13/8)) := by
    have : ((7:ℝ)/4) / (13/8) = 14/13 := by norm_num
    rw [this]; linarith [one_div_fourteen_le_log]
  have hnum : Real.log (M / ‖f c‖) ≤ Real.log (6 * M) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hfc0]
    nlinarith
  have hden : Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) ≤ 14 * Real.log (6 * M) := by
    rcases le_or_gt (Real.log (M / ‖f c‖)) 0 with hle | hgt
    · have h6M : (0:ℝ) ≤ Real.log (6 * M) :=
        Real.log_nonneg (by nlinarith)
      have : Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hlogpos.le
      linarith
    · have h1413 : ((7:ℝ)/4) / (13/8) = 14/13 := by norm_num
      have hb : (1/14 : ℝ) ≤ Real.log ((7/4) / (13/8)) := by
        rw [h1413]; exact one_div_fourteen_le_log
      calc Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8))
          ≤ Real.log (M / ‖f c‖) / (1/14) :=
            div_le_div_of_nonneg_left hgt.le (by norm_num) hb
        _ = 14 * Real.log (M / ‖f c‖) := by ring
        _ ≤ 14 * Real.log (6 * M) := by linarith
  calc (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ)
      = ((∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) : ℝ) := hcast
    _ ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hkey
    _ ≤ Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) := J
    _ ≤ 14 * Real.log (6 * M) := hden
end Generic
section ZeroBox
variable {N : ℕ} [NeZero N]
lemma isCompact_box (σ T : ℝ) :
    IsCompact {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
  have hclosed : IsClosed {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    have h1 : IsClosed {s : ℂ | σ ≤ s.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {s : ℂ | s.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {s : ℂ | |s.im| ≤ T} :=
      isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    have : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}
        = {s : ℂ | σ ≤ s.re} ∩ ({s : ℂ | s.re ≤ 1} ∩ {s : ℂ | |s.im| ≤ T}) := by
      ext s; simp
    rw [this]
    exact h1.inter (h2.inter h3)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) (|σ| + 1 + |T|))
    hclosed ?_
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hs
  simp only [mem_closedBall, dist_zero_right]
  have hre : |s.re| ≤ |σ| + 1 := by
    rcases abs_cases σ with ⟨hσ, _⟩ | ⟨hσ, _⟩ <;> rcases abs_cases s.re with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      linarith
  have him : |s.im| ≤ |T| := le_trans h3 (le_abs_self T)
  linarith [norm_le_abs_re_add_abs_im s]
def LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) : Set ℂ :=
  {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧ DirichletCharacter.LFunction χ s = 0}
noncomputable def eulerFactor (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))
lemma differentiable_eulerFactor (N : ℕ) : Differentiable ℂ (eulerFactor N) := by
  have heq : eulerFactor N = ∏ p ∈ N.primeFactors, fun s : ℂ => (1 - (p : ℂ) ^ (-s)) := by
    funext s
    rw [eulerFactor, Finset.prod_apply]
  rw [heq]
  apply Differentiable.finsetProd
  intro p _
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).ne_zero
  exact (differentiable_const 1).sub ((differentiable_id.neg).const_cpow (Or.inl hp0))
lemma eulerFactor_ne_zero {N : ℕ} {s : ℂ} (hs : 0 < s.re) : eulerFactor N s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0:ℝ) < (p:ℝ) := by positivity
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [show ((p:ℕ):ℂ) = ((p:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp2.trans_lt' one_lt_two
    · simpa using hs
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hnorm
  simp at hnorm
theorem finite_LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (LZerosBox χ σ T).Finite := by
  have hbox := isCompact_box σ T
  by_cases hχ : χ = 1
  ·
    subst hχ
    have hE : {s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} | eulerFactor N s = 0}.Finite :=
      finite_zeros_inter_compact (differentiable_eulerFactor N)
        (w := 2) (eulerFactor_ne_zero (by norm_num)) hbox
    have hZ : ({s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite :=
      hbox.inter_riemannZetaZeros_finite
    apply (hE.union hZ).subset
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hLs : eulerFactor N s * riemannZeta s = 0 := by
      rw [eulerFactor, ← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4]
      exact h5
    rcases mul_eq_zero.mp hLs with h | h
    · exact Or.inl ⟨⟨h1, h2, h3⟩, h⟩
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h⟩
  ·
    have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 := by
      intro h
      have := one_third_le_norm_LFunction_of_two_le_re χ (s := 2) (by norm_num)
      rw [h, norm_zero] at this
      linarith
    apply (finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
      hL2 hbox).subset
    rintro s ⟨h1, h2, h3, _, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h5⟩
noncomputable def zeroFinset (χ : DirichletCharacter ℂ N) (σ T : ℝ) : Finset ℂ :=
  (finite_LZerosBox χ σ T).toFinset
@[simp] lemma mem_zeroFinset {χ : DirichletCharacter ℂ N} {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroFinset χ σ T ↔
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧ ρ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [zeroFinset, Set.Finite.mem_toFinset]
  rfl
end ZeroBox
section Eta
end Eta
section Disks
lemma disk_re_ge {t₀ : ℝ} {z : ℂ} (hz : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    1/4 ≤ z.re := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  have h := Complex.abs_re_le_norm (z - ((2:ℂ) + t₀ * I))
  have hre : (z - ((2:ℂ) + t₀ * I)).re = z.re - 2 := by simp
  rw [hre] at h
  have := abs_le.mp (le_trans h hz)
  linarith [this.1]
lemma norm_center_le (t₀ : ℝ) : ‖(2:ℂ) + t₀ * I‖ ≤ 2 + |t₀| := by
  calc ‖(2:ℂ) + t₀ * I‖ ≤ ‖(2:ℂ)‖ + ‖(t₀:ℂ) * I‖ := norm_add_le _ _
    _ = 2 + |t₀| := by simp
lemma disk_norm_le {t₀ : ℝ} {z : ℂ} (hz : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    ‖z‖ ≤ |t₀| + 15/4 := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  calc ‖z‖ = ‖(z - ((2:ℂ) + t₀ * I)) + ((2:ℂ) + t₀ * I)‖ := by ring_nf
    _ ≤ ‖z - ((2:ℂ) + t₀ * I)‖ + ‖(2:ℂ) + t₀ * I‖ := norm_add_le _ _
    _ ≤ 7/4 + (2 + |t₀|) := add_le_add hz (norm_center_le t₀)
    _ = |t₀| + 15/4 := by ring
lemma re_center (t₀ : ℝ) : ((2:ℂ) + t₀ * I).re = 2 := by simp
theorem sum_ord_LFunction_disk_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (t₀ : ℝ) {F : Finset ℂ}
    (hF : ∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
      ≤ 112 * Real.log (N * (|t₀| + 2)) := by
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ N * (|t₀| + 2) := by nlinarith
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hM : (1:ℝ) ≤ 15 * N * (|t₀| + 2) := by nlinarith
  have hlow : 1/6 ≤ ‖DirichletCharacter.LFunction χ ((2:ℂ) + t₀ * I)‖ := by
    have h13 := one_third_le_norm_LFunction_of_two_le_re χ
      (s := (2:ℂ) + t₀ * I) (by rw [re_center])
    linarith
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ),
      ‖DirichletCharacter.LFunction χ z‖ ≤ 15 * N * (|t₀| + 2) := by
    intro z hz
    have hz' : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) := sphere_subset_closedBall hz
    have h1 := norm_LFunction_le_of_one_quarter_le_re χ hχ (disk_re_ge hz')
    have h2 := disk_norm_le hz'
    nlinarith
  have key := sum_analyticOrderNatAt_le hA hM hlow hbd hF
  have hlog : Real.log (6 * (15 * N * (|t₀| + 2))) ≤ 8 * Real.log (N * (|t₀| + 2)) := by
    have h : (6:ℝ) * (15 * N * (|t₀| + 2)) = 90 * (N * (|t₀| + 2)) := by ring
    rw [h]
    exact log_ninety_mul_le hX2
  linarith
end Disks
section BoxCount
end BoxCount
section Interface
end Interface
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
lemma log_fortyfive_mul_le {X : ℝ} (hX : 2 ≤ X) :
    Real.log (45 * X) ≤ 7 * Real.log X := by
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : Real.log (45 * X) = Real.log 45 + Real.log X :=
    Real.log_mul (by norm_num) (ne_of_gt hX0)
  have h45 : (45 : ℝ) ≤ X ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hX 6
    nlinarith
  have h2 : Real.log 45 ≤ Real.log (X ^ 6) := Real.log_le_log (by norm_num) h45
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith
lemma log_sixteen_le : Real.log 16 ≤ 2.78 := by
  have h : (16 : ℝ) = 2 ^ 4 := by norm_num
  rw [h, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith
lemma accPt_closedBall {c : ℂ} {r : ℝ} (hr : 0 < r) {x : ℂ}
    (hx : x ∈ closedBall c r) : AccPt x (𝓟 (closedBall c r)) := by
  have hnt : (closedBall c r).Nontrivial := by
    refine ⟨c, mem_closedBall_self hr.le, c + r, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      simp [abs_of_pos hr]
    · intro h
      have h0 : (r : ℂ) = 0 := by linear_combination h.symm
      exact hr.ne' (Complex.ofReal_eq_zero.mp h0)
  have hpre : Preperfect (closedBall c r) :=
    IsPreconnected.preperfect_of_nontrivial hnt
      (convex_closedBall c r).isPreconnected
  exact hpre x hx
lemma eq_on_of_meromorphic_of_codiscreteWithin {f g : ℂ → ℂ} {U : Set ℂ}
    (hU : ∀ x ∈ U, AccPt x (𝓟 U))
    (hf : ∀ x ∈ U, MeromorphicAt f x) (hg : ∀ x ∈ U, MeromorphicAt g x)
    (hfc : ∀ x ∈ U, ContinuousAt f x) (hgc : ∀ x ∈ U, ContinuousAt g x)
    (h : f =ᶠ[Filter.codiscreteWithin U] g) : ∀ x ∈ U, f x = g x := by
  intro x hx
  have hev : f =ᶠ[𝓝[≠] x] g :=
    (hf x hx).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin
      (hg x hx) hx (hU x hx) h
  have h1 : Tendsto f (𝓝[≠] x) (𝓝 (f x)) :=
    ((hfc x hx).tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g (𝓝[≠] x) (𝓝 (g x)) :=
    ((hgc x hx).tendsto).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto f (𝓝[≠] x) (𝓝 (g x)) := h2.congr' hev.symm
  exact tendsto_nhds_unique h1 h3
end Helpers
section ZeroDisk
variable {N : ℕ} [NeZero N]
def LZerosDisk (χ : DirichletCharacter ℂ N) (t₀ : ℝ) : Set ℂ :=
  {s ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ) | DirichletCharacter.LFunction χ s = 0}
lemma LFunction_two_ne_zero (χ : DirichletCharacter ℂ N) :
    DirichletCharacter.LFunction χ 2 ≠ 0 := by
  intro h
  have h13 := one_third_le_norm_LFunction_of_two_le_re χ (s := 2) (by norm_num)
  rw [h, norm_zero] at h13
  linarith
lemma finite_LZerosDisk (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t₀ : ℝ) :
    (LZerosDisk χ t₀).Finite :=
  finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
    (LFunction_two_ne_zero χ) (isCompact_closedBall _ _)
open scoped Classical in
noncomputable def zeroDiskFinset (χ : DirichletCharacter ℂ N) (t₀ : ℝ) : Finset ℂ :=
  if h : (LZerosDisk χ t₀).Finite then h.toFinset else ∅
lemma mem_zeroDiskFinset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {t₀ : ℝ} {ρ : ℂ} :
    ρ ∈ zeroDiskFinset χ t₀ ↔
      ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)
        ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [zeroDiskFinset, dif_pos (finite_LZerosDisk χ hχ t₀), Set.Finite.mem_toFinset]
  rfl
lemma sum_ord_zeroDiskFinset_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t₀ : ℝ) :
    (∑ ρ ∈ zeroDiskFinset χ t₀,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
      ≤ 112 * Real.log (N * (|t₀| + 2)) :=
  sum_ord_LFunction_disk_le χ hχ t₀
    (fun _ρ hρ => ((mem_zeroDiskFinset hχ).mp hρ).1)
end ZeroDisk
section Factorization
variable {N : ℕ} [NeZero N]
lemma analyticOrderAt_ne_top_on_disk {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (t₀ : ℝ) {u : ℂ} (hu : u ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    analyticOrderAt (DirichletCharacter.LFunction χ) u ≠ ⊤ := by
  intro htop
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 u] 0 := by
    filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
  have hEq : Set.EqOn (DirichletCharacter.LFunction χ) 0
      (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :=
    hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall _ _).isPreconnected hu hev
  have hc : DirichletCharacter.LFunction χ ((2:ℂ) + t₀ * I) = 0 :=
    hEq (mem_closedBall_self (by norm_num))
  have h13 := one_third_le_norm_LFunction_of_two_le_re χ
    (s := (2:ℂ) + t₀ * I) (by rw [re_center])
  rw [hc, norm_zero] at h13
  linarith
theorem exists_LFunction_factorization {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (t₀ : ℝ) :
    ∃ h : ℂ → ℂ,
      AnalyticOnNhd ℂ h (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) ∧
      (∀ z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ),
        DirichletCharacter.LFunction χ z
          = (∏ ρ ∈ zeroDiskFinset χ t₀,
              (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) ∧
      (∀ z ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ), h z ≠ 0) := by
  classical
  set c : ℂ := (2:ℂ) + t₀ * I with hcdef
  set U : Set ℂ := closedBall c (7/4 : ℝ) with hUdef
  set L : ℂ → ℂ := DirichletCharacter.LFunction χ with hLdef
  set m : ℂ → ℕ := fun ρ => analyticOrderNatAt L ρ with hmdef
  have hL_diff : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hA : AnalyticOnNhd ℂ L U := fun z _ => hL_diff.analyticAt z
  have hMero : MeromorphicOn L U := hA.meromorphicOn
  have hUc : IsCompact U := isCompact_closedBall c (7/4 : ℝ)
  have hordU : ∀ u ∈ U, analyticOrderAt L u ≠ ⊤ := fun u hu =>
    analyticOrderAt_ne_top_on_disk hχ t₀ hu
  have h₂f : ∀ u : U, meromorphicOrderAt L u ≠ ⊤ := by
    intro u
    rw [(hA u u.2).meromorphicOrderAt_eq, ne_eq, ENat.map_eq_top_iff]
    exact hordU u u.2
  have h₃f : (MeromorphicOn.divisor L U).support.Finite :=
    (MeromorphicOn.divisor L U).finiteSupport hUc
  obtain ⟨g, hg_an, hg_ne, heq⟩ := hMero.extract_zeros_poles h₂f h₃f
  have hDval : ∀ u ∈ U, MeromorphicOn.divisor L U u = (m u : ℤ) := by
    intro u hu
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu,
      ← Nat.cast_analyticOrderNatAt (hordU u hu)]
    rfl
  set Z : Finset ℂ := h₃f.toFinset with hZdef
  have hZsubU : ∀ u ∈ Z, u ∈ U := fun u hu =>
    (MeromorphicOn.divisor L U).supportWithinDomain (h₃f.mem_toFinset.mp hu)
  have hZzero : ∀ u ∈ Z, L u = 0 := by
    intro u hu
    have hne : MeromorphicOn.divisor L U u ≠ 0 := h₃f.mem_toFinset.mp hu
    by_contra hLu
    have h0 : analyticOrderAt L u = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hLu)
    have h1 : m u = 0 := by rw [hmdef]; simp [analyticOrderNatAt, h0]
    rw [hDval u (hZsubU u hu), h1] at hne
    exact hne (by norm_num)
  have hKsubZ : ∀ ρ ∈ zeroDiskFinset χ t₀, ρ ∈ Z := by
    intro ρ hρ
    obtain ⟨hρ13, hρ0⟩ := (mem_zeroDiskFinset hχ).mp hρ
    have hρU : ρ ∈ U := closedBall_subset_closedBall (by norm_num) hρ13
    rw [hZdef, h₃f.mem_toFinset]
    show MeromorphicOn.divisor L U ρ ≠ 0
    rw [hDval ρ hρU]
    have hne0 : analyticOrderAt L ρ ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨hL_diff.analyticAt ρ, hρ0⟩
    have h1 : m ρ ≠ 0 := by
      rw [hmdef]
      intro h0
      rcases ENat.toNat_eq_zero.mp h0 with h | h
      · exact hne0 h
      · exact hordU ρ hρU h
    exact_mod_cast h1
  have hZ13 : ∀ u ∈ Z, u ∈ closedBall c (13/8 : ℝ) → u ∈ zeroDiskFinset χ t₀ :=
    fun u hu h13 => (mem_zeroDiskFinset hχ).mpr ⟨h13, hZzero u hu⟩
  have hPfull : (∏ᶠ u, (· - u) ^ (MeromorphicOn.divisor L U u))
      = fun z => ∏ u ∈ Z, (z - u) ^ (m u) := by
    have hsub : (fun u => (· - u) ^ (MeromorphicOn.divisor L U u)).mulSupport ⊆ ↑Z := by
      rw [Function.FactorizedRational.mulSupport]
      intro u hu
      have : MeromorphicOn.divisor L U u ≠ 0 := hu
      simpa [hZdef, h₃f.mem_toFinset] using this
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z
    rw [Finset.prod_apply]
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [Pi.pow_apply, hDval u (hZsubU u hu), zpow_natCast]
  have hProdDiff : ∀ S : Finset ℂ, Differentiable ℂ (fun z => ∏ u ∈ S, (z - u) ^ (m u)) := by
    intro S
    have hrw : (fun z => ∏ u ∈ S, (z - u) ^ (m u))
        = ∏ u ∈ S, fun z => (z - u) ^ (m u) := by
      funext z; rw [Finset.prod_apply]
    rw [hrw]
    apply Differentiable.finsetProd
    intro u _
    exact (differentiable_id.sub_const u).pow _
  have hfac : ∀ z ∈ U, L z = (∏ u ∈ Z, (z - u) ^ (m u)) * g z := by
    have heq' : L =ᶠ[Filter.codiscreteWithin U]
        fun z => (∏ u ∈ Z, (z - u) ^ (m u)) * g z := by
      filter_upwards [heq] with z hz
      calc L z = ((∏ᶠ u, (· - u) ^ (MeromorphicOn.divisor L U u)) • g) z := hz
        _ = (∏ᶠ u, (· - u) ^ (MeromorphicOn.divisor L U u)) z * g z := by
            simp [Pi.smul_apply']
        _ = (∏ u ∈ Z, (z - u) ^ (m u)) * g z := by rw [hPfull]
    have hUacc : ∀ x ∈ U, AccPt x (𝓟 U) := fun x hx =>
      accPt_closedBall (by norm_num) hx
    exact eq_on_of_meromorphic_of_codiscreteWithin hUacc
      (fun x hx => (hA x hx).meromorphicAt)
      (fun x hx => (((hProdDiff Z).analyticAt x).mul (hg_an x hx)).meromorphicAt)
      (fun x _hx => hL_diff.continuous.continuousAt)
      (fun x hx => ((hProdDiff Z).continuous.continuousAt.mul
        (hg_an x hx).continuousAt))
      heq'
  have hKZ : zeroDiskFinset χ t₀ ⊆ Z := fun ρ hρ => hKsubZ ρ hρ
  refine ⟨fun z => (∏ u ∈ Z \ zeroDiskFinset χ t₀, (z - u) ^ (m u)) * g z, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hProdDiff _).analyticAt x).mul (hg_an x hx)
  · intro z hz
    rw [hfac z hz, ← Finset.prod_sdiff hKZ]
    ring
  · intro z hz13
    have hzU : z ∈ U := closedBall_subset_closedBall (by norm_num) hz13
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]
      intro u hu
      apply pow_ne_zero
      rw [sub_ne_zero]
      intro hzu
      rw [Finset.mem_sdiff] at hu
      exact hu.2 (hZ13 u hu.1 (hzu ▸ hz13))
    · exact hg_ne ⟨z, hzU⟩
end Factorization
section AnalyticLog
lemma exists_exp_eq_of_forall_ne_zero {h : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (han : ∀ z ∈ ball c r, AnalyticAt ℂ h z)
    (hne : ∀ z ∈ ball c r, h z ≠ 0) :
    ∃ φ : ℂ → ℂ, (∀ z ∈ ball c r, HasDerivAt φ (deriv h z / h z) z) ∧
      (∀ z ∈ ball c r, Complex.exp (φ z) = h z) := by
  have hcball : c ∈ ball c r := mem_ball_self hr
  have hq_diff : DifferentiableOn ℂ (fun z => deriv h z / h z) (ball c r) := by
    intro z hz
    exact (((han z hz).deriv.differentiableAt).div
      (han z hz).differentiableAt (hne z hz)).differentiableWithinAt
  obtain ⟨F, hFc, hF⟩ := (hq_diff.isExactOn_ball).with_val_at c (Complex.log (h c))
  have hderiv : ∀ z ∈ ball c r,
      HasDerivWithinAt (fun w => h w * Complex.exp (-F w)) 0 (ball c r) z := by
    intro z hz
    have h1 : HasDerivAt h (deriv h z) z := (han z hz).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w => Complex.exp (-F w))
        (Complex.exp (-F z) * -(deriv h z / h z)) z := ((hF z hz).neg).cexp
    have h3 : HasDerivAt (fun w => h w * Complex.exp (-F w)) 0 z := by
      have h4 := h1.mul h2
      beta_reduce at h4
      have hz0 : h z ≠ 0 := hne z hz
      have hval : deriv h z * Complex.exp (-F z)
          + h z * (Complex.exp (-F z) * -(deriv h z / h z)) = 0 := by
        field_simp
        ring
      rw [hval] at h4
      exact h4
    exact h3.hasDerivWithinAt
  have hu : ∀ z ∈ ball c r, h z * Complex.exp (-F z) = 1 := by
    intro z hz
    have hkey := (convex_ball c r).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv (C := 0) (fun w _ => by simp) hcball hz
    have h0 : h z * Complex.exp (-F z) = h c * Complex.exp (-F c) := by
      have h1 : ‖h z * Complex.exp (-F z) - h c * Complex.exp (-F c)‖ ≤ 0 := by
        simpa using hkey
      have := norm_le_zero_iff.mp h1
      linear_combination this
    rw [h0, hFc, Complex.exp_neg, Complex.exp_log (hne c hcball),
      mul_inv_cancel₀ (hne c hcball)]
  refine ⟨F, hF, fun z hz => ?_⟩
  have h1 := hu z hz
  rw [Complex.exp_neg] at h1
  exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp h1).symm
end AnalyticLog
section BCSchwarz
lemma norm_logDeriv_le_of_log_norm_bound {h : ℂ → ℂ} {c : ℂ} {M : ℝ} (hM : 0 < M)
    (han : ∀ z ∈ ball c (13/8 : ℝ), AnalyticAt ℂ h z)
    (hne : ∀ z ∈ ball c (13/8 : ℝ), h z ≠ 0)
    (hre : ∀ z ∈ ball c (13/8 : ℝ), Real.log ‖h z‖ - Real.log ‖h c‖ ≤ M)
    {s : ℂ} (hs : s ∈ closedBall c (3/2 : ℝ)) :
    ‖deriv h s / h s‖ ≤ 1600 * M := by
  have hc_ball : c ∈ ball c (13/8 : ℝ) := mem_ball_self (by norm_num)
  obtain ⟨φ, hφd, hφe⟩ := exists_exp_eq_of_forall_ne_zero (by norm_num) han hne
  have hφre : ∀ z ∈ ball c (13/8 : ℝ), (φ z).re = Real.log ‖h z‖ := by
    intro z hz
    have h1 : ‖h z‖ = Real.exp (φ z).re := by rw [← hφe z hz, Complex.norm_exp]
    rw [h1, Real.log_exp]
  have hmemtrans : ∀ w : ℂ, w ∈ ball (0:ℂ) (13/8 : ℝ) → c + w ∈ ball c (13/8 : ℝ) := by
    intro w hw
    rw [mem_ball, dist_zero_right] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw
  have hψderiv : ∀ w ∈ ball (0:ℂ) (13/8 : ℝ),
      HasDerivAt (fun w => φ (c + w) - φ c) (deriv h (c + w) / h (c + w)) w := by
    intro w hw
    have h1 := hφd (c + w) (hmemtrans w hw)
    have h2 : HasDerivAt (fun x : ℂ => c + x) 1 w := (hasDerivAt_id w).const_add c
    have h3 : HasDerivAt (fun x : ℂ => φ (c + x))
        (deriv h (c + w) / h (c + w) * 1) w := h1.comp w h2
    rw [mul_one] at h3
    exact h3.sub_const (φ c)
  have hψdiff : DifferentiableOn ℂ (fun w => φ (c + w) - φ c) (ball (0:ℂ) (13/8 : ℝ)) :=
    fun w hw => ((hψderiv w hw).differentiableAt).differentiableWithinAt
  have hψ0 : (fun w => φ (c + w) - φ c) 0 = 0 := by simp
  have hψre : Set.MapsTo (fun w => φ (c + w) - φ c) (ball (0:ℂ) (13/8 : ℝ))
      {z : ℂ | z.re ≤ M} := by
    intro w hw
    have hz := hmemtrans w hw
    show (φ (c + w) - φ c).re ≤ M
    rw [Complex.sub_re, hφre _ hz, hφre c hc_ball]
    exact hre _ hz
  have hBC : ∀ w : ℂ, ‖w‖ ≤ 25/16 → ‖φ (c + w) - φ c‖ ≤ 50 * M := by
    intro w hw
    have hwball : w ∈ ball (0:ℂ) (13/8 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have h1 := Complex.borelCaratheodory_zero hM hψdiff hψre
      (by norm_num : (0:ℝ) < 13/8) hwball hψ0
    have hden : (1/16 : ℝ) ≤ 13/8 - ‖w‖ := by linarith
    calc ‖φ (c + w) - φ c‖ ≤ 2 * M * ‖w‖ / (13/8 - ‖w‖) := by
          simpa using h1
      _ ≤ (2 * M * (25/16)) / (1/16) :=
          div_le_div₀ (by positivity)
            (by nlinarith [norm_nonneg w]) (by norm_num) hden
      _ = 50 * M := by ring
  have hw₀ : ‖s - c‖ ≤ 3/2 := by
    rw [mem_closedBall, dist_eq_norm] at hs
    exact hs
  have hmaps : Set.MapsTo (fun w => φ (c + w) - φ c) (ball (s - c) (1/16 : ℝ))
      (closedBall ((fun w => φ (c + w) - φ c) (s - c)) (100 * M)) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hwn : ‖w‖ ≤ 25/16 := by
      calc ‖w‖ = ‖(w - (s - c)) + (s - c)‖ := by ring_nf
        _ ≤ ‖w - (s - c)‖ + ‖s - c‖ := norm_add_le _ _
        _ ≤ 25/16 := by linarith
    rw [mem_closedBall, dist_eq_norm]
    calc ‖(φ (c + w) - φ c) - (φ (c + (s - c)) - φ c)‖
        ≤ ‖φ (c + w) - φ c‖ + ‖φ (c + (s - c)) - φ c‖ := norm_sub_le _ _
      _ ≤ 50 * M + 50 * M := add_le_add (hBC w hwn) (hBC (s - c) (by linarith))
      _ = 100 * M := by ring
  have hψdiff' : DifferentiableOn ℂ (fun w => φ (c + w) - φ c)
      (ball (s - c) (1/16 : ℝ)) := by
    apply hψdiff.mono
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball, dist_zero_right]
    calc ‖w‖ = ‖(w - (s - c)) + (s - c)‖ := by ring_nf
      _ ≤ ‖w - (s - c)‖ + ‖s - c‖ := norm_add_le _ _
      _ < 13/8 := by linarith
  have hSch := Complex.norm_deriv_le_div_of_mapsTo_ball hψdiff' hmaps
    (by norm_num : (0:ℝ) < 1/16)
  have hderiv_eq : deriv (fun w => φ (c + w) - φ c) (s - c) = deriv h s / h s := by
    have h1 := hψderiv (s - c) (by
      rw [mem_ball, dist_zero_right]
      linarith)
    have h2 : c + (s - c) = s := by ring
    rw [h2] at h1
    exact h1.deriv
  rw [hderiv_eq] at hSch
  calc ‖deriv h s / h s‖ ≤ 100 * M / (1/16) := hSch
    _ = 1600 * M := by ring
end BCSchwarz
section Landau
variable {N : ℕ} [NeZero N]
theorem norm_logDeriv_sub_sum_zeroDiskFinset_le {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (t₀ : ℝ) {s : ℂ}
    (hs : s ∈ closedBall ((2:ℂ) + t₀ * I) (3/2 : ℝ))
    (hLs : DirichletCharacter.LFunction χ s ≠ 0) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      - ∑ ρ ∈ zeroDiskFinset χ t₀,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖
      ≤ 520000 * Real.log ((N : ℝ) * (|t₀| + 2)) := by
  obtain ⟨h, hh_an, hh_fac, hh_ne⟩ := exists_LFunction_factorization hχ t₀
  set c : ℂ := (2:ℂ) + t₀ * I with hcdef
  set X : ℝ := (N : ℝ) * (|t₀| + 2) with hXdef
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ X := by rw [hXdef]; nlinarith
  have hX0 : (0:ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set n : ℕ := ∑ ρ ∈ zeroDiskFinset χ t₀,
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ with hndef
  have hn : (n : ℝ) ≤ 112 * Real.log X := by
    have h0 := sum_ord_zeroDiskFinset_le hχ t₀
    rw [hndef]
    push_cast
    exact h0
  have hs13 : s ∈ ball c (13/8 : ℝ) := by
    rw [mem_closedBall] at hs
    rw [mem_ball]
    linarith
  have hs13c : s ∈ closedBall c (13/8 : ℝ) := ball_subset_closedBall hs13
  have hsU : s ∈ closedBall c (7/4 : ℝ) :=
    closedBall_subset_closedBall (by norm_num) hs13c
  have hball13_sub : ball c (13/8 : ℝ) ⊆ closedBall c (7/4 : ℝ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hsphere : ∀ z ∈ sphere c (7/4 : ℝ), ‖h z‖ ≤ 15 * X * 8^n := by
    intro z hz
    have hzU : z ∈ closedBall c (7/4 : ℝ) := sphere_subset_closedBall hz
    have hLz : ‖DirichletCharacter.LFunction χ z‖ ≤ 15 * X := by
      have h1 := norm_LFunction_le_of_one_quarter_le_re χ hχ (disk_re_ge hzU)
      have h2 := disk_norm_le hzU
      rw [hXdef]
      nlinarith
    have hPz : ((1:ℝ)/8)^n ≤ ‖∏ ρ ∈ zeroDiskFinset χ t₀,
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ‖ := by
      rw [norm_prod, hndef, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun ρ _ => by positivity) (fun ρ hρ => ?_)
      rw [norm_pow]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      have hρc : dist ρ c ≤ 13/8 :=
        mem_closedBall.mp ((mem_zeroDiskFinset hχ).mp hρ).1
      have hzc : dist z c = 7/4 := mem_sphere.mp hz
      have htri := dist_triangle z ρ c
      rw [← dist_eq_norm]
      linarith
    have h8n : (0:ℝ) < (1/8:ℝ)^n := by positivity
    have h1 : (1/8:ℝ)^n * ‖h z‖ ≤ 15 * X := by
      calc (1/8:ℝ)^n * ‖h z‖
          ≤ ‖∏ ρ ∈ zeroDiskFinset χ t₀,
              (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ‖ * ‖h z‖ :=
            mul_le_mul_of_nonneg_right hPz (norm_nonneg _)
        _ = ‖DirichletCharacter.LFunction χ z‖ := by rw [hh_fac z hzU, norm_mul]
        _ ≤ 15 * X := hLz
    have h2 : ‖h z‖ ≤ 15 * X / (1/8:ℝ)^n := (le_div_iff₀' h8n).mpr h1
    calc ‖h z‖ ≤ 15 * X / (1/8:ℝ)^n := h2
      _ = 15 * X * 8^n := by
          rw [one_div, inv_pow, div_eq_mul_inv, inv_inv]
  have hball_bound : ∀ z ∈ closedBall c (7/4 : ℝ), ‖h z‖ ≤ 15 * X * 8^n := by
    intro z hz
    have hd : DiffContOnCl ℂ h (ball c (7/4 : ℝ)) := by
      refine ⟨fun w hw => (hh_an w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt, ?_⟩
      rw [closure_ball c (by norm_num : (7/4:ℝ) ≠ 0)]
      exact fun w hw => (hh_an w hw).continuousAt.continuousWithinAt
    have hfr : ∀ w ∈ frontier (ball c (7/4 : ℝ)), ‖h w‖ ≤ 15 * X * 8^n := by
      rw [frontier_ball c (by norm_num : (7/4:ℝ) ≠ 0)]
      exact hsphere
    have hcl : z ∈ closure (ball c (7/4 : ℝ)) := by
      rw [closure_ball c (by norm_num : (7/4:ℝ) ≠ 0)]
      exact hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfr hcl
  have hcU : c ∈ closedBall c (7/4 : ℝ) := mem_closedBall_self (by norm_num)
  have hc13 : c ∈ closedBall c (13/8 : ℝ) := mem_closedBall_self (by norm_num)
  have hLc : 1/3 ≤ ‖DirichletCharacter.LFunction χ c‖ :=
    one_third_le_norm_LFunction_of_two_le_re χ (by rw [hcdef, re_center])
  have hPc : ‖∏ ρ ∈ zeroDiskFinset χ t₀,
      (c - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ‖ ≤ 2^n := by
    rw [norm_prod, hndef, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun ρ _ => by positivity) (fun ρ hρ => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have hρc : dist ρ c ≤ 13/8 :=
      mem_closedBall.mp ((mem_zeroDiskFinset hχ).mp hρ).1
    rw [← dist_eq_norm, dist_comm]
    linarith
  have hhc : (1/3:ℝ) * (1/2)^n ≤ ‖h c‖ := by
    have heq : ‖DirichletCharacter.LFunction χ c‖
        = ‖∏ ρ ∈ zeroDiskFinset χ t₀,
            (c - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ‖ * ‖h c‖ := by
      rw [hh_fac c hcU, norm_mul]
    have hhalf : ((1/2:ℝ))^n * 2^n = 1 := by
      rw [← mul_pow]
      norm_num
    have h2n : (0:ℝ) < (2:ℝ)^n := by positivity
    have h1 : 1/3 ≤ 2^n * ‖h c‖ := by
      have h2 : ‖∏ ρ ∈ zeroDiskFinset χ t₀,
          (c - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ‖ * ‖h c‖
          ≤ 2^n * ‖h c‖ :=
        mul_le_mul_of_nonneg_right hPc (norm_nonneg _)
      linarith [heq ▸ hLc]
    nlinarith [norm_nonneg (h c), pow_pos (by norm_num : (0:ℝ) < 1/2) n]
  have hM0 : (0:ℝ) < 325 * Real.log X := by linarith
  have hre : ∀ z ∈ ball c (13/8 : ℝ),
      Real.log ‖h z‖ - Real.log ‖h c‖ ≤ 325 * Real.log X := by
    intro z hz
    have hz74 : z ∈ closedBall c (7/4 : ℝ) := hball13_sub hz
    have hz13 : z ∈ closedBall c (13/8 : ℝ) := ball_subset_closedBall hz
    have hpos : 0 < ‖h z‖ := norm_pos_iff.mpr (hh_ne z hz13)
    have hposc : 0 < ‖h c‖ := norm_pos_iff.mpr (hh_ne c hc13)
    have h1 : Real.log ‖h z‖ ≤ Real.log (15 * X * 8^n) :=
      Real.log_le_log hpos (hball_bound z hz74)
    have h2 : Real.log ((1/3:ℝ) * (1/2)^n) ≤ Real.log ‖h c‖ :=
      Real.log_le_log (by positivity) hhc
    have h3 : Real.log (15 * X * 8^n)
        = Real.log 15 + Real.log X + n * Real.log 8 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hX0), Real.log_pow]
    have h4 : Real.log ((1/3:ℝ) * (1/2)^n)
        = -Real.log 3 - n * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        one_div, Real.log_inv, one_div, Real.log_inv]
      ring
    have h45 : Real.log 15 + Real.log 3 = Real.log 45 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h16 : Real.log 8 + Real.log 2 = Real.log 16 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h6 : Real.log (45 * X) ≤ 7 * Real.log X := log_fortyfive_mul_le hX2
    have h7 : Real.log (45 * X) = Real.log 45 + Real.log X :=
      Real.log_mul (by norm_num) (ne_of_gt hX0)
    have h8 : Real.log 16 ≤ 2.78 := log_sixteen_le
    have h16nn : (0:ℝ) ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    have h9 : (n:ℝ) * Real.log 16 ≤ 112 * Real.log X * 2.78 :=
      mul_le_mul hn h8 h16nn (by linarith)
    have h10 : (n:ℝ) * Real.log 8 + n * Real.log 2 = n * Real.log 16 := by
      rw [← h16]
      ring
    linarith
  have hbound := norm_logDeriv_le_of_log_norm_bound hM0
    (fun z hz => hh_an z (hball13_sub hz))
    (fun z hz => hh_ne z (ball_subset_closedBall hz)) hre hs
  have hPdiff : Differentiable ℂ (fun z => ∏ ρ ∈ zeroDiskFinset χ t₀,
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) := by
    have hrw : (fun z => ∏ ρ ∈ zeroDiskFinset χ t₀,
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
        = ∏ ρ ∈ zeroDiskFinset χ t₀,
          fun z => (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
      funext z
      rw [Finset.prod_apply]
    rw [hrw]
    apply Differentiable.finsetProd
    intro u _
    exact (differentiable_id.sub_const u).pow _
  have hPs_ne : (∏ ρ ∈ zeroDiskFinset χ t₀,
      (s - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ρ hρ
    apply pow_ne_zero
    rw [sub_ne_zero]
    intro hsρ
    exact hLs (hsρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2)
  have hhs_ne : h s ≠ 0 := hh_ne s hs13c
  have hh_diffAt : DifferentiableAt ℂ h s := (hh_an s hsU).differentiableAt
  have hnb : DirichletCharacter.LFunction χ =ᶠ[𝓝 s]
      fun z => (∏ ρ ∈ zeroDiskFinset χ t₀,
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z := by
    filter_upwards [isOpen_ball.mem_nhds hs13] with z hz
    exact hh_fac z (hball13_sub hz)
  have hd1 : deriv (DirichletCharacter.LFunction χ) s
      = deriv (fun z => (∏ ρ ∈ zeroDiskFinset χ t₀,
          (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) s :=
    hnb.deriv_eq
  have hval : DirichletCharacter.LFunction χ s
      = (∏ ρ ∈ zeroDiskFinset χ t₀,
          (s - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h s :=
    hh_fac s hsU
  have hld : logDeriv (fun z => (∏ ρ ∈ zeroDiskFinset χ t₀,
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) s
      = logDeriv (fun z => ∏ ρ ∈ zeroDiskFinset χ t₀,
          (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
        + logDeriv h s :=
    logDeriv_mul s hPs_ne hhs_ne (hPdiff s) hh_diffAt
  have hPld : logDeriv (fun z => ∏ ρ ∈ zeroDiskFinset χ t₀,
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
      = ∑ ρ ∈ zeroDiskFinset χ t₀,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ) := by
    have h1 : logDeriv (fun z => ∏ ρ ∈ zeroDiskFinset χ t₀,
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
        = ∑ ρ ∈ zeroDiskFinset χ t₀,
          logDeriv (fun z =>
            (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s := by
      exact logDeriv_prod
        (f := fun ρ => fun z =>
          (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
        (fun ρ hρ => by
          apply pow_ne_zero
          rw [sub_ne_zero]
          intro hsρ
          exact hLs (hsρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2))
        (fun ρ _ => ((differentiable_id.sub_const ρ).pow _).differentiableAt)
    rw [h1]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hsρ : s - ρ ≠ 0 := by
      rw [sub_ne_zero]
      intro hsρ
      exact hLs (hsρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2)
    have h2 : logDeriv (fun z =>
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
        = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
          * logDeriv (fun z => z - ρ) s :=
      logDeriv_fun_pow ((differentiable_id.sub_const ρ).differentiableAt) _
    have h3 : logDeriv (fun z => z - ρ) s = 1 / (s - ρ) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [h2, h3]
    ring
  have hfinal : deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s
      - ∑ ρ ∈ zeroDiskFinset χ t₀,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)
      = deriv h s / h s := by
    have hLD : deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s
        = logDeriv (fun z => (∏ ρ ∈ zeroDiskFinset χ t₀,
            (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) s := by
      rw [logDeriv_apply, ← hd1, ← hval]
    rw [hLD, hld, hPld, logDeriv_apply]
    ring
  rw [hfinal]
  calc ‖deriv h s / h s‖ ≤ 1600 * (325 * Real.log X) := hbound
    _ = 520000 * Real.log X := by ring
end Landau
section GoodLine
variable {N : ℕ} [NeZero N]
lemma one_le_ord_of_mem_zeroDiskFinset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {t₀ : ℝ} {ρ : ℂ} (hρ : ρ ∈ zeroDiskFinset χ t₀) :
    1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  obtain ⟨hρ13, hρ0⟩ := (mem_zeroDiskFinset hχ).mp hρ
  have hρU : ρ ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) :=
    closedBall_subset_closedBall (by norm_num) hρ13
  have hne0 : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr
      ⟨(DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ, hρ0⟩
  have hnetop := analyticOrderAt_ne_top_on_disk hχ t₀ hρU
  rw [Nat.one_le_iff_ne_zero, analyticOrderNatAt]
  intro h0
  rcases ENat.toNat_eq_zero.mp h0 with h | h
  · exact hne0 h
  · exact hnetop h
end GoodLine
end Carmichael
end
section
open Complex Finset Metric Filter Carmichael
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Census
noncomputable section
lemma rpow_diff_le {u : ℝ} (hu : 0 < u) {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-u) - (x + 1) ^ (-u) ≤ u * x ^ (-u - 1) := by
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hderiv : ∀ y ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun y : ℝ => -(y ^ (-u))) (u * y ^ (-u - 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    have h0 := (Real.hasDerivAt_rpow_const (p := -u) (x := y) (Or.inl hy0)).neg
    rw [show -(-u * y ^ (-u - 1)) = u * y ^ (-u - 1) from by ring] at h0
    exact h0
  have hcont : ContinuousOn (fun y : ℝ => -(y ^ (-u))) (Set.Icc x (x + 1)) := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    exact ((Real.hasDerivAt_rpow_const (p := -u)
      (Or.inl hy0)).neg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => -(y ^ (-u)))
    (fun y => u * y ^ (-u - 1)) (by linarith : x < x + 1) hcont hderiv
  have hmono : c ^ (-u - 1) ≤ x ^ (-u - 1) :=
    Real.rpow_le_rpow_of_nonpos hx0 hc.1.le (by linarith)
  have heq : u * c ^ (-u - 1) = x ^ (-u) - (x + 1) ^ (-u) := by
    rw [hc', show x + 1 - x = 1 from by ring, div_one]
    ring
  nlinarith [hmono, hu.le]
lemma summable_zeta_rpow {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => (n:ℝ) ^ (-(1+u))) :=
  Real.summable_nat_rpow.mpr (by linarith)
lemma one_div_le_tsum_zeta {u : ℝ} (hu : 0 < u) :
    1 / u ≤ ∑' n : ℕ, (n:ℝ) ^ (-(1+u)) := by
  set T : ℝ := ∑' n : ℕ, (n:ℝ) ^ (-(1+u)) with hT
  have hsum := summable_zeta_rpow hu
  have hnonneg : ∀ n : ℕ, 0 ≤ (n:ℝ) ^ (-(1+u)) :=
    fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have key : ∀ N : ℕ, 1 - ((N:ℝ)+1) ^ (-u) ≤ u * T := by
    intro N
    have htel : ∑ i ∈ range N,
        ((((i:ℕ):ℝ)+1) ^ (-u) - (((i+1:ℕ):ℝ)+1) ^ (-u))
        = (((0:ℕ):ℝ)+1) ^ (-u) - (((N:ℕ):ℝ)+1) ^ (-u) :=
      Finset.sum_range_sub' (fun i : ℕ => (((i:ℕ):ℝ)+1) ^ (-u)) N
    have hstep : ∀ i ∈ range N,
        (((i:ℕ):ℝ)+1) ^ (-u) - (((i+1:ℕ):ℝ)+1) ^ (-u)
          ≤ u * (((i+1 : ℕ):ℕ):ℝ) ^ (-(1+u)) := by
      intro i _
      have h1 : (1:ℝ) ≤ (i:ℝ)+1 := by
        have := Nat.cast_nonneg (α := ℝ) i; linarith
      have h2 := rpow_diff_le hu h1
      push_cast
      calc ((i:ℝ)+1) ^ (-u) - ((i:ℝ)+1+1) ^ (-u)
          ≤ u * ((i:ℝ)+1) ^ (-u-1) := h2
        _ = u * ((i:ℝ)+1) ^ (-(1+u)) := by
            rw [show (-u-1 : ℝ) = -(1+u) from by ring]
    have hsum_le : ∑ i ∈ range N,
        ((((i:ℕ):ℝ)+1) ^ (-u) - (((i+1:ℕ):ℝ)+1) ^ (-u))
          ≤ u * ∑ i ∈ range N, (((i+1 : ℕ):ℕ):ℝ) ^ (-(1+u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hstep
    have hinj : ∀ x ∈ range N, ∀ y ∈ range N, x + 1 = y + 1 → x = y := by
      intro a _ b _ h; omega
    have himg : ∑ n ∈ (range N).image (fun i : ℕ => i + 1), (n:ℝ) ^ (-(1+u))
        = ∑ i ∈ range N, (((i+1 : ℕ):ℕ):ℝ) ^ (-(1+u)) := Finset.sum_image hinj
    have hle_T : ∑ n ∈ (range N).image (fun i : ℕ => i + 1),
        (n:ℝ) ^ (-(1+u)) ≤ T :=
      Summable.sum_le_tsum _ (fun n _ => hnonneg n) hsum
    have h01 : (((0:ℕ):ℝ)+1) ^ (-u) = 1 := by
      norm_num
    have hfin : ∑ i ∈ range N, (((i+1 : ℕ):ℕ):ℝ) ^ (-(1+u)) ≤ T := by
      rw [← himg]; exact hle_T
    have := htel
    nlinarith [hsum_le, hfin, hu.le, htel, h01]
  have hlim0 : Tendsto (fun N : ℕ => ((N:ℝ)+1) ^ (-u)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop hu).comp h1
  have hlim : Tendsto (fun N : ℕ => 1 - ((N:ℝ)+1) ^ (-u)) atTop (nhds 1) := by
    have := hlim0.const_sub 1
    simpa using this
  have h1uT : 1 ≤ u * T := le_of_tendsto' hlim key
  rw [div_le_iff₀ hu]
  linarith [h1uT]
lemma log_le_rpow_half {u : ℝ} (hu : 0 < u) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (2/u) * x ^ (u/2) := by
  have h0 : (0:ℝ) < x := by linarith
  have h1 : Real.log (x ^ (u/2)) ≤ x ^ (u/2) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h0 _)
  rw [Real.log_rpow h0] at h1
  have h2 : (u/2) * Real.log x ≤ x ^ (u/2) := by
    nlinarith [Real.rpow_pos_of_pos h0 (u/2)]
  have h3 : Real.log x = (2/u) * ((u/2) * Real.log x) := by
    field_simp
  rw [h3]
  have h4 : (0:ℝ) < 2/u := by positivity
  nlinarith [h2, h4]
lemma summable_log_rpow {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => Real.log n * (n:ℝ) ^ (-(1+u))) := by
  have hmaj : Summable (fun n : ℕ => (2/u) * (n:ℝ) ^ (-(1+u/2))) := by
    exact (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmaj
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have := Real.log_nonneg h1
      have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+u))
      positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
      positivity
    · have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have h0 : (0:ℝ) < (n:ℝ) := by linarith
      have h2 := log_le_rpow_half hu h1
      have h3 : Real.log n * (n:ℝ) ^ (-(1+u))
          ≤ ((2/u) * (n:ℝ) ^ (u/2)) * (n:ℝ) ^ (-(1+u)) := by
        have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+u))
        nlinarith
      have h4 : ((2/u) * (n:ℝ) ^ (u/2)) * (n:ℝ) ^ (-(1+u))
          = (2/u) * (n:ℝ) ^ (-(1+u/2)) := by
        rw [mul_assoc, ← Real.rpow_add h0,
          show u/2 + -(1+u) = -(1+u/2) from by ring]
      linarith [h3, h4.le, h4.ge]
lemma log_mul_rpow_decreasing {u a b : ℝ} (hu : 0 < u) (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log b * b ^ (-(1+u)) ≤ Real.log a * a ^ (-(1+u)) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  have hla : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha0]
    have := Real.exp_one_lt_d9
    linarith
  have hba1 : 1 ≤ b / a := (one_le_div ha0).mpr hab
  have h1 : Real.log b ≤ Real.log a * (b / a) := by
    have h2 : Real.log b = Real.log a + Real.log (b/a) := by
      rw [← Real.log_mul ha0.ne' (by positivity : (b/a : ℝ) ≠ 0)]
      congr 1
      field_simp
    have h3 : Real.log (b/a) ≤ b/a - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    nlinarith [hla, hba1]
  have h5 : b ^ (-u) ≤ a ^ (-u) :=
    Real.rpow_le_rpow_of_nonpos ha0 hab (by linarith)
  have h6 : (b/a) * b ^ (-(1+u)) ≤ a ^ (-(1+u)) := by
    have hbrw : b ^ (-(1+u)) = b ^ (-u) * b⁻¹ := by
      rw [← Real.rpow_neg_one b, ← Real.rpow_add hb0]
      congr 1; ring
    have harw : a ^ (-(1+u)) = a ^ (-u) * a⁻¹ := by
      rw [← Real.rpow_neg_one a, ← Real.rpow_add ha0]
      congr 1; ring
    rw [hbrw, harw]
    have hrw : (b/a) * (b ^ (-u) * b⁻¹) = b ^ (-u) * a⁻¹ := by
      field_simp
    rw [hrw]
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  have hlogb0 : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  have hrpb : 0 ≤ b ^ (-(1+u)) := Real.rpow_nonneg hb0.le _
  calc Real.log b * b ^ (-(1+u))
      ≤ (Real.log a * (b/a)) * b ^ (-(1+u)) :=
        mul_le_mul_of_nonneg_right h1 hrpb
    _ = Real.log a * ((b/a) * b ^ (-(1+u))) := by ring
    _ ≤ Real.log a * a ^ (-(1+u)) :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
lemma Gfun_hasDerivAt {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t ^ (-u) * (Real.log t / u + 1/u^2))
      (-(Real.log t * t ^ (-(1+u)))) t := by
  have hu' : u ≠ 0 := hu.ne'
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-u)) (-u * t ^ (-u - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun t : ℝ => Real.log t / u + 1/u^2) (t⁻¹ / u) t :=
    ((Real.hasDerivAt_log ht.ne').div_const u).add_const _
  have h3 := h1.mul h2
  have e1 : t ^ (-u - 1) = t ^ (-u) * t⁻¹ := by
    rw [show (-u - 1 : ℝ) = -u + (-1) from by ring, Real.rpow_add ht,
      Real.rpow_neg_one]
  have e2 : t ^ (-(1+u)) = t ^ (-u) * t⁻¹ := by
    rw [show (-(1 + u) : ℝ) = -u + (-1) from by ring, Real.rpow_add ht,
      Real.rpow_neg_one]
  have hval : -u * t ^ (-u - 1) * (Real.log t / u + 1 / u ^ 2) + t ^ (-u) * (t⁻¹ / u)
      = -(Real.log t * t ^ (-(1+u))) := by
    rw [e1, e2]
    field_simp
    ring
  have hfun : ((fun t : ℝ => t ^ (-u)) * fun t : ℝ => Real.log t / u + 1 / u ^ 2)
      = (fun t : ℝ => t ^ (-u) * (Real.log t / u + 1/u^2)) := rfl
  rw [hfun, hval] at h3
  exact h3
lemma log_rpow_le_G_diff {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 4 ≤ n) :
    Real.log n * (n:ℝ) ^ (-(1+u))
      ≤ ((n:ℝ)-1) ^ (-u) * (Real.log ((n:ℝ)-1) / u + 1/u^2)
          - (n:ℝ) ^ (-u) * (Real.log (n:ℝ) / u + 1/u^2) := by
  have hn4 : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hab : (n:ℝ) - 1 < (n:ℝ) := by linarith
  set G : ℝ → ℝ := fun t => t ^ (-u) * (Real.log t / u + 1/u^2) with hG
  have hcont : ContinuousOn G (Set.Icc ((n:ℝ)-1) (n:ℝ)) := by
    intro y hy
    have hy0 : (0:ℝ) < y := by have := hy.1; linarith
    exact (Gfun_hasDerivAt hu hy0).continuousAt.continuousWithinAt
  have hderiv : ∀ y ∈ Set.Ioo ((n:ℝ)-1) (n:ℝ),
      HasDerivAt G (-(Real.log y * y ^ (-(1+u)))) y := by
    intro y hy
    have hy0 : (0:ℝ) < y := by have := hy.1; linarith
    exact Gfun_hasDerivAt hu hy0
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope G
    (fun y => -(Real.log y * y ^ (-(1+u)))) hab hcont hderiv
  have hc3 : (3:ℝ) ≤ c := by have := hc.1; linarith
  have hmono := log_mul_rpow_decreasing hu hc3 hc.2.le
  have heq : G ((n:ℝ)-1) - G (n:ℝ) = Real.log c * c ^ (-(1+u)) := by
    have h := hc'
    rw [show (n:ℝ) - ((n:ℝ)-1) = 1 from by ring, div_one] at h
    have h' : -(Real.log c * c ^ (-(1+u))) = G (n:ℝ) - G ((n:ℝ)-1) := h
    linarith [h'.le, h'.ge]
  calc Real.log n * (n:ℝ) ^ (-(1+u))
      ≤ Real.log c * c ^ (-(1+u)) := hmono
    _ = G ((n:ℝ)-1) - G (n:ℝ) := heq.symm
lemma tsum_log_rpow_le {u : ℝ} (hu : 0 < u) (_hu1 : u ≤ 1) :
    ∑' n : ℕ, Real.log n * (n:ℝ) ^ (-(1+u)) ≤ 1/u^2 + 1.4/u + 0.9 := by
  have hnn : ∀ n : ℕ, 0 ≤ Real.log n * (n:ℝ) ^ (-(1+u)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have := Real.log_nonneg h1
      have := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+u))
      positivity
  have hu2 : (0:ℝ) < u^2 := by positivity
  have hB0 : (0:ℝ) ≤ 1/u^2 + 1.4/u := by positivity
  have hlog2 : Real.log 2 ≤ 0.6931472 := by linarith [Real.log_two_lt_d9]
  have hlog3 : Real.log 3 ≤ 1.3862944 := by
    calc Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 2 := by
          rw [show (4:ℝ) = 2^(2:ℕ) from by norm_num, Real.log_pow]
          push_cast; ring
      _ ≤ 1.3862944 := by linarith
  have e2 : Real.log 2 * (2:ℝ) ^ (-(1+u)) ≤ 0.3465736 := by
    have h1 : (2:ℝ) ^ (-(1+u)) ≤ 2 ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2:ℝ) ^ (-(1:ℝ)) = 1/2 := by
      rw [Real.rpow_neg_one]; norm_num
    have h3 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.log 2 * (2:ℝ) ^ (-(1+u))
        ≤ Real.log 2 * (1/2) := by
          apply mul_le_mul_of_nonneg_left _ h3
          rw [← h2]; exact h1
      _ ≤ 0.6931472 * (1/2) := by linarith
      _ ≤ 0.3465736 := by norm_num
  have e3 : Real.log 3 * (3:ℝ) ^ (-(1+u)) ≤ 0.4620982 := by
    have h1 : (3:ℝ) ^ (-(1+u)) ≤ 3 ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (3:ℝ) ^ (-(1:ℝ)) = 1/3 := by
      rw [Real.rpow_neg_one]; norm_num
    have h3 : (0:ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    calc Real.log 3 * (3:ℝ) ^ (-(1+u))
        ≤ Real.log 3 * (1/3) := by
          apply mul_le_mul_of_nonneg_left _ h3
          rw [← h2]; exact h1
      _ ≤ 1.3862944 * (1/3) := by linarith
      _ ≤ 0.4620982 := by norm_num
  set G : ℝ → ℝ := fun t => t ^ (-u) * (Real.log t / u + 1/u^2) with hG
  have hGnonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ G t := by
    intro t ht
    have h1 : (0:ℝ) ≤ t ^ (-u) := Real.rpow_nonneg (by linarith) _
    have h2 : (0:ℝ) ≤ Real.log t := Real.log_nonneg ht
    have h3 : (0:ℝ) ≤ Real.log t / u + 1/u^2 := by positivity
    exact mul_nonneg h1 h3
  have hG3 : G 3 ≤ 1.4/u + 1/u^2 := by
    have h1 : (3:ℝ) ^ (-u) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hl3 : (0:ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h2 : (0:ℝ) ≤ Real.log 3 / u + 1/u^2 := by positivity
    have h3 : G 3 ≤ Real.log 3 / u + 1/u^2 := by
      calc G 3 = (3:ℝ) ^ (-u) * (Real.log 3 / u + 1/u^2) := rfl
        _ ≤ 1 * (Real.log 3 / u + 1/u^2) := mul_le_mul_of_nonneg_right h1 h2
        _ = Real.log 3 / u + 1/u^2 := one_mul _
    have h4 : Real.log 3 / u ≤ 1.4/u := by gcongr; linarith
    linarith
  have hhead : ∑ n ∈ range 4, Real.log n * (n:ℝ) ^ (-(1+u)) ≤ 0.9 := by
    have hz : Real.log 0 * (0:ℝ) ^ (-(1+u)) = 0 := by rw [Real.log_zero]; ring
    have ho : Real.log 1 * (1:ℝ) ^ (-(1+u)) = 0 := by rw [Real.log_one]; ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    push_cast
    rw [hz, ho]
    linarith [e2, e3]
  have hrange : ∀ N : ℕ, ∑ n ∈ range N, Real.log n * (n:ℝ) ^ (-(1+u))
      ≤ 1/u^2 + 1.4/u + 0.9 := by
    intro N
    rcases le_or_gt N 4 with hN | hN
    · have hsub : range N ⊆ range 4 := by
        intro x hx
        rw [Finset.mem_range] at *
        omega
      have h1 : ∑ n ∈ range N, Real.log n * (n:ℝ) ^ (-(1+u))
          ≤ ∑ n ∈ range 4, Real.log n * (n:ℝ) ^ (-(1+u)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hnn n)
      linarith
    ·
      have h4N : (4:ℕ) ≤ N := hN.le
      have hsplit := Finset.sum_Ico_consecutive
        (f := fun n : ℕ => Real.log n * (n:ℝ) ^ (-(1+u)))
        (by norm_num : (0:ℕ) ≤ 4) h4N
      rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at hsplit
      have htail : ∑ n ∈ Finset.Ico 4 N, Real.log n * (n:ℝ) ^ (-(1+u)) ≤ G 3 := by
        rw [Finset.sum_Ico_eq_sum_range]
        set K : ℕ → ℝ := fun i => G ((i:ℝ)+3) with hK
        have hstep : ∀ i ∈ range (N-4),
            Real.log ((4+i : ℕ)) * ((4+i:ℕ):ℝ) ^ (-(1+u)) ≤ K i - K (i+1) := by
          intro i _
          have h := log_rpow_le_G_diff hu (n := 4+i) (by omega)
          have hc : ((4+i : ℕ):ℝ) = (i:ℝ)+4 := by push_cast; ring
          rw [hc, show (i:ℝ)+4-1 = (i:ℝ)+3 from by ring] at h
          have hKi : K i = ((i:ℝ)+3) ^ (-u) * (Real.log ((i:ℝ)+3) / u + 1/u^2) := rfl
          have hKi1 : K (i+1) = ((i:ℝ)+4) ^ (-u) * (Real.log ((i:ℝ)+4) / u + 1/u^2) := by
            simp only [hK, hG]
            push_cast
            ring_nf
          rw [hKi, hKi1]
          calc Real.log ((4+i : ℕ)) * ((4+i:ℕ):ℝ) ^ (-(1+u))
              = Real.log ((i:ℝ)+4) * ((i:ℝ)+4) ^ (-(1+u)) := by rw [hc]
            _ ≤ _ := h
        have htel : ∑ i ∈ range (N-4), (K i - K (i+1)) = K 0 - K (N-4) :=
          Finset.sum_range_sub' K (N-4)
        have hK0 : K 0 = G 3 := by
          simp only [hK]
          norm_num
        have hKN : 0 ≤ K (N-4) := by
          apply hGnonneg
          have : (0:ℝ) ≤ ((N-4 : ℕ):ℝ) := Nat.cast_nonneg _
          linarith
        calc ∑ i ∈ range (N-4), Real.log ((4+i : ℕ)) * ((4+i:ℕ):ℝ) ^ (-(1+u))
            ≤ ∑ i ∈ range (N-4), (K i - K (i+1)) := Finset.sum_le_sum hstep
          _ = K 0 - K (N-4) := htel
          _ ≤ G 3 := by rw [hK0]; linarith
      have := hsplit
      linarith [hhead, htail, hG3]
  exact Real.tsum_le_of_sum_range_le hnn hrange
lemma summable_vonMangoldt_rpow {u : ℝ} (hu : 0 < u) :
    Summable (fun n : ℕ => vonMangoldt n * (n:ℝ) ^ (-(1+u))) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_log_rpow hu)
  · have h1 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h2 : (0:ℝ) ≤ (n:ℝ) ^ (-(1+u)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    positivity
  · exact mul_le_mul_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
lemma LSeries_ofReal_eq {f : ℕ → ℝ} {x : ℝ} (hx : 0 < x) :
    LSeries (fun n => (f n : ℂ)) ((x : ℝ) : ℂ)
      = ((∑' n : ℕ, f n * (n:ℝ) ^ (-x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero]
    rw [show ((0:ℕ):ℝ) = (0:ℝ) from by norm_num, Real.zero_rpow (by linarith : -x ≠ 0)]
    norm_num
  · rw [LSeries.term_of_ne_zero hn]
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have h1 : (n:ℂ) ^ ((x:ℝ):ℂ) = (((n:ℝ) ^ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hn0 x]
      norm_num
    rw [h1, show ((f n : ℂ)) / (((n:ℝ)^x : ℝ):ℂ) = ((f n / (n:ℝ)^x : ℝ) : ℂ) from by
      push_cast; ring]
    congr 1
    rw [Real.rpow_neg hn0]
    ring
lemma tsum_vonMangoldt_rpow_le {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/20) :
    ∑' n : ℕ, vonMangoldt n * (n:ℝ) ^ (-(1+u)) ≤ 1/u + 2 := by
  have hx0 : (0:ℝ) < 1 + u := by linarith
  have hxre : 1 < (((1+u : ℝ)):ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  set a : ℝ := ∑' n : ℕ, vonMangoldt n * (n:ℝ) ^ (-(1+u)) with ha
  set z : ℝ := ∑' n : ℕ, (1:ℝ) * (n:ℝ) ^ (-(1+u)) with hz
  set w : ℝ := ∑' n : ℕ, Real.log n * (n:ℝ) ^ (-(1+u)) with hw
  have hA : LSeries (fun n => (vonMangoldt n : ℂ)) (((1+u:ℝ)):ℂ) = (a:ℂ) :=
    LSeries_ofReal_eq hx0
  have hZfun : (fun n : ℕ => ((1:ℝ) : ℂ)) = (1 : ℕ → ℂ) := by
    funext n; norm_num
  have hZ : LSeries (1 : ℕ → ℂ) (((1+u:ℝ)):ℂ) = (z:ℂ) := by
    rw [← hZfun]
    exact LSeries_ofReal_eq hx0
  have hW : LSeries (fun n => ((Real.log n : ℝ) : ℂ)) (((1+u:ℝ)):ℂ) = (w:ℂ) :=
    LSeries_ofReal_eq hx0
  have hΛs : LSeriesSummable (fun n => (vonMangoldt n : ℂ)) (((1+u:ℝ)):ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hxre
  have h1s : LSeriesSummable (1 : ℕ → ℂ) (((1+u:ℝ)):ℂ) :=
    LSeriesSummable_one_iff.mpr hxre
  have hconv := LSeries_convolution' hΛs h1s
  have hlogeq : LSeries (LSeries.convolution (fun n => (vonMangoldt n : ℂ)) 1)
      (((1+u:ℝ)):ℂ) = LSeries (fun n => ((Real.log n : ℝ) : ℂ)) (((1+u:ℝ)):ℂ) := by
    apply LSeries_congr
    intro n _
    rw [LSeries.convolution_def]
    simp only [Pi.one_apply, mul_one]
    rw [show (∑ p ∈ n.divisorsAntidiagonal, (vonMangoldt p.1 : ℂ))
        = ((∑ p ∈ n.divisorsAntidiagonal, vonMangoldt p.1 : ℝ) : ℂ) from by
      push_cast; rfl]
    congr 1
    rw [show (∑ p ∈ n.divisorsAntidiagonal, vonMangoldt p.1)
        = ∑ i ∈ n.divisors, vonMangoldt i from
      Nat.sum_divisorsAntidiagonal (fun i _ => vonMangoldt i)]
    exact ArithmeticFunction.vonMangoldt_sum
  have hreal : a * z = w := by
    have h := hconv
    rw [hlogeq, hA, hZ, hW, ← Complex.ofReal_mul] at h
    exact_mod_cast h.symm
  have ha0 : 0 ≤ a := by
    rw [ha]
    apply tsum_nonneg
    intro n
    have h1 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h2 : (0:ℝ) ≤ (n:ℝ) ^ (-(1+u)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    positivity
  have hzlow : 1/u ≤ z := by
    rw [hz]
    calc 1/u ≤ ∑' n : ℕ, (n:ℝ) ^ (-(1+u)) := one_div_le_tsum_zeta hu
      _ = ∑' n : ℕ, (1:ℝ) * (n:ℝ) ^ (-(1+u)) := by
          apply tsum_congr; intro n; ring
  have hwup : w ≤ 1/u^2 + 1.4/u + 0.9 := tsum_log_rpow_le hu (by linarith)
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hzlow
  have haz : a * (1/u) ≤ a * z := mul_le_mul_of_nonneg_left hzlow ha0
  have hauw : a ≤ u * w := by
    rw [hreal] at haz
    have h2 : a * (1/u) = a / u := by ring
    rw [h2] at haz
    calc a = (a / u) * u := by field_simp
      _ ≤ w * u := mul_le_mul_of_nonneg_right haz hu.le
      _ = u * w := by ring
  have hfin : u * w ≤ 1/u + 2 := by
    have h1 : u * w ≤ u * (1/u^2 + 1.4/u + 0.9) :=
      mul_le_mul_of_nonneg_left hwup hu.le
    have h2 : u * (1/u^2 + 1.4/u + 0.9) = 1/u + 1.4 + 0.9*u := by
      field_simp
    rw [h2] at h1
    linarith
  linarith
lemma re_natCast_div_nonneg {m : ℕ} {w : ℂ} (hw : 0 ≤ w.re) :
    0 ≤ ((m:ℂ) / w).re := by
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  have h1 : (0:ℝ) ≤ Complex.normSq w := Complex.normSq_nonneg w
  positivity
def badChars (σ ν : ℝ) (d : ℕ) : Finset (DirichletCharacter ℂ d) :=
  if h : d = 0 then ∅ else
    haveI : NeZero d := ⟨h⟩
    ((univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => χ.IsPrimitive ∧ (zeroFinset χ σ ν).Nonempty))
lemma mem_badChars {σ ν : ℝ} {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} :
    χ ∈ badChars σ ν d ↔ χ.IsPrimitive ∧ (zeroFinset χ σ ν).Nonempty := by
  rw [badChars, dif_neg (NeZero.ne d)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
def censusCount (σ ν : ℝ) (K : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 K, (badChars σ ν d).card
def censusC₂ (ν : ℝ) : ℝ := (10:ℝ) ^ (1000000000 : ℕ) * (ν + 2)
def censusC₃ : ℝ := 10 ^ 12
def MidCensusHyp : Prop :=
  ∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z →
    1 - σ < 2/censusC₃ →
    1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) →
    (censusCount σ ν ⌊Z⌋₊ : ℝ) ≤ censusC₂ ν * Z ^ (censusC₃ * (1 - σ))
end
end Census
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
lemma re_natCast_div_ge {m : ℕ} {z : ℂ} {w : ℝ} (hw : 0 < w)
    (hre : w ≤ z.re) (hns : Complex.normSq z ≤ 4 * w ^ 2) :
    (m : ℝ) / (4 * w) ≤ ((m : ℂ) / z).re := by
  have hns0 : 0 < Complex.normSq z := by
    have h1 : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    nlinarith [sq_nonneg z.im, sq_nonneg z.re]
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [div_le_div_iff₀ (by positivity) hns0]
  have ha : (m : ℝ) * Complex.normSq z ≤ (m : ℝ) * (4 * w ^ 2) :=
    mul_le_mul_of_nonneg_left hns hm
  have hb : (m : ℝ) * w ≤ (m : ℝ) * z.re := mul_le_mul_of_nonneg_left hre hm
  nlinarith [ha, hb, hw]
lemma normSq_le_of_norm_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) :
    Complex.normSq z ≤ r ^ 2 := by
  have h0 : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have h1 : Complex.normSq z = ‖z‖ ^ 2 := (Complex.normSq_eq_norm_sq z)
  nlinarith
section Series
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
lemma norm_term_twist_le (χ : DirichletCharacter ℂ N) {s : ℂ} {x : ℝ}
    (hre : s.re = x) (n : ℕ) :
    ‖LSeries.term ((fun n : ℕ => χ ((n : ZMod N)))
        * (fun n : ℕ => (vonMangoldt n : ℂ))) s n‖
      ≤ vonMangoldt n * (n : ℝ) ^ (-x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, norm_zero,
      show vonMangoldt 0 = 0 from ArithmeticFunction.map_zero]
    simp
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre,
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    simp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := DirichletCharacter.norm_le_one χ ((n : ZMod N))
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n),
      norm_nonneg (χ ((n : ZMod N)))]
lemma norm_logDeriv_le_of_re_eq {χ : DirichletCharacter ℂ N} {w : ℝ}
    (hw0 : 0 < w) (hw : w ≤ 1/20) {s : ℂ} (hsre : s.re = 1 + w) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
      ≤ 1/w + 2 := by
  have hsre1 : 1 < s.re := by rw [hsre]; linarith
  set twf : ℕ → ℂ := (fun n : ℕ => χ ((n : ZMod N)))
    * (fun n : ℕ => (vonMangoldt n : ℂ)) with htwf
  have h1 : LSeries twf s
      = -deriv (LSeries (fun n : ℕ => χ ((n : ZMod N)))) s
        / LSeries (fun n : ℕ => χ ((n : ZMod N))) s := by
    simp only [htwf]
    exact DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hsre1
  have h2 : deriv (LSeries (fun n : ℕ => χ ((n : ZMod N)))) s
      = deriv (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hsre1).symm
  have h3 : LSeries (fun n : ℕ => χ ((n : ZMod N))) s
      = DirichletCharacter.LFunction χ s :=
    (DirichletCharacter.LFunction_eq_LSeries χ hsre1).symm
  have hEq : deriv (DirichletCharacter.LFunction χ) s
      / DirichletCharacter.LFunction χ s = -LSeries twf s := by
    rw [h1, h2, h3, neg_div, neg_neg]
  rw [hEq, norm_neg]
  have hbase : Summable (fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-(1 + w))) :=
    Census.summable_vonMangoldt_rpow hw0
  have hterm := norm_term_twist_le χ (x := 1 + w) hsre
  have hsummN : Summable (fun n : ℕ => ‖LSeries.term twf s n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    exact hterm n
  calc ‖LSeries twf s‖ = ‖∑' n : ℕ, LSeries.term twf s n‖ := by rw [LSeries]
    _ ≤ ∑' n : ℕ, ‖LSeries.term twf s n‖ := norm_tsum_le_tsum_norm hsummN
    _ ≤ ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-(1 + w)) :=
        hsummN.tsum_le_tsum hterm hbase
    _ ≤ 1/w + 2 := Census.tsum_vonMangoldt_rpow_le hw0 hw
end Series
open Complex Finset Metric Carmichael in
theorem sum_ord_smallDisk_le {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (τ : ℝ)
    {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1/20) :
    ((∑ ρ ∈ (zeroDiskFinset χ τ).filter
        (fun ρ => dist ρ (1 + τ * Complex.I) ≤ w),
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      ≤ 5 + 2400000 * w * Real.log (N * (|τ| + 2)) := by
  have hs₀re : (((1 + w : ℝ) : ℂ) + τ * I).re = 1 + w := by simp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hX2 : (2 : ℝ) ≤ (N : ℝ) * (|τ| + 2) := by nlinarith [abs_nonneg τ]
  have hlog0 : 0 ≤ Real.log ((N : ℝ) * (|τ| + 2)) := Real.log_nonneg (by linarith)
  have hmem : ((1 + w : ℝ) : ℂ) + τ * I ∈ closedBall ((2 : ℂ) + τ * I) (3/2 : ℝ) := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : ((1 + w : ℝ) : ℂ) + τ * I - ((2 : ℂ) + τ * I) = ((1 + w - 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hL0 : DirichletCharacter.LFunction χ (((1 + w : ℝ) : ℂ) + τ * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by rw [hs₀re]; linarith)
  have hpf := norm_logDeriv_sub_sum_zeroDiskFinset_le hχ τ hmem hL0
  have hzre : ∀ ρ ∈ zeroDiskFinset χ τ, ρ.re < 1 := by
    intro ρ hρ
    by_contra hcon
    push Not at hcon
    exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon)
      ((mem_zeroDiskFinset hχ).mp hρ).2
  have hnonneg : ∀ ρ ∈ zeroDiskFinset χ τ,
      0 ≤ ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
        / (((1 + w : ℝ) : ℂ) + τ * I - ρ)).re := by
    intro ρ hρ
    apply Census.re_natCast_div_nonneg
    rw [Complex.sub_re, hs₀re]
    linarith [hzre ρ hρ]
  have hstrong : ∀ ρ ∈ (zeroDiskFinset χ τ).filter
        (fun ρ => dist ρ (1 + τ * Complex.I) ≤ w),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / (4 * w)
        ≤ ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
            / (((1 + w : ℝ) : ℂ) + τ * I - ρ)).re := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρD, hρd⟩ := hρ
    refine re_natCast_div_ge hw0 ?_ ?_
    · rw [Complex.sub_re, hs₀re]
      linarith [hzre ρ hρD]
    · have hdd : ((1 + w : ℝ) : ℂ) + τ * I - ρ
          = ((w : ℝ) : ℂ) + ((1 + (τ : ℂ) * Complex.I) - ρ) := by
        push_cast; ring
      have hin : ‖(1 + (τ : ℂ) * Complex.I) - ρ‖ ≤ w := by
        rw [norm_sub_rev, ← Complex.dist_eq]
        exact hρd
      have hnorm : ‖((1 + w : ℝ) : ℂ) + τ * I - ρ‖ ≤ 2 * w := by
        rw [hdd]
        refine le_trans (norm_add_le _ _) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
        linarith
      have h3 := normSq_le_of_norm_le hnorm
      nlinarith [h3]
  have hchain : (∑ ρ ∈ (zeroDiskFinset χ τ).filter
        (fun ρ => dist ρ (1 + τ * Complex.I) ≤ w),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) / (4 * w)
      ≤ (∑ ρ ∈ zeroDiskFinset χ τ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
            / (((1 + w : ℝ) : ℂ) + τ * I - ρ)).re := by
    rw [Finset.sum_div, Complex.re_sum]
    refine le_trans (Finset.sum_le_sum hstrong) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ρ hρ _ => hnonneg ρ hρ)
  have hPFside : (∑ ρ ∈ zeroDiskFinset χ τ,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
        / (((1 + w : ℝ) : ℂ) + τ * I - ρ)).re
      ≤ (1/w + 2) + 520000 * Real.log ((N : ℝ) * (|τ| + 2)) := by
    have hnormLD := norm_logDeriv_le_of_re_eq (χ := χ) hw0 hw hs₀re
    have habs := Complex.abs_re_le_norm
      (deriv (DirichletCharacter.LFunction χ) (((1 + w : ℝ) : ℂ) + τ * I)
          / DirichletCharacter.LFunction χ (((1 + w : ℝ) : ℂ) + τ * I)
        - ∑ ρ ∈ zeroDiskFinset χ τ,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
              / (((1 + w : ℝ) : ℂ) + τ * I - ρ))
    rw [Complex.sub_re] at habs
    have h1 := abs_le.mp (le_trans habs hpf)
    have h2 := abs_le.mp (Complex.abs_re_le_norm
      (deriv (DirichletCharacter.LFunction χ) (((1 + w : ℝ) : ℂ) + τ * I)
        / DirichletCharacter.LFunction χ (((1 + w : ℝ) : ℂ) + τ * I)))
    linarith [h1.1, h2.2]
  have hmass := le_trans hchain hPFside
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * w)] at hmass
  push_cast
  have hwinv : w * (1/w) = 1 := by field_simp
  nlinarith [hmass, hlog0, hw0, hw, hwinv]
end
end Carmichael
end
section
open Finset Polynomial
namespace Carmichael
namespace Turan
noncomputable section
def absP (p : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ p.support, Polynomial.C ‖p.coeff i‖ * Polynomial.X ^ i
lemma absP_coeff (p : ℂ[X]) (k : ℕ) : (absP p).coeff k = ‖p.coeff k‖ := by
  classical
  simp only [absP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (p.support) k (fun i => ‖p.coeff i‖)]
  by_cases hk : k ∈ p.support
  · simp [hk]
  · simp [hk, Polynomial.notMem_support_iff.mp hk]
lemma absP_natDegree_le (p : ℂ[X]) : (absP p).natDegree ≤ p.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro n hn
  rw [absP_coeff]
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hn]
def l1 (p : ℂ[X]) : ℝ := (absP p).eval 1
lemma l1_eq_sum_range {p : ℂ[X]} {n : ℕ} (hn : p.natDegree < n) :
    l1 p = ∑ i ∈ Finset.range n, ‖p.coeff i‖ := by
  have hd : (absP p).natDegree < n := lt_of_le_of_lt (absP_natDegree_le p) hn
  rw [l1, Polynomial.eval_eq_sum_range' hd]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [absP_coeff, one_pow, mul_one]
lemma l1_nonneg (p : ℂ[X]) : 0 ≤ l1 p := by
  rw [l1_eq_sum_range (Nat.lt_succ_self p.natDegree)]
  exact Finset.sum_nonneg fun i _ => norm_nonneg _
lemma l1_mul_le (p q : ℂ[X]) : l1 (p * q) ≤ l1 p * l1 q := by
  set n := p.natDegree + q.natDegree + 1 with hn
  have hpq : (p * q).natDegree < n := by
    have := Polynomial.natDegree_mul_le (p := p) (q := q)
    omega
  have hp : p.natDegree < n := by omega
  have hq : q.natDegree < n := by omega
  rw [l1_eq_sum_range hpq, l1_eq_sum_range hp, l1_eq_sum_range hq]
  set f : ℕ → ℝ := fun i => ‖p.coeff i‖ with hf
  set g : ℕ → ℝ := fun i => ‖q.coeff i‖ with hg
  have hf0 : ∀ i, 0 ≤ f i := fun i => norm_nonneg _
  have hg0 : ∀ i, 0 ≤ g i := fun i => norm_nonneg _
  have key : ∀ k, ‖(p * q).coeff k‖
      ≤ ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
    intro k
    rw [Polynomial.coeff_mul]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_of_eq ?_
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun x : ℕ × ℕ => f x.1 * g x.2) k]
    exact Finset.sum_congr rfl fun x _ => norm_mul _ _
  refine le_trans (Finset.sum_le_sum fun k _ => key k) ?_
  have hswap : ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), f i * g (k - i)
      = ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Ico i n, f i * g (k - i) := by
    refine Finset.sum_comm' ?_
    intro k i
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hswap, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i _
  have hreindex : ∑ k ∈ Finset.Ico i n, f i * g (k - i)
      = ∑ j ∈ Finset.range (n - i), f i * g j := by
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp
  rw [hreindex, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hf0 i)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hg0 j)
  intro x hx
  simp only [Finset.mem_range] at hx ⊢
  omega
section Construction
variable {N : ℕ}
end Construction
end
end Turan
end Carmichael
namespace Carmichael
namespace Turan
noncomputable section
lemma exists_abs_eval_ge {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ∈ Set.Icc (0 : ℝ) δ, 2 * (δ / 4) ^ n ≤ |p.eval R| := by
  obtain ⟨R, hRmem, hRmax⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := δ)).exists_isMaxOn
      (Set.nonempty_Icc.mpr hδ.le) (p.continuous.abs.continuousOn)
  refine ⟨R, hRmem, ?_⟩
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  have hp0 : p ≠ 0 := hp.ne_zero
  have hApos : 0 < |p.eval R| := by
    obtain ⟨x, hx⟩ := ((Set.Icc_infinite hδ).sdiff
      (p.finite_setOfPred_isRoot hp0)).nonempty
    have hx2 : ¬ p.IsRoot x := hx.2
    calc (0 : ℝ) < |p.eval x| := abs_pos.mpr hx2
      _ ≤ |p.eval R| := isMaxOn_iff.mp hRmax x hx.1
  set A : ℝ := |p.eval R| with hA
  set q : ℝ[X] := p.comp (Polynomial.C (δ/2) * Polynomial.X + Polynomial.C (δ/2)) with hq
  have hlin_deg : (Polynomial.C (δ/2) * Polynomial.X + Polynomial.C (δ/2)).natDegree = 1 :=
    Polynomial.natDegree_linear (ne_of_gt hδ2)
  have hqdeg : q.natDegree = n := by
    rw [hq, Polynomial.natDegree_comp, hlin_deg, hdeg, mul_one]
  have hqcoeff : q.coeff n = (δ/2) ^ n := by
    have h1 : q.leadingCoeff = (δ/2) ^ n := by
      rw [hq, Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero),
        hp.leadingCoeff, one_mul, Polynomial.leadingCoeff_linear (ne_of_gt hδ2), hdeg]
    rwa [Polynomial.leadingCoeff, hqdeg] at h1
  have hqval : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |q.eval y| ≤ A := by
    intro y hy
    rw [hq, Polynomial.eval_comp]
    have harg : (Polynomial.C (δ/2) * Polynomial.X + Polynomial.C (δ/2)).eval y
        = δ/2 * y + δ/2 := by simp
    rw [harg]
    refine isMaxOn_iff.mp hRmax _ ⟨?_, ?_⟩
    · nlinarith [hy.1]
    · nlinarith [hy.2]
  set P : ℝ[X] := Polynomial.C A⁻¹ * q with hP
  have hPnat : P.natDegree ≤ n := by
    rw [hP]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hqdeg)
  have hPdeg : P.degree ≤ (n : ℕ) :=
    le_trans Polynomial.degree_le_natDegree (by exact_mod_cast hPnat)
  have hPbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 := by
    intro y hy
    rw [hP, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv, abs_of_pos hApos]
    calc A⁻¹ * |q.eval y| ≤ A⁻¹ * A :=
          mul_le_mul_of_nonneg_left (hqval y hy) (inv_nonneg.mpr hApos.le)
      _ = 1 := inv_mul_cancel₀ hApos.ne'
  have hcoeff := Polynomial.Chebyshev.coeff_le_of_forall_abs_le_one hPdeg hPbnd
  have hPc : P.coeff n = A⁻¹ * (δ/2) ^ n := by
    rw [hP, Polynomial.coeff_C_mul, hqcoeff]
  rw [hPc] at hcoeff
  have h3 : (δ/2) ^ n ≤ A * 2 ^ (n - 1) := by
    have h4 := mul_le_mul_of_nonneg_left hcoeff hApos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hApos.ne', one_mul] at h4
  have h2n : (2 : ℝ) * (δ/4) ^ n * 2 ^ (n - 1) = (δ/2) ^ n := by
    have e1 : ((4 : ℝ)) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    have e2 : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc (2 : ℝ) * (δ/4) ^ n * 2 ^ (n - 1)
        = (2 * 2 ^ (n - 1)) * (δ ^ n / (2 ^ n * 2 ^ n)) := by rw [div_pow, e1]; ring
      _ = 2 ^ n * (δ ^ n / (2 ^ n * 2 ^ n)) := by rw [e2]
      _ = (2 ^ n * δ ^ n) / (2 ^ n * 2 ^ n) := by rw [mul_div_assoc']
      _ = δ ^ n / 2 ^ n := mul_div_mul_left _ _ (by positivity)
      _ = (δ/2) ^ n := (div_pow δ 2 n).symm
  have h5 : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have h6 : 2 * (δ/4) ^ n * 2 ^ (n - 1) ≤ A * 2 ^ (n - 1) := by
    rw [h2n]; exact h3
  exact le_of_mul_le_mul_right h6 h5
lemma exists_cheb_radius {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ∈ Set.Icc (0 : ℝ) δ,
      2 * (δ / 4) ^ n ≤ ∏ h ∈ Finset.range n, |R - d h| := by
  have hmon : ∀ h ∈ Finset.range n, (Polynomial.X - Polynomial.C (d h)).Monic :=
    fun h _ => Polynomial.monic_X_sub_C (d h)
  have hp : (∏ h ∈ Finset.range n, (Polynomial.X - Polynomial.C (d h))).Monic :=
    Polynomial.monic_prod_of_monic _ _ hmon
  have hdeg : (∏ h ∈ Finset.range n, (Polynomial.X - Polynomial.C (d h))).natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    simp
  obtain ⟨R, hR, hval⟩ := exists_abs_eval_ge hn hp hdeg hδ
  refine ⟨R, hR, ?_⟩
  calc 2 * (δ/4) ^ n
      ≤ |(∏ h ∈ Finset.range n, (Polynomial.X - Polynomial.C (d h))).eval R| := hval
    _ = ∏ h ∈ Finset.range n, |R - d h| := by
        rw [Polynomial.eval_prod, Finset.abs_prod]
        exact Finset.prod_congr rfl fun h _ => by simp
lemma prod_range_pow_le_prod_prefix_pow (f : ℕ → ℝ) {n : ℕ}
    (hpos : ∀ h, h < n → 0 < f h)
    (hanti : ∀ h h', h ≤ h' → h' < n → f h' ≤ f h)
    {i : ℕ} (hi : i ≤ n) :
    (∏ h ∈ Finset.range n, f h) ^ i ≤ (∏ h ∈ Finset.range i, f h) ^ n := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  set c : ℝ := f (i - 1) with hc
  have hi1 : i - 1 < n := by omega
  have hcpos : 0 < c := hpos _ hi1
  have hA : 0 < ∏ h ∈ Finset.range i, f h :=
    Finset.prod_pos fun h hh => hpos h (by
      have := Finset.mem_range.mp hh; omega)
  have hB0 : 0 < ∏ h ∈ Finset.Ico i n, f h :=
    Finset.prod_pos fun h hh => hpos h (Finset.mem_Ico.mp hh).2
  have hsplit : (∏ h ∈ Finset.range i, f h) * ∏ h ∈ Finset.Ico i n, f h
      = ∏ h ∈ Finset.range n, f h := Finset.prod_range_mul_prod_Ico f hi
  have hBle : ∏ h ∈ Finset.Ico i n, f h ≤ c ^ (n - i) := by
    calc ∏ h ∈ Finset.Ico i n, f h ≤ ∏ _h ∈ Finset.Ico i n, c := by
          refine Finset.prod_le_prod (fun h hh => (hpos h (Finset.mem_Ico.mp hh).2).le) ?_
          intro h hh
          have hh' := Finset.mem_Ico.mp hh
          exact hanti (i - 1) h (by omega) hh'.2
      _ = c ^ (n - i) := by rw [Finset.prod_const, Nat.card_Ico]
  have hAge : c ^ i ≤ ∏ h ∈ Finset.range i, f h := by
    calc c ^ i = ∏ _h ∈ Finset.range i, c := by
          rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ h ∈ Finset.range i, f h := by
          refine Finset.prod_le_prod (fun _ _ => hcpos.le) ?_
          intro h hh
          have hhi := Finset.mem_range.mp hh
          exact hanti h (i - 1) (by omega) hi1
  have key : (∏ h ∈ Finset.Ico i n, f h) ^ i ≤ (∏ h ∈ Finset.range i, f h) ^ (n - i) := by
    calc (∏ h ∈ Finset.Ico i n, f h) ^ i ≤ (c ^ (n - i)) ^ i :=
          pow_le_pow_left₀ hB0.le hBle i
      _ = (c ^ i) ^ (n - i) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (∏ h ∈ Finset.range i, f h) ^ (n - i) :=
          pow_le_pow_left₀ (by positivity) hAge _
  calc (∏ h ∈ Finset.range n, f h) ^ i
      = ((∏ h ∈ Finset.range i, f h) * ∏ h ∈ Finset.Ico i n, f h) ^ i := by rw [hsplit]
    _ = (∏ h ∈ Finset.range i, f h) ^ i * (∏ h ∈ Finset.Ico i n, f h) ^ i := mul_pow _ _ _
    _ ≤ (∏ h ∈ Finset.range i, f h) ^ i * (∏ h ∈ Finset.range i, f h) ^ (n - i) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (∏ h ∈ Finset.range i, f h) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hi]
lemma l1_zero : l1 (0 : ℂ[X]) = 0 := by
  rw [l1_eq_sum_range (n := 1) (by simp)]
  simp
lemma l1_one : l1 (1 : ℂ[X]) = 1 := by
  rw [l1_eq_sum_range (n := 1) (by simp)]
  simp
lemma l1_add_le (p q : ℂ[X]) : l1 (p + q) ≤ l1 p + l1 q := by
  set n := max p.natDegree q.natDegree + 1 with hn
  have h1 : (p + q).natDegree < n :=
    Nat.lt_succ_of_le (le_trans (Polynomial.natDegree_add_le p q) le_rfl)
  have h2 : p.natDegree < n := Nat.lt_succ_of_le (le_max_left _ _)
  have h3 : q.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  rw [l1_eq_sum_range h1, l1_eq_sum_range h2, l1_eq_sum_range h3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _
lemma l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [l1_zero]
  | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      calc l1 (f a + ∑ i ∈ t, f i) ≤ l1 (f a) + l1 (∑ i ∈ t, f i) := l1_add_le _ _
        _ ≤ l1 (f a) + ∑ i ∈ t, l1 (f i) := by linarith [ih]
lemma l1_C_mul_le (a : ℂ) (p : ℂ[X]) : l1 (Polynomial.C a * p) ≤ ‖a‖ * l1 p := by
  have h1 : (Polynomial.C a * p).natDegree < p.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_C_mul_le a p)
  rw [l1_eq_sum_range h1, l1_eq_sum_range (Nat.lt_succ_self p.natDegree), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.coeff_C_mul, norm_mul]
lemma l1_X_sub_C (a : ℂ) : l1 (Polynomial.X - Polynomial.C a) = 1 + ‖a‖ := by
  have h : (Polynomial.X - Polynomial.C a).natDegree < 2 := by
    rw [Polynomial.natDegree_X_sub_C]; omega
  rw [l1_eq_sum_range h, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : (Polynomial.X - Polynomial.C a).coeff 0 = -a := by simp
  have h1 : (Polynomial.X - Polynomial.C a).coeff 1 = 1 := by simp
  rw [h0, h1, norm_neg, norm_one]
  ring
lemma l1_prod_X_sub_C_le (ν : ℕ → ℂ) (i : ℕ) :
    l1 (∏ h ∈ Finset.range i, (Polynomial.X - Polynomial.C (ν h)))
      ≤ ∏ h ∈ Finset.range i, (1 + ‖ν h‖) := by
  induction i with
  | zero => simp [l1_one]
  | succ i ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine le_trans (l1_mul_le _ _) ?_
      rw [l1_X_sub_C]
      refine mul_le_mul ih le_rfl (by positivity) ?_
      exact Finset.prod_nonneg fun _ _ => by positivity
section Contour
open Metric
lemma newton_telescope (N : ℕ) (ν : ℕ → ℂ) (x ζ : ℂ)
    (hζ : ∀ h, h < N → ζ - ν h ≠ 0) :
    (∑ i ∈ Finset.range N,
        (∏ h ∈ Finset.range i, (x - ν h)) * (∏ h ∈ Finset.range (i+1), (ζ - ν h))⁻¹)
      * (ζ - x)
      = 1 - (∏ h ∈ Finset.range N, (x - ν h)) * (∏ h ∈ Finset.range N, (ζ - ν h))⁻¹ := by
  have key : ∀ i ∈ Finset.range N,
      ((∏ h ∈ Finset.range i, (x - ν h)) * (∏ h ∈ Finset.range (i+1), (ζ - ν h))⁻¹) * (ζ - x)
        = (∏ h ∈ Finset.range i, (x - ν h)) * (∏ h ∈ Finset.range i, (ζ - ν h))⁻¹
          - (∏ h ∈ Finset.range (i+1), (x - ν h)) * (∏ h ∈ Finset.range (i+1), (ζ - ν h))⁻¹ := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    have hzi : ζ - ν i ≠ 0 := hζ i hiN
    have hB : (∏ h ∈ Finset.range i, (ζ - ν h)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun h hh => hζ h (lt_trans (Finset.mem_range.mp hh) hiN)
    rw [Finset.prod_range_succ (fun h => x - ν h), Finset.prod_range_succ (fun h => ζ - ν h),
      mul_inv]
    field_simp
    ring
  rw [Finset.sum_mul, Finset.sum_congr rfl key,
    Finset.sum_range_sub' (fun i => (∏ h ∈ Finset.range i, (x - ν h)) *
      (∏ h ∈ Finset.range i, (ζ - ν h))⁻¹)]
  simp
lemma norm_ge_of_mem_sphere {R : ℝ} {ζ : ℂ} (hζ : ζ ∈ sphere (1 : ℂ) R) :
    1 - R ≤ ‖ζ‖ := by
  rw [mem_sphere_iff_norm] at hζ
  have h := abs_norm_sub_norm_le ζ (1 : ℂ)
  rw [hζ, norm_one] at h
  have := (abs_le.mp h).1
  linarith
lemma dist_node_le_of_mem_sphere {R : ℝ} {ζ w : ℂ} (hζ : ζ ∈ sphere (1 : ℂ) R) :
    |R - ‖w - 1‖| ≤ ‖ζ - w‖ := by
  rw [mem_sphere_iff_norm] at hζ
  have h := abs_norm_sub_norm_le (ζ - 1) (w - 1)
  rw [hζ] at h
  have he : ζ - 1 - (w - 1) = ζ - w := by ring
  rwa [he] at h
theorem exists_window_interpolant (M N : ℕ) (hN : 0 < N) (ν : ℕ → ℂ) {R : ℝ}
    (hR0 : 0 < R) (hR1 : R < 1) (hoff : ∀ h, h < N → ‖ν h - 1‖ ≠ R) :
    ∃ P : ℂ[X], P.natDegree < N ∧
      (∀ j, j < N → P.eval (ν j) = if ‖ν j - 1‖ < R then ((ν j) ^ (M+1))⁻¹ else 0) ∧
      l1 P ≤ ∑ i ∈ Finset.range N,
        R / ((1 - R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|) *
          ∏ h ∈ Finset.range i, (1 + ‖ν h‖) := by
  classical
  have h1R : (0 : ℝ) < 1 - R := by linarith
  have hfacpos : ∀ h, h < N → 0 < |R - ‖ν h - 1‖| := fun h hh =>
    abs_pos.mpr (sub_ne_zero.mpr fun hEq => hoff h hh hEq.symm)
  have hprodpos : ∀ i, i < N → 0 < ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖| := by
    intro i hi
    exact Finset.prod_pos fun h hh => hfacpos h
      (lt_of_lt_of_le (Finset.mem_range.mp hh) (Nat.succ_le_of_lt hi))
  set F : ℕ → ℂ → ℂ :=
    fun i ζ => ((ζ ^ (M+1)) * ∏ h ∈ Finset.range (i+1), (ζ - ν h))⁻¹ with hF
  have hsz : ∀ ζ ∈ sphere (1 : ℂ) R, ζ ≠ 0 := by
    intro ζ hζ h0
    have := norm_ge_of_mem_sphere hζ
    rw [h0, norm_zero] at this
    linarith
  have hsnode : ∀ ζ ∈ sphere (1 : ℂ) R, ∀ h, h < N → ζ - ν h ≠ 0 := by
    intro ζ hζ h hh h0
    have h1 := dist_node_le_of_mem_sphere (w := ν h) hζ
    have h2 := hfacpos h hh
    rw [h0, norm_zero] at h1
    linarith
  have hden : ∀ i, i < N → ∀ ζ ∈ sphere (1 : ℂ) R,
      (ζ ^ (M+1)) * ∏ h ∈ Finset.range (i+1), (ζ - ν h) ≠ 0 := by
    intro i hi ζ hζ
    refine mul_ne_zero (pow_ne_zero _ (hsz ζ hζ)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun h hh => hsnode ζ hζ h
      (lt_of_lt_of_le (Finset.mem_range.mp hh) (Nat.succ_le_of_lt hi))
  have hFcont : ∀ i, i < N → ContinuousOn (F i) (sphere (1 : ℂ) R) := by
    intro i hi
    refine ContinuousOn.inv₀ ?_ (hden i hi)
    exact ((continuous_pow (M+1)).mul
      (continuous_finsetProd _ fun h _ => continuous_id.sub continuous_const)).continuousOn
  have hFint : ∀ i, i < N → CircleIntegrable (F i) 1 R := fun i hi =>
    (hFcont i hi).circleIntegrable hR0.le
  set b : ℕ → ℂ :=
    fun i => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ζ in C(1, R), F i ζ with hb
  set P : ℂ[X] := ∑ i ∈ Finset.range N,
    Polynomial.C (b i) * ∏ h ∈ Finset.range i, (Polynomial.X - Polynomial.C (ν h)) with hP
  have hPdeg : P.natDegree < N := by
    have hle : P.natDegree ≤ N - 1 := by
      rw [hP]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      have hstep : (∏ h ∈ Finset.range i,
          (Polynomial.X - Polynomial.C (ν h))).natDegree ≤ i := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        rw [Finset.sum_congr rfl (fun h _ => Polynomial.natDegree_X_sub_C (ν h))]
        simp
      have hiN := Finset.mem_range.mp hi
      exact le_trans hstep (by omega)
    omega
  have hbnd : ∀ i, i < N →
      ‖b i‖ ≤ R / ((1 - R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|) := by
    intro i hi
    set D : ℝ := (1 - R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖| with hD
    have hDpos : 0 < D := mul_pos (pow_pos h1R _) (hprodpos i hi)
    have hpt : ∀ ζ ∈ sphere (1 : ℂ) R, ‖F i ζ‖ ≤ D⁻¹ := by
      intro ζ hζ
      simp only [hF]
      rw [norm_inv, norm_mul, norm_pow]
      refine inv_anti₀ hDpos ?_
      rw [hD]
      have hp1 : (1 - R) ^ (M+1) ≤ ‖ζ‖ ^ (M+1) :=
        pow_le_pow_left₀ h1R.le (norm_ge_of_mem_sphere hζ) _
      have hp2 : ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|
          ≤ ∏ h ∈ Finset.range (i+1), ‖ζ - ν h‖ :=
        Finset.prod_le_prod (fun h _ => abs_nonneg _)
          (fun h _ => dist_node_le_of_mem_sphere hζ)
      have hnp : ‖∏ h ∈ Finset.range (i+1), (ζ - ν h)‖
          = ∏ h ∈ Finset.range (i+1), ‖ζ - ν h‖ := norm_prod _ _
      rw [hnp]
      exact mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (by positivity)
    have hnorm := circleIntegral.norm_integral_le_of_norm_le_const hR0.le hpt
    have h2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    have hπpos : (0 : ℝ) < 2 * Real.pi := by positivity
    calc ‖b i‖ = ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * ‖∮ ζ in C(1, R), F i ζ‖ := by
          rw [hb]; exact norm_mul _ _
      _ ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ * (2 * Real.pi * R * D⁻¹) := by
          refine mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = (2 * Real.pi)⁻¹ * (2 * Real.pi * R * D⁻¹) := by rw [norm_inv, h2pi]
      _ = ((2 * Real.pi)⁻¹ * (2 * Real.pi)) * (R * D⁻¹) := by ring
      _ = R * D⁻¹ := by rw [inv_mul_cancel₀ (ne_of_gt hπpos), one_mul]
      _ = R / D := (div_eq_mul_inv R D).symm
  have hval : ∀ j, j < N →
      P.eval (ν j) = if ‖ν j - 1‖ < R then ((ν j) ^ (M+1))⁻¹ else 0 := by
    intro j hj
    have hev : P.eval (ν j)
        = ∑ i ∈ Finset.range N, b i * ∏ h ∈ Finset.range i, (ν j - ν h) := by
      rw [hP, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      exact Finset.prod_congr rfl fun h _ => by simp
    have hintKF : ∀ i ∈ Finset.range N, CircleIntegrable
        (fun ζ => (∏ h ∈ Finset.range i, (ν j - ν h)) * F i ζ) 1 R := by
      intro i hi
      exact (continuousOn_const.mul (hFcont i (Finset.mem_range.mp hi))).circleIntegrable
        hR0.le
    have hswap : ∑ i ∈ Finset.range N, b i * ∏ h ∈ Finset.range i, (ν j - ν h)
        = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ ζ in C(1, R), ∑ i ∈ Finset.range N,
            (∏ h ∈ Finset.range i, (ν j - ν h)) * F i ζ := by
      rw [circleIntegral.integral_fun_sum hintKF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [circleIntegral.integral_const_mul]
      simp only [hb]
      ring
    have hpt : Set.EqOn
        (fun ζ => ∑ i ∈ Finset.range N, (∏ h ∈ Finset.range i, (ν j - ν h)) * F i ζ)
        (fun ζ => (ζ - ν j)⁻¹ * ((ζ ^ (M+1) : ℂ))⁻¹)
        (sphere (1 : ℂ) R) := by
      intro ζ hζ
      simp only
      have hnodes : ∀ h, h < N → ζ - ν h ≠ 0 := hsnode ζ hζ
      have hζj : ζ - ν j ≠ 0 := hnodes j hj
      have htel := newton_telescope N ν (ν j) ζ hnodes
      have hΦ : (∏ h ∈ Finset.range N, (ν j - ν h)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hj) (sub_self _)
      rw [hΦ, zero_mul, sub_zero] at htel
      set S : ℂ := ∑ i ∈ Finset.range N,
        (∏ h ∈ Finset.range i, (ν j - ν h)) * (∏ h ∈ Finset.range (i+1), (ζ - ν h))⁻¹
        with hS
      have hSeq : S = (ζ - ν j)⁻¹ := by
        calc S = S * ((ζ - ν j) * (ζ - ν j)⁻¹) := by
              rw [mul_inv_cancel₀ hζj, mul_one]
          _ = (S * (ζ - ν j)) * (ζ - ν j)⁻¹ := by ring
          _ = 1 * (ζ - ν j)⁻¹ := by rw [htel]
          _ = (ζ - ν j)⁻¹ := one_mul _
      have hexp : ∑ i ∈ Finset.range N, (∏ h ∈ Finset.range i, (ν j - ν h)) * F i ζ
          = ((ζ ^ (M+1) : ℂ))⁻¹ * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hF]
        rw [mul_inv]
        ring
      rw [hexp, hSeq]
      ring
    rw [hev, hswap, circleIntegral.integral_congr hR0.le hpt]
    rcases lt_or_gt_of_ne (hoff j hj) with hin | hout
    ·
      rw [if_pos hin]
      have hball : ν j ∈ ball (1 : ℂ) R := by
        rw [mem_ball, dist_eq_norm]; exact hin
      have hcont : ContinuousOn (fun ζ : ℂ => ((ζ ^ (M+1) : ℂ))⁻¹)
          (closedBall (1 : ℂ) R) := by
        refine ContinuousOn.inv₀ (continuous_pow (M+1)).continuousOn ?_
        intro ζ hζ
        refine pow_ne_zero _ ?_
        intro h0
        rw [mem_closedBall, dist_eq_norm, h0, zero_sub, norm_neg, norm_one] at hζ
        linarith
      have hdiff : ∀ x ∈ ball (1 : ℂ) R \ (∅ : Set ℂ), DifferentiableAt ℂ
          (fun ζ : ℂ => ((ζ ^ (M+1) : ℂ))⁻¹) x := by
        intro x hx
        have hx0 : x ≠ 0 := by
          intro h0
          have hx1 := hx.1
          rw [mem_ball, dist_eq_norm, h0, zero_sub, norm_neg, norm_one] at hx1
          linarith
        exact (differentiableAt_pow (M+1)).inv (pow_ne_zero _ hx0)
      have hcau := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty hball hcont hdiff
      simp only [smul_eq_mul] at hcau
      exact hcau
    ·
      rw [if_neg (not_lt.mpr hout.le)]
      have hne : ∀ ζ : ℂ, ζ ∈ closedBall (1 : ℂ) R → (ζ - ν j ≠ 0 ∧ ζ ≠ 0) := by
        intro ζ hζ
        rw [mem_closedBall, dist_eq_norm] at hζ
        constructor
        · intro h0
          have h1 : ζ = ν j := sub_eq_zero.mp h0
          rw [h1] at hζ
          linarith
        · intro h0
          rw [h0, zero_sub, norm_neg, norm_one] at hζ
          linarith
      have hcont : ContinuousOn (fun ζ : ℂ => (ζ - ν j)⁻¹ * ((ζ ^ (M+1) : ℂ))⁻¹)
          (closedBall (1 : ℂ) R) := by
        refine ContinuousOn.mul ?_ ?_
        · exact ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn
            fun ζ hζ => (hne ζ hζ).1
        · exact ContinuousOn.inv₀ (continuous_pow (M+1)).continuousOn
            fun ζ hζ => pow_ne_zero _ (hne ζ hζ).2
      have hdiff : ∀ x ∈ ball (1 : ℂ) R \ (∅ : Set ℂ), DifferentiableAt ℂ
          (fun ζ : ℂ => (ζ - ν j)⁻¹ * ((ζ ^ (M+1) : ℂ))⁻¹) x := by
        intro x hx
        have hx1 := hne x (ball_subset_closedBall hx.1)
        have hd0 : DifferentiableAt ℂ (fun ζ : ℂ => ζ - ν j) x :=
          differentiableAt_id.sub_const _
        have hd1 : DifferentiableAt ℂ (fun ζ : ℂ => (ζ - ν j)⁻¹) x := hd0.inv hx1.1
        have hd2 : DifferentiableAt ℂ (fun ζ : ℂ => ((ζ ^ (M+1) : ℂ))⁻¹) x :=
          (differentiableAt_pow (M+1)).inv (pow_ne_zero _ hx1.2)
        exact hd1.mul hd2
      have hzero := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
        hR0.le Set.countable_empty hcont hdiff
      rw [hzero, mul_zero]
  have hl1 : l1 P ≤ ∑ i ∈ Finset.range N,
      R / ((1 - R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|) *
        ∏ h ∈ Finset.range i, (1 + ‖ν h‖) := by
    rw [hP]
    refine le_trans (l1_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
    refine le_trans (l1_C_mul_le _ _) ?_
    refine mul_le_mul (hbnd i (Finset.mem_range.mp hi)) (l1_prod_X_sub_C_le ν i)
      (l1_nonneg _) ?_
    exact div_nonneg hR0.le (mul_nonneg (pow_nonneg h1R.le _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _))
  exact ⟨P, hPdeg, hval, hl1⟩
end Contour
section Endgame
lemma one_add_div_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (1 + x / ((m : ℝ) + 1)) ^ (m + 1) ≤ Real.exp x := by
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : 1 + x / ((m : ℝ) + 1) ≤ Real.exp (x / ((m : ℝ) + 1)) := by
    have := Real.add_one_le_exp (x / ((m : ℝ) + 1))
    linarith
  have h3 : (0 : ℝ) ≤ 1 + x / ((m : ℝ) + 1) := by positivity
  calc (1 + x / ((m : ℝ) + 1)) ^ (m + 1)
      ≤ (Real.exp (x / ((m : ℝ) + 1))) ^ (m + 1) := pow_le_pow_left₀ h3 h2 _
    _ = Real.exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
lemma endgame_bound (M N : ℕ) (hN2 : 2 ≤ N) :
    (32/7 : ℝ) * (((M : ℝ) + N) / ((M : ℝ) + 1)) ^ (M + 1)
      * (8 / (((N : ℝ) - 1) / ((M : ℝ) + N))) ^ (N - 1)
      * ((N : ℝ) / (8 * Real.exp 1 * ((M : ℝ) + N))) ^ N ≤ 4/7 := by
  have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hn1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMN : (0 : ℝ) < (M : ℝ) + N := by linarith
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hK : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  have h1 : (((M : ℝ) + N) / ((M : ℝ) + 1)) ^ (M + 1) ≤ Real.exp ((N : ℝ) - 1) := by
    have harg : ((M : ℝ) + N) / ((M : ℝ) + 1) = 1 + ((N : ℝ) - 1) / ((M : ℝ) + 1) := by
      field_simp
      ring
    rw [harg]
    exact one_add_div_pow_le_exp (by linarith) M
  have hpow1 : ((N : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) ≤ Real.exp 1 := by
    have hNn1 : (N : ℝ) / ((N : ℝ) - 1) = 1 + 1 / ((N : ℝ) - 1) := by
      field_simp
      ring
    have h2 : 1 + 1 / ((N : ℝ) - 1) ≤ Real.exp (1 / ((N : ℝ) - 1)) := by
      have := Real.add_one_le_exp (1 / ((N : ℝ) - 1))
      linarith
    rw [hNn1]
    calc (1 + 1 / ((N : ℝ) - 1)) ^ (N - 1)
        ≤ (Real.exp (1 / ((N : ℝ) - 1))) ^ (N - 1) :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = Real.exp (((N - 1 : ℕ) : ℝ) * (1 / ((N : ℝ) - 1))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by
          rw [hK]
          congr 1
          field_simp
  have hcombo : (8 / (((N : ℝ) - 1) / ((M : ℝ) + N)))
      * ((N : ℝ) / (8 * Real.exp 1 * ((M : ℝ) + N)))
      = (N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1)) := by
    field_simp
  have hexpK : Real.exp ((N : ℝ) - 1) = Real.exp 1 ^ (N - 1) := by
    rw [← Real.exp_nat_mul, hK, mul_one]
  have hsplitmid : ((N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1))) ^ (N - 1)
      = ((N : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) * (Real.exp 1 ^ (N - 1))⁻¹ := by
    rw [show (N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1))
        = ((N : ℝ) / ((N : ℝ) - 1)) / Real.exp 1 by field_simp]
    rw [div_pow, div_eq_mul_inv]
  have hmid : ((N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1))) ^ (N - 1) * Real.exp ((N : ℝ) - 1)
      ≤ Real.exp 1 := by
    rw [hsplitmid, hexpK]
    have hEK : (0 : ℝ) < Real.exp 1 ^ (N - 1) := by positivity
    calc ((N : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) * (Real.exp 1 ^ (N - 1))⁻¹ * Real.exp 1 ^ (N - 1)
        = ((N : ℝ) / ((N : ℝ) - 1)) ^ (N - 1) := by
          rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hEK), mul_one]
      _ ≤ Real.exp 1 := hpow1
  set c : ℝ := (N : ℝ) / (8 * Real.exp 1 * ((M : ℝ) + N)) with hc
  set B : ℝ := 8 / (((N : ℝ) - 1) / ((M : ℝ) + N)) with hB
  set A : ℝ := (((M : ℝ) + N) / ((M : ℝ) + 1)) ^ (M + 1) with hA
  have hc0 : 0 < c := by rw [hc]; positivity
  have hB0 : 0 < B := by
    rw [hB]
    exact div_pos (by norm_num) (div_pos hn1 hMN)
  have hA0 : 0 < A := by rw [hA]; positivity
  have hcsplit : c ^ N = c * c ^ (N - 1) := by
    conv_lhs => rw [show N = 1 + (N - 1) by omega]
    rw [pow_add, pow_one]
  have hBc : B * c = (N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1)) := hcombo
  have hre : (32/7 : ℝ) * A * B ^ (N - 1) * c ^ N
      = (32/7) * c * (((B * c) ^ (N - 1)) * A) := by
    rw [hcsplit, mul_pow]
    ring
  rw [hre, hBc]
  have hstep1 : ((N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1))) ^ (N - 1) * A
      ≤ ((N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1))) ^ (N - 1) * Real.exp ((N : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hstep2 : (32/7 : ℝ) * c * (((N : ℝ) / (Real.exp 1 * ((N : ℝ) - 1))) ^ (N - 1) * A)
      ≤ (32/7) * c * Real.exp 1 := by
    refine mul_le_mul_of_nonneg_left (le_trans hstep1 hmid) ?_
    positivity
  refine le_trans hstep2 ?_
  have hfin : (32/7 : ℝ) * c * Real.exp 1 = 4 * (N : ℝ) / (7 * ((M : ℝ) + N)) := by
    rw [hc]
    field_simp
    ring
  rw [hfin]
  have h9 : (4 : ℝ) * (N : ℝ) / (7 * ((M : ℝ) + N)) = 4/7 * ((N : ℝ) / ((M : ℝ) + N)) := by
    field_simp
  have h10 : (N : ℝ) / ((M : ℝ) + N) ≤ 1 := by
    rw [div_le_one hMN]; linarith
  calc (4 : ℝ) * (N : ℝ) / (7 * ((M : ℝ) + N))
      = 4/7 * ((N : ℝ) / ((M : ℝ) + N)) := h9
    _ ≤ 4/7 * 1 := mul_le_mul_of_nonneg_left h10 (by norm_num)
    _ = 4/7 := mul_one _
end Endgame
section Core
open Metric
theorem core_norm_bound (M N : ℕ) (hN2 : 2 ≤ N) (hN0 : 0 < N) (z : Fin N → ℂ)
    (h0 : z ⟨0, hN0⟩ = 1) (hle : ∀ j, ‖z j‖ ≤ 1) :
    ∃ k : ℕ, M + 1 ≤ k ∧ k ≤ M + N ∧
      ((N : ℝ) / (8 * Real.exp 1 * (M + N))) ^ N ≤ ‖∑ j, z j ^ k‖ := by
  classical
  set cN : ℝ := ((N : ℝ) / (8 * Real.exp 1 * (M + N))) ^ N with hcN
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMN : (0 : ℝ) < (M : ℝ) + N := by linarith
  set δ : ℝ := ((N : ℝ) - 1) / ((M : ℝ) + N) with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact div_pos (by linarith) hMN
  have hδ1 : δ < 1 := by
    rw [hδdef, div_lt_one hMN]
    linarith
  set d' : ℕ → ℝ := fun h => if hh : h < N then ‖z ⟨h, hh⟩ - 1‖ else 0 with hd'
  obtain ⟨R, hRmem, hRprod⟩ := exists_cheb_radius (by omega : 1 ≤ N) d' hδ0
  have hRδ : R ≤ δ := hRmem.2
  have hRnn : 0 ≤ R := hRmem.1
  have hprodpos' : (0 : ℝ) < ∏ h ∈ Finset.range N, |R - d' h| :=
    lt_of_lt_of_le (by positivity) hRprod
  have hfac' : ∀ h, h < N → (0 : ℝ) < |R - d' h| := by
    intro h hh
    rcases (abs_nonneg (R - d' h)).lt_or_eq with hpos | heq
    · exact hpos
    · exfalso
      have h00 : |R - d' h| = 0 := heq.symm
      have hz := Finset.prod_eq_zero (f := fun h => |R - d' h|)
        (Finset.mem_range.mpr hh) h00
      rw [hz] at hprodpos'
      exact lt_irrefl _ hprodpos'
  have hR0 : 0 < R := by
    rcases hRnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have hd0 : d' 0 = 0 := by
        simp only [hd']
        rw [dif_pos hN0, h0, sub_self, norm_zero]
      have := hfac' 0 hN0
      rw [hd0, ← h, sub_zero, abs_zero] at this
      exact lt_irrefl _ this
  have hR1 : R < 1 := lt_of_le_of_lt hRδ hδ1
  obtain ⟨σ, hσmono⟩ : ∃ σ : Equiv.Perm (Fin N),
      Monotone ((fun j => -|R - ‖z j - 1‖|) ∘ σ) :=
    ⟨Tuple.sort _, Tuple.monotone_sort _⟩
  set ν : ℕ → ℂ := fun h => if hh : h < N then z (σ ⟨h, hh⟩) else 0 with hν
  have hνval : ∀ j : Fin N, ν (j : ℕ) = z (σ j) := by
    intro j
    rw [hν]
    simp only
    rw [dif_pos j.isLt, Fin.eta]
  have hd'j : ∀ j : Fin N, d' (j : ℕ) = ‖z j - 1‖ := by
    intro j
    rw [hd']
    simp only
    rw [dif_pos j.isLt, Fin.eta]
  have htrans : ∏ h ∈ Finset.range N, |R - ‖ν h - 1‖|
      = ∏ h ∈ Finset.range N, |R - d' h| := by
    calc ∏ h ∈ Finset.range N, |R - ‖ν h - 1‖|
        = ∏ j : Fin N, |R - ‖ν (j : ℕ) - 1‖| :=
          (Fin.prod_univ_eq_prod_range (fun h => |R - ‖ν h - 1‖|) N).symm
      _ = ∏ j : Fin N, |R - ‖z (σ j) - 1‖| :=
          Finset.prod_congr rfl fun j _ => by rw [hνval j]
      _ = ∏ j : Fin N, |R - ‖z j - 1‖| :=
          Equiv.prod_comp σ (fun j => |R - ‖z j - 1‖|)
      _ = ∏ j : Fin N, |R - d' (j : ℕ)| :=
          Finset.prod_congr rfl fun j _ => by rw [hd'j j]
      _ = ∏ h ∈ Finset.range N, |R - d' h| :=
          Fin.prod_univ_eq_prod_range (fun h => |R - d' h|) N
  have hwfull : 2 * (δ/4) ^ N ≤ ∏ h ∈ Finset.range N, |R - ‖ν h - 1‖| := by
    rw [htrans]; exact hRprod
  have hwprodpos : (0 : ℝ) < ∏ h ∈ Finset.range N, |R - ‖ν h - 1‖| :=
    lt_of_lt_of_le (by positivity) hwfull
  have hwpos : ∀ h, h < N → (0 : ℝ) < |R - ‖ν h - 1‖| := by
    intro h hh
    rcases (abs_nonneg (R - ‖ν h - 1‖)).lt_or_eq with hpos | heq
    · exact hpos
    · exfalso
      have h00 : |R - ‖ν h - 1‖| = 0 := heq.symm
      have hz := Finset.prod_eq_zero (f := fun h => |R - ‖ν h - 1‖|)
        (Finset.mem_range.mpr hh) h00
      rw [hz] at hwprodpos
      exact lt_irrefl _ hwprodpos
  have hwanti : ∀ h h', h ≤ h' → h' < N → |R - ‖ν h' - 1‖| ≤ |R - ‖ν h - 1‖| := by
    intro h h' hhh hh'
    have hh : h < N := lt_of_le_of_lt hhh hh'
    have hmk : (⟨h, hh⟩ : Fin N) ≤ ⟨h', hh'⟩ := by
      rw [Fin.mk_le_mk]; exact hhh
    have hmono := hσmono hmk
    simp only [Function.comp_apply] at hmono
    have e1 : ν h = z (σ ⟨h, hh⟩) := by rw [hν]; simp only; rw [dif_pos hh]
    have e2 : ν h' = z (σ ⟨h', hh'⟩) := by rw [hν]; simp only; rw [dif_pos hh']
    rw [e1, e2]
    linarith
  have hoff : ∀ h, h < N → ‖ν h - 1‖ ≠ R := by
    intro h hh hEq
    have := hwpos h hh
    rw [hEq, sub_self, abs_zero] at this
    exact lt_irrefl _ this
  have hprefix : ∀ i, i < N →
      (δ/4) ^ (i+1) ≤ ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖| := by
    intro i hiN
    have hkey := prod_range_pow_le_prod_prefix_pow (fun h => |R - ‖ν h - 1‖|)
      hwpos hwanti (Nat.succ_le_of_lt hiN)
    have h1 : (((δ/4 : ℝ)) ^ (i+1)) ^ N
        ≤ (∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|) ^ N := by
      calc (((δ/4 : ℝ)) ^ (i+1)) ^ N = (((δ/4 : ℝ)) ^ N) ^ (i+1) := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ (∏ h ∈ Finset.range N, |R - ‖ν h - 1‖|) ^ (i+1) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have hnn : (0:ℝ) ≤ (δ/4) ^ N := by positivity
            linarith [hwfull]
        _ ≤ (∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|) ^ N := hkey
    exact le_of_pow_le_pow_left₀ (by omega) (Finset.prod_nonneg fun _ _ => abs_nonneg _) h1
  obtain ⟨P, hPdeg, hPval, hPl1⟩ := exists_window_interpolant M N hN0 ν hR0 hR1 hoff
  have hq8 : (8 : ℝ) ≤ 8 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith [hδ1]
  have hgeom : ∑ i ∈ Finset.range N, ((8:ℝ)/δ) ^ i ≤ (8/7) * ((8:ℝ)/δ) ^ (N-1) := by
    set q : ℝ := 8/δ with hqdef
    have hq1 : (1:ℝ) < q := by linarith
    have hqN : q ^ N = q ^ (N-1) * q := by
      rw [← pow_succ]
      congr 1
      omega
    have hsum : ∑ i ∈ Finset.range N, q ^ i = (q ^ N - 1) / (q - 1) := by
      rw [eq_div_iff (by linarith : q - 1 ≠ 0)]
      exact geom_sum_mul q N
    rw [hsum, div_le_iff₀ (by linarith)]
    have h87 : q ≤ (8/7) * (q - 1) := by linarith
    have hqpow : (0:ℝ) ≤ q ^ (N-1) := by positivity
    calc q ^ N - 1 ≤ q ^ N := by linarith
      _ = q ^ (N-1) * q := hqN
      _ ≤ q ^ (N-1) * ((8/7) * (q - 1)) := mul_le_mul_of_nonneg_left h87 hqpow
      _ = 8/7 * q ^ (N-1) * (q - 1) := by ring
  have h1δ : (1:ℝ) - δ = ((M:ℝ) + 1) / ((M:ℝ) + N) := by
    rw [hδdef]
    field_simp
    ring
  have h1δ0 : (0:ℝ) < 1 - δ := by linarith
  have hinv : (((1:ℝ) - δ) ^ (M+1))⁻¹ = (((M:ℝ) + N) / ((M:ℝ) + 1)) ^ (M+1) := by
    rw [h1δ, ← inv_pow, inv_div]
  have hchain : l1 P ≤ (32/7) * (((M:ℝ) + N) / ((M:ℝ) + 1)) ^ (M+1) * ((8:ℝ)/δ) ^ (N-1) := by
    refine le_trans hPl1 ?_
    have hstep : ∀ i ∈ Finset.range N,
        R / ((1-R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|) *
          ∏ h ∈ Finset.range i, (1 + ‖ν h‖)
        ≤ (((1:ℝ)-δ) ^ (M+1))⁻¹ * (4 * ((8:ℝ)/δ) ^ i) := by
      intro i hi
      have hiN := Finset.mem_range.mp hi
      have hpre := hprefix i hiN
      have hd1 : (0:ℝ) < (1-δ) ^ (M+1) := by positivity
      have hd2 : (0:ℝ) < (δ/4) ^ (i+1) := by positivity
      have hdenle : (1-δ) ^ (M+1) * (δ/4) ^ (i+1)
          ≤ (1-R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖| := by
        refine mul_le_mul (pow_le_pow_left₀ h1δ0.le (by linarith) _) hpre hd2.le ?_
        positivity
      have hmass : ∏ h ∈ Finset.range i, (1 + ‖ν h‖) ≤ 2 ^ i := by
        calc ∏ h ∈ Finset.range i, (1 + ‖ν h‖) ≤ ∏ _h ∈ Finset.range i, 2 := by
              refine Finset.prod_le_prod (fun _ _ => by positivity) ?_
              intro h hh
              have hhN : h < N := lt_trans (Finset.mem_range.mp hh) hiN
              have hν1 : ‖ν h‖ ≤ 1 := by
                rw [hν]
                simp only
                rw [dif_pos hhN]
                exact hle _
              linarith
          _ = 2 ^ i := by rw [Finset.prod_const, Finset.card_range]
      have hdiv : R / ((1-R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|)
          ≤ δ / ((1-δ) ^ (M+1) * (δ/4) ^ (i+1)) :=
        div_le_div₀ hδ0.le hRδ (mul_pos hd1 hd2) hdenle
      have hcomb : R / ((1-R) ^ (M+1) * ∏ h ∈ Finset.range (i+1), |R - ‖ν h - 1‖|) *
            ∏ h ∈ Finset.range i, (1 + ‖ν h‖)
          ≤ δ / ((1-δ) ^ (M+1) * (δ/4) ^ (i+1)) * 2 ^ i := by
        refine mul_le_mul hdiv hmass (Finset.prod_nonneg fun _ _ => by positivity) ?_
        positivity
      refine le_trans hcomb (le_of_eq ?_)
      have e1 : (((δ/4 : ℝ)) ^ (i+1))⁻¹ = ((4:ℝ)/δ) ^ (i+1) := by
        rw [← inv_pow, inv_div]
      have e4 : δ * ((4:ℝ)/δ) = 4 := by field_simp
      have e5 : ((4:ℝ)/δ) * 2 = 8/δ := by
        rw [div_mul_eq_mul_div]
        norm_num
      have e2 : δ * ((4:ℝ)/δ) ^ (i+1) * (2:ℝ) ^ i = 4 * ((8:ℝ)/δ) ^ i := by
        rw [pow_succ]
        calc δ * (((4:ℝ)/δ) ^ i * (4/δ)) * 2 ^ i
            = (δ * ((4:ℝ)/δ)) * (((4:ℝ)/δ) * 2) ^ i := by rw [mul_pow]; ring
          _ = 4 * ((8:ℝ)/δ) ^ i := by rw [e4, e5]
      rw [div_eq_mul_inv, mul_inv, e1]
      calc δ * ((((1:ℝ)-δ) ^ (M+1))⁻¹ * ((4:ℝ)/δ) ^ (i+1)) * 2 ^ i
          = (((1:ℝ)-δ) ^ (M+1))⁻¹ * (δ * ((4:ℝ)/δ) ^ (i+1) * 2 ^ i) := by ring
        _ = (((1:ℝ)-δ) ^ (M+1))⁻¹ * (4 * ((8:ℝ)/δ) ^ i) := by rw [e2]
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [← Finset.mul_sum]
    have h4sum : ∑ i ∈ Finset.range N, 4 * ((8:ℝ)/δ) ^ i ≤ (32/7) * ((8:ℝ)/δ) ^ (N-1) := by
      rw [← Finset.mul_sum]
      calc 4 * ∑ i ∈ Finset.range N, ((8:ℝ)/δ) ^ i
          ≤ 4 * ((8/7) * ((8:ℝ)/δ) ^ (N-1)) := by
            refine mul_le_mul_of_nonneg_left hgeom (by norm_num)
        _ = (32/7) * ((8:ℝ)/δ) ^ (N-1) := by ring
    calc (((1:ℝ)-δ) ^ (M+1))⁻¹ * ∑ i ∈ Finset.range N, 4 * ((8:ℝ)/δ) ^ i
        ≤ (((1:ℝ)-δ) ^ (M+1))⁻¹ * ((32/7) * ((8:ℝ)/δ) ^ (N-1)) := by
          refine mul_le_mul_of_nonneg_left h4sum (by positivity)
      _ = (32/7) * (((1:ℝ)-δ) ^ (M+1))⁻¹ * ((8:ℝ)/δ) ^ (N-1) := by ring
      _ = (32/7) * (((M:ℝ) + N) / ((M:ℝ) + 1)) ^ (M+1) * ((8:ℝ)/δ) ^ (N-1) := by
          rw [hinv]
  by_contra hcon
  have hall : ∀ k, M + 1 ≤ k → k ≤ M + N → ‖∑ j, z j ^ k‖ ≤ cN := by
    intro k h1 h2
    by_contra h3
    exact hcon ⟨k, h1, h2, (not_le.mp h3).le⟩
  set T : ℂ[X] := P * Polynomial.X ^ (M+1) with hT
  have hTdeg : T.natDegree < M + N + 1 := by
    have h1 : T.natDegree ≤ P.natDegree + (M+1) := by
      rw [hT]
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_X_pow]
    omega
  have hTcoeff : ∀ k, T.coeff k = if M+1 ≤ k then P.coeff (k - (M+1)) else 0 := by
    intro k
    rw [hT, Polynomial.coeff_mul_X_pow']
  have hTeval : ∀ x : ℂ, T.eval x = P.eval x * x ^ (M+1) := by
    intro x
    rw [hT, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hvalsum : ∑ j, T.eval (z j)
      = (((Finset.range N).filter (fun h => ‖ν h - 1‖ < R)).card : ℂ) := by
    have h1 : ∑ j, T.eval (z j) = ∑ j : Fin N, T.eval (z (σ j)) :=
      (Equiv.sum_comp σ (fun j => T.eval (z j))).symm
    have h2 : ∑ j : Fin N, T.eval (z (σ j)) = ∑ h ∈ Finset.range N, T.eval (ν h) := by
      rw [← Fin.sum_univ_eq_sum_range (fun h => T.eval (ν h)) N]
      exact Finset.sum_congr rfl fun j _ => by rw [hνval j]
    have h3 : ∀ h ∈ Finset.range N, T.eval (ν h) = if ‖ν h - 1‖ < R then 1 else 0 := by
      intro h hh
      have hhN := Finset.mem_range.mp hh
      rw [hTeval, hPval h hhN]
      by_cases hcase : ‖ν h - 1‖ < R
      · rw [if_pos hcase, if_pos hcase]
        have hν0 : ν h ≠ 0 := by
          intro h00
          rw [h00, zero_sub, norm_neg, norm_one] at hcase
          linarith
        rw [inv_mul_cancel₀ (pow_ne_zero _ hν0)]
      · rw [if_neg hcase, if_neg hcase, zero_mul]
    rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_boole]
  have hcard1 : 1 ≤ ((Finset.range N).filter (fun h => ‖ν h - 1‖ < R)).card := by
    refine Finset.card_pos.mpr ?_
    refine ⟨((σ.symm ⟨0, hN0⟩ : Fin N) : ℕ), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (σ.symm ⟨0, hN0⟩).isLt, ?_⟩
    have hν0 : ν ((σ.symm ⟨0, hN0⟩ : Fin N) : ℕ) = 1 := by
      rw [hνval (σ.symm ⟨0, hN0⟩), Equiv.apply_symm_apply]
      exact h0
    rw [hν0, sub_self, norm_zero]
    exact hR0
  have hpair : ∑ j, T.eval (z j)
      = ∑ k ∈ Finset.Ico (M+1) (M+N+1), T.coeff k * ∑ j, z j ^ k := by
    have h1 : ∑ j, T.eval (z j)
        = ∑ j, ∑ k ∈ Finset.range (M+N+1), T.coeff k * z j ^ k :=
      Finset.sum_congr rfl fun j _ => Polynomial.eval_eq_sum_range' hTdeg (z j)
    rw [h1, Finset.sum_comm]
    have h2 : ∀ k ∈ Finset.range (M+N+1),
        ∑ j, T.coeff k * z j ^ k = T.coeff k * ∑ j, z j ^ k := fun k _ => by
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl h2, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le (M+1)) (by omega : M+1 ≤ M+N+1)]
    have hlow : ∑ k ∈ Finset.Ico 0 (M+1), T.coeff k * ∑ j, z j ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 := (Finset.mem_Ico.mp hk).2
      rw [hTcoeff k, if_neg (by omega), zero_mul]
    rw [hlow, zero_add]
  have hnorm1 : (1:ℝ) ≤ ‖∑ j, T.eval (z j)‖ := by
    rw [hvalsum, Complex.norm_natCast]
    exact_mod_cast hcard1
  have hcN0 : (0:ℝ) ≤ cN := by rw [hcN]; positivity
  have hnorm2 : ‖∑ j, T.eval (z j)‖ ≤ l1 P * cN := by
    rw [hpair]
    refine le_trans (norm_sum_le _ _) ?_
    have hterm2 : ∀ k ∈ Finset.Ico (M+1) (M+N+1),
        ‖T.coeff k * ∑ j, z j ^ k‖ ≤ ‖T.coeff k‖ * cN := by
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hall k hk'.1 (by omega)) (norm_nonneg _)
    refine le_trans (Finset.sum_le_sum hterm2) ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hcN0
    have hre : ∑ k ∈ Finset.Ico (M+1) (M+N+1), ‖T.coeff k‖
        = ∑ r ∈ Finset.range N, ‖P.coeff r‖ := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hNN : M + N + 1 - (M + 1) = N := by omega
      rw [hNN]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hTcoeff, if_pos (by omega)]
      have hidx : M + 1 + r - (M + 1) = r := by omega
      rw [hidx]
    rw [hre, ← l1_eq_sum_range hPdeg]
  have hfinal : l1 P * cN ≤ 4/7 := by
    calc l1 P * cN
        ≤ ((32/7) * (((M:ℝ) + N) / ((M:ℝ) + 1)) ^ (M+1) * ((8:ℝ)/δ) ^ (N-1)) * cN :=
          mul_le_mul_of_nonneg_right hchain hcN0
      _ ≤ 4/7 := by
          rw [hcN, hδdef]
          exact endgame_bound M N hN2
  have : (1:ℝ) ≤ 4/7 := le_trans hnorm1 (le_trans hnorm2 hfinal)
  norm_num at this
end Core
theorem turan_power_sum_max {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (z : Fin N → ℂ)
    (hmax : ∀ j, ‖z j‖ ≤ ‖z ⟨0, hN⟩‖) :
    ∃ k : ℕ, M + 1 ≤ k ∧ k ≤ M + N ∧
      ((N : ℝ) / (8 * Real.exp 1 * (M + N))) ^ N * ‖z ⟨0, hN⟩‖ ^ k
        ≤ ‖∑ j, z j ^ k‖ := by
  rcases eq_or_ne (z ⟨0, hN⟩) 0 with h00 | h00
  ·
    refine ⟨M + 1, le_rfl, by omega, ?_⟩
    rw [h00, norm_zero, zero_pow (by omega : M + 1 ≠ 0), mul_zero]
    exact norm_nonneg _
  · have hz0pos : 0 < ‖z ⟨0, hN⟩‖ := norm_pos_iff.mpr h00
    rcases Nat.lt_or_ge N 2 with hN1 | hN2
    ·
      have hN1' : N = 1 := by omega
      subst hN1'
      refine ⟨M + 1, le_rfl, by omega, ?_⟩
      have hz : ∑ j, z j ^ (M + 1) = z ⟨0, hN⟩ ^ (M + 1) := by
        rw [Fin.sum_univ_one]
        congr 1
      rw [hz, norm_pow, pow_one]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      refine mul_le_of_le_one_left (by positivity) ?_
      push_cast
      rw [div_le_one (by nlinarith)]
      nlinarith
    ·
      have hN0 : 0 < N := by omega
      set w : Fin N → ℂ := fun j => z j / z ⟨0, hN⟩ with hw
      have hw0 : w ⟨0, hN0⟩ = 1 := by
        rw [hw]
        simp only
        exact div_self h00
      have hwle : ∀ j, ‖w j‖ ≤ 1 := by
        intro j
        rw [hw]
        simp only [norm_div]
        rw [div_le_one hz0pos]
        exact hmax j
      obtain ⟨k, hk1, hk2, hk3⟩ := core_norm_bound M N hN2 hN0 w hw0 hwle
      refine ⟨k, hk1, hk2, ?_⟩
      have hsum : ∑ j, w j ^ k = (∑ j, z j ^ k) / (z ⟨0, hN⟩) ^ k := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hw]
        simp only
        rw [div_pow]
      rw [hsum, norm_div, norm_pow] at hk3
      rw [le_div_iff₀ (pow_pos hz0pos k)] at hk3
      exact hk3
theorem turan_power_sum_max_lb {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (z : Fin N → ℂ)
    {t : ℝ} (ht0 : 0 ≤ t) (hmax : ∀ j, ‖z j‖ ≤ ‖z ⟨0, hN⟩‖)
    (ht : t ≤ ‖z ⟨0, hN⟩‖) :
    ∃ k : ℕ, M + 1 ≤ k ∧ k ≤ M + N ∧
      ((N : ℝ) / (8 * Real.exp 1 * (M + N))) ^ N * t ^ k
        ≤ ‖∑ j, z j ^ k‖ := by
  obtain ⟨k, hk1, hk2, hk3⟩ := turan_power_sum_max hN M z hmax
  refine ⟨k, hk1, hk2, le_trans ?_ hk3⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_left₀ ht0 ht k
end
end Turan
end Carmichael
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
noncomputable def Ndet (η L : ℝ) : ℕ := ⌈(6 : ℝ) + 28800000 * η * L⌉₊
noncomputable def Mdet (η L : ℝ) : ℕ := 6 * Ndet η L
noncomputable def Xone (η L : ℝ) : ℝ := Real.exp ((Mdet η L : ℝ) / (16 * η))
noncomputable def Xtwo (η L : ℝ) : ℝ := Real.exp (16 * (Mdet η L : ℝ) / η)
noncomputable def primeWindowSum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (τ X u : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ => p.Prime ∧ X < (p : ℝ)),
    χ p * (Real.log p : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I)
lemma six_le_Ndet (η L : ℝ) (hη : 0 ≤ η) (hL : 0 ≤ L) : 6 ≤ Ndet η L := by
  have h : (6 : ℝ) ≤ 6 + 28800000 * η * L := by nlinarith
  have := Nat.le_ceil ((6 : ℝ) + 28800000 * η * L)
  have h6 : ((6 : ℕ) : ℝ) ≤ (Ndet η L : ℕ) := by
    unfold Ndet
    exact_mod_cast h.trans (Nat.le_ceil _)
  exact_mod_cast h6
lemma Ndet_pos (η L : ℝ) (hη : 0 ≤ η) (hL : 0 ≤ L) : 0 < Ndet η L :=
  lt_of_lt_of_le (by norm_num) (six_le_Ndet η L hη hL)
lemma le_Ndet_cast (η L : ℝ) : (6 : ℝ) + 28800000 * η * L ≤ (Ndet η L : ℝ) :=
  Nat.le_ceil _
lemma Ndet_cast_lt (η L : ℝ) (hη : 0 ≤ η) (hL : 0 ≤ L) :
    (Ndet η L : ℝ) < 7 + 28800000 * η * L := by
  have h : (0:ℝ) ≤ 6 + 28800000 * η * L := by nlinarith
  have := Nat.ceil_lt_add_one (a := (6 : ℝ) + 28800000 * η * L) h
  unfold Ndet
  linarith
lemma Mdet_eq (η L : ℝ) : Mdet η L = 6 * Ndet η L := rfl
lemma Mdet_pos (η L : ℝ) (hη : 0 ≤ η) (hL : 0 ≤ L) : 0 < Mdet η L := by
  have := Ndet_pos η L hη hL
  simpa [Mdet] using Nat.mul_pos (by norm_num : 0 < 6) this
lemma Xone_pos (η L : ℝ) : 0 < Xone η L := Real.exp_pos _
lemma Xone_lt_Xtwo {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) : Xone η L < Xtwo η L := by
  have hM : (0:ℝ) < (Mdet η L : ℝ) := by
    exact_mod_cast Mdet_pos η L hη.le hL
  apply Real.exp_lt_exp.mpr
  rw [div_lt_div_iff₀ (by positivity) hη]
  nlinarith
section Remainder
variable {N : ℕ} [NeZero N]
theorem exists_logDeriv_remainder {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (t₀ : ℝ) :
    ∃ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (ball ((2:ℂ) + t₀ * I) (13/8 : ℝ)) ∧
      (∀ s ∈ ball ((2:ℂ) + t₀ * I) (3/2 : ℝ),
          ‖g s‖ ≤ 520000 * Real.log ((N : ℝ) * (|t₀| + 2))) ∧
      (∀ s ∈ ball ((2:ℂ) + t₀ * I) (13/8 : ℝ),
          DirichletCharacter.LFunction χ s ≠ 0 →
            deriv (DirichletCharacter.LFunction χ) s
                / DirichletCharacter.LFunction χ s
              - ∑ ρ ∈ zeroDiskFinset χ t₀,
                  (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
                    / (s - ρ)
              = g s) := by
  classical
  obtain ⟨h, hh_an, hh_fac, hh_ne⟩ := exists_LFunction_factorization hχ t₀
  set c : ℂ := (2:ℂ) + t₀ * I with hcdef
  set L : ℂ → ℂ := DirichletCharacter.LFunction χ with hLdef
  set m : ℂ → ℕ := fun ρ => analyticOrderNatAt L ρ with hmdef
  have hsub_13_74 : ball c (13/8 : ℝ) ⊆ closedBall c (7/4 : ℝ) := fun z hz =>
    closedBall_subset_closedBall (by norm_num : (13/8:ℝ) ≤ 7/4)
      (ball_subset_closedBall hz)
  have hsub_13c : ball c (13/8 : ℝ) ⊆ closedBall c (13/8 : ℝ) :=
    ball_subset_closedBall
  have hsub_32_13 : ball c (3/2 : ℝ) ⊆ ball c (13/8 : ℝ) :=
    ball_subset_ball (by norm_num)
  refine ⟨logDeriv h, ?_, ?_, ?_⟩
  ·
    intro z hz
    have h1 : AnalyticAt ℂ h z := hh_an z (hsub_13_74 hz)
    have h2 : h z ≠ 0 := hh_ne z (hsub_13c hz)
    simpa [logDeriv] using (h1.deriv.div h1 h2)
  ·
    intro s hs
    have hgood : ∀ z ∈ ball c (3/2 : ℝ), L z ≠ 0 →
        ‖logDeriv h z‖ ≤ 520000 * Real.log ((N : ℝ) * (|t₀| + 2)) := by
      intro z hz hLz
      have hz32 : z ∈ closedBall c (3/2 : ℝ) := ball_subset_closedBall hz
      have hzU : z ∈ closedBall c (7/4 : ℝ) := hsub_13_74 (hsub_32_13 hz)
      have hz13 : z ∈ closedBall c (13/8 : ℝ) := hsub_13c (hsub_32_13 hz)
      have hPz_ne : (∏ ρ ∈ zeroDiskFinset χ t₀, (z - ρ) ^ m ρ) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro ρ hρ
        refine pow_ne_zero _ ?_
        rw [sub_ne_zero]
        intro hzρ
        exact hLz (hzρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2)
      have hhz_ne : h z ≠ 0 := hh_ne z hz13
      have hPdiff : Differentiable ℂ (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀,
          (w - ρ) ^ m ρ) := by
        have hrw : (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ)
            = ∏ ρ ∈ zeroDiskFinset χ t₀, fun w => (w - ρ) ^ m ρ := by
          funext w; rw [Finset.prod_apply]
        rw [hrw]
        exact Differentiable.finsetProd fun u _ => (differentiable_id.sub_const u).pow _
      have hnb : L =ᶠ[nhds z] fun w =>
          (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w := by
        filter_upwards [isOpen_ball.mem_nhds (hsub_32_13 hz)] with w hw
        exact hh_fac w (hsub_13_74 hw)
      have hd1 : deriv L z
          = deriv (fun w => (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w) z :=
        hnb.deriv_eq
      have hval : L z = (∏ ρ ∈ zeroDiskFinset χ t₀, (z - ρ) ^ m ρ) * h z :=
        hh_fac z hzU
      have hld : logDeriv (fun w =>
          (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w) z
          = logDeriv (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) z
            + logDeriv h z :=
        logDeriv_mul z hPz_ne hhz_ne (hPdiff z) ((hh_an z hzU).differentiableAt)
      have hPld : logDeriv (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) z
          = ∑ ρ ∈ zeroDiskFinset χ t₀, (m ρ : ℂ) / (z - ρ) := by
        have h1 : logDeriv (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) z
            = ∑ ρ ∈ zeroDiskFinset χ t₀,
                logDeriv (fun w => (w - ρ) ^ m ρ) z :=
          logDeriv_prod (f := fun ρ => fun w => (w - ρ) ^ m ρ)
            (fun ρ hρ => by
              refine pow_ne_zero _ ?_
              rw [sub_ne_zero]
              intro hzρ
              exact hLz (hzρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2))
            (fun ρ _ => ((differentiable_id.sub_const ρ).pow _).differentiableAt)
        rw [h1]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hzρ : z - ρ ≠ 0 := by
          rw [sub_ne_zero]
          intro hzρ
          exact hLz (hzρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2)
        have h2 : logDeriv (fun w => (w - ρ) ^ m ρ) z
            = (m ρ : ℂ) * logDeriv (fun w => w - ρ) z :=
          logDeriv_fun_pow ((differentiable_id.sub_const ρ).differentiableAt) _
        have h3 : logDeriv (fun w => w - ρ) z = 1 / (z - ρ) := by
          rw [logDeriv_apply, deriv_sub_const, deriv_id'']
        rw [h2, h3]; ring
      have hfinal : deriv L z / L z
          - ∑ ρ ∈ zeroDiskFinset χ t₀, (m ρ : ℂ) / (z - ρ) = logDeriv h z := by
        have hLD : deriv L z / L z = logDeriv (fun w =>
            (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w) z := by
          rw [logDeriv_apply, ← hd1, ← hval]
        rw [hLD, hld, hPld]
        ring
      rw [← hfinal]
      exact norm_logDeriv_sub_sum_zeroDiskFinset_le hχ t₀ hz32 hLz
    by_cases hLs : L s = 0
    ·
      have hs74 : s ∈ closedBall c (7/4 : ℝ) := hsub_13_74 (hsub_32_13 hs)
      have hLan : AnalyticAt ℂ L s :=
        (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
      have hne : ∀ᶠ z in nhdsWithin s {s}ᶜ, L z ≠ 0 := by
        rcases hLan.eventually_eq_zero_or_eventually_ne_zero with hz | hz
        · exact absurd (analyticOrderAt_eq_top.mpr hz)
            (analyticOrderAt_ne_top_on_disk hχ t₀ hs74)
        · exact hz
      have hballev : ∀ᶠ z in nhdsWithin s {s}ᶜ, z ∈ ball c (3/2 : ℝ) :=
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hs)
      have hev : ∀ᶠ z in nhdsWithin s {s}ᶜ,
          ‖logDeriv h z‖ ≤ 520000 * Real.log ((N : ℝ) * (|t₀| + 2)) := by
        filter_upwards [hne, hballev] with z hz1 hz2 using hgood z hz2 hz1
      have hcont : ContinuousAt (fun z => ‖logDeriv h z‖) s := by
        have h1 : AnalyticAt ℂ h s := hh_an s hs74
        have h2 : h s ≠ 0 := hh_ne s (hsub_13c (hsub_32_13 hs))
        have : AnalyticAt ℂ (logDeriv h) s := by
          simpa [logDeriv] using (h1.deriv.div h1 h2)
        exact this.continuousAt.norm
      exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    · exact hgood s hs hLs
  ·
    intro s hs hLs
    have hsU : s ∈ closedBall c (7/4 : ℝ) := hsub_13_74 hs
    have hs13 : s ∈ closedBall c (13/8 : ℝ) := hsub_13c hs
    have hPs_ne : (∏ ρ ∈ zeroDiskFinset χ t₀, (s - ρ) ^ m ρ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro ρ hρ
      refine pow_ne_zero _ ?_
      rw [sub_ne_zero]
      intro hsρ
      exact hLs (hsρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2)
    have hhs_ne : h s ≠ 0 := hh_ne s hs13
    have hPdiff : Differentiable ℂ (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀,
        (w - ρ) ^ m ρ) := by
      have hrw : (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ)
          = ∏ ρ ∈ zeroDiskFinset χ t₀, fun w => (w - ρ) ^ m ρ := by
        funext w; rw [Finset.prod_apply]
      rw [hrw]
      exact Differentiable.finsetProd fun u _ => (differentiable_id.sub_const u).pow _
    have hnb : L =ᶠ[nhds s] fun w =>
        (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w := by
      filter_upwards [isOpen_ball.mem_nhds hs] with w hw
      exact hh_fac w (hsub_13_74 hw)
    have hd1 : deriv L s
        = deriv (fun w => (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w) s :=
      hnb.deriv_eq
    have hval : L s = (∏ ρ ∈ zeroDiskFinset χ t₀, (s - ρ) ^ m ρ) * h s :=
      hh_fac s hsU
    have hld : logDeriv (fun w =>
        (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w) s
        = logDeriv (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) s
          + logDeriv h s :=
      logDeriv_mul s hPs_ne hhs_ne (hPdiff s) ((hh_an s hsU).differentiableAt)
    have hPld : logDeriv (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) s
        = ∑ ρ ∈ zeroDiskFinset χ t₀, (m ρ : ℂ) / (s - ρ) := by
      have h1 : logDeriv (fun w => ∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) s
          = ∑ ρ ∈ zeroDiskFinset χ t₀, logDeriv (fun w => (w - ρ) ^ m ρ) s :=
        logDeriv_prod (f := fun ρ => fun w => (w - ρ) ^ m ρ)
          (fun ρ hρ => by
            refine pow_ne_zero _ ?_
            rw [sub_ne_zero]
            intro hsρ
            exact hLs (hsρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2))
          (fun ρ _ => ((differentiable_id.sub_const ρ).pow _).differentiableAt)
      rw [h1]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hsρ : s - ρ ≠ 0 := by
        rw [sub_ne_zero]
        intro hsρ
        exact hLs (hsρ ▸ ((mem_zeroDiskFinset hχ).mp hρ).2)
      have h2 : logDeriv (fun w => (w - ρ) ^ m ρ) s
          = (m ρ : ℂ) * logDeriv (fun w => w - ρ) s :=
        logDeriv_fun_pow ((differentiable_id.sub_const ρ).differentiableAt) _
      have h3 : logDeriv (fun w => w - ρ) s = 1 / (s - ρ) := by
        rw [logDeriv_apply, deriv_sub_const, deriv_id'']
      rw [h2, h3]; ring
    have hLD : deriv L s / L s = logDeriv (fun w =>
        (∏ ρ ∈ zeroDiskFinset χ t₀, (w - ρ) ^ m ρ) * h w) s := by
      rw [logDeriv_apply, ← hd1, ← hval]
    rw [hLD, hld, hPld]
    ring
end Remainder
section Cauchy
lemma norm_iteratedDeriv_le_of_bounded_on_disk {g : ℂ → ℂ} {c : ℂ} {C : ℝ}
    (hg : AnalyticOnNhd ℂ g (ball c (13/8 : ℝ)))
    (hb : ∀ s ∈ ball c (3/2 : ℝ), ‖g s‖ ≤ C)
    {s₀ : ℂ} (hs₀ : dist s₀ c < 1) (k : ℕ) :
    ‖iteratedDeriv k g s₀‖ ≤ (k.factorial : ℝ) * C * 2 ^ k := by
  have hsub : closedBall s₀ (1/2 : ℝ) ⊆ ball c (13/8 : ℝ) := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    calc dist z c ≤ dist z s₀ + dist s₀ c := dist_triangle _ _ _
      _ < 1/2 + 1 := by linarith
      _ ≤ 13/8 := by norm_num
  have hdiff : DiffContOnCl ℂ g (ball s₀ (1/2 : ℝ)) := by
    constructor
    · intro z hz
      exact ((hg z (hsub (ball_subset_closedBall hz))).differentiableAt).differentiableWithinAt
    · intro z hz
      rw [closure_ball s₀ (by norm_num : (1/2:ℝ) ≠ 0)] at hz
      exact ((hg z (hsub hz)).continuousAt).continuousWithinAt
  have hsph : ∀ z ∈ sphere s₀ (1/2 : ℝ), ‖g z‖ ≤ C := by
    intro z hz
    rw [mem_sphere] at hz
    refine hb z ?_
    rw [mem_ball]
    calc dist z c ≤ dist z s₀ + dist s₀ c := dist_triangle _ _ _
      _ < 1/2 + 1 := by rw [hz]; linarith
      _ ≤ 3/2 := by norm_num
  have := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := s₀) (R := (1/2 : ℝ))
    (C := C) (f := g) k (by norm_num) hdiff hsph
  calc ‖iteratedDeriv k g s₀‖ ≤ (k.factorial : ℝ) * C / (1/2 : ℝ) ^ k := this
    _ = (k.factorial : ℝ) * C * 2 ^ k := by
        rw [div_pow, one_pow]
        field_simp
end Cauchy
section PoleDeriv
lemma iteratedDeriv_sub_inv (ρ : ℂ) : ∀ (k : ℕ) {z : ℂ}, z ≠ ρ →
    iteratedDeriv k (fun w => (w - ρ)⁻¹) z
      = (-1) ^ k * (k.factorial : ℂ) / (z - ρ) ^ (k + 1) := by
  intro k
  induction k with
  | zero => intro z hz; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro z hz
    have hz0 : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    have hopen : IsOpen {w : ℂ | w ≠ ρ} := isOpen_ne
    have hev : iteratedDeriv n (fun w => (w - ρ)⁻¹)
        =ᶠ[nhds z] fun w =>
          ((-1) ^ n * (n.factorial : ℂ)) * ((w - ρ) ^ (n + 1))⁻¹ := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      rw [ih hw, div_eq_mul_inv]
    have h1 : HasDerivAt (fun w : ℂ => w - ρ) 1 z := (hasDerivAt_id z).sub_const ρ
    have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ (n + 1))
        (((n : ℂ) + 1) * (z - ρ) ^ n) z := by
      have h2 := h1.pow (n + 1)
      simp only [Nat.add_sub_cancel, mul_one, Nat.cast_add, Nat.cast_one] at h2
      exact h2
    have hne : (z - ρ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hz0
    have hinv : HasDerivAt (fun w : ℂ => ((w - ρ) ^ (n + 1))⁻¹)
        (-(((n : ℂ) + 1) * (z - ρ) ^ n) / ((z - ρ) ^ (n + 1)) ^ 2) z := hd.inv hne
    have hD := hinv.const_mul ((-1 : ℂ) ^ n * (n.factorial : ℂ))
    rw [iteratedDeriv_succ, hev.deriv_eq, hD.deriv]
    have hfac : (((n + 1).factorial : ℕ) : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hsq : ((z - ρ) ^ (n + 1)) ^ 2 = (z - ρ) ^ n * (z - ρ) ^ (n + 2) := by ring
    rw [hfac, hsq]
    have hzn : (z - ρ) ^ n ≠ 0 := pow_ne_zero _ hz0
    have hz2 : (z - ρ) ^ (n + 2) ≠ 0 := pow_ne_zero _ hz0
    field_simp
    ring
end PoleDeriv
section Representation
variable {N : ℕ} [NeZero N]
lemma logMul_iterate (f : ℕ → ℂ) : ∀ (k n : ℕ),
    LSeries.logMul^[k] f n = (Real.log n : ℂ) ^ k * f n := by
  intro k
  induction k with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    rw [Function.iterate_succ_apply']
    show Complex.log (n : ℂ) * (LSeries.logMul^[m] f n) = _
    rw [ih n]
    have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hlog]
    ring
omit [NeZero N] in
lemma abscissa_twist_vonMangoldt_le (χ : DirichletCharacter ℂ N) :
    LSeries.abscissaOfAbsConv
        ((fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => (vonMangoldt n : ℂ))
      ≤ (1 : ℝ) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) ?_
  intro y hy
  refine DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ ?_
  rw [Complex.ofReal_re]
  exact hy
lemma logDeriv_LFunction_eq {χ : DirichletCharacter ℂ N} {s : ℂ} (hs : 1 < s.re) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = -LSeries ((fun n : ℕ => χ (n : ZMod N))
          * fun n : ℕ => (vonMangoldt n : ℂ)) s := by
  have h1 : LSeries ((fun n : ℕ => χ (n : ZMod N))
        * fun n : ℕ => (vonMangoldt n : ℂ)) s
      = -deriv (LSeries (fun n : ℕ => χ (n : ZMod N))) s
        / LSeries (fun n : ℕ => χ (n : ZMod N)) s :=
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  have h2 : deriv (LSeries (fun n : ℕ => χ (n : ZMod N))) s
      = deriv (DirichletCharacter.LFunction χ) s :=
    (DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs).symm
  have h3 : LSeries (fun n : ℕ => χ (n : ZMod N)) s
      = DirichletCharacter.LFunction χ s :=
    (DirichletCharacter.LFunction_eq_LSeries χ hs).symm
  rw [h1, h2, h3, neg_div, neg_neg]
lemma iteratedDeriv_zeroSum {χ : DirichletCharacter ℂ N} (τ : ℝ) {s₀ : ℂ}
    (hs₀ : ∀ ρ ∈ zeroDiskFinset χ τ, s₀ ≠ ρ) (k : ℕ) :
    iteratedDeriv k (fun s => ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)) s₀
      = (-1) ^ k * (k.factorial : ℂ) * ∑ ρ ∈ zeroDiskFinset χ τ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
            / (s₀ - ρ) ^ (k + 1) := by
  classical
  have hinv : ∀ ρ ∈ zeroDiskFinset χ τ,
      ContDiffAt ℂ (k : ℕ∞) (fun s : ℂ => (s - ρ)⁻¹) s₀ := by
    intro ρ hρ
    have h1 : ContDiffAt ℂ (k : ℕ∞) (fun s : ℂ => s - ρ) s₀ :=
      contDiffAt_id.sub contDiffAt_const
    exact h1.inv (sub_ne_zero.mpr (hs₀ ρ hρ))
  have hrw : (fun s : ℂ => ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
      = fun s : ℂ => ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((s - ρ)⁻¹) := by
    funext s
    exact Finset.sum_congr rfl fun ρ _ => div_eq_mul_inv _ _
  rw [hrw]
  rw [iteratedDeriv_fun_sum (fun ρ hρ => contDiffAt_const.mul (hinv ρ hρ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [iteratedDeriv_const_mul
    (c := (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ))
    (f := fun s : ℂ => (s - ρ)⁻¹) (hinv ρ hρ),
    iteratedDeriv_sub_inv ρ k (hs₀ ρ hρ)]
  ring
theorem kderiv_representation {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (τ : ℝ)
    {g : ℂ → ℂ}
    (hgan : AnalyticOnNhd ℂ g (ball ((2:ℂ) + τ * I) (13/8 : ℝ)))
    (hgid : ∀ s ∈ ball ((2:ℂ) + τ * I) (13/8 : ℝ),
        DirichletCharacter.LFunction χ s ≠ 0 →
          deriv (DirichletCharacter.LFunction χ) s
              / DirichletCharacter.LFunction χ s
            - ∑ ρ ∈ zeroDiskFinset χ τ,
                (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
                  / (s - ρ)
            = g s)
    {s₀ : ℂ} (hs₀mem : s₀ ∈ ball ((2:ℂ) + τ * I) (13/8 : ℝ))
    (hs₀re : 1 < s₀.re) (k : ℕ) :
    ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
          / (s₀ - ρ) ^ (k + 1)
      = -(LSeries (fun n : ℕ => (Real.log n : ℂ) ^ k
              * (χ (n : ZMod N) * (vonMangoldt n : ℂ))) s₀
            + (-1) ^ k * iteratedDeriv k g s₀) / (k.factorial : ℂ) := by
  classical
  set f : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod N))
    * fun n : ℕ => (vonMangoldt n : ℂ) with hfdef
  set Zf : ℂ → ℂ := fun s => ∑ ρ ∈ zeroDiskFinset χ τ,
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)
    with hZdef
  have hL0 : ∀ s : ℂ, 1 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := fun s hs =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
  have hne : ∀ ρ ∈ zeroDiskFinset χ τ, s₀ ≠ ρ := by
    intro ρ hρ hcon
    exact hL0 s₀ hs₀re (hcon ▸ ((mem_zeroDiskFinset hχ).mp hρ).2)
  have hV : IsOpen (ball ((2:ℂ) + τ * I) (13/8 : ℝ) ∩ {s : ℂ | 1 < s.re}) :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hVmem : s₀ ∈ ball ((2:ℂ) + τ * I) (13/8 : ℝ) ∩ {s : ℂ | 1 < s.re} :=
    ⟨hs₀mem, hs₀re⟩
  have hEqOn : ∀ s ∈ ball ((2:ℂ) + τ * I) (13/8 : ℝ) ∩ {s : ℂ | 1 < s.re},
      LSeries f s = -(Zf s + g s) := by
    rintro s ⟨hs1, hs2⟩
    have h1 := hgid s hs1 (hL0 s hs2)
    rw [logDeriv_LFunction_eq (χ := χ) (s := s) hs2] at h1
    show LSeries f s = -((∑ ρ ∈ zeroDiskFinset χ τ,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)) + g s)
    linear_combination -h1
  have hev : LSeries f =ᶠ[nhds s₀] fun s => -(Zf s + g s) := by
    filter_upwards [hV.mem_nhds hVmem] with s hs using hEqOn s hs
  have hZcd : ContDiffAt ℂ (k : ℕ∞) Zf s₀ := by
    have hinv : ∀ ρ ∈ zeroDiskFinset χ τ,
        ContDiffAt ℂ (k : ℕ∞) (fun s : ℂ => (s - ρ)⁻¹) s₀ := by
      intro ρ hρ
      exact (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.mpr (hne ρ hρ))
    have hrw : Zf = fun s : ℂ => ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((s - ρ)⁻¹) := by
      rw [hZdef]
      funext s
      exact Finset.sum_congr rfl fun ρ _ => div_eq_mul_inv _ _
    rw [hrw]
    exact ContDiffAt.sum fun ρ hρ => contDiffAt_const.mul (hinv ρ hρ)
  have hgcd : ContDiffAt ℂ (k : ℕ∞) g s₀ := (hgan s₀ hs₀mem).contDiffAt
  have hLHS : iteratedDeriv k (LSeries f) s₀
      = (-1) ^ k * LSeries (LSeries.logMul^[k] f) s₀ := by
    refine LSeries_iteratedDeriv k ?_
    refine lt_of_le_of_lt (abscissa_twist_vonMangoldt_le χ) ?_
    exact_mod_cast EReal.coe_lt_coe hs₀re
  have hRHS : iteratedDeriv k (fun s => -(Zf s + g s)) s₀
      = -((-1) ^ k * (k.factorial : ℂ)
          * (∑ ρ ∈ zeroDiskFinset χ τ,
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
                / (s₀ - ρ) ^ (k + 1))
        + iteratedDeriv k g s₀) := by
    have hfun : (fun s => -(Zf s + g s)) = -(Zf + g) := rfl
    rw [hfun, iteratedDeriv_neg, iteratedDeriv_add hZcd hgcd, hZdef,
      iteratedDeriv_zeroSum τ hne k]
  have hkey := hev.iteratedDeriv_eq k
  rw [hLHS, hRHS] at hkey
  have hser : LSeries (LSeries.logMul^[k] f) s₀
      = LSeries (fun n : ℕ => (Real.log n : ℂ) ^ k
          * (χ (n : ZMod N) * (vonMangoldt n : ℂ))) s₀ := by
    congr 1
    funext n
    rw [logMul_iterate f k n]
    rfl
  rw [hser] at hkey
  have hfac : ((k.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have he : ((-1 : ℂ)) ^ k * ((-1 : ℂ)) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  rw [eq_div_iff hfac]
  linear_combination ((-1 : ℂ)) ^ k * hkey
    - (LSeries (fun n : ℕ => (Real.log n : ℂ) ^ k
          * (χ (n : ZMod N) * (vonMangoldt n : ℂ))) s₀
        + (k.factorial : ℂ) * ∑ ρ ∈ zeroDiskFinset χ τ,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
              / (s₀ - ρ) ^ (k + 1)) * he
end Representation
section FarZeros
variable {N : ℕ} [NeZero N]
lemma div_normSq_le_re_div {m : ℕ} {z : ℂ} {η : ℝ} (hη : 0 < η) (hre : η ≤ z.re) :
    (m : ℝ) / ‖z‖ ^ 2 ≤ (1/η) * ((m : ℂ) / z).re := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
    linarith
  have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  have hns0 : (0 : ℝ) < ‖z‖ ^ 2 := by
    have : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
    positivity
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  rw [hns]
  rw [div_le_iff₀ hns0]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hstep : (m : ℝ) * η ≤ (m : ℝ) * z.re := mul_le_mul_of_nonneg_left hre hm
  have hexp : (1/η) * ((m : ℝ) * z.re / ‖z‖ ^ 2) * ‖z‖ ^ 2
      = (1/η) * ((m : ℝ) * z.re) := by
    field_simp
  rw [hexp]
  have hu : (0 : ℝ) < 1/η := by positivity
  have h3 : (1/η) * ((m : ℝ) * η) ≤ (1/η) * ((m : ℝ) * z.re) :=
    mul_le_mul_of_nonneg_left hstep hu.le
  have h4 : (1/η) * ((m : ℝ) * η) = (m : ℝ) := by field_simp
  linarith [h3, h4]
lemma sum_ord_div_normSq_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (τ : ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/20) :
    ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
          / ‖(((1 + η : ℝ) : ℂ) + τ * I) - ρ‖ ^ 2
      ≤ (1/η) * (1/η + 2 + 520000 * Real.log ((N : ℝ) * (|τ| + 2))) := by
  classical
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + τ * I with hs₀def
  have hs₀re : s₀.re = 1 + η := by rw [hs₀def]; simp
  have hL0 : DirichletCharacter.LFunction χ s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by rw [hs₀re]; linarith)
  have hmem : s₀ ∈ closedBall ((2 : ℂ) + τ * I) (3/2 : ℝ) := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : s₀ - ((2 : ℂ) + τ * I) = ((1 + η - 2 : ℝ) : ℂ) := by
      rw [hs₀def]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hzre : ∀ ρ ∈ zeroDiskFinset χ τ, ρ.re < 1 := by
    intro ρ hρ
    by_contra hcon
    push Not at hcon
    exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon)
      ((mem_zeroDiskFinset hχ).mp hρ).2
  have hterm : ∀ ρ ∈ zeroDiskFinset χ τ,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖s₀ - ρ‖ ^ 2
        ≤ (1/η) * (((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
            / (s₀ - ρ)).re) := by
    intro ρ hρ
    refine div_normSq_le_re_div hη0 ?_
    rw [Complex.sub_re, hs₀re]
    linarith [hzre ρ hρ]
  have hPF : (∑ ρ ∈ zeroDiskFinset χ τ,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s₀ - ρ)).re
      ≤ 1/η + 2 + 520000 * Real.log ((N : ℝ) * (|τ| + 2)) := by
    have hpf := norm_logDeriv_sub_sum_zeroDiskFinset_le hχ τ hmem hL0
    have hnormLD := norm_logDeriv_le_of_re_eq (χ := χ) hη0 hη hs₀re
    have habs := Complex.abs_re_le_norm
      (deriv (DirichletCharacter.LFunction χ) s₀ / DirichletCharacter.LFunction χ s₀
        - ∑ ρ ∈ zeroDiskFinset χ τ,
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s₀ - ρ))
    rw [Complex.sub_re] at habs
    have h1 := abs_le.mp (le_trans habs hpf)
    have h2 := abs_le.mp (Complex.abs_re_le_norm
      (deriv (DirichletCharacter.LFunction χ) s₀
        / DirichletCharacter.LFunction χ s₀))
    linarith [h1.1, h2.2]
  calc ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖s₀ - ρ‖ ^ 2
      ≤ ∑ ρ ∈ zeroDiskFinset χ τ, (1/η) *
          (((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
            / (s₀ - ρ)).re) := Finset.sum_le_sum hterm
    _ = (1/η) * (∑ ρ ∈ zeroDiskFinset χ τ,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
            / (s₀ - ρ)).re := by
        rw [Complex.re_sum, Finset.mul_sum]
    _ ≤ (1/η) * (1/η + 2 + 520000 * Real.log ((N : ℝ) * (|τ| + 2))) := by
        exact mul_le_mul_of_nonneg_left hPF (by positivity)
lemma norm_sum_far_le {χ : DirichletCharacter ℂ N} (τ : ℝ) {s₀ : ℂ}
    {r : ℝ} (hr : 0 < r) (j : ℕ) {A : ℝ} {p : ℂ → Prop} [DecidablePred p]
    (hp : ∀ ρ ∈ (zeroDiskFinset χ τ).filter p, r < ‖s₀ - ρ‖)
    (hA : ∑ ρ ∈ zeroDiskFinset χ τ,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
          / ‖s₀ - ρ‖ ^ 2 ≤ A) :
    ‖∑ ρ ∈ (zeroDiskFinset χ τ).filter p,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
          / (s₀ - ρ) ^ (j + 2)‖ ≤ A / r ^ j := by
  classical
  set K := (zeroDiskFinset χ τ).filter p with hKdef
  have hterm : ∀ ρ ∈ K,
      ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
        / (s₀ - ρ) ^ (j + 2)‖
        ≤ (1 / r ^ j)
          * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              / ‖s₀ - ρ‖ ^ 2) := by
    intro ρ hρ
    have hd : r < ‖s₀ - ρ‖ := hp ρ hρ
    rw [hKdef, Finset.mem_filter] at hρ
    have hd0 : (0 : ℝ) < ‖s₀ - ρ‖ := lt_trans hr hd
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hsplit : ‖s₀ - ρ‖ ^ (j + 2) = ‖s₀ - ρ‖ ^ j * ‖s₀ - ρ‖ ^ 2 := by ring
    rw [hsplit]
    have hrj : r ^ j ≤ ‖s₀ - ρ‖ ^ j := pow_le_pow_left₀ hr.le hd.le j
    have hrj0 : (0 : ℝ) < r ^ j := by positivity
    have hm : (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
      Nat.cast_nonneg _
    rw [div_le_iff₀ (by positivity)]
    have hgoal : (1 / r ^ j)
        * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
            / ‖s₀ - ρ‖ ^ 2) * (‖s₀ - ρ‖ ^ j * ‖s₀ - ρ‖ ^ 2)
        = (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
            * (‖s₀ - ρ‖ ^ j / r ^ j) := by
      field_simp
    rw [hgoal]
    have h1 : (1 : ℝ) ≤ ‖s₀ - ρ‖ ^ j / r ^ j := by
      rw [le_div_iff₀ hrj0]
      linarith
    nlinarith [hm, h1]
  have hnonneg : ∀ ρ ∈ zeroDiskFinset χ τ,
      (0 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
        / ‖s₀ - ρ‖ ^ 2 := by
    intro ρ _
    positivity
  calc ‖∑ ρ ∈ K, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
          / (s₀ - ρ) ^ (j + 2)‖
      ≤ ∑ ρ ∈ K, ‖(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
          / (s₀ - ρ) ^ (j + 2)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ K, (1 / r ^ j)
          * ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              / ‖s₀ - ρ‖ ^ 2) := Finset.sum_le_sum hterm
    _ = (1 / r ^ j) * ∑ ρ ∈ K,
          ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              / ‖s₀ - ρ‖ ^ 2) := by rw [Finset.mul_sum]
    _ ≤ (1 / r ^ j) * ∑ ρ ∈ zeroDiskFinset χ τ,
          ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              / ‖s₀ - ρ‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ρ hρ _ => hnonneg ρ hρ)
    _ ≤ (1 / r ^ j) * A := by
        exact mul_le_mul_of_nonneg_left hA (by positivity)
    _ = A / r ^ j := by ring
end FarZeros
section Diagonal
lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
  have hnonneg : ∀ i ∈ Finset.range (k + 1), 0 ≤ x ^ i / (i.factorial : ℝ) := by
    intro i _
    have : (0:ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    positivity
  have hsingle : x ^ k / (k.factorial : ℝ)
      ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum hnonneg hmem
  have hfac : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have := (div_le_iff₀ hfac).mp (le_trans hsingle hsum)
  linarith
lemma log_pow_le_rpow {v : ℝ} (hv : 0 < v) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.log n) ^ k ≤ (k.factorial : ℝ) * (n : ℝ) ^ v / v ^ k := by
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h1 : (v * Real.log n) ^ k ≤ (k.factorial : ℝ) * Real.exp (v * Real.log n) :=
    pow_le_factorial_mul_exp (by positivity) k
  have h2 : Real.exp (v * Real.log n) = (n : ℝ) ^ v := by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  rw [h2, mul_pow] at h1
  rw [le_div_iff₀ (by positivity : (0:ℝ) < v ^ k)]
  linarith
lemma tsum_vonMangoldt_log_pow_rpow_le {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (hw' : w ≤ 1/20) (k : ℕ) :
    ∑' n : ℕ, vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))
      ≤ (k.factorial : ℝ) / v ^ k * (1/w + 2) := by
  have hvk : (0:ℝ) < v ^ k := by positivity
  have hbase : Summable (fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-(1 + w))) :=
    Census.summable_vonMangoldt_rpow hw
  have hmaj : Summable (fun n : ℕ => (k.factorial : ℝ) / v ^ k
      * (vonMangoldt n * (n : ℝ) ^ (-(1 + w)))) := hbase.mul_left _
  have hterm : ∀ n : ℕ,
      vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))
        ≤ (k.factorial : ℝ) / v ^ k * (vonMangoldt n * (n : ℝ) ^ (-(1 + w))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hΛ : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hlp := log_pow_le_rpow hv k hn
    have hsplit : (n : ℝ) ^ (-(1 + (v + w))) * (n : ℝ) ^ v = (n : ℝ) ^ (-(1 + w)) := by
      rw [← Real.rpow_add hn0]
      ring_nf
    have hrp : (0:ℝ) < (n : ℝ) ^ (-(1 + (v + w))) := Real.rpow_pos_of_pos hn0 _
    have hstep : (Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))
        ≤ (k.factorial : ℝ) / v ^ k * ((n : ℝ) ^ (-(1 + w))) := by
      have := mul_le_mul_of_nonneg_right hlp hrp.le
      calc (Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))
          ≤ ((k.factorial : ℝ) * (n : ℝ) ^ v / v ^ k)
              * (n : ℝ) ^ (-(1 + (v + w))) := this
        _ = (k.factorial : ℝ) / v ^ k
              * ((n : ℝ) ^ (-(1 + (v + w))) * (n : ℝ) ^ v) := by ring
        _ = (k.factorial : ℝ) / v ^ k * ((n : ℝ) ^ (-(1 + w))) := by rw [hsplit]
    calc vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))
        = vonMangoldt n * ((Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))) := by ring
      _ ≤ vonMangoldt n * ((k.factorial : ℝ) / v ^ k * ((n : ℝ) ^ (-(1 + w)))) :=
          mul_le_mul_of_nonneg_left hstep hΛ
      _ = (k.factorial : ℝ) / v ^ k * (vonMangoldt n * (n : ℝ) ^ (-(1 + w))) := by
          ring
  have hLsum : Summable (fun n : ℕ =>
      vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) hterm hmaj
    have hΛ : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hlog : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have : (0:ℝ) ≤ (n : ℝ) ^ (-(1 + (v + w))) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) _
    positivity
  calc ∑' n : ℕ, vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + (v + w)))
      ≤ ∑' n : ℕ, (k.factorial : ℝ) / v ^ k
          * (vonMangoldt n * (n : ℝ) ^ (-(1 + w))) :=
        hLsum.tsum_le_tsum hterm hmaj
    _ = (k.factorial : ℝ) / v ^ k
          * ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-(1 + w)) := tsum_mul_left
    _ ≤ (k.factorial : ℝ) / v ^ k * (1/w + 2) := by
        refine mul_le_mul_of_nonneg_left (Census.tsum_vonMangoldt_rpow_le hw hw') ?_
        positivity
lemma tsum_vonMangoldt_log_pow_rpow_le' {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/20)
    (k : ℕ) :
    ∑' n : ℕ, vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + u))
      ≤ (k.factorial : ℝ) * Real.exp 1 * ((k : ℝ) + 2) / u ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∑' n : ℕ, vonMangoldt n * (Real.log n) ^ (0:ℕ) * (n : ℝ) ^ (-(1 + u))
        = ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-(1 + u)) := by
      refine tsum_congr fun n => ?_
      rw [pow_zero, mul_one]
    rw [h0]
    have hbase := Census.tsum_vonMangoldt_rpow_le hu hu'
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hgoal : 1/u + 2 ≤ (Nat.factorial 0 : ℝ) * Real.exp 1 * ((0:ℕ) + 2) / u ^ (0 + 1) := by
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
        pow_one]
      rw [le_div_iff₀ hu]
      have : (1/u) * u = 1 := by field_simp
      nlinarith [he, hu, hu']
    linarith
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hkpos : (0:ℝ) < (k:ℝ) := by linarith
  set v : ℝ := u * ((k:ℝ)/((k:ℝ)+1)) with hvdef
  set w : ℝ := u / ((k:ℝ)+1) with hwdef
  have hv : (0:ℝ) < v := by rw [hvdef]; positivity
  have hw : (0:ℝ) < w := by rw [hwdef]; positivity
  have hvw : v + w = u := by rw [hvdef, hwdef]; field_simp
  have hw' : w ≤ 1/20 := by
    rw [hwdef]
    have : u / ((k:ℝ)+1) ≤ u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hmain := tsum_vonMangoldt_log_pow_rpow_le hv hw hw' k
  rw [hvw] at hmain
  refine le_trans hmain ?_
  have hc : (((k:ℝ)+1)/(k:ℝ)) ^ k ≤ Real.exp 1 := by
    have h1 : ((k:ℝ)+1)/(k:ℝ) ≤ Real.exp (1/(k:ℝ)) := by
      have h2 := Real.add_one_le_exp (1/(k:ℝ))
      have heq : ((k:ℝ)+1)/(k:ℝ) = 1/(k:ℝ) + 1 := by field_simp; ring
      rw [heq]; linarith
    calc (((k:ℝ)+1)/(k:ℝ)) ^ k ≤ (Real.exp (1/(k:ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp ((k:ℝ) * (1/(k:ℝ))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
          rw [mul_one_div, div_self (ne_of_gt hkpos)]
  have h1v : 1/v = (1/u) * (((k:ℝ)+1)/(k:ℝ)) := by
    rw [hvdef]; field_simp
  have hinv : (1/v) ^ k ≤ (1/u) ^ k * Real.exp 1 := by
    rw [h1v, mul_pow]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hwval : 1/w + 2 = ((k:ℝ)+1)/u + 2 := by rw [hwdef]; field_simp
  calc (k.factorial : ℝ) / v ^ k * (1/w + 2)
      = (k.factorial : ℝ) * (1/v) ^ k * (((k:ℝ)+1)/u + 2) := by
        rw [hwval, one_div_pow]
        ring
    _ ≤ (k.factorial : ℝ) * ((1/u) ^ k * Real.exp 1) * (((k:ℝ)+1)/u + 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (k.factorial : ℝ) * Real.exp 1 * (((k:ℝ)+1) + 2*u) / u ^ (k+1) := by
        rw [one_div_pow]
        field_simp
        ring
    _ ≤ (k.factorial : ℝ) * Real.exp 1 * ((k:ℝ) + 2) / u ^ (k+1) := by
        have hup : (0:ℝ) < u ^ (k+1) := by positivity
        have hE : (0:ℝ) ≤ (k.factorial : ℝ) * Real.exp 1 := by positivity
        have hnum : (k.factorial : ℝ) * Real.exp 1 * (((k:ℝ)+1) + 2*u)
            ≤ (k.factorial : ℝ) * Real.exp 1 * ((k:ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hE
        exact div_le_div_of_nonneg_right hnum hup.le
end Diagonal
section Bridge
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
lemma norm_term_log_pow_twist_le (χ : DirichletCharacter ℂ N) {s : ℂ} {x : ℝ}
    (hre : s.re = x) (k n : ℕ) :
    ‖LSeries.term (fun n : ℕ => (Real.log n : ℂ) ^ k
        * (χ ((n : ZMod N)) * (vonMangoldt n : ℂ))) s n‖
      ≤ vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, norm_zero,
      show vonMangoldt 0 = 0 from ArithmeticFunction.map_zero]
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hlog : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
    rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre,
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := DirichletCharacter.norm_le_one χ ((n : ZMod N))
    have h2 : (0:ℝ) ≤ (Real.log n) ^ k := by positivity
    have hΛ : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have h3 : (0:ℝ) ≤ (Real.log n) ^ k * vonMangoldt n
        * (1 - ‖χ ((n : ZMod N))‖) :=
      mul_nonneg (mul_nonneg h2 hΛ) (by linarith)
    nlinarith [h3]
end Bridge
section TuranApply
lemma sum_range_getD (f : ℂ → ℂ) (hf : f 0 = 0) :
    ∀ (l : List ℂ) {n : ℕ}, l.length ≤ n →
      ∑ i ∈ Finset.range n, f (l.getD i 0) = (l.map f).sum := by
  intro l
  induction l with
  | nil =>
    intro n _
    simp [hf]
  | cons a t ih =>
    intro n hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      have : 1 ≤ n := le_trans (by simp) hn
      exact ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hlen : t.length ≤ n' := by
      have := hn
      simp only [List.length_cons] at this
      omega
    have hstep : ∀ i : ℕ, (a :: t).getD (i + 1) 0 = t.getD i 0 := fun i => rfl
    have hzero : (a :: t).getD 0 0 = a := rfl
    simp only [hstep, hzero]
    rw [ih hlen, List.map_cons, List.sum_cons]
    ring
lemma sum_multiset_bind {α : Type*} (s : Multiset α) (f : α → Multiset ℂ) :
    (s.bind f).sum = (s.map fun a => (f a).sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]
lemma turan_family_power_sum {S : Finset ℂ} (m : ℂ → ℕ) {s₀ ρ₀ : ℂ}
    {N M₀ : ℕ} (hN : 1 ≤ N) (hmass : ∑ ρ ∈ S, m ρ ≤ N)
    (hρ₀ : ρ₀ ∈ S) (hm₀ : 1 ≤ m ρ₀) (hs₀ : s₀ ≠ ρ₀)
    (hmin : ∀ ρ ∈ S, ‖s₀ - ρ₀‖ ≤ ‖s₀ - ρ‖)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t * ‖s₀ - ρ₀‖ ≤ 1) :
    ∃ k : ℕ, M₀ + 1 ≤ k ∧ k ≤ M₀ + N ∧
      ((N : ℝ) / (8 * Real.exp 1 * (M₀ + N))) ^ N * t ^ k
        ≤ ‖∑ ρ ∈ S, (m ρ : ℂ) / (s₀ - ρ) ^ k‖ := by
  classical
  set w : ℂ := (s₀ - ρ₀)⁻¹ with hwdef
  set B : Multiset ℂ := S.val.bind fun ρ => Multiset.replicate (m ρ) ((s₀ - ρ)⁻¹)
    with hBdef
  have hwB : w ∈ B := by
    rw [hBdef, Multiset.mem_bind]
    exact ⟨ρ₀, hρ₀, Multiset.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  obtain ⟨B', hB'⟩ := Multiset.exists_cons_of_mem hwB
  set l : List ℂ := w :: B'.toList with hldef
  have hlB : (l : Multiset ℂ) = B := by
    rw [hldef, hB', ← Multiset.cons_coe, Multiset.coe_toList]
  have hcard : Multiset.card B = ∑ ρ ∈ S, m ρ := by
    rw [hBdef, Multiset.card_bind]
    show (S.val.map fun ρ => Multiset.card
      (Multiset.replicate (m ρ) ((s₀ - ρ)⁻¹))).sum = (S.val.map fun ρ => m ρ).sum
    simp only [Multiset.card_replicate]
  have hlen : l.length ≤ N := by
    have h1 : l.length = Multiset.card B := by
      rw [← hlB, Multiset.coe_card]
    omega
  have hwpos : 0 < ‖s₀ - ρ₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs₀)
  have hnormw : ‖w‖ = ‖s₀ - ρ₀‖⁻¹ := by rw [hwdef, norm_inv]
  have hmaxB : ∀ x ∈ B, ‖x‖ ≤ ‖w‖ := by
    intro x hx
    rw [hBdef, Multiset.mem_bind] at hx
    obtain ⟨ρ, hρS, hxr⟩ := hx
    rw [Multiset.eq_of_mem_replicate hxr, norm_inv, hnormw]
    exact (inv_le_inv₀ (lt_of_lt_of_le hwpos (hmin ρ hρS)) hwpos).mpr (hmin ρ hρS)
  set z : Fin N → ℂ := fun i => l.getD i 0 with hzdef
  have hz0 : z ⟨0, hN⟩ = w := rfl
  have hmax : ∀ j, ‖z j‖ ≤ ‖z ⟨0, hN⟩‖ := by
    intro j
    rw [hz0, hzdef]
    simp only
    rcases lt_or_ge (j : ℕ) l.length with hj | hj
    · have hmem : l.getD (j : ℕ) 0 ∈ l := by
        rw [List.getD_eq_getElem l 0 hj]
        exact List.getElem_mem hj
      refine hmaxB _ ?_
      rw [← hlB]
      exact_mod_cast hmem
    · rw [List.getD_eq_default _ _ hj]
      simp
  have htw : t ≤ ‖z ⟨0, hN⟩‖ := by
    rw [hz0, hnormw, ← one_div, le_div_iff₀ hwpos]
    exact ht
  obtain ⟨k, hk1, hk2, hk3⟩ := Turan.turan_power_sum_max_lb hN M₀ z ht0 hmax htw
  have hk0 : k ≠ 0 := by omega
  have hps : ∑ j, z j ^ k = ∑ ρ ∈ S, (m ρ : ℂ) / (s₀ - ρ) ^ k := by
    have h1 : ∑ j, z j ^ k
        = ∑ i ∈ Finset.range N, (fun x : ℂ => x ^ k) (l.getD i 0) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (l.getD i 0) ^ k) N
    rw [h1, sum_range_getD (fun x : ℂ => x ^ k) (zero_pow hk0) l hlen]
    have h2 : (l.map fun x : ℂ => x ^ k).sum
        = ((l : Multiset ℂ).map fun x : ℂ => x ^ k).sum := by
      rw [Multiset.map_coe, Multiset.sum_coe]
    rw [h2, hlB, hBdef, Multiset.map_bind, sum_multiset_bind]
    have h3 : ∀ ρ : ℂ, ((Multiset.replicate (m ρ) ((s₀ - ρ)⁻¹)).map
          fun x : ℂ => x ^ k).sum = (m ρ : ℂ) / (s₀ - ρ) ^ k := by
      intro ρ
      rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, inv_pow,
        div_eq_mul_inv]
    show (S.val.map fun ρ => ((Multiset.replicate (m ρ) ((s₀ - ρ)⁻¹)).map
        fun x : ℂ => x ^ k).sum).sum = _
    rw [show (S.val.map fun ρ => ((Multiset.replicate (m ρ) ((s₀ - ρ)⁻¹)).map
        fun x : ℂ => x ^ k).sum) = S.val.map fun ρ => (m ρ : ℂ) / (s₀ - ρ) ^ k from
      Multiset.map_congr rfl fun ρ _ => h3 ρ]
    rfl
  exact ⟨k, hk1, hk2, by rwa [hps] at hk3⟩
lemma dist_one_le_norm_sub {η τ : ℝ} (hη : 0 ≤ η) {ρ : ℂ} (hρ : ρ.re < 1) :
    dist ρ ((1 : ℂ) + τ * I) ≤ ‖(((1 + η : ℝ) : ℂ) + τ * I) - ρ‖ := by
  have h1 : dist ρ ((1:ℂ) + τ * I) = ‖((1:ℂ) + τ * I) - ρ‖ := by
    rw [Complex.dist_eq, ← norm_neg]
    congr 1
    ring
  rw [h1]
  have e1 : ‖((1:ℂ) + τ * I) - ρ‖ ^ 2
      = (1 - ρ.re) * (1 - ρ.re) + (τ - ρ.im) * (τ - ρ.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  have e2 : ‖(((1 + η : ℝ) : ℂ) + τ * I) - ρ‖ ^ 2
      = (1 + η - ρ.re) * (1 + η - ρ.re) + (τ - ρ.im) * (τ - ρ.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  have hsq : ‖((1:ℂ) + τ * I) - ρ‖ ^ 2 ≤ ‖(((1 + η : ℝ) : ℂ) + τ * I) - ρ‖ ^ 2 := by
    rw [e1, e2]
    nlinarith [mul_nonneg hη (le_of_lt (sub_pos.mpr hρ))]
  have hu := norm_nonneg (((1:ℂ) + τ * I) - ρ)
  have hv := norm_nonneg ((((1 + η : ℝ) : ℂ) + τ * I) - ρ)
  nlinarith [hsq, hu, hv]
end TuranApply
section Step2
variable {N : ℕ} [NeZero N]
lemma mem_zeroDiskFinset_of_near {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {τ : ℝ}
    {ρ : ℂ} (hzero : DirichletCharacter.LFunction χ ρ = 0)
    {r : ℝ} (hr : r ≤ 1/2) (hρ : dist ρ (1 + τ * Complex.I) ≤ r) :
    ρ ∈ zeroDiskFinset χ τ := by
  rw [mem_zeroDiskFinset hχ]
  refine ⟨?_, hzero⟩
  rw [mem_closedBall]
  have h1 : dist ((1:ℂ) + τ * Complex.I) ((2:ℂ) + τ * I) = 1 := by
    rw [Complex.dist_eq]
    have : ((1:ℂ) + τ * Complex.I) - ((2:ℂ) + τ * I) = -1 := by ring
    rw [this, norm_neg, norm_one]
  calc dist ρ ((2:ℂ) + τ * I)
      ≤ dist ρ ((1:ℂ) + τ * Complex.I) + dist ((1:ℂ) + τ * Complex.I) ((2:ℂ) + τ * I) :=
        dist_triangle _ _ _
    _ ≤ r + 1 := by rw [h1]; linarith
    _ ≤ 13/8 := by linarith
lemma re_lt_one_of_mem_zeroDiskFinset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {τ : ℝ}
    {ρ : ℂ} (hρ : ρ ∈ zeroDiskFinset χ τ) : ρ.re < 1 := by
  by_contra hcon
  push Not at hcon
  exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon)
    ((mem_zeroDiskFinset hχ).mp hρ).2
lemma exists_turan_index {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (τ : ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/2) {Nz : ℕ} (hNz : 1 ≤ Nz)
    (hmass : ((∑ ρ ∈ (zeroDiskFinset χ τ).filter
        (fun ρ => dist ρ (1 + τ * Complex.I) ≤ 6 * η),
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) ≤ Nz)
    (hzero : ∃ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 ∧
      dist ρ (1 + τ * Complex.I) ≤ η)
    (M₀ : ℕ) :
    ∃ k : ℕ, M₀ + 1 ≤ k ∧ k ≤ M₀ + Nz ∧
      ((Nz : ℝ) / (8 * Real.exp 1 * (M₀ + Nz))) ^ Nz * (1 / (2 * η)) ^ k
        ≤ ‖∑ ρ ∈ (zeroDiskFinset χ τ).filter
            (fun ρ => dist ρ (1 + τ * Complex.I) ≤ 6 * η),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
              / ((((1 + η : ℝ) : ℂ) + τ * I) - ρ) ^ k‖ := by
  obtain ⟨ρ₁, hρ₁z, hρ₁d⟩ := hzero
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + τ * I with hs₀def
  set S := (zeroDiskFinset χ τ).filter
    (fun ρ => dist ρ (1 + τ * Complex.I) ≤ 6 * η) with hSdef
  have hρ₁S : ρ₁ ∈ S := by
    rw [hSdef, Finset.mem_filter]
    refine ⟨mem_zeroDiskFinset_of_near hχ hρ₁z hη hρ₁d, ?_⟩
    linarith
  obtain ⟨ρ₀, hρ₀S, hmin⟩ := Finset.exists_min_image S (fun ρ => ‖s₀ - ρ‖) ⟨ρ₁, hρ₁S⟩
  have hρ₀D : ρ₀ ∈ zeroDiskFinset χ τ := (Finset.mem_filter.mp hρ₀S).1
  have hmassN : ∑ ρ ∈ S, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≤ Nz := by
    exact_mod_cast hmass
  have hm₀ : 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ₀ :=
    one_le_ord_of_mem_zeroDiskFinset hχ hρ₀D
  have hs₀ne : s₀ ≠ ρ₀ := by
    intro h
    have h1 : s₀.re = 1 + η := by rw [hs₀def]; simp
    have h2 := re_lt_one_of_mem_zeroDiskFinset hχ hρ₀D
    rw [← h, h1] at h2
    linarith
  have hnear : ‖s₀ - ρ₁‖ ≤ 2 * η := by
    have hsplit : s₀ - ρ₁ = ((η : ℝ) : ℂ) + (((1:ℂ) + τ * Complex.I) - ρ₁) := by
      rw [hs₀def]; push_cast; ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη0, ← Complex.dist_eq, dist_comm]
    linarith
  have ht : (1 / (2 * η)) * ‖s₀ - ρ₀‖ ≤ 1 := by
    have h1 : ‖s₀ - ρ₀‖ ≤ 2 * η := le_trans (hmin ρ₁ hρ₁S) hnear
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact h1
  exact turan_family_power_sum (fun ρ => analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
    hNz hmassN hρ₀S hm₀ hs₀ne hmin (by positivity) ht
end Step2
section Budgets
lemma nat_le_two_pow (N : ℕ) : (N : ℝ) ≤ 2 ^ N := by
  have := Nat.lt_two_pow_self (n := N)
  exact_mod_cast this.le
lemma nat_mul_pow_le_pow {a b : ℝ} (N : ℕ) (ha : 0 ≤ a) (hab : 2 * a ≤ b) :
    (N : ℝ) * a ^ N ≤ b ^ N := by
  calc (N : ℝ) * a ^ N ≤ 2 ^ N * a ^ N :=
        mul_le_mul_of_nonneg_right (nat_le_two_pow N) (by positivity)
    _ = (2 * a) ^ N := by rw [mul_pow]
    _ ≤ b ^ N := pow_le_pow_left₀ (by positivity) hab N
lemma turan_const_bounds : (152 : ℝ) < 56 * Real.exp 1 ∧ 56 * Real.exp 1 < 153 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  constructor <;> linarith
lemma turan_floor_eq {η : ℝ} (hη0 : 0 < η) (N k : ℕ) :
    (1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k / 8
      = 1 / (8 * (56 * Real.exp 1) ^ N * (2 * η) ^ k) := by
  rw [one_div_pow, one_div_pow]
  have h1 : (0:ℝ) < (56 * Real.exp 1) ^ N := by positivity
  have h2 : (0:ℝ) < (2 * η) ^ k := by positivity
  field_simp
lemma factorial_ge_div_exp_pow (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have h := pow_le_factorial_mul_exp (Nat.cast_nonneg m) m
  have he : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_one_pow]
  rw [he] at h
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact h
lemma budget_far {η L A : ℝ} {N k j : ℕ} (hη0 : 0 < η) (hη : η ≤ 1/5000)
    (hL : 0 ≤ L) (hNL : 28800000 * η * L ≤ (N:ℝ) - 6) (hN : (41:ℝ) ≤ N)
    (hk1 : 6 * N + 1 ≤ k) (hkj : k = j + 2)
    (hA : A ≤ (1/η) * (1/η + 2 + 1040000 * L)) :
    A / (6 * η) ^ j ≤ (1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k / 8 := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 56 * Real.exp 1 := ⟨_, rfl⟩
  have hT := turan_const_bounds
  rw [← hTdef] at hT
  have hT0 : (0:ℝ) < T := by linarith [hT.1]
  rw [turan_floor_eq hη0, ← hTdef]
  have hTN : (0:ℝ) < T ^ N := by positivity
  have h2η : (0:ℝ) < (2 * η) ^ k := by positivity
  have h6η : (0:ℝ) < (6 * η) ^ j := by positivity
  rw [div_le_div_iff₀ h6η (by positivity)]
  have hAη : A * η ^ 2 ≤ 1 + 2 * η + 1040000 * η * L := by
    have := mul_le_mul_of_nonneg_right hA (sq_nonneg η)
    calc A * η ^ 2 ≤ (1/η) * (1/η + 2 + 1040000 * L) * η ^ 2 := this
      _ = 1 + 2 * η + 1040000 * η * L := by field_simp
  have hηL : 0 ≤ η * L := by positivity
  have h32 : 32 * (A * η ^ 2) ≤ 2 * (N : ℝ) := by nlinarith
  have hN3 : 3 ≤ N := by
    have : (3:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hp1 : (3:ℝ) ^ (6 * N) ≤ 3 ^ (j + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : (3:ℝ) ^ (6 * N) = 729 ^ N := by rw [pow_mul]; norm_num
  have hp3 : (4 * T) ^ N ≤ (729:ℝ) ^ N :=
    pow_le_pow_left₀ (by positivity) (by linarith [hT.2]) N
  have hp4 : (4 * T) ^ N = (4:ℝ) ^ N * T ^ N := mul_pow _ _ _
  have hp5 : (6:ℝ) * N ≤ 4 ^ N := by
    have ha : (N:ℝ) ≤ 2 ^ N := nat_le_two_pow N
    have hb : (8:ℝ) ≤ 2 ^ N := by
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hN3
      norm_num at this
      exact this
    have hc : (4:ℝ) ^ N = 2 ^ N * 2 ^ N := by
      rw [← mul_pow]; norm_num
    rw [hc]
    nlinarith
  have hp6 : (6:ℝ) * N * T ^ N ≤ 3 * 3 ^ j := by
    calc (6:ℝ) * N * T ^ N ≤ 4 ^ N * T ^ N :=
          mul_le_mul_of_nonneg_right hp5 hTN.le
      _ = (4 * T) ^ N := hp4.symm
      _ ≤ 729 ^ N := hp3
      _ = 3 ^ (6 * N) := hp2.symm
      _ ≤ 3 ^ (j + 1) := hp1
      _ = 3 * 3 ^ j := by rw [pow_succ]; ring
  have key : A * 8 * T ^ N * (2 * η) ^ 2 ≤ 3 ^ j := by
    have : A * 8 * T ^ N * (2 * η) ^ 2 = 32 * (A * η ^ 2) * T ^ N := by ring
    rw [this]
    calc 32 * (A * η ^ 2) * T ^ N ≤ 2 * (N:ℝ) * T ^ N :=
          mul_le_mul_of_nonneg_right h32 hTN.le
      _ ≤ 3 ^ j := by linarith
  have hsplit : (2 * η) ^ k = (2 * η) ^ j * (2 * η) ^ 2 := by
    rw [hkj, pow_add]
  have h6 : (6 * η) ^ j = 3 ^ j * (2 * η) ^ j := by
    rw [← mul_pow]; congr 1; ring
  rw [hsplit, h6]
  calc A * (8 * T ^ N * ((2 * η) ^ j * (2 * η) ^ 2))
      = (A * 8 * T ^ N * (2 * η) ^ 2) * (2 * η) ^ j := by ring
    _ ≤ 3 ^ j * (2 * η) ^ j := mul_le_mul_of_nonneg_right key (by positivity)
    _ = 1 * (3 ^ j * (2 * η) ^ j) := by ring
lemma budget_cauchy {η L C : ℝ} {N k j : ℕ} (hη0 : 0 < η) (hη : η ≤ 1/5000)
    (hL : 0 ≤ L) (hNL : 28800000 * η * L ≤ (N:ℝ) - 6)
    (hk1 : 6 * N + 1 ≤ k) (hkj : k = j + 2)
    (hC : C ≤ 1040000 * L) :
    C * 2 ^ (j + 1) ≤ (1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k / 8 := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 56 * Real.exp 1 := ⟨_, rfl⟩
  have hT := turan_const_bounds
  rw [← hTdef] at hT
  have hT0 : (0:ℝ) < T := by linarith [hT.1]
  rw [turan_floor_eq hη0, ← hTdef]
  have hTN : (0:ℝ) < T ^ N := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hsplit : (2 * η) ^ k = (2 * η) ^ (j + 1) * (2 * η) := by
    rw [hkj, show j + 2 = (j + 1) + 1 from rfl, pow_succ]
  have hcomb : (2:ℝ) ^ (j + 1) * (2 * η) ^ (j + 1) = (4 * η) ^ (j + 1) := by
    rw [← mul_pow]; congr 1; ring
  have hCη : C * η ≤ (N:ℝ) / 27 := by
    have h1 : C * η ≤ 1040000 * L * η := mul_le_mul_of_nonneg_right hC hη0.le
    have h2 : 27 * (1040000 * L * η) ≤ 28800000 * η * L := by nlinarith [mul_nonneg hL hη0.le]
    linarith
  have hgeom : (4 * η) ^ (j + 1) ≤ (1 / 1250 ^ 6) ^ N := by
    calc (4 * η) ^ (j + 1) ≤ (1 / 1250) ^ (j + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (1 / 1250) ^ (6 * N) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 1250 ^ 6) ^ N := by rw [pow_mul]; norm_num
  have hmain : (N:ℝ) * (T / 1250 ^ 6) ^ N ≤ 1 := by
    have := nat_mul_pow_le_pow (a := T / 1250 ^ 6) (b := 1) N (by positivity)
      (by rw [mul_div_assoc']; rw [div_le_one (by norm_num)]; linarith [hT.2])
    simpa using this
  calc C * 2 ^ (j + 1) * (8 * T ^ N * (2 * η) ^ k)
      = 16 * (C * η) * ((2:ℝ) ^ (j + 1) * (2 * η) ^ (j + 1)) * T ^ N := by
        rw [hsplit]; ring
    _ = 16 * (C * η) * (4 * η) ^ (j + 1) * T ^ N := by rw [hcomb]
    _ ≤ 16 * ((N:ℝ) / 27) * (1 / 1250 ^ 6) ^ N * T ^ N := by
        gcongr
    _ = (16 / 27) * ((N:ℝ) * (T / 1250 ^ 6) ^ N) := by
        rw [div_pow, one_pow, div_pow]; ring
    _ ≤ (16 / 27) * 1 := by gcongr
    _ ≤ 1 := by norm_num
lemma budget_primepow {η : ℝ} {N k j : ℕ} (hη0 : 0 < η) (hη : η ≤ 1/5000)
    (hk1 : 6 * N + 1 ≤ k) (hkj : k = j + 2) :
    150 * 4 ^ (j + 1) ≤ (1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k / 8 := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 56 * Real.exp 1 := ⟨_, rfl⟩
  have hT := turan_const_bounds
  rw [← hTdef] at hT
  have hT0 : (0:ℝ) < T := by linarith [hT.1]
  rw [turan_floor_eq hη0, ← hTdef]
  have hTN : (0:ℝ) < T ^ N := by positivity
  rw [le_div_iff₀ (by positivity)]
  have hsplit : (2 * η) ^ k = (2 * η) ^ (j + 1) * (2 * η) := by
    rw [hkj, show j + 2 = (j + 1) + 1 from rfl, pow_succ]
  have hcomb : (4:ℝ) ^ (j + 1) * (2 * η) ^ (j + 1) = (8 * η) ^ (j + 1) := by
    rw [← mul_pow]; congr 1; ring
  have hgeom : (8 * η) ^ (j + 1) ≤ (1 / 625 ^ 6) ^ N := by
    calc (8 * η) ^ (j + 1) ≤ (1 / 625) ^ (j + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (1 / 625) ^ (6 * N) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = (1 / 625 ^ 6) ^ N := by rw [pow_mul]; norm_num
  have hmain : (T / 625 ^ 6) ^ N ≤ 1 :=
    pow_le_one₀ (by positivity) (by rw [div_le_one (by norm_num)]; linarith [hT.2])
  calc 150 * (4:ℝ) ^ (j + 1) * (8 * T ^ N * (2 * η) ^ k)
      = 2400 * η * ((4:ℝ) ^ (j + 1) * (2 * η) ^ (j + 1)) * T ^ N := by
        rw [hsplit]; ring
    _ = 2400 * η * (8 * η) ^ (j + 1) * T ^ N := by rw [hcomb]
    _ ≤ 2400 * η * (1 / 625 ^ 6) ^ N * T ^ N := by gcongr
    _ = 2400 * η * (T / 625 ^ 6) ^ N := by
        rw [div_pow, one_pow, div_pow]; ring
    _ ≤ 2400 * (1/5000) * 1 := by gcongr
    _ ≤ 1 := by norm_num
lemma budget_low {η : ℝ} {N M k j : ℕ} (hη0 : 0 < η) (hη : η ≤ 1/5000)
    (hN5 : 5 ≤ N) (hM : M = 6 * N)
    (hk1 : 6 * N + 1 ≤ k) (hkj : k = j + 2) :
    ((M:ℝ) / (16 * η)) ^ (j + 1) * (1 / η + 2)
      ≤ ((j + 1).factorial : ℝ)
        * ((1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k / 8) := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 56 * Real.exp 1 := ⟨_, rfl⟩
  have hT := turan_const_bounds
  rw [← hTdef] at hT
  have hT0 : (0:ℝ) < T := by linarith [hT.1]
  have hE := Real.exp_one_lt_three
  have hE0 := Real.exp_pos 1
  rw [turan_floor_eq hη0, ← hTdef]
  have hTN : (0:ℝ) < T ^ N := by positivity
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have hsplit : (2 * η) ^ k = (2 * η) ^ (j + 1) * (2 * η) := by
    rw [hkj, show j + 2 = (j + 1) + 1 from rfl, pow_succ]
  have hcomb : ((M:ℝ) / (16 * η)) ^ (j + 1) * (2 * η) ^ (j + 1) = ((M:ℝ) / 8) ^ (j + 1) := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have hjM : M ≤ j + 1 := by omega
  have hstir : ((M:ℝ) / Real.exp 1) ^ (j + 1) ≤ ((j + 1).factorial : ℝ) := by
    refine le_trans ?_ (factorial_ge_div_exp_pow (j + 1))
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (M:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hjM
    exact div_le_div_of_nonneg_right this hE0.le
  have hME : ((M:ℝ) / Real.exp 1) ^ (j + 1)
      = ((M:ℝ) / 8) ^ (j + 1) * (8 / Real.exp 1) ^ (j + 1) := by
    rw [← mul_pow]; congr 1; field_simp
  have h8E : (2 * T) ^ N ≤ (8 / Real.exp 1) ^ (j + 1) := by
    calc (2 * T) ^ N ≤ ((8 / Real.exp 1) ^ 6) ^ N := by
          refine pow_le_pow_left₀ (by positivity) ?_ N
          rw [div_pow, le_div_iff₀ (by positivity), hTdef]
          have h7 : Real.exp 1 ^ 7 ≤ 3 ^ 7 := pow_le_pow_left₀ hE0.le hE.le 7
          nlinarith [h7]
      _ = (8 / Real.exp 1) ^ (6 * N) := by rw [pow_mul]
      _ ≤ (8 / Real.exp 1) ^ (j + 1) := by
          refine pow_le_pow_right₀ ?_ (by omega)
          rw [le_div_iff₀ hE0]; linarith
  have h2N : (24:ℝ) ≤ 2 ^ N := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hN5
    norm_num at this; linarith
  have h24 : 24 * T ^ N ≤ (8 / Real.exp 1) ^ (j + 1) := by
    calc 24 * T ^ N ≤ 2 ^ N * T ^ N := mul_le_mul_of_nonneg_right h2N hTN.le
      _ = (2 * T) ^ N := (mul_pow 2 T N).symm
      _ ≤ _ := h8E
  have hM0 : (0:ℝ) ≤ (M:ℝ) / 8 := by positivity
  calc ((M:ℝ) / (16 * η)) ^ (j + 1) * (1 / η + 2) * (8 * T ^ N * (2 * η) ^ k)
      = (((M:ℝ) / (16 * η)) ^ (j + 1) * (2 * η) ^ (j + 1))
          * ((2 * η) * (1 / η + 2)) * (8 * T ^ N) := by
        rw [hsplit]; ring
    _ = ((M:ℝ) / 8) ^ (j + 1) * (2 + 4 * η) * (8 * T ^ N) := by
        rw [hcomb]; congr 1; congr 1; field_simp; ring
    _ ≤ ((M:ℝ) / 8) ^ (j + 1) * 3 * (8 * T ^ N) := by gcongr; linarith
    _ = ((M:ℝ) / 8) ^ (j + 1) * (24 * T ^ N) := by ring
    _ ≤ ((M:ℝ) / 8) ^ (j + 1) * (8 / Real.exp 1) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left h24 (by positivity)
    _ = ((M:ℝ) / Real.exp 1) ^ (j + 1) := hME.symm
    _ ≤ ((j + 1).factorial : ℝ) := hstir
lemma budget_high {η : ℝ} {N M k j : ℕ} (hη0 : 0 < η)
    (hN1 : 1 ≤ N) (hM : M = 6 * N)
    (hk2 : k ≤ 7 * N) (hkj : k = j + 2) :
    Real.exp (-(8 * (M:ℝ))) * (((j + 1).factorial : ℝ) * Real.exp 1 * ((j:ℝ) + 1 + 2)
        / (η / 2) ^ (j + 2))
      ≤ ((j + 1).factorial : ℝ)
        * ((1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k / 8) := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 56 * Real.exp 1 := ⟨_, rfl⟩
  have hT := turan_const_bounds
  rw [← hTdef] at hT
  have hT0 : (0:ℝ) < T := by linarith [hT.1]
  have hE := Real.exp_one_lt_three
  have hE0 := Real.exp_pos 1
  rw [turan_floor_eq hη0, ← hTdef]
  have hTN : (0:ℝ) < T ^ N := by positivity
  have hfac : (0:ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hη2 : (0:ℝ) < (η / 2) ^ (j + 2) := by positivity
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have hcomb : (2 * η) ^ k / (η / 2) ^ (j + 2) = (4:ℝ) ^ k := by
    rw [hkj, ← div_pow]; congr 1; field_simp; ring
  have hexp : Real.exp (8 * (M:ℝ)) = (Real.exp 48) ^ N := by
    rw [← Real.exp_nat_mul, hM]; push_cast; ring_nf
  have hj3 : (j:ℝ) + 1 + 2 ≤ 8 * N := by
    have hN1' : (1:ℝ) ≤ N := by exact_mod_cast hN1
    have : ((k:ℕ):ℝ) ≤ 7 * N := by exact_mod_cast hk2
    have hk' : (k:ℝ) = j + 2 := by exact_mod_cast hkj
    linarith
  have h4k : (4:ℝ) ^ k ≤ 16384 ^ N := by
    calc (4:ℝ) ^ k ≤ 4 ^ (7 * N) := pow_le_pow_right₀ (by norm_num) hk2
      _ = 16384 ^ N := by rw [pow_mul]; norm_num
  have he48 : (2 * (16384 * T * (64 * Real.exp 1))) ≤ Real.exp 48 := by
    have h1 : Real.exp 48 = (Real.exp 1) ^ 48 := by rw [Real.exp_one_pow]; norm_num
    have h2 : (2.7182818283 : ℝ) ^ 48 ≤ (Real.exp 1) ^ 48 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 48
    rw [h1]
    have h3 : 2 * (16384 * T * (64 * Real.exp 1)) ≤ 2 * (16384 * 153 * (64 * 3)) := by
      gcongr; exact hT.2.le
    have h4 : (2 * (16384 * 153 * (64 * 3)) : ℝ) ≤ (2.7182818283 : ℝ) ^ 48 := by norm_num
    linarith
  have hmain : (N:ℝ) * (16384 * T * (64 * Real.exp 1)) ^ N ≤ (Real.exp 48) ^ N :=
    nat_mul_pow_le_pow N (by positivity) he48
  have h64 : (64 * Real.exp 1) ≤ (64 * Real.exp 1) ^ N := by
    calc (64 * Real.exp 1) = (64 * Real.exp 1) ^ 1 := (pow_one _).symm
      _ ≤ (64 * Real.exp 1) ^ N := pow_le_pow_right₀ (by linarith) hN1
  have hexpneg : Real.exp (-(8 * (M:ℝ))) = 1 / Real.exp (8 * (M:ℝ)) := by
    rw [Real.exp_neg, one_div]
  rw [hexpneg]
  have hpos48 : (0:ℝ) < Real.exp (8 * (M:ℝ)) := Real.exp_pos _
  have hgoal : 8 * Real.exp 1 * ((j:ℝ) + 1 + 2) * (4:ℝ) ^ k * T ^ N
      ≤ Real.exp (8 * (M:ℝ)) := by
    calc 8 * Real.exp 1 * ((j:ℝ) + 1 + 2) * (4:ℝ) ^ k * T ^ N
        ≤ 8 * Real.exp 1 * (8 * N) * 16384 ^ N * T ^ N := by gcongr
      _ = (N:ℝ) * (16384 * T) ^ N * (64 * Real.exp 1) := by rw [mul_pow 16384 T N]; ring
      _ ≤ (N:ℝ) * (16384 * T) ^ N * (64 * Real.exp 1) ^ N := by gcongr
      _ = (N:ℝ) * (16384 * T * (64 * Real.exp 1)) ^ N := by
          rw [mul_pow (16384 * T) (64 * Real.exp 1) N]; ring
      _ ≤ (Real.exp 48) ^ N := hmain
      _ = Real.exp (8 * (M:ℝ)) := hexp.symm
  calc 1 / Real.exp (8 * (M:ℝ)) * (((j + 1).factorial : ℝ) * Real.exp 1 * ((j:ℝ) + 1 + 2)
        / (η / 2) ^ (j + 2)) * (8 * T ^ N * (2 * η) ^ k)
      = ((j + 1).factorial : ℝ) * (8 * Real.exp 1 * ((j:ℝ) + 1 + 2)
          * ((2 * η) ^ k / (η / 2) ^ (j + 2)) * T ^ N) / Real.exp (8 * (M:ℝ)) := by
        field_simp
    _ = ((j + 1).factorial : ℝ) * (8 * Real.exp 1 * ((j:ℝ) + 1 + 2)
          * (4:ℝ) ^ k * T ^ N) / Real.exp (8 * (M:ℝ)) := by rw [hcomb]
    _ ≤ ((j + 1).factorial : ℝ) * Real.exp (8 * (M:ℝ)) / Real.exp (8 * (M:ℝ)) := by
        gcongr
    _ = ((j + 1).factorial : ℝ) := by field_simp
lemma budget_boundary {η : ℝ} {N M k j : ℕ} (hη0 : 0 < η) (hη : η ≤ 1/5000)
    (hN1 : 1 ≤ N) (hM : M = 6 * N)
    (hk1 : 6 * N + 1 ≤ k) (hk2 : k ≤ 7 * N) (hkj : k = j + 2) :
    (16 * (M:ℝ) / η) ^ (j + 1) * Real.exp (-(16 * (M:ℝ)))
        * (Real.exp 1 * (16 * (M:ℝ) / η + 2))
      ≤ ((j + 1).factorial : ℝ)
        * ((1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k / 8) := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 56 * Real.exp 1 := ⟨_, rfl⟩
  have hT := turan_const_bounds
  rw [← hTdef] at hT
  have hT0 : (0:ℝ) < T := by linarith [hT.1]
  have hE := Real.exp_one_lt_three
  have hE0 := Real.exp_pos 1
  rw [turan_floor_eq hη0, ← hTdef]
  have hTN : (0:ℝ) < T ^ N := by positivity
  have hM1 : (1:ℝ) ≤ M := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have hsplit : (2 * η) ^ k = (2 * η) ^ (j + 1) * (2 * η) := by
    rw [hkj, show j + 2 = (j + 1) + 1 from rfl, pow_succ]
  have hcomb : (16 * (M:ℝ) / η) ^ (j + 1) * (2 * η) ^ (j + 1) = (32 * (M:ℝ)) ^ (j + 1) := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have hjM : M ≤ j + 1 := by omega
  have hj7 : j + 1 ≤ 7 * N := by omega
  have hstir : ((M:ℝ) / Real.exp 1) ^ (j + 1) ≤ ((j + 1).factorial : ℝ) := by
    refine le_trans ?_ (factorial_ge_div_exp_pow (j + 1))
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (M:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hjM
    exact div_le_div_of_nonneg_right this hE0.le
  have hME : ((M:ℝ) / Real.exp 1) ^ (j + 1)
      = (32 * (M:ℝ)) ^ (j + 1) * (1 / (32 * Real.exp 1)) ^ (j + 1) := by
    rw [← mul_pow]; congr 1; field_simp
  have hexp : Real.exp (16 * (M:ℝ)) = (Real.exp 96) ^ N := by
    rw [← Real.exp_nat_mul, hM]; push_cast; ring_nf
  have h32E : (32 * Real.exp 1) ^ (j + 1) ≤ ((32 * Real.exp 1) ^ 7) ^ N := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) hj7
  have he96 : 2 * ((32 * Real.exp 1) ^ 7 * T * (1584 * Real.exp 1)) ≤ Real.exp 96 := by
    have h1 : Real.exp 96 = (Real.exp 1) ^ 96 := by rw [Real.exp_one_pow]; norm_num
    have h2 : (2.7182818283 : ℝ) ^ 96 ≤ (Real.exp 1) ^ 96 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 96
    rw [h1]
    have h3 : 2 * ((32 * Real.exp 1) ^ 7 * T * (1584 * Real.exp 1))
        ≤ 2 * ((32 * 3) ^ 7 * 153 * (1584 * 3)) := by
      gcongr; linarith [hT.2]
    have h4 : (2 * ((32 * 3) ^ 7 * 153 * (1584 * 3)) : ℝ) ≤ (2.7182818283 : ℝ) ^ 96 := by
      norm_num
    linarith
  have hmain : (N:ℝ) * ((32 * Real.exp 1) ^ 7 * T * (1584 * Real.exp 1)) ^ N
      ≤ (Real.exp 96) ^ N :=
    nat_mul_pow_le_pow N (by positivity) he96
  have h1584 : (1584 * Real.exp 1) ≤ (1584 * Real.exp 1) ^ N := by
    calc (1584 * Real.exp 1) = (1584 * Real.exp 1) ^ 1 := (pow_one _).symm
      _ ≤ (1584 * Real.exp 1) ^ N := pow_le_pow_right₀ (by linarith) hN1
  have hkey : 264 * (M:ℝ) * Real.exp 1 * (32 * Real.exp 1) ^ (j + 1) * T ^ N
      ≤ Real.exp (16 * (M:ℝ)) := by
    calc 264 * (M:ℝ) * Real.exp 1 * (32 * Real.exp 1) ^ (j + 1) * T ^ N
        ≤ 264 * (M:ℝ) * Real.exp 1 * ((32 * Real.exp 1) ^ 7) ^ N * T ^ N := by gcongr
      _ = (N:ℝ) * ((32 * Real.exp 1) ^ 7 * T) ^ N * (1584 * Real.exp 1) := by
          rw [mul_pow, hM]; push_cast; ring
      _ ≤ (N:ℝ) * ((32 * Real.exp 1) ^ 7 * T) ^ N * (1584 * Real.exp 1) ^ N := by gcongr
      _ = (N:ℝ) * ((32 * Real.exp 1) ^ 7 * T * (1584 * Real.exp 1)) ^ N := by
          rw [mul_pow ((32 * Real.exp 1) ^ 7 * T)]; ring
      _ ≤ (Real.exp 96) ^ N := hmain
      _ = Real.exp (16 * (M:ℝ)) := hexp.symm
  have hexpneg : Real.exp (-(16 * (M:ℝ))) = 1 / Real.exp (16 * (M:ℝ)) := by
    rw [Real.exp_neg, one_div]
  have hpos : (0:ℝ) < Real.exp (16 * (M:ℝ)) := Real.exp_pos _
  have h32Epos : (0:ℝ) < (32 * Real.exp 1) ^ (j + 1) := by positivity
  have hred : 264 * (M:ℝ) * Real.exp 1 * T ^ N / Real.exp (16 * (M:ℝ))
      ≤ (1 / (32 * Real.exp 1)) ^ (j + 1) := by
    rw [one_div_pow, div_le_div_iff₀ hpos h32Epos]
    linarith [hkey]
  rw [hexpneg]
  calc (16 * (M:ℝ) / η) ^ (j + 1) * (1 / Real.exp (16 * (M:ℝ)))
        * (Real.exp 1 * (16 * (M:ℝ) / η + 2)) * (8 * T ^ N * (2 * η) ^ k)
      = ((16 * (M:ℝ) / η) ^ (j + 1) * (2 * η) ^ (j + 1))
          * ((2 * η) * (16 * (M:ℝ) / η + 2)) * (8 * Real.exp 1 * T ^ N)
          / Real.exp (16 * (M:ℝ)) := by
        rw [hsplit]; ring
    _ = (32 * (M:ℝ)) ^ (j + 1) * (32 * M + 4 * η) * (8 * Real.exp 1 * T ^ N)
          / Real.exp (16 * (M:ℝ)) := by
        rw [hcomb]; congr 2; field_simp; ring
    _ ≤ (32 * (M:ℝ)) ^ (j + 1) * (33 * M) * (8 * Real.exp 1 * T ^ N)
          / Real.exp (16 * (M:ℝ)) := by
        gcongr; linarith
    _ = (32 * (M:ℝ)) ^ (j + 1)
          * (264 * (M:ℝ) * Real.exp 1 * T ^ N / Real.exp (16 * (M:ℝ))) := by ring
    _ ≤ (32 * (M:ℝ)) ^ (j + 1) * (1 / (32 * Real.exp 1)) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left hred (by positivity)
    _ = ((M:ℝ) / Real.exp 1) ^ (j + 1) := hME.symm
    _ ≤ ((j + 1).factorial : ℝ) := hstir
lemma budget_endgame {η : ℝ} {N M k j : ℕ} (hη0 : 0 < η)
    (hN : (73984:ℝ) ≤ N) (hM : M = 6 * N)
    (hk2 : k ≤ 7 * N) (hkj : k = j + 2) :
    1 ≤ η ^ 3 * (M:ℝ) * Real.exp (6 * (M:ℝ))
      * (η * ((1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ k * η ^ j / 68) ^ 2
          / (16 * (M:ℝ))) := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 56 * Real.exp 1 := ⟨_, rfl⟩
  have hT := turan_const_bounds
  rw [← hTdef] at hT
  have hT0 : (0:ℝ) < T := by linarith [hT.1]
  have hE0 := Real.exp_pos 1
  rw [← hTdef]
  have hM0 : (0:ℝ) < M := by
    have : 0 < M := by
      have : (1:ℝ) ≤ N := by linarith
      have : 1 ≤ N := by exact_mod_cast this
      omega
    exact_mod_cast this
  have hTN : (0:ℝ) < T ^ N := by positivity
  have hG : (1 / T) ^ N * (1 / (2 * η)) ^ k * η ^ j / 68 * η ^ 2
      = (1 / T) ^ N * (1 / 2) ^ k / 68 := by
    rw [hkj, one_div_pow, one_div_pow (2 * η), mul_pow, one_div_pow]
    field_simp
    ring
  have hexp : Real.exp (6 * (M:ℝ)) = (Real.exp 36) ^ N := by
    rw [← Real.exp_nat_mul, hM]; push_cast; ring_nf
  have h4k : (4:ℝ) ^ k ≤ 16384 ^ N := by
    calc (4:ℝ) ^ k ≤ 4 ^ (7 * N) := pow_le_pow_right₀ (by norm_num) hk2
      _ = 16384 ^ N := by rw [pow_mul]; norm_num
  have he36 : 2 * (T ^ 2 * 16384) ≤ Real.exp 36 := by
    have h1 : Real.exp 36 = (Real.exp 1) ^ 36 := by rw [Real.exp_one_pow]; norm_num
    have h2 : (2.7182818283 : ℝ) ^ 36 ≤ (Real.exp 1) ^ 36 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 36
    rw [h1]
    have h3 : 2 * (T ^ 2 * 16384) ≤ 2 * (153 ^ 2 * 16384) := by
      gcongr; exact hT.2.le
    have h4 : (2 * (153 ^ 2 * 16384) : ℝ) ≤ (2.7182818283 : ℝ) ^ 36 := by norm_num
    linarith
  have hmain : (N:ℝ) * (T ^ 2 * 16384) ^ N ≤ (Real.exp 36) ^ N :=
    nat_mul_pow_le_pow N (by positivity) he36
  have hkey : 73984 * (T ^ N) ^ 2 * (4:ℝ) ^ k ≤ Real.exp (6 * (M:ℝ)) := by
    calc 73984 * (T ^ N) ^ 2 * (4:ℝ) ^ k ≤ (N:ℝ) * (T ^ N) ^ 2 * 16384 ^ N := by gcongr
      _ = (N:ℝ) * (T ^ 2 * 16384) ^ N := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 N]; ring
      _ ≤ (Real.exp 36) ^ N := hmain
      _ = Real.exp (6 * (M:ℝ)) := hexp.symm
  have hexpr : η ^ 3 * (M:ℝ) * Real.exp (6 * (M:ℝ))
      * (η * ((1 / T) ^ N * (1 / (2 * η)) ^ k * η ^ j / 68) ^ 2 / (16 * (M:ℝ)))
      = Real.exp (6 * (M:ℝ)) * ((1 / T) ^ N * (1 / (2 * η)) ^ k * η ^ j / 68 * η ^ 2) ^ 2
          / 16 := by
    field_simp
  rw [hexpr, hG]
  rw [le_div_iff₀ (by norm_num)]
  have h4 : ((1 / T) ^ N * (1 / 2) ^ k / 68) ^ 2
      = 1 / (4624 * (T ^ N) ^ 2 * (4:ℝ) ^ k) := by
    rw [one_div_pow, one_div_pow]
    have h2k : ((2:ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    rw [h2k]; ring
  rw [h4]
  have hpos : (0:ℝ) < 4624 * (T ^ N) ^ 2 * (4:ℝ) ^ k := by positivity
  rw [mul_one_div, le_div_iff₀ hpos]
  linarith [hkey]
end Budgets
section Step3
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 800000 in
lemma norm_LSeries_ge_of_turan {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (τ : ℝ)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/20) (j : ℕ) {Q : ℝ}
    (hQ : Q ≤ ‖∑ ρ ∈ (zeroDiskFinset χ τ).filter
        (fun ρ => dist ρ (1 + τ * Complex.I) ≤ 6 * η),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
          / ((((1 + η : ℝ) : ℂ) + τ * I) - ρ) ^ (j + 2)‖)
    (hfar : (1/η) * (1/η + 2 + 520000 * Real.log ((N:ℝ) * (|τ| + 2))) / (6 * η) ^ j
      ≤ Q / 8)
    (hcauchy : 520000 * Real.log ((N:ℝ) * (|τ| + 2)) * 2 ^ (j + 1) ≤ Q / 8) :
    ((j + 1).factorial : ℝ) * (3/4 * Q)
      ≤ ‖LSeries (fun n : ℕ => (Real.log n : ℂ) ^ (j + 1)
          * (χ (n : ZMod N) * (vonMangoldt n : ℂ))) (((1 + η : ℝ) : ℂ) + τ * I)‖ := by
  classical
  obtain ⟨g, hgan, hgb, hgid⟩ := exists_logDeriv_remainder hχ τ
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + τ * I with hs₀def
  have hdist : dist s₀ ((2:ℂ) + τ * I) = 1 - η := by
    rw [Complex.dist_eq, hs₀def]
    have : ((1 + η : ℝ) : ℂ) + τ * I - ((2:ℂ) + τ * I) = ((η - 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have hs₀mem : s₀ ∈ ball ((2:ℂ) + τ * I) (13/8 : ℝ) := by
    rw [mem_ball, hdist]; linarith
  have hs₀re : 1 < s₀.re := by
    rw [hs₀def]; simp; linarith
  have hrep := kderiv_representation hχ τ hgan hgid hs₀mem hs₀re (j + 1)
  have hcau := norm_iteratedDeriv_le_of_bounded_on_disk hgan hgb
    (by rw [hdist]; linarith) (j + 1)
  obtain ⟨LS, hLS⟩ : ∃ z : ℂ, z = LSeries (fun n : ℕ => (Real.log n : ℂ) ^ (j + 1)
    * (χ (n : ZMod N) * (vonMangoldt n : ℂ))) s₀ := ⟨_, rfl⟩
  obtain ⟨Sall, hSall⟩ : ∃ z : ℂ, z = ∑ ρ ∈ zeroDiskFinset χ τ,
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s₀ - ρ) ^ (j + 2) :=
    ⟨_, rfl⟩
  obtain ⟨Snear, hSnear⟩ : ∃ z : ℂ, z = ∑ ρ ∈ (zeroDiskFinset χ τ).filter
    (fun ρ => dist ρ (1 + τ * Complex.I) ≤ 6 * η),
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s₀ - ρ) ^ (j + 2) :=
    ⟨_, rfl⟩
  obtain ⟨Sfar, hSfar⟩ : ∃ z : ℂ, z = ∑ ρ ∈ (zeroDiskFinset χ τ).filter
    (fun ρ => ¬ dist ρ (1 + τ * Complex.I) ≤ 6 * η),
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s₀ - ρ) ^ (j + 2) :=
    ⟨_, rfl⟩
  rw [← hSnear] at hQ
  rw [← hLS]
  have hsplit : Sall = Snear + Sfar := by
    rw [hSall, hSnear, hSfar]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hrep' : Sall = -(LS + (-1) ^ (j + 1) * iteratedDeriv (j + 1) g s₀)
      / ((j + 1).factorial : ℂ) := by
    rw [hSall, hLS]; exact hrep
  have hfacC : ((j + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfac0 : (0:ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hmul : ((j + 1).factorial : ℂ) * Sall
      = -(LS + (-1) ^ (j + 1) * iteratedDeriv (j + 1) g s₀) := by
    rw [hrep', mul_div_cancel₀ _ hfacC]
  have h1 : ((j + 1).factorial : ℝ) * ‖Sall‖
      = ‖LS + (-1) ^ (j + 1) * iteratedDeriv (j + 1) g s₀‖ := by
    rw [← Complex.norm_natCast ((j + 1).factorial), ← norm_mul, hmul, norm_neg]
  have h2 : ‖LS + (-1) ^ (j + 1) * iteratedDeriv (j + 1) g s₀‖
      ≤ ‖LS‖ + ‖iteratedDeriv (j + 1) g s₀‖ := by
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hp : ∀ ρ ∈ (zeroDiskFinset χ τ).filter
      (fun ρ => ¬ dist ρ (1 + τ * Complex.I) ≤ 6 * η), 6 * η < ‖s₀ - ρ‖ := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    have hre := re_lt_one_of_mem_zeroDiskFinset hχ hρ.1
    have := dist_one_le_norm_sub (η := η) (τ := τ) hη0.le hre
    push Not at hρ
    linarith [hρ.2]
  have hfarnorm : ‖Sfar‖
      ≤ (1/η) * (1/η + 2 + 520000 * Real.log ((N:ℝ) * (|τ| + 2))) / (6 * η) ^ j := by
    rw [hSfar]
    exact norm_sum_far_le τ (r := 6 * η) (by positivity) j hp
      (sum_ord_div_normSq_le hχ τ hη0 hη)
  have hnear : ‖Snear‖ ≤ ‖Sall‖ + ‖Sfar‖ := by
    have : Snear = Sall - Sfar := by rw [hsplit]; ring
    rw [this]; exact norm_sub_le _ _
  have hFnear : ((j + 1).factorial : ℝ) * Q ≤ ((j + 1).factorial : ℝ) * ‖Snear‖ :=
    mul_le_mul_of_nonneg_left hQ hfac0.le
  have hFfar : ((j + 1).factorial : ℝ) * ‖Sfar‖ ≤ ((j + 1).factorial : ℝ) * (Q / 8) :=
    mul_le_mul_of_nonneg_left (le_trans hfarnorm hfar) hfac0.le
  have hFall : ((j + 1).factorial : ℝ) * ‖Snear‖
      ≤ ((j + 1).factorial : ℝ) * (‖Sall‖ + ‖Sfar‖) :=
    mul_le_mul_of_nonneg_left hnear hfac0.le
  have hFg : ((j + 1).factorial : ℝ)
      * (520000 * Real.log ((N:ℝ) * (|τ| + 2)) * 2 ^ (j + 1))
      ≤ ((j + 1).factorial : ℝ) * (Q / 8) :=
    mul_le_mul_of_nonneg_left hcauchy hfac0.le
  have hcau' : ‖iteratedDeriv (j + 1) g s₀‖ ≤ ((j + 1).factorial : ℝ)
      * (520000 * Real.log ((N:ℝ) * (|τ| + 2)) * 2 ^ (j + 1)) := by
    calc ‖iteratedDeriv (j + 1) g s₀‖
        ≤ ((j + 1).factorial : ℝ) * (520000 * Real.log ((N:ℝ) * (|τ| + 2)))
            * 2 ^ (j + 1) := hcau
      _ = _ := by ring
  linarith only [hFnear, hFfar, hFall, hFg, hcau', h1, h2]
end Step3
section Tails
lemma summable_vonMangoldt_log_pow_rpow {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Summable (fun n : ℕ => vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + u))) := by
  have hv : 0 < u/2 := by linarith
  have hbase : Summable (fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-(1 + u/2))) :=
    Census.summable_vonMangoldt_rpow hv
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (hbase.mul_left ((k.factorial : ℝ) / (u/2) ^ k))
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlog : (0:ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have h1 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have h2 : (0:ℝ) ≤ (n : ℝ) ^ (-(1 + u)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      positivity
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hΛ : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hlp := log_pow_le_rpow hv k hn
      have hsplit : (n : ℝ) ^ (-(1 + u)) * (n : ℝ) ^ (u/2) = (n : ℝ) ^ (-(1 + u/2)) := by
        rw [← Real.rpow_add hn0]; ring_nf
      have hrp : (0:ℝ) < (n : ℝ) ^ (-(1 + u)) := Real.rpow_pos_of_pos hn0 _
      calc vonMangoldt n * (Real.log n) ^ k * (n : ℝ) ^ (-(1 + u))
          = vonMangoldt n * ((Real.log n) ^ k * (n : ℝ) ^ (-(1 + u))) := by ring
        _ ≤ vonMangoldt n * (((k.factorial : ℝ) * (n : ℝ) ^ (u/2) / (u/2) ^ k)
              * (n : ℝ) ^ (-(1 + u))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlp hrp.le) hΛ
        _ = (k.factorial : ℝ) / (u/2) ^ k
              * (vonMangoldt n * ((n : ℝ) ^ (-(1 + u)) * (n : ℝ) ^ (u/2))) := by ring
        _ = (k.factorial : ℝ) / (u/2) ^ k
              * (vonMangoldt n * (n : ℝ) ^ (-(1 + u/2))) := by rw [hsplit]
lemma tsum_nonprime_vonMangoldt_rpow_le :
    Summable (fun n : ℕ => if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ))) ∧
    ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ))) ≤ 150 := by
  classical
  set g₁ : ℕ → ℝ := fun p => vonMangoldt p * (p : ℝ) ^ (-(3/2 : ℝ)) with hg₁
  set g₂ : ℕ → ℝ := fun a => (9/4 : ℝ) * (2/3 : ℝ) ^ a with hg₂
  have hg₁nn : ∀ p, 0 ≤ g₁ p := fun p =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hg₂nn : ∀ a, 0 ≤ g₂ a := fun a => by positivity
  have hg₁s : Summable g₁ := by
    have := Census.summable_vonMangoldt_rpow (u := 1/2) (by norm_num)
    refine this.congr fun n => ?_
    rw [hg₁]; norm_num
  have hg₁b : ∑' p, g₁ p ≤ 22 := by
    have hbase := Census.tsum_vonMangoldt_rpow_le (u := 1/20) (by norm_num) (by norm_num)
    have hsum20 := Census.summable_vonMangoldt_rpow (u := 1/20) (by norm_num)
    have hle : ∀ p, g₁ p ≤ vonMangoldt p * (p : ℝ) ^ (-(1 + 1/20 : ℝ)) := by
      intro p
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp [hg₁]
      · have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
        refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    calc ∑' p, g₁ p ≤ ∑' p, vonMangoldt p * (p : ℝ) ^ (-(1 + 1/20 : ℝ)) :=
          hg₁s.tsum_le_tsum hle hsum20
      _ ≤ 1 / (1/20) + 2 := hbase
      _ = 22 := by norm_num
  have hg₂s : Summable g₂ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hg₂b : ∑' a, g₂ a = 27/4 := by
    rw [hg₂, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hgs : Summable (fun x : ℕ × ℕ => g₁ x.1 * g₂ x.2) :=
    hg₁s.mul_of_nonneg hg₂s hg₁nn hg₂nn
  set ι : ℕ → ℕ × ℕ := fun n =>
    if IsPrimePow n then (n.minFac, n.factorization n.minFac) else (0, n) with hι
  have hinj : Function.Injective ι := by
    intro a b hab
    simp only [hι] at hab
    by_cases ha : IsPrimePow a <;> by_cases hb : IsPrimePow b
    · rw [if_pos ha, if_pos hb, Prod.mk.injEq] at hab
      have h1 := ha.minFac_pow_factorization_eq
      have h2 := hb.minFac_pow_factorization_eq
      rw [← h1, ← h2, hab.2, hab.1]
    · rw [if_pos ha, if_neg hb, Prod.mk.injEq] at hab
      exact absurd hab.1 (Nat.minFac_pos a).ne'
    · rw [if_neg ha, if_pos hb, Prod.mk.injEq] at hab
      exact absurd hab.1.symm (Nat.minFac_pos b).ne'
    · rw [if_neg ha, if_neg hb, Prod.mk.injEq] at hab
      exact hab.2
  have hle : ∀ n, (if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ)))
      ≤ g₁ (ι n).1 * g₂ (ι n).2 := by
    intro n
    by_cases hp : n.Prime
    · rw [if_pos hp]; exact mul_nonneg (hg₁nn _) (hg₂nn _)
    rw [if_neg hp]
    by_cases hpp : IsPrimePow n
    · obtain ⟨p, a, hpr, ha, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hιv : ι (p ^ a) = (p, a) := by
        simp only [hι, if_pos hpp, hpr.pow_minFac ha.ne', hpr.factorization_pow,
          Finsupp.single_eq_same]
      rw [hιv]
      simp only [hg₁, hg₂]
      rw [ArithmeticFunction.vonMangoldt_apply_pow ha.ne']
      have hΛ : 0 ≤ vonMangoldt p := ArithmeticFunction.vonMangoldt_nonneg
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := by
        rcases a with _ | _ | b
        · exact absurd ha (lt_irrefl 0)
        · exact absurd (by simpa using hpr : (p ^ (0 + 1)).Prime) hp
        · exact ⟨b, rfl⟩
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
      set q : ℝ := (p : ℝ) ^ (-(3/4 : ℝ)) with hq
      have hq0 : 0 ≤ q := Real.rpow_nonneg hp0.le _
      have hpow : (((p ^ (b + 2) : ℕ) : ℝ)) ^ (-(3/4 : ℝ)) = q ^ (b + 2) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, mul_comm,
          Real.rpow_mul hp0.le, Real.rpow_natCast]
      have hq2 : q ^ 2 = (p : ℝ) ^ (-(3/2 : ℝ)) := by
        rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
      have hq4 : q ^ 4 ≤ (2/3 : ℝ) ^ 4 := by
        have : q ^ 4 = ((p : ℝ) ^ 3)⁻¹ := by
          rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast,
            ← Real.rpow_neg hp0.le]
          norm_num
        rw [this]
        have h8 : (8:ℝ) ≤ (p : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp2 3
          norm_num at this; exact this
        calc ((p : ℝ) ^ 3)⁻¹ ≤ (8:ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
          _ ≤ (2/3 : ℝ) ^ 4 := by norm_num
      have hq23 : q ≤ 2/3 := (pow_le_pow_iff_left₀ hq0 (by norm_num) (by norm_num)).mp hq4
      have hqb : q ^ b ≤ (2/3 : ℝ) ^ b := pow_le_pow_left₀ hq0 hq23 b
      rw [hpow]
      calc vonMangoldt p * q ^ (b + 2) = vonMangoldt p * (q ^ 2 * q ^ b) := by ring
        _ ≤ vonMangoldt p * (q ^ 2 * (2/3 : ℝ) ^ b) := by gcongr
        _ = vonMangoldt p * (p : ℝ) ^ (-(3/2 : ℝ)) * (9/4 * (2/3 : ℝ) ^ (b + 2)) := by
            rw [hq2]; ring
    · have : vonMangoldt n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      rw [this, zero_mul]; exact mul_nonneg (hg₁nn _) (hg₂nn _)
  have hlhs : Summable (fun n : ℕ =>
      if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) hle (hgs.comp_injective hinj)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨hlhs, ?_⟩
  calc ∑' n, (if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ)))
      ≤ ∑' x : ℕ × ℕ, g₁ x.1 * g₂ x.2 :=
        hlhs.tsum_le_tsum_of_inj ι hinj (fun c _ => mul_nonneg (hg₁nn _) (hg₂nn _)) hle hgs
    _ = (∑' p, g₁ p) * (∑' a, g₂ a) := (hg₁s.tsum_mul_tsum hg₂s hgs).symm
    _ ≤ 22 * (27/4) := by
        rw [hg₂b]
        exact mul_le_mul_of_nonneg_right hg₁b (by norm_num)
    _ ≤ 150 := by norm_num
lemma tsum_nonprime_log_pow_le {η : ℝ} (hη0 : 0 < η) (m : ℕ) :
    ∑' n : ℕ, (if n.Prime then 0
        else vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η)))
      ≤ 150 * (4 ^ m * (m.factorial : ℝ)) := by
  obtain ⟨hs, hb⟩ := tsum_nonprime_vonMangoldt_rpow_le
  have hpt : ∀ n : ℕ, (if n.Prime then 0
        else vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η)))
      ≤ (4 ^ m * (m.factorial : ℝ))
        * (if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ))) := by
    intro n
    by_cases hp : n.Prime
    · simp [hp]
    rw [if_neg hp, if_neg hp]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
    have h1 : (Real.log n) ^ m ≤ 4 ^ m * (m.factorial : ℝ) * (n:ℝ) ^ (1/4 : ℝ) := by
      have := pow_le_factorial_mul_exp (x := Real.log n / 4) (by positivity) m
      have he : Real.exp (Real.log n / 4) = (n:ℝ) ^ (1/4 : ℝ) := by
        rw [Real.rpow_def_of_pos hn0]; congr 1; ring
      rw [he, div_pow, div_le_iff₀ (by positivity)] at this
      linarith [this]
    have h2 : (n:ℝ) ^ (-(1 + η)) ≤ (n:ℝ) ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h3 : (n:ℝ) ^ (1/4 : ℝ) * (n:ℝ) ^ (-(1:ℝ)) = (n:ℝ) ^ (-(3/4 : ℝ)) := by
      rw [← Real.rpow_add hn0]; norm_num
    have hΛ : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    calc vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η))
        ≤ vonMangoldt n * (4 ^ m * (m.factorial : ℝ) * (n:ℝ) ^ (1/4 : ℝ))
            * (n:ℝ) ^ (-(1:ℝ)) := by gcongr
      _ = (4 ^ m * (m.factorial : ℝ))
            * (vonMangoldt n * ((n:ℝ) ^ (1/4 : ℝ) * (n:ℝ) ^ (-(1:ℝ)))) := by ring
      _ = _ := by rw [h3]
  have hlhs : Summable (fun n : ℕ => if n.Prime then 0
      else vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η))) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) hpt (hs.mul_left _)
    split_ifs
    · exact le_rfl
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
        have h1 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+η))
        have h2 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        positivity
  calc _ ≤ ∑' n, (4 ^ m * (m.factorial : ℝ))
          * (if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ))) :=
        hlhs.tsum_le_tsum hpt (hs.mul_left _)
    _ = (4 ^ m * (m.factorial : ℝ))
          * ∑' n, (if n.Prime then 0 else vonMangoldt n * (n : ℝ) ^ (-(3/4 : ℝ))) :=
        tsum_mul_left
    _ ≤ (4 ^ m * (m.factorial : ℝ)) * 150 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 150 * (4 ^ m * (m.factorial : ℝ)) := by ring
lemma tsum_low_log_pow_le {η X : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/20) (hX : 1 ≤ X) (m : ℕ) :
    ∑' n : ℕ, (if n ≤ ⌊X⌋₊ then vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η))
        else 0)
      ≤ (Real.log X) ^ m * (1/η + 2) := by
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hsupp : ∀ n ∉ Finset.Icc 0 ⌊X⌋₊,
      (if n ≤ ⌊X⌋₊ then vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η)) else 0)
        = 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [if_neg]; omega
  rw [tsum_eq_sum hsupp]
  have hpt : ∀ n ∈ Finset.Icc 0 ⌊X⌋₊,
      (if n ≤ ⌊X⌋₊ then vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η)) else 0)
        ≤ (Real.log X) ^ m * (vonMangoldt n * (n : ℝ) ^ (-(1 + η))) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [if_pos hn.2]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
    have hnX : (n:ℝ) ≤ X := by
      calc (n:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast hn.2
        _ ≤ X := Nat.floor_le (by linarith)
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hll : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
    have hpow : (Real.log n) ^ m ≤ (Real.log X) ^ m := pow_le_pow_left₀ hlog hll m
    have hΛ : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hr : 0 ≤ (n:ℝ) ^ (-(1 + η)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    calc vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η))
        ≤ vonMangoldt n * (Real.log X) ^ m * (n : ℝ) ^ (-(1 + η)) := by gcongr
      _ = (Real.log X) ^ m * (vonMangoldt n * (n : ℝ) ^ (-(1 + η))) := by ring
  have hsum := Census.summable_vonMangoldt_rpow hη0
  calc ∑ n ∈ Finset.Icc 0 ⌊X⌋₊,
        (if n ≤ ⌊X⌋₊ then vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η)) else 0)
      ≤ ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, (Real.log X) ^ m * (vonMangoldt n * (n : ℝ) ^ (-(1 + η))) :=
        Finset.sum_le_sum hpt
    _ = (Real.log X) ^ m * ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, vonMangoldt n * (n : ℝ) ^ (-(1 + η)) := by
        rw [Finset.mul_sum]
    _ ≤ (Real.log X) ^ m * ∑' n, vonMangoldt n * (n : ℝ) ^ (-(1 + η)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine hsum.sum_le_tsum _ (fun n _ => ?_)
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ (Real.log X) ^ m * (1/η + 2) :=
        mul_le_mul_of_nonneg_left (Census.tsum_vonMangoldt_rpow_le hη0 hη) (by positivity)
lemma tsum_high_log_pow_le {η X : ℝ} (hη0 : 0 < η) (hη : η ≤ 1/10) (hX : 0 < X) (m : ℕ) :
    ∑' n : ℕ, (if ⌊X⌋₊ < n then vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η))
        else 0)
      ≤ X ^ (-(η/2)) * ((m.factorial : ℝ) * Real.exp 1 * ((m:ℝ) + 2) / (η/2) ^ (m + 1)) := by
  have hv : 0 < η/2 := by linarith
  have hdiag := tsum_vonMangoldt_log_pow_rpow_le' hv (by linarith) m
  have hsum := summable_vonMangoldt_log_pow_rpow hv m
  have hXr : 0 ≤ X ^ (-(η/2)) := Real.rpow_nonneg hX.le _
  have hnn : ∀ n : ℕ, 0 ≤ vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η/2)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have h1 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+η/2))
      have h2 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      positivity
  have hpt : ∀ n : ℕ,
      (if ⌊X⌋₊ < n then vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η)) else 0)
        ≤ X ^ (-(η/2)) * (vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η/2))) := by
    intro n
    split_ifs with hlt
    · have hXn : X < n := (Nat.floor_lt hX.le).mp hlt
      have hn0 : (0:ℝ) < n := lt_trans hX hXn
      have hnpos : 0 < n := by exact_mod_cast hn0
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hnpos
      have hsplit : (n:ℝ) ^ (-(1 + η)) = (n:ℝ) ^ (-(η/2)) * (n:ℝ) ^ (-(1 + η/2)) := by
        rw [← Real.rpow_add hn0]; ring_nf
      have hmono : (n:ℝ) ^ (-(η/2)) ≤ X ^ (-(η/2)) := by
        rw [Real.rpow_neg hn0.le, Real.rpow_neg hX.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hX _) (Real.rpow_le_rpow hX.le hXn.le hv.le)
      have hΛ : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have hlog : 0 ≤ (Real.log n) ^ m := by
        have : 0 ≤ Real.log n := Real.log_nonneg hn1
        positivity
      have hr : 0 ≤ (n:ℝ) ^ (-(1 + η/2)) := Real.rpow_nonneg hn0.le _
      rw [hsplit]
      calc vonMangoldt n * (Real.log n) ^ m * ((n:ℝ) ^ (-(η/2)) * (n:ℝ) ^ (-(1 + η/2)))
          ≤ vonMangoldt n * (Real.log n) ^ m * (X ^ (-(η/2)) * (n:ℝ) ^ (-(1 + η/2))) := by
            gcongr
        _ = X ^ (-(η/2)) * (vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η/2))) := by
            ring
    · exact mul_nonneg hXr (hnn n)
  have hlhs : Summable (fun n : ℕ =>
      if ⌊X⌋₊ < n then vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η)) else 0) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) hpt (hsum.mul_left _)
    split_ifs
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
        have h1 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+η))
        have h2 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        positivity
    · exact le_rfl
  calc _ ≤ ∑' n, X ^ (-(η/2)) * (vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η/2))) :=
        hlhs.tsum_le_tsum hpt (hsum.mul_left _)
    _ = X ^ (-(η/2)) * ∑' n, vonMangoldt n * (Real.log n) ^ m * (n : ℝ) ^ (-(1 + η/2)) :=
        tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiag hXr
end Tails
section Window
variable {q : ℕ}
lemma measurable_primeWindowSum (χ : DirichletCharacter ℂ q) (τ X : ℝ) :
    Measurable (fun u : ℝ => primeWindowSum χ τ X u) := by
  unfold primeWindowSum
  exact (measurable_from_nat (f := fun n : ℕ =>
    ∑ p ∈ (Finset.Icc 1 n).filter (fun p : ℕ => p.Prime ∧ X < (p : ℝ)),
      χ p * (Real.log p : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I))).comp
    Nat.measurable_floor
lemma primeWindowSum_eq_zero_of_le (χ : DirichletCharacter ℂ q) (τ : ℝ) {X u : ℝ}
    (hu : u ≤ X) : primeWindowSum χ τ X u = 0 := by
  unfold primeWindowSum
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  exfalso
  have h1 : (p : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hp.1.2
  have hu1 : 1 ≤ u := Nat.floor_pos.mp (lt_of_lt_of_le hp.1.1 hp.1.2)
  have h2 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  linarith [hp.2.2]
lemma norm_primeWindowSum_le (χ : DirichletCharacter ℂ q) (τ X : ℝ) {X₂ u : ℝ}
    (hX₂ : Real.exp 20 ≤ X₂) (hu : u ≤ X₂) :
    ‖primeWindowSum χ τ X u‖ ≤ Real.exp 1 * (Real.log X₂ + 2) := by
  have hX₂pos : 0 < X₂ := lt_of_lt_of_le (Real.exp_pos _) hX₂
  have hlog20 : 20 ≤ Real.log X₂ := by
    have := Real.log_le_log (Real.exp_pos 20) hX₂
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log X₂ := by linarith
  set u₀ : ℝ := 1 / Real.log X₂ with hu₀
  have hu₀pos : 0 < u₀ := by positivity
  have hu₀le : u₀ ≤ 1/20 := by
    rw [hu₀, div_le_div_iff₀ hlogpos (by norm_num)]; linarith
  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ => p.Prime ∧ X < (p : ℝ)),
      ‖χ p * (Real.log p : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I)‖
        ≤ Real.exp 1 * (vonMangoldt p * (p : ℝ) ^ (-(1 + u₀))) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp1 : 1 ≤ p := hp.1.1
    have hppos : 0 < p := hp1
    have hpr : (0:ℝ) < p := by exact_mod_cast hppos
    have hp1r : (1:ℝ) ≤ p := by exact_mod_cast hp1
    have hu1 : 1 ≤ u := Nat.floor_pos.mp (lt_of_lt_of_le hp.1.1 hp.1.2)
    have hpX₂ : (p : ℝ) ≤ X₂ := by
      calc (p : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hp.1.2
        _ ≤ u := Nat.floor_le (by linarith)
        _ ≤ X₂ := hu
    have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1r
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hppos, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hlog]
    have hre : (-(1 : ℂ) - (τ : ℂ) * Complex.I).re = -1 := by simp
    rw [hre, ArithmeticFunction.vonMangoldt_apply_prime hp.2.1]
    have hχ := DirichletCharacter.norm_le_one χ (p : ZMod q)
    have hsplit : (p : ℝ) ^ (-1 : ℝ) = (p : ℝ) ^ (-(1 + u₀)) * (p : ℝ) ^ u₀ := by
      rw [← Real.rpow_add hpr]; ring_nf
    have hpu₀ : (p : ℝ) ^ u₀ ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hpr]
      refine Real.exp_le_exp.mpr ?_
      have hlogp : Real.log p ≤ Real.log X₂ := Real.log_le_log hpr hpX₂
      rw [hu₀]
      calc Real.log p * (1 / Real.log X₂) ≤ Real.log X₂ * (1 / Real.log X₂) := by gcongr
        _ = 1 := by field_simp
    have hr0 : 0 ≤ (p : ℝ) ^ (-(1 + u₀)) := Real.rpow_nonneg hpr.le _
    calc ‖χ (p : ZMod q)‖ * Real.log p * (p : ℝ) ^ (-1 : ℝ)
        ≤ 1 * Real.log p * ((p : ℝ) ^ (-(1 + u₀)) * Real.exp 1) := by
          rw [hsplit]; gcongr
      _ = Real.exp 1 * (Real.log p * (p : ℝ) ^ (-(1 + u₀))) := by ring
  have hsum := Census.summable_vonMangoldt_rpow hu₀pos
  calc ‖primeWindowSum χ τ X u‖
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ => p.Prime ∧ X < (p : ℝ)),
          ‖χ p * (Real.log p : ℂ) * (p : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ => p.Prime ∧ X < (p : ℝ)),
          Real.exp 1 * (vonMangoldt p * (p : ℝ) ^ (-(1 + u₀))) := Finset.sum_le_sum hterm
    _ = Real.exp 1 * ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ => p.Prime ∧ X < (p : ℝ)),
          vonMangoldt p * (p : ℝ) ^ (-(1 + u₀)) := by rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * ∑' p : ℕ, vonMangoldt p * (p : ℝ) ^ (-(1 + u₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
        refine hsum.sum_le_tsum _ (fun p _ => ?_)
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    _ ≤ Real.exp 1 * (1 / u₀ + 2) :=
        mul_le_mul_of_nonneg_left (Census.tsum_vonMangoldt_rpow_le hu₀pos hu₀le)
          (Real.exp_pos 1).le
    _ = Real.exp 1 * (Real.log X₂ + 2) := by rw [hu₀]; field_simp
end Window
section Kernel
noncomputable def detKernel (η : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  u ^ (-1 - η) * (Real.log u) ^ j * (((j : ℝ) + 1) - η * Real.log u)
lemma hasDerivAt_detWeight {η : ℝ} (j : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => (Real.log t) ^ (j + 1) * t ^ (-η)) (detKernel η j u) u := by
  have h1 : HasDerivAt (fun t : ℝ => (Real.log t) ^ (j + 1))
      ((((j + 1 : ℕ) : ℝ)) * (Real.log u) ^ (j + 1 - 1) * u⁻¹) u :=
    (Real.hasDerivAt_log hu.ne').pow (j + 1)
  have h2 : HasDerivAt (fun t : ℝ => t ^ (-η)) ((-η) * u ^ (-η - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  refine (h1.mul h2).congr_deriv ?_
  unfold detKernel
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hinv : u⁻¹ = u ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  have hsplit : u ^ (-1 - η) = u ^ (-1 : ℝ) * u ^ (-η) := by
    rw [← Real.rpow_add hu]; ring_nf
  have hsplit' : u ^ (-η - 1) = u ^ (-1 : ℝ) * u ^ (-η) := by
    rw [← Real.rpow_add hu]; ring_nf
  rw [hinv, hsplit, hsplit']
  ring
lemma abs_detKernel_mul_le {η : ℝ} (hη0 : 0 < η) {j M : ℕ} (hjM : M ≤ j + 1) {u : ℝ}
    (hu1 : 1 ≤ u) (hu : η * Real.log u ≤ 16 * M) :
    |detKernel η j u| * u ≤ 17 * ((j : ℝ) + 1) * (j.factorial : ℝ) / η ^ j := by
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hMj : (M : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hjM
  have hkey : (Real.log u) ^ j * u ^ (-η) ≤ (j.factorial : ℝ) / η ^ j := by
    have h1 := pow_le_factorial_mul_exp (x := η * Real.log u) (by positivity) j
    have h2 : Real.exp (η * Real.log u) = u ^ η := by
      rw [Real.rpow_def_of_pos hu0, mul_comm]
    rw [h2, mul_pow] at h1
    have hη : 0 < η ^ j := by positivity
    have hpos : 0 < u ^ η := Real.rpow_pos_of_pos hu0 _
    have hneg : u ^ (-η) = (u ^ η)⁻¹ := Real.rpow_neg hu0.le _
    rw [hneg, le_div_iff₀ hη]
    calc (Real.log u) ^ j * (u ^ η)⁻¹ * η ^ j
        = (η ^ j * (Real.log u) ^ j) * (u ^ η)⁻¹ := by ring
      _ ≤ ((j.factorial : ℝ) * u ^ η) * (u ^ η)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (j.factorial : ℝ) := by field_simp
  have habs : |((j : ℝ) + 1) - η * Real.log u| ≤ 17 * ((j : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hη0.le hlog]
  have hsplit : u ^ (-1 - η) * u = u ^ (-η) := by
    have : u ^ (-1 - η) * u = u ^ (-1 - η) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [this, ← Real.rpow_add hu0]; ring_nf
  have hlogj : 0 ≤ (Real.log u) ^ j := by positivity
  have hupos : 0 ≤ u ^ (-η) := Real.rpow_nonneg hu0.le _
  calc |detKernel η j u| * u
      = (u ^ (-1 - η) * u) * (Real.log u) ^ j * |((j : ℝ) + 1) - η * Real.log u| := by
        unfold detKernel
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
          abs_of_nonneg hlogj]
        ring
    _ = ((Real.log u) ^ j * u ^ (-η)) * |((j : ℝ) + 1) - η * Real.log u| := by
        rw [hsplit]; ring
    _ ≤ ((j.factorial : ℝ) / η ^ j) * (17 * ((j : ℝ) + 1)) := by
        gcongr
    _ = 17 * ((j : ℝ) + 1) * (j.factorial : ℝ) / η ^ j := by ring
end Kernel
section Endgame
lemma integral_normSq_div_ge {S : ℝ → ℂ} {ψ : ℝ → ℝ} {X₁ X₂ B C₇ G K : ℝ}
    (hX₁ : 0 < X₁) (hX : X₁ ≤ X₂) (hS : Measurable S)
    (hSb : ∀ u ∈ Set.Icc X₁ X₂, ‖S u‖ ≤ B)
    (hψ : ∀ u ∈ Set.Icc X₁ X₂, |ψ u| * u ≤ C₇) (hC₇ : 0 < C₇)
    (hK : Real.log X₂ - Real.log X₁ ≤ K) (hK0 : 0 < K) (hG : 0 < G)
    (hlow : G * C₇ ≤ ‖∫ t in X₁..X₂, (ψ t : ℂ) * S t‖) :
    G ^ 2 / K ≤ ∫ u in X₁..X₂, ‖S u‖ ^ 2 / u := by
  have hX₂ : 0 < X₂ := lt_of_lt_of_le hX₁ hX
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hSb X₁ ⟨le_rfl, hX⟩)
  have hImeas : Measurable (fun u : ℝ => ‖S u‖ ^ 2 / u) :=
    (hS.norm.pow_const 2).div measurable_id
  have hIint : MeasureTheory.IntegrableOn (fun u : ℝ => ‖S u‖ ^ 2 / u) (Set.Ioc X₁ X₂) := by
    refine MeasureTheory.Measure.integrableOn_of_bounded (M := B ^ 2 / X₁)
      measure_Ioc_lt_top.ne hImeas.aestronglyMeasurable ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun u hu => ?_
    have hu1 : X₁ < u := hu.1
    have hu0 : 0 < u := lt_trans hX₁ hu1
    have hSu := hSb u ⟨hu1.le, hu.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖S u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hSu 2
    calc ‖S u‖ ^ 2 / u ≤ B ^ 2 / u := div_le_div_of_nonneg_right h1 hu0.le
      _ ≤ B ^ 2 / X₁ := div_le_div_of_nonneg_left (by positivity) hX₁ hu1.le
  have hIint' : IntervalIntegrable (fun u : ℝ => ‖S u‖ ^ 2 / u) MeasureTheory.volume X₁ X₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mpr hIint
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume X₁ X₂ := by
    refine intervalIntegral.intervalIntegrable_inv (f := fun x => x) (fun x hx => ?_) continuousOn_id
    rw [Set.uIcc_of_le hX] at hx
    exact ne_of_gt (lt_of_lt_of_le hX₁ hx.1)
  have hinvint : MeasureTheory.IntegrableOn (fun u : ℝ => u⁻¹) (Set.Ioc X₁ X₂) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX).mp hinv
  set l : ℝ := K / G with hl
  have hl0 : 0 < l := by positivity
  set g : ℝ → ℝ := fun u => C₇ * ((l / 2) * (‖S u‖ ^ 2 / u) + (1 / (2 * l)) * u⁻¹) with hg
  have hgint : MeasureTheory.IntegrableOn g (Set.Ioc X₁ X₂) := by
    rw [hg]
    exact ((hIint.const_mul _).add (hinvint.const_mul _)).const_mul _
  have hpt : ∀ u ∈ Set.Ioc X₁ X₂, ‖(ψ u : ℂ) * S u‖ ≤ g u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hX₁ hu.1
    have hψu := hψ u ⟨hu.1.le, hu.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hamgm : ‖S u‖ ≤ (l / 2) * ‖S u‖ ^ 2 + 1 / (2 * l) := by
      have h := sq_nonneg (l * ‖S u‖ - 1)
      rw [← sub_nonneg]
      have : (l / 2) * ‖S u‖ ^ 2 + 1 / (2 * l) - ‖S u‖ = (l * ‖S u‖ - 1) ^ 2 / (2 * l) := by
        field_simp; ring
      rw [this]; positivity
    have hψ' : |ψ u| ≤ C₇ / u := by
      rw [le_div_iff₀ hu0]; exact hψu
    calc |ψ u| * ‖S u‖ ≤ (C₇ / u) * ((l / 2) * ‖S u‖ ^ 2 + 1 / (2 * l)) := by
          gcongr
      _ = g u := by rw [hg]; field_simp
  have hstep1 : ‖∫ t in X₁..X₂, (ψ t : ℂ) * S t‖ ≤ ∫ t in X₁..X₂, ‖(ψ t : ℂ) * S t‖ :=
    intervalIntegral.norm_integral_le_integral_norm hX
  have hstep2 : ∫ t in X₁..X₂, ‖(ψ t : ℂ) * S t‖ ≤ ∫ t in X₁..X₂, g t := by
    rw [intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
      hgint ?_
    exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hpt)
  have hstep3 : ∫ t in X₁..X₂, g t
      = C₇ * ((l / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) + (1 / (2 * l)) * (Real.log X₂ - Real.log X₁)) := by
    rw [hg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hIint'.const_mul _) (hinv.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hX₁ hX₂, Real.log_div hX₂.ne' hX₁.ne']
  have hI0 : 0 ≤ ∫ u in X₁..X₂, ‖S u‖ ^ 2 / u := by
    refine intervalIntegral.integral_nonneg hX fun u hu => ?_
    have : 0 < u := lt_of_lt_of_le hX₁ hu.1
    positivity
  have hmain : G * C₇ ≤ C₇ * ((l / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) + (1 / (2 * l)) * K) := by
    have := le_trans hlow (le_trans hstep1 hstep2)
    rw [hstep3] at this
    have h2 : C₇ * ((l / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) + (1 / (2 * l)) * (Real.log X₂ - Real.log X₁))
        ≤ C₇ * ((l / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) + (1 / (2 * l)) * K) := by
      gcongr
    exact le_trans this h2
  have hG' : G ≤ (l / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) + (1 / (2 * l)) * K := by
    have hmain' : C₇ * G ≤ C₇ * ((l / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) + (1 / (2 * l)) * K) := by
      linarith [hmain]
    exact le_of_mul_le_mul_left hmain' hC₇
  rw [hl] at hG'
  have hK2 : (1 / (2 * (K / G))) * K = G / 2 := by field_simp
  rw [hK2] at hG'
  have : G / 2 ≤ (K / G / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) := by linarith
  rw [div_le_iff₀ hK0]
  have h3 : (K / G / 2) * (∫ u in X₁..X₂, ‖S u‖ ^ 2 / u) * (2 * G) = K * ∫ u in X₁..X₂, ‖S u‖ ^ 2 / u := by
    field_simp
  nlinarith [this, h3, hG]
end Endgame
section Abel
variable {q : ℕ}
lemma sum_Icc_eq_primeWindowSum (χ : DirichletCharacter ℂ q) (τ X t : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, (if n.Prime ∧ X < (n : ℝ) then
        χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I) else 0)
      = primeWindowSum χ τ X t := by
  unfold primeWindowSum
  rw [Finset.sum_filter, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
    if_neg (fun h => Nat.not_prime_zero h.1), zero_add]
  have : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [this]
lemma continuousOn_detKernel (η : ℝ) (j : ℕ) {X₁ X₂ : ℝ} (hX₁ : 0 < X₁) :
    ContinuousOn (fun t : ℝ => (detKernel η j t : ℂ)) (Set.Icc X₁ X₂) := by
  have hne : ∀ t ∈ Set.Icc X₁ X₂, t ≠ 0 := fun t ht => ne_of_gt (lt_of_lt_of_le hX₁ ht.1)
  have hlog : ContinuousOn Real.log (Set.Icc X₁ X₂) :=
    Real.continuousOn_log.mono fun t ht => Set.mem_compl_singleton_iff.mpr (hne t ht)
  have hrpow : ContinuousOn (fun t : ℝ => t ^ (-1 - η)) (Set.Icc X₁ X₂) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (hne t ht)
  have hcont : ContinuousOn (fun t : ℝ => detKernel η j t) (Set.Icc X₁ X₂) := by
    unfold detKernel
    exact (hrpow.mul (hlog.pow j)).mul (continuousOn_const.sub (continuousOn_const.mul hlog))
  exact Complex.continuous_ofReal.comp_continuousOn hcont
lemma abel_window (χ : DirichletCharacter ℂ q) (τ : ℝ) {η X₁ X₂ : ℝ} (hX₁ : 0 < X₁)
    (hX : X₁ ≤ X₂) (j : ℕ) :
    ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
        (((Real.log n) ^ (j + 1) * (n : ℝ) ^ (-η) : ℝ) : ℂ)
          * (if n.Prime ∧ X₁ < (n : ℝ) then
              χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I) else 0)
      = (((Real.log X₂) ^ (j + 1) * X₂ ^ (-η) : ℝ) : ℂ) * primeWindowSum χ τ X₁ X₂
        - ∫ t in Set.Ioc X₁ X₂, (detKernel η j t : ℂ) * primeWindowSum χ τ X₁ t := by
  have hderiv : ∀ t ∈ Set.Icc X₁ X₂,
      HasDerivAt (fun t : ℝ => (((Real.log t) ^ (j + 1) * t ^ (-η) : ℝ) : ℂ))
        ((detKernel η j t : ℝ) : ℂ) t :=
    fun t ht => (hasDerivAt_detWeight j (lt_of_lt_of_le hX₁ ht.1)).ofReal_comp
  have hdiff : ∀ t ∈ Set.Icc X₁ X₂,
      DifferentiableAt ℝ (fun t : ℝ => (((Real.log t) ^ (j + 1) * t ^ (-η) : ℝ) : ℂ)) t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hint : MeasureTheory.IntegrableOn
      (deriv (fun t : ℝ => (((Real.log t) ^ (j + 1) * t ^ (-η) : ℝ) : ℂ))) (Set.Icc X₁ X₂) := by
    refine ((continuousOn_detKernel η j hX₁).integrableOn_Icc).congr_fun ?_ measurableSet_Icc
    intro t ht
    exact ((hderiv t ht).deriv).symm
  have habel := sum_mul_eq_sub_sub_integral_mul
    (fun n : ℕ => if n.Prime ∧ X₁ < (n : ℝ) then
      χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I) else 0)
    hX₁.le hX hdiff hint
  rw [sum_Icc_eq_primeWindowSum, sum_Icc_eq_primeWindowSum,
    primeWindowSum_eq_zero_of_le χ τ le_rfl, mul_zero, sub_zero] at habel
  have hcongr : ∫ t in Set.Ioc X₁ X₂,
        deriv (fun t : ℝ => (((Real.log t) ^ (j + 1) * t ^ (-η) : ℝ) : ℂ)) t
          * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime ∧ X₁ < (k : ℝ) then
              χ k * (Real.log k : ℂ) * (k : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I) else 0)
      = ∫ t in Set.Ioc X₁ X₂, (detKernel η j t : ℂ) * primeWindowSum χ τ X₁ t := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv, sum_Icc_eq_primeWindowSum]
  rw [hcongr] at habel
  exact habel
end Abel
section Tail
variable {N : ℕ}
lemma norm_LSeries_sub_window_le (χ : DirichletCharacter ℂ N) (τ : ℝ)
    {η X₁ X₂ : ℝ} (hη0 : 0 < η) (hX₁ : 0 ≤ X₁) (j : ℕ) :
    ‖LSeries (fun n : ℕ => (Real.log n : ℂ) ^ (j + 1)
          * (χ (n : ZMod N) * (vonMangoldt n : ℂ))) (((1 + η : ℝ) : ℂ) + τ * I)
      - ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
        (((Real.log n) ^ (j + 1) * (n : ℝ) ^ (-η) : ℝ) : ℂ)
          * (if n.Prime ∧ X₁ < (n : ℝ) then
              χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I) else 0)‖
      ≤ ∑' n : ℕ, (if n.Prime then 0
            else vonMangoldt n * (Real.log n) ^ (j + 1) * (n : ℝ) ^ (-(1 + η)))
        + ∑' n : ℕ, (if n ≤ ⌊X₁⌋₊ then
            vonMangoldt n * (Real.log n) ^ (j + 1) * (n : ℝ) ^ (-(1 + η)) else 0)
        + ∑' n : ℕ, (if ⌊X₂⌋₊ < n then
            vonMangoldt n * (Real.log n) ^ (j + 1) * (n : ℝ) ^ (-(1 + η)) else 0) := by
  classical
  set s₀ : ℂ := ((1 + η : ℝ) : ℂ) + τ * I with hs₀
  set F : ℕ → ℂ := fun n : ℕ => (Real.log n : ℂ) ^ (j + 1)
    * (χ (n : ZMod N) * (vonMangoldt n : ℂ)) with hF
  set D : ℕ → ℝ := fun n => vonMangoldt n * (Real.log n) ^ (j + 1) * (n : ℝ) ^ (-(1 + η))
    with hD
  set P : Finset ℕ := (Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊).filter Nat.Prime with hP
  have hs₀re : s₀.re = 1 + η := by rw [hs₀]; simp
  have hterm : ∀ n, ‖LSeries.term F s₀ n‖ ≤ D n := fun n =>
    norm_term_log_pow_twist_le χ hs₀re (j + 1) n
  have hD0 : ∀ n, 0 ≤ D n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hD]
    · have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      have h1 := Real.rpow_nonneg (Nat.cast_nonneg n) (-(1+η))
      have h2 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      rw [hD]; positivity
  have hDsum : Summable D := summable_vonMangoldt_log_pow_rpow hη0 (j + 1)
  have hFsum : Summable (LSeries.term F s₀) := hDsum.of_norm_bounded hterm
  have hwin : ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
        (((Real.log n) ^ (j + 1) * (n : ℝ) ^ (-η) : ℝ) : ℂ)
          * (if n.Prime ∧ X₁ < (n : ℝ) then
              χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I) else 0)
      = ∑ n ∈ P, LSeries.term F s₀ n := by
    rw [hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hX₁n : X₁ < n := (Nat.floor_lt hX₁).mp hn.1
    by_cases hp : n.Prime
    · rw [if_pos ⟨hp, hX₁n⟩, if_pos hp]
      have hn0 : n ≠ 0 := hp.ne_zero
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      rw [LSeries.term_of_ne_zero hn0, hF]
      simp only
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hc : (((n : ℝ) ^ (-η) : ℝ) : ℂ) = (n : ℂ) ^ (-(η : ℂ)) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; ring_nf
      have hmul : (n : ℂ) ^ (-(η : ℂ)) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I)
          = ((n : ℂ) ^ s₀)⁻¹ := by
        rw [← Complex.cpow_add _ _ hnC, ← Complex.cpow_neg]
        congr 1
        rw [hs₀]; push_cast; ring
      push_cast
      rw [hc, div_eq_mul_inv, ← hmul]
      ring
    · rw [if_neg (fun h => hp h.1), if_neg hp, mul_zero]
  rw [hwin]
  have hPsum : Summable (fun n => if n ∈ P then LSeries.term F s₀ n else 0) :=
    summable_of_ne_finset_zero (s := P) fun n hn => if_neg hn
  have hPeq : ∑ n ∈ P, LSeries.term F s₀ n = ∑' n, (if n ∈ P then LSeries.term F s₀ n else 0) := by
    rw [tsum_eq_sum (s := P) fun n hn => if_neg hn]
    exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm
  rw [hPeq, LSeries, ← hFsum.tsum_sub hPsum]
  have hdiff : ∀ n, LSeries.term F s₀ n - (if n ∈ P then LSeries.term F s₀ n else 0)
      = (if n ∈ P then 0 else LSeries.term F s₀ n) := by
    intro n; split_ifs <;> simp
  simp_rw [hdiff]
  set m₁ : ℕ → ℝ := fun n => if n.Prime then 0 else D n with hm₁
  set m₂ : ℕ → ℝ := fun n => if n ≤ ⌊X₁⌋₊ then D n else 0 with hm₂
  set m₃ : ℕ → ℝ := fun n => if ⌊X₂⌋₊ < n then D n else 0 with hm₃
  have hm₁0 : ∀ n, 0 ≤ m₁ n := fun n => by simp only [hm₁]; split_ifs <;> [exact le_rfl; exact hD0 n]
  have hm₂0 : ∀ n, 0 ≤ m₂ n := fun n => by simp only [hm₂]; split_ifs <;> [exact hD0 n; exact le_rfl]
  have hm₃0 : ∀ n, 0 ≤ m₃ n := fun n => by simp only [hm₃]; split_ifs <;> [exact hD0 n; exact le_rfl]
  have hm₁D : ∀ n, m₁ n ≤ D n := fun n => by simp only [hm₁]; split_ifs <;> [exact hD0 n; exact le_rfl]
  have hm₂D : ∀ n, m₂ n ≤ D n := fun n => by simp only [hm₂]; split_ifs <;> [exact le_rfl; exact hD0 n]
  have hm₃D : ∀ n, m₃ n ≤ D n := fun n => by simp only [hm₃]; split_ifs <;> [exact le_rfl; exact hD0 n]
  have hm₁s : Summable m₁ := Summable.of_nonneg_of_le hm₁0 hm₁D hDsum
  have hm₂s : Summable m₂ := Summable.of_nonneg_of_le hm₂0 hm₂D hDsum
  have hm₃s : Summable m₃ := Summable.of_nonneg_of_le hm₃0 hm₃D hDsum
  have hpt : ∀ n, ‖(if n ∈ P then 0 else LSeries.term F s₀ n)‖ ≤ m₁ n + m₂ n + m₃ n := by
    intro n
    by_cases hnP : n ∈ P
    · rw [if_pos hnP, norm_zero]
      linarith [hm₁0 n, hm₂0 n, hm₃0 n]
    · rw [if_neg hnP]
      refine le_trans (hterm n) ?_
      rw [hm₁, hm₂, hm₃]
      simp only
      by_cases hp : n.Prime
      · by_cases h1 : n ≤ ⌊X₁⌋₊
        · rw [if_pos hp, if_pos h1]; linarith [hm₃0 n]
        · by_cases h2 : ⌊X₂⌋₊ < n
          · rw [if_pos hp, if_neg h1, if_pos h2]; linarith
          · exfalso
            exact hnP (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp⟩)
      · rw [if_neg hp]; linarith [hm₂0 n, hm₃0 n]
  have hnormsum : Summable (fun n => ‖(if n ∈ P then 0 else LSeries.term F s₀ n)‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpt ((hm₁s.add hm₂s).add hm₃s)
  calc ‖∑' n, (if n ∈ P then 0 else LSeries.term F s₀ n)‖
      ≤ ∑' n, ‖(if n ∈ P then 0 else LSeries.term F s₀ n)‖ := norm_tsum_le_tsum_norm hnormsum
    _ ≤ ∑' n, (m₁ n + m₂ n + m₃ n) := hnormsum.tsum_le_tsum hpt ((hm₁s.add hm₂s).add hm₃s)
    _ = ∑' n, m₁ n + ∑' n, m₂ n + ∑' n, m₃ n := by
        rw [(hm₁s.add hm₂s).tsum_add hm₃s, hm₁s.tsum_add hm₂s]
end Tail
section Main
variable {q : ℕ} [NeZero q]
lemma ne_one_of_isPrimitive {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 2 ≤ q) :
    χ ≠ 1 := by
  intro h
  have h1 := hχ
  rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h1
  omega
set_option maxHeartbeats 4000000 in
theorem kderiv_detection {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 2 ≤ q) {W τ η : ℝ}
    (hqW : (q : ℝ) ≤ W) (hτW : |τ| + 2 ≤ W) (_hW : Real.exp 500 ≤ W)
    (hη0 : 0 < η) (hηup : η ≤ 1/5000)
    (hηlow : 1 ≤ 12 * η * Real.log W)
    (hzero : ∃ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 ∧
      dist ρ (1 + τ * Complex.I) ≤ η) :
    1 ≤ η ^ 3 * (Mdet η (Real.log W) : ℝ) *
        Real.exp (6 * (Mdet η (Real.log W) : ℝ)) *
        ∫ u in (Xone η (Real.log W))..(Xtwo η (Real.log W)),
          ‖primeWindowSum χ τ (Xone η (Real.log W)) u‖ ^ 2 / u := by
  classical
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive hχ hq
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log W := ⟨_, rfl⟩
  rw [← hLdef] at hηlow ⊢
  have hηL : 1/12 ≤ η * L := by linarith
  have hL0 : 0 < L := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hη0.le h]
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hτ2 : (2:ℝ) ≤ |τ| + 2 := by linarith [abs_nonneg τ]
  have hW1 : (1:ℝ) ≤ W := le_trans hq1 hqW
  have hlogq : Real.log ((q:ℝ) * (|τ| + 2)) ≤ 2 * L := by
    have h1 : (q:ℝ) * (|τ| + 2) ≤ W * W := mul_le_mul hqW hτW (by linarith) (by linarith)
    have h2 : Real.log ((q:ℝ) * (|τ| + 2)) ≤ Real.log (W * W) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (W * W) = 2 * L := by
      rw [Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith)), hLdef]; ring
    linarith
  have hlogq0 : 0 ≤ Real.log ((q:ℝ) * (|τ| + 2)) := Real.log_nonneg (by nlinarith)
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = Ndet η L := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = Mdet η L := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁def⟩ : ∃ X : ℝ, X = Xone η L := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂def⟩ : ∃ X : ℝ, X = Xtwo η L := ⟨_, rfl⟩
  rw [← hMdef, ← hX₁def, ← hX₂def]
  have hM6 : M = 6 * N := by rw [hMdef, hNdef]; rfl
  have hN6 : (6:ℝ) + 28800000 * η * L ≤ N := by rw [hNdef]; exact le_Ndet_cast η L
  have hNlow : (2400006:ℝ) ≤ N := by linarith
  have hNL : 28800000 * η * L ≤ (N:ℝ) - 6 := by linarith
  have hN41 : (41:ℝ) ≤ N := by linarith
  have hN1 : 1 ≤ N := by
    have : (1:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hN5 : 5 ≤ N := by
    have : (5:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := by omega
  have hMr : (6:ℝ) ≤ M := by
    have : 6 ≤ M := by omega
    exact_mod_cast this
  have hX₁eq : X₁ = Real.exp ((M:ℝ) / (16 * η)) := by rw [hX₁def, Xone, hMdef]
  have hX₂eq : X₂ = Real.exp (16 * (M:ℝ) / η) := by rw [hX₂def, Xtwo, hMdef]
  have hX₁pos : 0 < X₁ := by rw [hX₁eq]; exact Real.exp_pos _
  have hX₂pos : 0 < X₂ := by rw [hX₂eq]; exact Real.exp_pos _
  have hX₁ge1 : 1 ≤ X₁ := by
    rw [hX₁eq]; exact Real.one_le_exp (by positivity)
  have hlogX₁ : Real.log X₁ = (M:ℝ) / (16 * η) := by rw [hX₁eq, Real.log_exp]
  have hlogX₂ : Real.log X₂ = 16 * (M:ℝ) / η := by rw [hX₂eq, Real.log_exp]
  have hX₁X₂ : X₁ ≤ X₂ := by
    rw [hX₁eq, hX₂eq]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) hη0]
    nlinarith
  have hX₂20 : Real.exp 20 ≤ X₂ := by
    rw [hX₂eq]
    refine Real.exp_le_exp.mpr ?_
    rw [le_div_iff₀ hη0]
    nlinarith
  have hmass : ((∑ ρ ∈ (zeroDiskFinset χ τ).filter
      (fun ρ => dist ρ (1 + τ * Complex.I) ≤ 6 * η),
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) ≤ N := by
    have h := sum_ord_smallDisk_le hχ1 τ (w := 6 * η) (by positivity) (by linarith)
    calc _ ≤ 5 + 2400000 * (6 * η) * Real.log ((q:ℝ) * (|τ| + 2)) := h
      _ ≤ 5 + 2400000 * (6 * η) * (2 * L) := by gcongr
      _ ≤ N := by linarith [hN6]
  obtain ⟨k, hk1, hk2, hk3⟩ :=
    exists_turan_index hχ1 τ hη0 (by linarith) hN1 hmass hzero M
  have hcoef : ((N:ℝ) / (8 * Real.exp 1 * ((M:ℝ) + N))) = 1 / (56 * Real.exp 1) := by
    rw [hM6]; push_cast
    have hN0 : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hE0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
    ring
  rw [hcoef] at hk3
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hk1' : 6 * N + 1 ≤ j + 2 := by omega
  have hk2' : j + 2 ≤ 7 * N := by omega
  have hjM : M ≤ j + 1 := by omega
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ,
    Q = (1 / (56 * Real.exp 1)) ^ N * (1 / (2 * η)) ^ (j + 2) := ⟨_, rfl⟩
  rw [← hQdef] at hk3
  have hQ0 : 0 < Q := by rw [hQdef]; positivity
  have hfac0 : (0:ℝ) < ((j + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfar := budget_far (A := (1/η) * (1/η + 2 + 520000 * Real.log ((q:ℝ) * (|τ| + 2))))
    hη0 hηup hL0.le hNL hN41 hk1' rfl
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcauchy := budget_cauchy (C := 520000 * Real.log ((q:ℝ) * (|τ| + 2)))
    hη0 hηup hL0.le hNL hk1' rfl (by linarith)
  rw [← hQdef] at hfar hcauchy
  have hLS := norm_LSeries_ge_of_turan hχ1 τ hη0 (by linarith) j hk3 hfar hcauchy
  have hB3 := budget_primepow (N := N) hη0 hηup hk1' rfl
  have hB4 := budget_low hη0 hηup hN5 hM6 hk1' rfl
  have hB5 := budget_high (η := η) hη0 hN1 hM6 hk2' rfl
  have hB6 := budget_boundary hη0 hηup hN1 hM6 hk1' hk2' rfl
  rw [← hQdef] at hB3 hB4 hB5 hB6
  have hT1 : ∑' n : ℕ, (if n.Prime then 0
        else vonMangoldt n * (Real.log n) ^ (j + 1) * (n : ℝ) ^ (-(1 + η)))
      ≤ ((j + 1).factorial : ℝ) * (Q / 8) := by
    refine le_trans (tsum_nonprime_log_pow_le hη0 (j + 1)) ?_
    calc 150 * (4 ^ (j + 1) * ((j + 1).factorial : ℝ))
        = ((j + 1).factorial : ℝ) * (150 * 4 ^ (j + 1)) := by ring
      _ ≤ ((j + 1).factorial : ℝ) * (Q / 8) := mul_le_mul_of_nonneg_left hB3 hfac0.le
  have hT2 : ∑' n : ℕ, (if n ≤ ⌊X₁⌋₊ then
        vonMangoldt n * (Real.log n) ^ (j + 1) * (n : ℝ) ^ (-(1 + η)) else 0)
      ≤ ((j + 1).factorial : ℝ) * (Q / 8) := by
    refine le_trans (tsum_low_log_pow_le hη0 (by linarith) hX₁ge1 (j + 1)) ?_
    rw [hlogX₁]
    exact hB4
  have hX₂pow : X₂ ^ (-(η / 2)) = Real.exp (-(8 * (M:ℝ))) := by
    rw [hX₂eq, ← Real.exp_mul]
    congr 1
    field_simp
    ring
  have hT3 : ∑' n : ℕ, (if ⌊X₂⌋₊ < n then
        vonMangoldt n * (Real.log n) ^ (j + 1) * (n : ℝ) ^ (-(1 + η)) else 0)
      ≤ ((j + 1).factorial : ℝ) * (Q / 8) := by
    refine le_trans (tsum_high_log_pow_le hη0 (by linarith) hX₂pos (j + 1)) ?_
    rw [hX₂pow]
    push_cast
    exact hB5
  have hwin := norm_LSeries_sub_window_le χ τ (X₂ := X₂) hη0 hX₁pos.le j
  obtain ⟨Dwin, hDwin⟩ : ∃ z : ℂ, z = ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
      (((Real.log n) ^ (j + 1) * (n : ℝ) ^ (-η) : ℝ) : ℂ)
        * (if n.Prime ∧ X₁ < (n : ℝ) then
            χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I) else 0) :=
    ⟨_, rfl⟩
  obtain ⟨LS, hLSdef⟩ : ∃ z : ℂ, z = LSeries (fun n : ℕ => (Real.log n : ℂ) ^ (j + 1)
      * (χ (n : ZMod q) * (vonMangoldt n : ℂ))) (((1 + η : ℝ) : ℂ) + τ * I) := ⟨_, rfl⟩
  rw [← hDwin, ← hLSdef] at hwin
  rw [← hLSdef] at hLS
  have hDwin_lb : ((j + 1).factorial : ℝ) * (3/8 * Q) ≤ ‖Dwin‖ := by
    have h1 := norm_sub_norm_le LS Dwin
    linarith [hwin, hT1, hT2, hT3, hLS]
  have habel := abel_window χ τ (η := η) hX₁pos hX₁X₂ j
  rw [← hDwin] at habel
  obtain ⟨J, hJdef⟩ : ∃ z : ℂ,
      z = ∫ t in Set.Ioc X₁ X₂, (detKernel η j t : ℂ) * primeWindowSum χ τ X₁ t := ⟨_, rfl⟩
  rw [← hJdef] at habel
  have hbdry : ‖(((Real.log X₂) ^ (j + 1) * X₂ ^ (-η) : ℝ) : ℂ) * primeWindowSum χ τ X₁ X₂‖
      ≤ ((j + 1).factorial : ℝ) * (Q / 8) := by
    have hS := norm_primeWindowSum_le χ τ X₁ hX₂20 (le_refl X₂)
    have hφ0 : 0 ≤ (Real.log X₂) ^ (j + 1) * X₂ ^ (-η) := by
      have : 0 ≤ Real.log X₂ := Real.log_nonneg (by linarith [hX₁ge1])
      have := Real.rpow_nonneg hX₂pos.le (-η)
      positivity
    have he : Real.exp (16 * (M:ℝ) / η) ^ (-η) = Real.exp (-(16 * (M:ℝ))) := by
      rw [← Real.exp_mul]; congr 1; field_simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ0]
    calc (Real.log X₂) ^ (j + 1) * X₂ ^ (-η) * ‖primeWindowSum χ τ X₁ X₂‖
        ≤ (Real.log X₂) ^ (j + 1) * X₂ ^ (-η) * (Real.exp 1 * (Real.log X₂ + 2)) :=
          mul_le_mul_of_nonneg_left hS hφ0
      _ = (16 * (M:ℝ) / η) ^ (j + 1) * Real.exp (-(16 * (M:ℝ)))
            * (Real.exp 1 * (16 * (M:ℝ) / η + 2)) := by
          rw [hlogX₂, hX₂eq, he]
      _ ≤ ((j + 1).factorial : ℝ) * (Q / 8) := hB6
  have hJ_lb : ((j + 1).factorial : ℝ) * (1/4 * Q) ≤ ‖J‖ := by
    have h1 : Dwin = (((Real.log X₂) ^ (j + 1) * X₂ ^ (-η) : ℝ) : ℂ)
        * primeWindowSum χ τ X₁ X₂ - J := habel
    have h2 : ‖Dwin‖ ≤ ‖(((Real.log X₂) ^ (j + 1) * X₂ ^ (-η) : ℝ) : ℂ)
        * primeWindowSum χ τ X₁ X₂‖ + ‖J‖ := by
      rw [h1]; exact norm_sub_le _ _
    linarith [hDwin_lb, hbdry]
  obtain ⟨C₇, hC₇def⟩ : ∃ c : ℝ, c = 17 * ((j : ℝ) + 1) * (j.factorial : ℝ) / η ^ j := ⟨_, rfl⟩
  have hC₇0 : 0 < C₇ := by rw [hC₇def]; positivity
  obtain ⟨G, hGdef⟩ : ∃ g : ℝ, g = ((j + 1).factorial : ℝ) * Q / (4 * C₇) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hGdef]; positivity
  have hGC : G * C₇ = ((j + 1).factorial : ℝ) * (1/4 * Q) := by
    rw [hGdef]; field_simp
  have hK0 : 0 < 16 * (M:ℝ) / η := by positivity
  have hKlog : Real.log X₂ - Real.log X₁ ≤ 16 * (M:ℝ) / η := by
    rw [hlogX₁, hlogX₂]
    have : 0 ≤ (M:ℝ) / (16 * η) := by positivity
    linarith
  have hSb : ∀ u ∈ Set.Icc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ≤ Real.exp 1 * (Real.log X₂ + 2) :=
    fun u hu => norm_primeWindowSum_le χ τ X₁ hX₂20 hu.2
  have hψ : ∀ u ∈ Set.Icc X₁ X₂, |detKernel η j u| * u ≤ C₇ := by
    intro u hu
    rw [hC₇def]
    have hu1 : 1 ≤ u := le_trans hX₁ge1 hu.1
    have hlogu : η * Real.log u ≤ 16 * M := by
      have h1 : Real.log u ≤ Real.log X₂ := Real.log_le_log (by linarith) hu.2
      rw [hlogX₂] at h1
      have h2 : η * Real.log u ≤ η * (16 * (M:ℝ) / η) := mul_le_mul_of_nonneg_left h1 hη0.le
      have h3 : η * (16 * (M:ℝ) / η) = 16 * M := by field_simp
      linarith
    exact abs_detKernel_mul_le hη0 hjM hu1 hlogu
  have hJ' : J = ∫ t in X₁..X₂, (detKernel η j t : ℂ) * primeWindowSum χ τ X₁ t := by
    rw [hJdef, intervalIntegral.integral_of_le hX₁X₂]
  have hlow : G * C₇ ≤ ‖∫ t in X₁..X₂, (detKernel η j t : ℂ) * primeWindowSum χ τ X₁ t‖ := by
    rw [hGC, ← hJ']; exact hJ_lb
  have hI := integral_normSq_div_ge (S := fun u => primeWindowSum χ τ X₁ u)
    (ψ := detKernel η j) hX₁pos hX₁X₂ (measurable_primeWindowSum χ τ X₁) hSb hψ hC₇0
    hKlog hK0 hG0 hlow
  have hGeq : G = Q * η ^ j / 68 := by
    rw [hGdef, hC₇def, Nat.factorial_succ]
    push_cast
    have hη : η ^ j ≠ 0 := by positivity
    have hj1 : ((j:ℝ) + 1) ≠ 0 := by positivity
    have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hB7 := budget_endgame (η := η) (N := N) (M := M) (k := j + 2) (j := j) hη0
    (by linarith) hM6 hk2' rfl
  rw [← hQdef, ← hGeq] at hB7
  have hI' : η * G ^ 2 / (16 * (M:ℝ)) ≤ ∫ u in X₁..X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    have : η * G ^ 2 / (16 * (M:ℝ)) = G ^ 2 / (16 * (M:ℝ) / η) := by
      field_simp
    rw [this]
    exact hI
  calc (1:ℝ) ≤ η ^ 3 * (M:ℝ) * Real.exp (6 * (M:ℝ)) * (η * G ^ 2 / (16 * (M:ℝ))) := hB7
    _ ≤ η ^ 3 * (M:ℝ) * Real.exp (6 * (M:ℝ))
          * ∫ u in X₁..X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u :=
        mul_le_mul_of_nonneg_left hI' (by positivity)
end Main
end
end Carmichael
end
section
namespace Carmichael
namespace MeanValue
open Complex MeasureTheory Finset intervalIntegral Filter
open scoped Real ComplexConjugate FourierTransform Classical
noncomputable def tri (β x : ℝ) : ℝ := max 0 (1 - |x| / β)
noncomputable def fejer (β : ℝ) : ℝ → ℝ := fun t =>
  if t = 0 then β else Real.sin (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2)
lemma tri_eq_zero {β x : ℝ} (hβ : 0 < β) (h : β ≤ |x|) : tri β x = 0 := by
  have h1 : (1 : ℝ) ≤ |x| / β := (one_le_div hβ).2 h
  exact max_eq_left (by linarith)
lemma tri_neg (β x : ℝ) : tri β (-x) = tri β x := by simp [tri]
lemma continuous_tri (β : ℝ) : Continuous (tri β) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const β))
lemma hasCompactSupport_triC {β : ℝ} (hβ : 0 < β) :
    HasCompactSupport fun x => ((tri β x : ℝ) : ℂ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -β) (b := β)) fun x hx => ?_
  rcases le_or_gt β |x| with h | h
  · rw [tri_eq_zero hβ h, Complex.ofReal_zero]
  · exact absurd (Set.mem_Icc.2 ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩) hx
lemma integrable_triC {β : ℝ} (hβ : 0 < β) : Integrable fun x => ((tri β x : ℝ) : ℂ) :=
  (Complex.continuous_ofReal.comp (continuous_tri β)).integrable_of_hasCompactSupport
    (hasCompactSupport_triC hβ)
lemma fejer_nonneg {β : ℝ} (hβ : 0 < β) (t : ℝ) : 0 ≤ fejer β t := by
  unfold fejer
  split_ifs with h
  · exact hβ.le
  · exact div_nonneg (sq_nonneg _) (by positivity)
lemma fejer_le {β : ℝ} (hβ : 0 < β) (t : ℝ) : fejer β t ≤ β := by
  unfold fejer
  split_ifs with h
  · exact le_rfl
  · have ht2 : (0 : ℝ) < t ^ 2 := pow_two_pos_of_ne_zero h
    have hden : (0 : ℝ) < π ^ 2 * β * t ^ 2 :=
      mul_pos (mul_pos (by positivity) hβ) ht2
    have h1 : Real.sin (π * β * t) ^ 2 ≤ (π * β * t) ^ 2 := by
      rw [← sq_abs (Real.sin (π * β * t)), ← sq_abs (π * β * t)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc Real.sin (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2)
        ≤ (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2) := by gcongr
      _ = β := by field_simp
lemma fejer_measurable (β : ℝ) : Measurable (fejer β) := by
  unfold fejer
  refine Measurable.ite ?_ measurable_const ?_
  · simp only [Set.ofPred_eq_eq_singleton]
    exact measurableSet_singleton (0 : ℝ)
  · fun_prop
lemma fejer_integrable {β : ℝ} (hβ : 0 < β) : Integrable (fejer β) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (β + 1 / (π ^ 2 * β)))
    (fejer_measurable β).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg hβ t)]
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have key : fejer β t * (1 + t ^ 2) ≤ β + 1 / (π ^ 2 * β) := by
    rcases eq_or_ne t 0 with rfl | ht
    · have h0 : (0 : ℝ) < 1 / (π ^ 2 * β) := by positivity
      have hf0 : fejer β 0 = β := if_pos rfl
      rw [hf0]
      nlinarith
    · have h2 : fejer β t ≤ β := fejer_le hβ t
      have h3 : fejer β t * t ^ 2 ≤ 1 / (π ^ 2 * β) := by
        unfold fejer
        rw [if_neg ht]
        have ht2 : (0 : ℝ) < t ^ 2 := pow_two_pos_of_ne_zero ht
        have heq : Real.sin (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2) * t ^ 2
            = Real.sin (π * β * t) ^ 2 / (π ^ 2 * β) := by
          field_simp
        rw [heq]
        gcongr
        exact Real.sin_sq_le_one _
      calc fejer β t * (1 + t ^ 2) = fejer β t + fejer β t * t ^ 2 := by ring
        _ ≤ β + 1 / (π ^ 2 * β) := add_le_add h2 h3
  calc fejer β t = fejer β t * (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by field_simp
    _ ≤ (β + 1 / (π ^ 2 * β)) * (1 + t ^ 2)⁻¹ := by
        exact mul_le_mul_of_nonneg_right key (by positivity)
lemma fejer_lower {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : |t| ≤ 1 / (4 * β)) :
    3 / 4 * β ≤ fejer β t := by
  unfold fejer
  split_ifs with h
  · linarith
  · set u := π * β * t with hu
    have hu0 : u ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hβ.ne') h
    have huabs : |u| ≤ π / 4 := by
      rw [hu, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hβ]
      calc π * β * |t| ≤ π * β * (1 / (4 * β)) := by
            exact mul_le_mul_of_nonneg_left ht (by positivity)
        _ = π / 4 := by field_simp
    have hv0 : 0 < |u| := abs_pos.2 hu0
    have hsin := Real.sin_gt_sub_cube hv0
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hπ0 : 0 < π := Real.pi_pos
    have hlow : 0 < 1 - |u| ^ 2 / 6 := by nlinarith
    have hbase : 0 ≤ |u| * (1 - |u| ^ 2 / 6) := mul_nonneg hv0.le hlow.le
    have hs1 : |u| * (1 - |u| ^ 2 / 6) ≤ Real.sin |u| := by nlinarith
    have hs2 : (|u| * (1 - |u| ^ 2 / 6)) ^ 2 ≤ Real.sin |u| ^ 2 := by
      exact pow_le_pow_left₀ hbase hs1 2
    have hsq : Real.sin u ^ 2 = Real.sin |u| ^ 2 := by
      rcases abs_choice u with h' | h'
      · rw [h']
      · rw [h', Real.sin_neg]; ring
    have hden : π ^ 2 * β * t ^ 2 = u ^ 2 / β := by
      rw [hu]; field_simp
    rw [hden, hsq]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < u ^ 2 / β)]
    have hueq : |u| ^ 2 = u ^ 2 := sq_abs u
    have hs_le : |u| ^ 2 ≤ 0.63 := by nlinarith [huabs, hpi, abs_nonneg u]
    have hbr : 0 ≤ 1 / 4 - |u| ^ 2 / 3 + (|u| ^ 2) ^ 2 / 36 := by
      nlinarith [hs_le, sq_nonneg (|u| ^ 2)]
    have hkey2 : 3 / 4 * |u| ^ 2 ≤ (|u| * (1 - |u| ^ 2 / 6)) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (|u| : ℝ)) hbr]
    have hfin : 3 / 4 * u ^ 2 ≤ Real.sin |u| ^ 2 := by nlinarith [hkey2, hs2]
    calc 3 / 4 * β * (u ^ 2 / β) = 3 / 4 * u ^ 2 := by field_simp
      _ ≤ Real.sin |u| ^ 2 := hfin
lemma tri_cos_integral {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    (∫ x in (0 : ℝ)..β, (1 - x / β) * (2 * Real.cos (c * x)))
      = if c = 0 then β else 2 * (1 - Real.cos (c * β)) / (c ^ 2 * β) := by
  split_ifs with hc
  · subst hc
    simp only [zero_mul, Real.cos_zero, mul_one]
    have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 2 * y - y ^ 2 / β) ((1 - x / β) * 2) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / β) (2 * x / β) x := by
        have := (hasDerivAt_pow 2 x).div_const β
        simpa using this
      have h3 := h1.sub h2
      have h4 : (1 - x / β) * 2 = 2 - 2 * x / β := by ring
      rw [h4]
      exact h3
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (((continuous_const.sub (continuous_id.div_const β)).mul continuous_const).intervalIntegrable _ _)]
    field_simp
    ring
  · have hF : ∀ x : ℝ, HasDerivAt
        (fun y : ℝ => (1 - y / β) * (2 / c * Real.sin (c * y)) - 2 / (c ^ 2 * β) * Real.cos (c * y))
        ((1 - x / β) * (2 * Real.cos (c * x))) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 1 - y / β) (-(1 / β)) x := by
        simpa using ((hasDerivAt_id x).div_const β).const_sub 1
      have hcx : HasDerivAt (fun y : ℝ => c * y) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have h2 : HasDerivAt (fun y : ℝ => 2 / c * Real.sin (c * y)) (2 / c * (Real.cos (c * x) * c)) x :=
        hcx.sin.const_mul (2 / c)
      have h3 : HasDerivAt (fun y : ℝ => 2 / (c ^ 2 * β) * Real.cos (c * y))
          (2 / (c ^ 2 * β) * (-Real.sin (c * x) * c)) x :=
        hcx.cos.const_mul (2 / (c ^ 2 * β))
      have h4 := (h1.mul h2).sub h3
      have h5 : (1 - x / β) * (2 * Real.cos (c * x))
          = -(1 / β) * (2 / c * Real.sin (c * x))
              + (1 - x / β) * (2 / c * (Real.cos (c * x) * c))
            - 2 / (c ^ 2 * β) * (-Real.sin (c * x) * c) := by
        field_simp
        ring
      rw [h5]
      exact h4
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (((continuous_const.sub (continuous_id.div_const β)).mul
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
    have hβ' : β ≠ 0 := hβ.ne'
    have hc' : c ≠ 0 := hc
    simp only [mul_zero, Real.sin_zero, Real.cos_zero]
    field_simp
    ring
lemma fourier_triC {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    𝓕 (fun x : ℝ => ((tri β x : ℝ) : ℂ)) t = ((fejer β t : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hzero : ∀ x : ℝ, x ∉ Set.Ioc (-β) β →
      Complex.exp ((-2 * π * x * t : ℝ) * Complex.I) * ((tri β x : ℝ) : ℂ) = 0 := by
    intro x hx
    rcases le_or_gt β |x| with h | h
    · rw [tri_eq_zero hβ h, Complex.ofReal_zero, mul_zero]
    · exact absurd (Set.mem_Ioc.2 ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩) hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [← integral_of_le (by linarith : -β ≤ β)]
  have hGcont : Continuous fun v : ℝ =>
      Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ) := by
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (continuous_tri β))
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  rw [← integral_add_adjacent_intervals (a := -β) (b := 0) (c := β)
    (hGcont.intervalIntegrable _ _) (hGcont.intervalIntegrable _ _)]
  have hneg : (∫ v in (-β)..(0 : ℝ),
      Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ))
      = ∫ v in (0 : ℝ)..β,
        Complex.exp ((-2 * π * (-v) * t : ℝ) * Complex.I) * ((tri β (-v) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_comp_neg
      (fun v => Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ))]
    norm_num
  have hGneg : Continuous fun v : ℝ =>
      Complex.exp ((-2 * π * -v * t : ℝ) * Complex.I) * ((tri β (-v) : ℝ) : ℂ) :=
    hGcont.comp continuous_neg
  rw [hneg, ← integral_add (hGneg.intervalIntegrable _ _) (hGcont.intervalIntegrable _ _)]
  have hcomb : Set.EqOn
      (fun v : ℝ => Complex.exp ((-2 * π * (-v) * t : ℝ) * Complex.I) * ((tri β (-v) : ℝ) : ℂ)
        + Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ))
      (fun v : ℝ => ((tri β v * (2 * Real.cos (2 * π * t * v)) : ℝ) : ℂ))
      (Set.uIcc 0 β) := by
    intro v _
    simp only [tri_neg]
    have h2c : Complex.exp ((2 * π * t * v : ℝ) * Complex.I)
        + Complex.exp ((-(2 * π * t * v) : ℝ) * Complex.I)
        = ((2 * Real.cos (2 * π * t * v) : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.two_cos]
    have e1 : ((-2 * π * -v * t : ℝ) : ℂ) = ((2 * π * t * v : ℝ) : ℂ) := by
      push_cast; ring
    have e2 : ((-2 * π * v * t : ℝ) : ℂ) = ((-(2 * π * t * v) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2, mul_comm _ ((tri β v : ℝ) : ℂ), mul_comm _ ((tri β v : ℝ) : ℂ), ← mul_add, h2c]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hcomb, intervalIntegral.integral_ofReal,
    Complex.ofReal_inj]
  have hEq : Set.EqOn (fun x : ℝ => tri β x * (2 * Real.cos (2 * π * t * x)))
      (fun x : ℝ => (1 - x / β) * (2 * Real.cos ((2 * π * t) * x))) (Set.uIcc 0 β) := by
    intro x hx
    rw [Set.uIcc_of_le hβ.le] at hx
    have h1 : tri β x = 1 - x / β := by
      unfold tri
      rw [abs_of_nonneg hx.1]
      exact max_eq_right (by
        have : x / β ≤ 1 := (div_le_one hβ).2 hx.2
        linarith)
    simp only [h1]
  rw [intervalIntegral.integral_congr hEq, tri_cos_integral hβ (2 * π * t)]
  unfold fejer
  rcases eq_or_ne t 0 with rfl | ht
  · rw [if_pos (by ring), if_pos rfl]
  · have hne : 2 * π * t ≠ 0 :=
      mul_ne_zero (by positivity : (0 : ℝ) < 2 * π).ne' ht
    rw [if_neg hne, if_neg ht]
    have hcos : Real.cos (2 * π * t * β) = 1 - 2 * Real.sin (π * t * β) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (π * t * β)
      calc Real.cos (2 * π * t * β) = Real.cos (2 * (π * t * β)) := by ring_nf
        _ = 1 - 2 * Real.sin (π * t * β) ^ 2 := h
    rw [hcos]
    have hsin : Real.sin (π * β * t) = Real.sin (π * t * β) := by ring_nf
    rw [hsin]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
lemma integral_fejer_mul_exp {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    (∫ t : ℝ, ((fejer β t : ℝ) : ℂ) * Complex.exp ((θ * t : ℝ) * Complex.I))
      = ((tri β (θ / (2 * π)) : ℝ) : ℂ) := by
  have hf : Integrable fun x : ℝ => ((tri β x : ℝ) : ℂ) := integrable_triC hβ
  have hFf : 𝓕 (fun x : ℝ => ((tri β x : ℝ) : ℂ)) = fun v : ℝ => ((fejer β v : ℝ) : ℂ) :=
    funext fun v => fourier_triC hβ v
  have hf2 : Integrable (𝓕 fun x : ℝ => ((tri β x : ℝ) : ℂ)) := by
    rw [hFf]; exact (fejer_integrable hβ).ofReal
  have hcont : ContinuousAt (fun x : ℝ => ((tri β x : ℝ) : ℂ)) (θ / (2 * π)) :=
    (Complex.continuous_ofReal.comp (continuous_tri β)).continuousAt
  have h3 := hf.fourierInv_fourier_eq hf2 hcont
  rw [Real.fourierInv_eq_fourier_neg, hFf, Real.fourier_real_eq_integral_exp_smul] at h3
  rw [← h3]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hreal : -2 * π * v * -(θ / (2 * π)) = θ * v := by
    field_simp
  simp only [smul_eq_mul]
  rw [hreal]
  exact mul_comm _ _
lemma exp_mul_conj_exp (x y t : ℝ) :
    Complex.exp ((x * t : ℝ) * Complex.I) * conj (Complex.exp ((y * t : ℝ) * Complex.I))
      = Complex.exp (((x - y) * t : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
lemma kernel_mvt {ι : Type*} (T : ℝ) (hT : 2 ≤ T) (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) :
    (∫ t in (-T)..T, ‖∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I)‖ ^ 2)
      ≤ 6 * T * (∑ i ∈ s, ∑ j ∈ s,
          c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)).re := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hβ : (0 : ℝ) < 1 / (4 * T) := by positivity
  set S : ℝ → ℂ := fun t => ∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I) with hS
  have hScont : Continuous S := by
    rw [hS]
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  set B : ℝ := ∑ i ∈ s, ‖c i‖ with hB
  have hSb : ∀ t, ‖S t‖ ≤ B := by
    intro t
    rw [hS, hB]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hKexp : ∀ θ : ℝ, Integrable fun t : ℝ =>
      ((fejer (1 / (4 * T)) t : ℝ) : ℂ) * Complex.exp ((θ * t : ℝ) * Complex.I) := by
    intro θ
    refine Integrable.mono' (fejer_integrable hβ) ?_ (Eventually.of_forall fun t => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
      · exact Complex.measurable_ofReal.comp (fejer_measurable _)
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).measurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg hβ t)]
  have hKu : Integrable fun t : ℝ => fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := by
    refine Integrable.mono' ((fejer_integrable hβ).const_mul (B ^ 2)) ?_
      (Eventually.of_forall fun t => ?_)
    · exact ((fejer_measurable _).mul ((hScont.norm.pow 2).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fejer_nonneg hβ t) (by positivity))]
      have h1 : ‖S t‖ ^ 2 ≤ B ^ 2 := by
        have h2 := hSb t
        nlinarith [norm_nonneg (S t)]
      calc fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 ≤ fejer (1 / (4 * T)) t * B ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (fejer_nonneg hβ t)
        _ = B ^ 2 * fejer (1 / (4 * T)) t := by ring
  have hstep12 : (∫ t in (-T)..T, ‖S t‖ ^ 2)
      ≤ (16 * T / 3) * ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := by
    have hmono : (∫ t in (-T)..T, ‖S t‖ ^ 2)
        ≤ ∫ t in (-T)..T, (16 * T / 3) * (fejer (1 / (4 * T)) t * ‖S t‖ ^ 2) := by
      refine integral_mono_on (by linarith) ((hScont.norm.pow 2).intervalIntegrable _ _)
        (hKu.const_mul _).intervalIntegrable fun x hx => ?_
      have hxT : |x| ≤ 1 / (4 * (1 / (4 * T))) := by
        have h1 : |x| ≤ T := abs_le.2 ⟨hx.1, hx.2⟩
        have h2 : 1 / (4 * (1 / (4 * T))) = T := by field_simp
        linarith [h2 ▸ h1]
      have hlow := fejer_lower hβ hxT
      have h0 : (0 : ℝ) ≤ ‖S x‖ ^ 2 := by positivity
      have hone : (16 * T / 3) * (3 / 4 * (1 / (4 * T))) = 1 := by
        field_simp
        norm_num
      calc ‖S x‖ ^ 2 = ((16 * T / 3) * (3 / 4 * (1 / (4 * T)))) * ‖S x‖ ^ 2 := by
            rw [hone, one_mul]
        _ ≤ (16 * T / 3) * (fejer (1 / (4 * T)) x * ‖S x‖ ^ 2) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlow h0) (by positivity)
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [integral_of_le (by linarith : -T ≤ T)]
    exact setIntegral_le_integral hKu
      (Eventually.of_forall fun t => mul_nonneg (fejer_nonneg hβ t) (by positivity))
  have hstep3 : (∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2)
      = (∑ i ∈ s, ∑ j ∈ s,
          c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)).re := by
    have hpt : ∀ t : ℝ, ((fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 : ℝ) : ℂ)
        = ∑ p ∈ s ×ˢ s, (c p.1 * conj (c p.2)) *
            (((fejer (1 / (4 * T)) t : ℝ) : ℂ) *
              Complex.exp (((lam p.1 - lam p.2) * t : ℝ) * Complex.I)) := by
      intro t
      have h1 : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * conj (S t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, h1]
      conv_lhs => rw [hS]
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul]
      have h2 : (c p.1 * Complex.exp ((lam p.1 * t : ℝ) * Complex.I)) *
          (conj (c p.2) * conj (Complex.exp ((lam p.2 * t : ℝ) * Complex.I)))
          = (c p.1 * conj (c p.2)) *
            (Complex.exp ((lam p.1 * t : ℝ) * Complex.I) *
              conj (Complex.exp ((lam p.2 * t : ℝ) * Complex.I))) := by ring
      rw [h2, exp_mul_conj_exp]
      ring
    have hC : (∫ t : ℝ, ((fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 : ℝ) : ℂ))
        = ∑ i ∈ s, ∑ j ∈ s,
            c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ) := by
      calc (∫ t : ℝ, ((fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 : ℝ) : ℂ))
          = ∫ t : ℝ, ∑ p ∈ s ×ˢ s, (c p.1 * conj (c p.2)) *
              (((fejer (1 / (4 * T)) t : ℝ) : ℂ) *
                Complex.exp (((lam p.1 - lam p.2) * t : ℝ) * Complex.I)) :=
            integral_congr_ae (Eventually.of_forall hpt)
        _ = ∑ p ∈ s ×ˢ s, ∫ t : ℝ, (c p.1 * conj (c p.2)) *
              (((fejer (1 / (4 * T)) t : ℝ) : ℂ) *
                Complex.exp (((lam p.1 - lam p.2) * t : ℝ) * Complex.I)) :=
            integral_finsetSum _ fun p _ => (hKexp _).const_mul _
        _ = ∑ p ∈ s ×ˢ s, (c p.1 * conj (c p.2)) *
              ((tri (1 / (4 * T)) ((lam p.1 - lam p.2) / (2 * π)) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [MeasureTheory.integral_const_mul, integral_fejer_mul_exp hβ]
        _ = ∑ i ∈ s, ∑ j ∈ s,
              c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ) :=
            Finset.sum_product' s s fun i j =>
              c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)
    have h4 := congrArg Complex.re hC
    rwa [integral_complex_ofReal] at h4
  have hnn : (0 : ℝ) ≤ ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 :=
    integral_nonneg fun t => mul_nonneg (fejer_nonneg hβ t) (by positivity)
  calc (∫ t in (-T)..T, ‖S t‖ ^ 2)
      ≤ (16 * T / 3) * ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := hstep12
    _ ≤ 6 * T * ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := by nlinarith
    _ = 6 * T * (∑ i ∈ s, ∑ j ∈ s,
          c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)).re := by
        rw [hstep3]
lemma conj_char_eq_inv {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {y : ZMod d}
    (hy : IsUnit y) : conj (χ y) = χ y⁻¹ := by
  have h1 : χ y * χ y⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit y hy, map_one]
  have hnorm : ‖χ y‖ = 1 := by
    have h2 := χ.unit_norm_eq_one hy.unit
    rwa [IsUnit.unit_spec] at h2
  rw [← Complex.inv_eq_conj hnorm]
  exact (eq_inv_of_mul_eq_one_right h1).symm
lemma sum_char_mul_conj {d : ℕ} [NeZero d] (x y : ZMod d) :
    (∑ χ : DirichletCharacter ℂ d, χ x * conj (χ y))
      = if x = y ∧ IsUnit y then ((d.totient : ℕ) : ℂ) else 0 := by
  by_cases hy : IsUnit y
  · have h1 : ∀ χ : DirichletCharacter ℂ d, χ x * conj (χ y) = χ y⁻¹ * χ x := fun χ => by
      rw [conj_char_eq_inv χ hy, mul_comm]
    rw [Finset.sum_congr rfl fun χ _ => h1 χ,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
    by_cases hxy : x = y
    · rw [if_pos hxy.symm, if_pos ⟨hxy, hy⟩]
    · rw [if_neg (fun h => hxy h.symm), if_neg (fun h => hxy h.1)]
  · rw [if_neg (fun h => hy h.2)]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hy, map_zero, mul_zero]
lemma hasDerivAt_exp_mul_I (lam t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp ((lam * u : ℝ) * Complex.I))
      (((lam : ℂ) * Complex.I) * Complex.exp ((lam * t : ℝ) * Complex.I)) t := by
  have h2 : (fun u : ℝ => ((lam * u : ℝ) : ℂ) * Complex.I)
      = fun u : ℝ => ((lam : ℂ) * Complex.I) * ((u : ℝ) : ℂ) := by
    funext u; push_cast; ring
  have h1 : HasDerivAt (fun u : ℝ => ((lam * u : ℝ) : ℂ) * Complex.I)
      ((lam : ℂ) * Complex.I) t := by
    rw [h2]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((lam : ℂ) * Complex.I)
  have h3 := h1.cexp
  convert h3 using 1
  ring
end MeanValue
end Carmichael
end
section
namespace Carmichael
open Finset
lemma totient_prod_primes (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    Nat.totient (∏ p ∈ t, p) = ∏ p ∈ t, (p - 1) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    have hq : q.Prime := ht q (mem_insert_self q s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => ht p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hs p hp)).mpr (by rintro rfl; exact hqs hp)
    rw [prod_insert hqs, prod_insert hqs, Nat.totient_mul hcop, Nat.totient_prime hq, ih hs]
lemma totient_prod_primes_real (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    ((Nat.totient (∏ p ∈ t, p) : ℕ) : ℝ) = ∏ p ∈ t, ((p : ℝ) - 1) := by
  rw [totient_prod_primes t ht, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp => by
    rw [Nat.cast_sub (ht p hp).one_lt.le, Nat.cast_one]
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega
variable (s : SelbergSieve)
end
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega
lemma geom_sum_range_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, x ^ k ≤ (1 - x)⁻¹ := by
  have hne : x ≠ 1 := ne_of_lt h1
  have hpos : 0 < 1 - x := by linarith
  rw [geom_sum_eq hne, show (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) by
    rw [div_eq_div_iff (by linarith) hpos.ne']; ring]
  rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  have := pow_nonneg h0 n
  linarith
lemma geom_sum_Icc_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, x ^ k ≤ x * (1 - x)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hins : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h00 : (0 : ℕ) ∉ Icc 1 n := by simp
  have hb := geom_sum_range_le h0 h1 (n + 1)
  rw [hins, sum_insert h00, pow_zero] at hb
  have heq : x * (1 - x)⁻¹ = (1 - x)⁻¹ - 1 := by
    field_simp
    ring
  rw [heq]
  linarith
lemma comp_mult_map_prod {α : Type*} (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfm : ∀ a b : ℕ, f (a * b) = f a * f b) (s : Finset α) (g : α → ℕ) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hf1
  | cons a s ha ih => rw [prod_cons, prod_cons, hfm, ih]
lemma sum_le_prod_sum_pow (Q : Finset ℕ) (K : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hf1 : f 1 = 1) (hfm : ∀ a b : ℕ, f (a * b) = f a * f b)
    (A : Finset ℕ) (hA0 : ∀ n ∈ A, n ≠ 0) (hAQ : ∀ n ∈ A, n.primeFactors ⊆ Q)
    (hAK : ∀ n ∈ A, ∀ p ∈ Q, n.factorization p ∈ K) :
    ∑ n ∈ A, f n ≤ ∏ p ∈ Q, ∑ k ∈ K, f (p ^ k) := by
  classical
  rw [Finset.prod_sum]
  have hrepr : ∀ n ∈ A, n = ∏ p ∈ Q, p ^ n.factorization p := by
    intro n hn
    have h1 : (n.factorization.prod fun p k => p ^ k) = n :=
      Nat.prod_factorization_pow_eq_self (hA0 n hn)
    rw [Finsupp.prod, Nat.support_factorization] at h1
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := h1.symm
      _ = ∏ p ∈ Q, p ^ n.factorization p := by
          apply Finset.prod_subset (hAQ n hn)
          intro p _ hp
          rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
          rw [hp, pow_zero]
  have hval : ∀ n ∈ A,
      f n = ∏ x ∈ Q.attach, f (x.1 ^ n.factorization x.1) := by
    intro n hn
    conv_lhs => rw [hrepr n hn]
    rw [comp_mult_map_prod f hf1 hfm,
      ← Finset.prod_attach Q (fun p => f (p ^ n.factorization p))]
  calc ∑ n ∈ A, f n
      = ∑ n ∈ A, ∏ x ∈ Q.attach,
          f (x.1 ^ (fun p (_ : p ∈ Q) => n.factorization p) x.1 x.2) :=
        sum_congr rfl fun n hn => hval n hn
    _ = ∑ e ∈ A.image (fun n => fun p (_ : p ∈ Q) => n.factorization p),
          ∏ x ∈ Q.attach, f (x.1 ^ e x.1 x.2) := by
        rw [Finset.sum_image]
        intro n₁ h₁ n₂ h₂ he
        apply Nat.eq_of_factorization_eq (hA0 _ h₁) (hA0 _ h₂)
        intro p
        by_cases hp : p ∈ Q
        · exact congrFun (congrFun he p) hp
        · have hz : ∀ n₀, n₀ ∈ A → n₀.factorization p = 0 := by
            intro n₀ h₀
            by_contra hc
            exact hp (hAQ _ h₀ (by
              rw [← Nat.support_factorization]
              exact Finsupp.mem_support_iff.mpr hc))
          rw [hz _ h₁, hz _ h₂]
    _ ≤ ∑ e ∈ Q.pi (fun _ => K), ∏ x ∈ Q.attach, f (x.1 ^ e x.1 x.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · rw [Finset.image_subset_iff]
          intro n hn
          rw [Finset.mem_pi]
          intro p hp
          exact hAK n hn p hp
        · intro e _ _
          exact Finset.prod_nonneg fun x _ => hf0 _
lemma prod_one_sub_inv_primeFactors {K : ℕ} (hK : K ≠ 0) :
    ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹) = (Nat.totient K : ℝ) / K := by
  have hprime : ∀ p ∈ K.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hppos : ∀ p ∈ K.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    exact_mod_cast (hprime p hp).pos
  have hsubcast : ((∏ p ∈ K.primeFactors, (p - 1) : ℕ) : ℝ)
      = ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (hprime p hp).one_lt.le, Nat.cast_one]
  have hcast : (Nat.totient K : ℝ) * ∏ p ∈ K.primeFactors, (p : ℝ)
      = (K : ℝ) * ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors K)
    simp only [Nat.cast_mul] at h
    rw [hsubcast] at h
    rw [Nat.cast_prod] at h
    exact h
  have hprodpos : (0 : ℝ) < ∏ p ∈ K.primeFactors, (p : ℝ) :=
    Finset.prod_pos hppos
  have hstep : ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹)
      = (∏ p ∈ K.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ K.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h0 : (p : ℝ) ≠ 0 := (hppos p hp).ne'
    field_simp
  have hK0 : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hK
  rw [hstep, div_eq_div_iff hprodpos.ne' hK0.ne']
  linarith [hcast]
variable {m z t : ℕ}
def radd (j : ℕ) : ℕ := ∏ p ∈ j.primeFactors, p
lemma radd_dvd_self (j : ℕ) : radd j ∣ j := Nat.prod_primeFactors_dvd j
lemma primeFactors_radd (j : ℕ) : (radd j).primeFactors = j.primeFactors :=
  Nat.primeFactors_prod_primeFactors j
lemma factorization_prod_pow_apply (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ Q, p ^ e p).factorization q = if q ∈ Q then e q else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hQ p hp).ne_zero),
    Finset.sum_apply']
  have hstep : ∀ p ∈ Q, ((p ^ e p).factorization) q = if p = q then e p else 0 := by
    intro p hp
    rw [(hQ p hp).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' Q q e]
end
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega
def smoothPartM (K n : ℕ) : ℕ := ∏ p ∈ K.primeFactors, p ^ n.factorization p
lemma smoothPartM_ne_zero (K n : ℕ) : smoothPartM K n ≠ 0 := by
  rw [smoothPartM]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
lemma smoothPartM_dvd (K : ℕ) {n : ℕ} (hn : n ≠ 0) : smoothPartM K n ∣ n := by
  have hQ : ∀ p ∈ K.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  rw [← Nat.factorization_le_iff_dvd (smoothPartM_ne_zero K n) hn, Finsupp.le_def]
  intro q
  rw [smoothPartM, factorization_prod_pow_apply _ hQ]
  split_ifs
  · exact le_refl _
  · exact Nat.zero_le _
lemma smoothPartM_primeFactors_subset (K n : ℕ) :
    (smoothPartM K n).primeFactors ⊆ K.primeFactors := by
  intro q hq
  have h0 : (smoothPartM K n).factorization q ≠ 0 := by
    rw [← Nat.support_factorization] at hq
    exact Finsupp.mem_support_iff.mp hq
  rw [smoothPartM, factorization_prod_pow_apply _
    (fun p hp => Nat.prime_of_mem_primeFactors hp)] at h0
  by_contra hc
  rw [if_neg hc] at h0
  exact h0 rfl
lemma coprime_div_smoothPartM {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (n / smoothPartM K n) K := by
  have hQ : ∀ p ∈ K.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hdvd := smoothPartM_dvd K hn
  have hb0 : n / smoothPartM K n ≠ 0 := by
    have h1 : smoothPartM K n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have h2 := Nat.div_pos h1 (Nat.pos_of_ne_zero (smoothPartM_ne_zero K n))
    omega
  apply Nat.coprime_of_dvd
  intro k hk hkdvd hkK
  have hkQ : k ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkK, hK⟩
  have hfact : (n / smoothPartM K n).factorization k = 0 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, smoothPartM,
      factorization_prod_pow_apply _ hQ, if_pos hkQ]
    omega
  have := hk.factorization_pos_of_dvd hb0 hkdvd
  omega
def coprimeSetM (K w : ℕ) : Finset ℕ :=
  (Icc 1 w).filter (fun i => Nat.Coprime i K)
lemma mem_coprimeSetM {K w i : ℕ} :
    i ∈ coprimeSetM K w ↔ (1 ≤ i ∧ i ≤ w) ∧ Nat.Coprime i K := by
  rw [coprimeSetM, mem_filter, mem_Icc]
variable {m z y : ℕ}
end
end Carmichael
end
section
namespace Carmichael
namespace LargeSieve
open Complex MeasureTheory Finset intervalIntegral DirichletCharacter
open scoped Real ComplexConjugate Classical
noncomputable def primChars (f : ℕ) : Finset (DirichletCharacter ℂ f) :=
  if h : f = 0 then ∅ else
    haveI : NeZero f := ⟨h⟩
    (Finset.univ.filter (fun ψ : DirichletCharacter ℂ f => ψ.IsPrimitive))
lemma mem_primChars {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} :
    ψ ∈ primChars f ↔ ψ.IsPrimitive := by
  rw [primChars, dif_neg (NeZero.ne f)]
  simp
lemma norm_sq_eq_mul_conj_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
  simp
lemma sum_units_eq {q : ℕ} [NeZero q] (F : ZMod q → ℂ)
    (hF : ∀ x : ZMod q, ¬IsUnit x → F x = 0) :
    ∑ x : ZMod q, F x = ∑ u : (ZMod q)ˣ, F u := by
  rw [← Finset.sum_filter_of_ne (p := fun x : ZMod q => IsUnit x)
    (fun x _ h => by by_contra hu; exact h (hF x hu))]
  refine Finset.sum_nbij' (fun x => if h : IsUnit x then h.unit else 1)
    (fun u => (u : ZMod q)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_univ _
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact u.isUnit
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [dif_pos hx, IsUnit.unit_spec]
  · intro u hu
    rw [dif_pos u.isUnit]
    ext
    rw [IsUnit.unit_spec]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [dif_pos hx, IsUnit.unit_spec]
lemma sum_char_mul_conj_self {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, χ x * conj (χ x) = (q.totient : ℂ) := by
  rw [sum_units_eq (fun x => χ x * conj (χ x))
    (fun x hx => by rw [χ.map_nonunit hx]; simp)]
  have h1 : ∀ u : (ZMod q)ˣ, χ u * conj (χ u) = 1 := by
    intro u
    have h2 := χ.unit_norm_eq_one u
    rw [Complex.mul_conj]
    have h3 : Complex.normSq (χ u) = 1 := by
      rw [Complex.normSq_eq_norm_sq, h2]; norm_num
    rw [h3]
    simp
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_univ, ZMod.card_units_eq_totient]
lemma sum_norm_sq_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ x : ZMod q, ‖χ x‖ ^ 2 = q.totient := by
  have h1 := congrArg Complex.re (sum_char_mul_conj_self χ)
  rw [Complex.re_sum] at h1
  calc ∑ x : ZMod q, ‖χ x‖ ^ 2
      = ∑ x : ZMod q, (χ x * conj (χ x)).re :=
        Finset.sum_congr rfl fun x _ => norm_sq_eq_mul_conj_re _
    _ = ((q.totient : ℂ) : ℂ).re := h1
    _ = q.totient := by norm_cast
lemma norm_sq_gaussSum_primitive {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hψ : ψ.IsPrimitive) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 = q := by
  set e : AddChar (ZMod q) ℂ := ZMod.stdAddChar with he
  set τ : ℂ := gaussSum ψ e with hτ
  have hkey : ∑ a : ZMod q, ‖gaussSum ψ (e.mulShift a)‖ ^ 2
      = (q : ℝ) * q.totient := by
    have hC : ∑ a : ZMod q, gaussSum ψ (e.mulShift a) * conj (gaussSum ψ (e.mulShift a))
        = (q : ℂ) * q.totient := by
      have hexp : ∀ a : ZMod q,
          gaussSum ψ (e.mulShift a) * conj (gaussSum ψ (e.mulShift a))
            = ∑ b : ZMod q, ∑ c : ZMod q, ψ b * conj (ψ c) * e (a * (b - c)) := by
        intro a
        rw [gaussSum, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul]
        have h1 : e.mulShift a b * conj (e.mulShift a c) = e (a * (b - c)) := by
          rw [AddChar.mulShift_apply, AddChar.mulShift_apply, ← AddChar.map_neg_eq_conj,
            ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
        calc ψ b * e.mulShift a b * (conj (ψ c) * conj (e.mulShift a c))
            = ψ b * conj (ψ c) * (e.mulShift a b * conj (e.mulShift a c)) := by ring
          _ = ψ b * conj (ψ c) * e (a * (b - c)) := by rw [h1]
      rw [Finset.sum_congr rfl fun a _ => hexp a, Finset.sum_comm]
      have hswap : ∀ b : ZMod q,
          ∑ a : ZMod q, ∑ c : ZMod q, ψ b * conj (ψ c) * e (a * (b - c))
            = ∑ c : ZMod q, ψ b * conj (ψ c) * ∑ a : ZMod q, e (a * (b - c)) := by
        intro b
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun b _ => hswap b]
      have hdiag : ∀ b : ZMod q, ∑ c : ZMod q, ψ b * conj (ψ c) * ∑ a : ZMod q, e (a * (b - c))
          = ψ b * conj (ψ b) * q := by
        intro b
        rw [Finset.sum_eq_single b]
        · rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
          rw [sub_self, if_pos rfl, ZMod.card]
        · intro c _ hc
          rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
            if_neg (sub_ne_zero.mpr (Ne.symm hc))]
          simp
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      rw [Finset.sum_congr rfl fun b _ => hdiag b, ← Finset.sum_mul,
        sum_char_mul_conj_self ψ]
      ring
    have hre := congrArg Complex.re hC
    rw [Complex.re_sum] at hre
    calc ∑ a : ZMod q, ‖gaussSum ψ (e.mulShift a)‖ ^ 2
        = ∑ a : ZMod q, (gaussSum ψ (e.mulShift a) * conj (gaussSum ψ (e.mulShift a))).re :=
          Finset.sum_congr rfl fun a _ => norm_sq_eq_mul_conj_re _
      _ = ((q : ℂ) * q.totient).re := hre
      _ = (q : ℝ) * q.totient := by
          norm_cast
  have hinv : ∀ a : ZMod q, ‖gaussSum ψ (e.mulShift a)‖ ^ 2 = ‖ψ⁻¹ a‖ ^ 2 * ‖τ‖ ^ 2 := by
    intro a
    rw [gaussSum_mulShift_of_isPrimitive e hψ a, norm_mul, mul_pow]
  have hsum : ∑ a : ZMod q, ‖gaussSum ψ (e.mulShift a)‖ ^ 2
      = (q.totient : ℝ) * ‖τ‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun a _ => hinv a, ← Finset.sum_mul, sum_norm_sq_char ψ⁻¹]
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast q.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h5 : (q.totient : ℝ) * ‖τ‖ ^ 2 = (q.totient : ℝ) * q := by
    rw [← hsum, hkey]
    ring
  exact mul_left_cancel₀ hφ.ne' h5
lemma addChar_zmod_ext {n : ℕ} [NeZero n] {e₁ e₂ : AddChar (ZMod n) ℂ}
    (h : e₁ 1 = e₂ 1) : e₁ = e₂ := by
  ext x
  have hx : (x.val : ℕ) • (1 : ZMod n) = x := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [← hx, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, h]
lemma stdAddChar_crt {u v : ℕ} [NeZero u] [NeZero v] [NeZero (u * v)]
    (huv : Nat.Coprime u v) :
    ∃ (A : (ZMod u)ˣ) (B : (ZMod v)ˣ), ∀ x : ZMod (u * v),
      ZMod.stdAddChar x
        = ZMod.stdAddChar ((A : ZMod u) * ZMod.castHom (dvd_mul_right u v) (ZMod u) x)
          * ZMod.stdAddChar ((B : ZMod v) * ZMod.castHom (dvd_mul_left v u) (ZMod v) x) := by
  set A : (ZMod u)ˣ := (ZMod.unitOfCoprime v huv.symm)⁻¹ with hA
  set B : (ZMod v)ˣ := (ZMod.unitOfCoprime u huv)⁻¹ with hB
  refine ⟨A, B, ?_⟩
  have hAv : (A : ZMod u) * (v : ZMod u) = 1 := by
    rw [hA, ← ZMod.coe_unitOfCoprime v huv.symm, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  have hBu : (B : ZMod v) * (u : ZMod v) = 1 := by
    rw [hB, ← ZMod.coe_unitOfCoprime u huv, ← Units.val_mul, inv_mul_cancel,
      Units.val_one]
  set E₁ : AddChar (ZMod (u * v)) ℂ := ZMod.stdAddChar with hE₁
  set Eu : AddChar (ZMod (u * v)) ℂ :=
    (ZMod.stdAddChar.mulShift (A : ZMod u)).compAddMonoidHom
      (ZMod.castHom (dvd_mul_right u v) (ZMod u)).toAddMonoidHom with hEu
  set Ev : AddChar (ZMod (u * v)) ℂ :=
    (ZMod.stdAddChar.mulShift (B : ZMod v)).compAddMonoidHom
      (ZMod.castHom (dvd_mul_left v u) (ZMod v)).toAddMonoidHom with hEv
  suffices hmain : E₁ = Eu * Ev by
    intro x
    have := congrFun (congrArg (fun e : AddChar (ZMod (u * v)) ℂ => (e : ZMod (u * v) → ℂ)) hmain) x
    simpa [hE₁, hEu, hEv, AddChar.mul_apply, AddChar.compAddMonoidHom_apply,
      AddChar.mulShift_apply] using this
  refine addChar_zmod_ext ?_
  set na : ℕ := (A : ZMod u).val with hna
  set nb : ℕ := (B : ZMod v).val with hnb
  have hcong : ((na * v + nb * u : ℕ) : ZMod (u * v)) = ((1 : ℕ) : ZMod (u * v)) := by
    apply (ZMod.chineseRemainder huv).injective
    rw [map_natCast, map_natCast]
    apply Prod.ext
    · rw [Prod.fst_natCast, Prod.fst_natCast]
      push_cast
      rw [ZMod.natCast_self]
      rw [show ((na : ZMod u)) = (A : ZMod u) by rw [hna, ZMod.natCast_zmod_val]]
      rw [hAv]
      norm_num
    · rw [Prod.snd_natCast, Prod.snd_natCast]
      push_cast
      rw [ZMod.natCast_self]
      rw [show ((nb : ZMod v)) = (B : ZMod v) by rw [hnb, ZMod.natCast_zmod_val]]
      rw [hBu]
      norm_num
  have hmodeq : (na * v + nb * u) ≡ 1 [MOD u * v] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcong
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (1 : ℤ) - ((na : ℤ) * v + nb * u) = (u * v) * k := by
    have h1 := (Nat.modEq_iff_dvd (n := u * v)).mp hmodeq
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, ?_⟩
    push_cast at hk ⊢
    linarith
  have hu0 : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
  have hv0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  have hlhs : E₁ (1 : ZMod (u * v)) = Complex.exp (2 * π * Complex.I * 1 / (u * v : ℕ)) := by
    rw [hE₁, show (1 : ZMod (u * v)) = ((1 : ℤ) : ZMod (u * v)) by norm_cast,
      ZMod.stdAddChar_coe]
    norm_num
  have hEu1 : Eu (1 : ZMod (u * v)) = Complex.exp (2 * π * Complex.I * na / u) := by
    rw [hEu, AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply]
    have h2 : (ZMod.castHom (dvd_mul_right u v) (ZMod u)).toAddMonoidHom (1 : ZMod (u * v))
        = 1 := by
      simp
    rw [h2, mul_one, show ((A : ZMod u)) = ((na : ℤ) : ZMod u) by
      rw [hna]; push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
    norm_num
  have hEv1 : Ev (1 : ZMod (u * v)) = Complex.exp (2 * π * Complex.I * nb / v) := by
    rw [hEv, AddChar.compAddMonoidHom_apply, AddChar.mulShift_apply]
    have h2 : (ZMod.castHom (dvd_mul_left v u) (ZMod v)).toAddMonoidHom (1 : ZMod (u * v))
        = 1 := by
      simp
    rw [h2, mul_one, show ((B : ZMod v)) = ((nb : ℤ) : ZMod v) by
      rw [hnb]; push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe]
    norm_num
  rw [hlhs, AddChar.mul_apply, hEu1, hEv1, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  have huv0 : ((u : ℂ) * v) ≠ 0 := mul_ne_zero hu0 hv0
  have hkC : ((na : ℂ) * v + nb * u) + k * (u * v) = 1 := by
    have h2 : ((1 : ℤ) - ((na : ℤ) * v + nb * u) : ℂ) = (((u * v) * k : ℤ) : ℂ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at h2
    linear_combination -h2
  have hexpand : 2 * π * Complex.I * (na : ℂ) / u + 2 * π * Complex.I * nb / v
        + k * (2 * π * Complex.I)
      = 2 * π * Complex.I * ((((na : ℂ) * v + nb * u) + k * (u * v)) / (u * v)) := by
    field_simp
  rw [hexpand, hkC]
  push_cast
  ring
section CRT
variable {u v : ℕ}
lemma crt_fst (huv : Nat.Coprime u v) (x : ZMod (u * v)) :
    (ZMod.chineseRemainder huv x).1 = ZMod.castHom (dvd_mul_right u v) (ZMod u) x := by
  have h : (RingHom.fst (ZMod u) (ZMod v)).comp
        ((ZMod.chineseRemainder huv : ZMod (u * v) ≃+* ZMod u × ZMod v) :
          ZMod (u * v) →+* ZMod u × ZMod v)
      = ZMod.castHom (dvd_mul_right u v) (ZMod u) := RingHom.ext_zmod _ _
  exact congrFun (congrArg (fun f : ZMod (u * v) →+* ZMod u => (f : ZMod (u * v) → ZMod u)) h) x
lemma crt_snd (huv : Nat.Coprime u v) (x : ZMod (u * v)) :
    (ZMod.chineseRemainder huv x).2 = ZMod.castHom (dvd_mul_left v u) (ZMod v) x := by
  have h : (RingHom.snd (ZMod u) (ZMod v)).comp
        ((ZMod.chineseRemainder huv : ZMod (u * v) ≃+* ZMod u × ZMod v) :
          ZMod (u * v) →+* ZMod u × ZMod v)
      = ZMod.castHom (dvd_mul_left v u) (ZMod v) := RingHom.ext_zmod _ _
  exact congrFun (congrArg (fun f : ZMod (u * v) →+* ZMod v => (f : ZMod (u * v) → ZMod v)) h) x
lemma isUnit_iff_casts (huv : Nat.Coprime u v) (x : ZMod (u * v)) :
    IsUnit x ↔ IsUnit (ZMod.castHom (dvd_mul_right u v) (ZMod u) x)
      ∧ IsUnit (ZMod.castHom (dvd_mul_left v u) (ZMod v) x) := by
  constructor
  · intro hx
    exact ⟨hx.map _, hx.map _⟩
  · rintro ⟨h1, h2⟩
    have h3 : IsUnit (ZMod.chineseRemainder huv x) := by
      rw [Prod.isUnit_iff, crt_fst huv x, crt_snd huv x]
      exact ⟨h1, h2⟩
    have h4 := h3.map (ZMod.chineseRemainder huv).symm.toRingHom
    simpa using h4
lemma changeLevel_mul_apply (huv : Nat.Coprime u v)
    (χ₁ : DirichletCharacter ℂ u) (χ₂ : DirichletCharacter ℂ v)
    (x : ZMod (u * v)) :
    (changeLevel (dvd_mul_right u v) χ₁ * changeLevel (dvd_mul_left v u) χ₂) x
      = χ₁ (ZMod.castHom (dvd_mul_right u v) (ZMod u) x)
        * χ₂ (ZMod.castHom (dvd_mul_left v u) (ZMod v) x) := by
  by_cases hx : IsUnit x
  · have hspec : (hx.unit : ZMod (u * v)) = x := hx.unit_spec
    rw [MulChar.mul_apply]
    congr 1
    · conv_lhs => rw [← hspec]
      rw [changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right u v) hx.unit, hspec,
        ZMod.castHom_apply]
    · conv_lhs => rw [← hspec]
      rw [changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left v u) hx.unit, hspec,
        ZMod.castHom_apply]
  · rw [MulChar.map_nonunit _ hx]
    rcases (not_and_or.mp (fun h => hx ((isUnit_iff_casts huv x).mpr h))) with h | h
    · rw [MulChar.map_nonunit χ₁ h, zero_mul]
    · rw [MulChar.map_nonunit χ₂ h, mul_zero]
lemma gaussSum_crt [NeZero u] [NeZero v] [NeZero (u * v)] (huv : Nat.Coprime u v)
    (χ₁ : DirichletCharacter ℂ u) (χ₂ : DirichletCharacter ℂ v) :
    ∃ (A : (ZMod u)ˣ) (B : (ZMod v)ˣ),
      gaussSum (changeLevel (dvd_mul_right u v) χ₁ * changeLevel (dvd_mul_left v u) χ₂)
          ZMod.stdAddChar
        = gaussSum χ₁ (ZMod.stdAddChar.mulShift (A : ZMod u))
          * gaussSum χ₂ (ZMod.stdAddChar.mulShift (B : ZMod v)) := by
  obtain ⟨A, B, hAB⟩ := stdAddChar_crt (u := u) (v := v) huv
  refine ⟨A, B, ?_⟩
  set cu := ZMod.castHom (dvd_mul_right u v) (ZMod u) with hcu
  set cv := ZMod.castHom (dvd_mul_left v u) (ZMod v) with hcv
  have hterm : ∀ x : ZMod (u * v),
      (changeLevel (dvd_mul_right u v) χ₁ * changeLevel (dvd_mul_left v u) χ₂) x
          * ZMod.stdAddChar x
        = (χ₁ (cu x) * ZMod.stdAddChar ((A : ZMod u) * cu x))
          * (χ₂ (cv x) * ZMod.stdAddChar ((B : ZMod v) * cv x)) := by
    intro x
    rw [changeLevel_mul_apply huv, hAB x]
    ring
  rw [gaussSum, Finset.sum_congr rfl fun x _ => hterm x]
  calc ∑ x : ZMod (u * v),
        (χ₁ (cu x) * ZMod.stdAddChar ((A : ZMod u) * cu x))
          * (χ₂ (cv x) * ZMod.stdAddChar ((B : ZMod v) * cv x))
      = ∑ y : ZMod u × ZMod v,
          (χ₁ y.1 * ZMod.stdAddChar ((A : ZMod u) * y.1))
            * (χ₂ y.2 * ZMod.stdAddChar ((B : ZMod v) * y.2)) := by
        refine Fintype.sum_bijective _ (ZMod.chineseRemainder huv).bijective _ _ fun x => ?_
        rw [crt_fst huv x, crt_snd huv x]
    _ = (∑ y₁ : ZMod u, χ₁ y₁ * ZMod.stdAddChar ((A : ZMod u) * y₁))
          * (∑ y₂ : ZMod v, χ₂ y₂ * ZMod.stdAddChar ((B : ZMod v) * y₂)) := by
        rw [Finset.sum_mul_sum]
        exact Fintype.sum_prod_type _
    _ = gaussSum χ₁ (ZMod.stdAddChar.mulShift (A : ZMod u))
          * gaussSum χ₂ (ZMod.stdAddChar.mulShift (B : ZMod v)) := by
        rw [gaussSum, gaussSum]
        congr 1
end CRT
lemma norm_gaussSum_one_squarefree :
    ∀ r : ℕ, ∀ [NeZero r], Squarefree r →
      ‖gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar‖ = 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro _ hsf
    have hr0 : r ≠ 0 := NeZero.ne r
    rcases eq_or_ne r 1 with rfl | hr1
    · have h1 : gaussSum (1 : DirichletCharacter ℂ 1) ZMod.stdAddChar = 1 := by
        rw [gaussSum, Fintype.sum_eq_single (0 : ZMod 1)
          (fun x hx => absurd (Subsingleton.elim x 0) hx)]
        rw [MulChar.one_apply (isUnit_of_subsingleton _), AddChar.map_zero_eq_one, one_mul]
      rw [h1, norm_one]
    ·
      obtain ⟨p, m, hp, hm0, rfl⟩ :
          ∃ p m, p.Prime ∧ m ≠ 0 ∧ r = p * m := by
        refine ⟨r.minFac, r / r.minFac, Nat.minFac_prime hr1, ?_, ?_⟩
        · intro h
          have := (Nat.mul_div_cancel' r.minFac_dvd).symm
          rw [h, mul_zero] at this
          exact hr0 this
        · exact (Nat.mul_div_cancel' r.minFac_dvd).symm
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero m := ⟨hm0⟩
      have hmdvd : m ∣ p * m := ⟨p, mul_comm p m⟩
      have hpm : ¬ p ∣ m := by
        intro hdvd
        obtain ⟨c, hc⟩ := hdvd
        have h2 : p * p ∣ p * m := ⟨c, by rw [hc]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p h2))
      have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpm
      have hsfm : Squarefree m := hsf.squarefree_of_dvd hmdvd
      have hmlt : m < p * m := by
        have h2 : 2 ≤ p := hp.two_le
        have h3 : 0 < m := Nat.pos_of_ne_zero hm0
        nlinarith
      have h1 : (1 : DirichletCharacter ℂ (p * m))
          = changeLevel (dvd_mul_right p m) (1 : DirichletCharacter ℂ p)
            * changeLevel (dvd_mul_left m p) (1 : DirichletCharacter ℂ m) := by
        rw [changeLevel_one, changeLevel_one, one_mul]
      obtain ⟨A, B, hAB⟩ := gaussSum_crt hcop
        (1 : DirichletCharacter ℂ p) (1 : DirichletCharacter ℂ m)
      have hshiftA : gaussSum (1 : DirichletCharacter ℂ p)
            (ZMod.stdAddChar.mulShift (A : ZMod p))
          = gaussSum (1 : DirichletCharacter ℂ p) ZMod.stdAddChar := by
        rw [gaussSum_mulShift_eq, inv_one, MulChar.one_apply_coe, one_mul]
      have hshiftB : gaussSum (1 : DirichletCharacter ℂ m)
            (ZMod.stdAddChar.mulShift (B : ZMod m))
          = gaussSum (1 : DirichletCharacter ℂ m) ZMod.stdAddChar := by
        rw [gaussSum_mulShift_eq, inv_one, MulChar.one_apply_coe, one_mul]
      have := Fact.mk hp
      have hne : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
        intro h
        have h2 : ZMod.stdAddChar (1 : ZMod p) = ZMod.stdAddChar (0 : ZMod p) := by
          rw [h, AddChar.one_apply, AddChar.one_apply]
        exact one_ne_zero (ZMod.injective_stdAddChar h2)
      have hprime : ‖gaussSum (1 : DirichletCharacter ℂ p) ZMod.stdAddChar‖ = 1 := by
        rw [show gaussSum (1 : DirichletCharacter ℂ p) ZMod.stdAddChar
            = gaussSum (1 : MulChar (ZMod p) ℂ) ZMod.stdAddChar from rfl,
          gaussSum_one_left hne, norm_neg, norm_one]
      rw [h1, hAB, norm_mul, hshiftA, hshiftB, hprime, one_mul]
      exact ih m hmlt hsfm
lemma norm_sq_gaussSum_changeLevel {f r : ℕ} [NeZero f] [NeZero r] [NeZero (r * f)]
    (hr : Squarefree r) (hrf : Nat.Coprime r f)
    {ψ : DirichletCharacter ℂ f} (hψ : ψ.IsPrimitive) :
    ‖gaussSum (changeLevel (dvd_mul_left f r) ψ) ZMod.stdAddChar‖ ^ 2 = f := by
  have h1 : changeLevel (dvd_mul_left f r) ψ
      = changeLevel (dvd_mul_right r f) (1 : DirichletCharacter ℂ r)
        * changeLevel (dvd_mul_left f r) ψ := by
    rw [changeLevel_one, one_mul]
  rw [h1]
  obtain ⟨A, B, hAB⟩ := gaussSum_crt hrf (1 : DirichletCharacter ℂ r) ψ
  rw [hAB, norm_mul, mul_pow]
  have hA : ‖gaussSum (1 : DirichletCharacter ℂ r)
      (ZMod.stdAddChar.mulShift (A : ZMod r))‖ = 1 := by
    rw [gaussSum_mulShift_eq, inv_one, MulChar.one_apply_coe, one_mul]
    exact norm_gaussSum_one_squarefree r hr
  have hB : ‖gaussSum ψ (ZMod.stdAddChar.mulShift (B : ZMod f))‖ ^ 2 = f := by
    rw [gaussSum_mulShift_eq, norm_mul, mul_pow]
    have h2 : ‖ψ⁻¹ (B : ZMod f)‖ = 1 := (ψ⁻¹).unit_norm_eq_one B
    rw [h2, one_pow, one_mul]
    exact norm_sq_gaussSum_primitive hψ
  rw [hA, hB, one_pow, one_mul]
lemma char_twisted_sum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s' : Finset κ) (c : κ → ℂ) (nn : κ → ℕ)
    (hcop : ∀ i ∈ s', IsUnit ((nn i : ZMod q))) :
    ∑ u : (ZMod q)ˣ, χ u *
        (∑ i ∈ s', c i * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q)))
      = gaussSum χ ZMod.stdAddChar * ∑ i ∈ s', c i * χ⁻¹ ((nn i : ZMod q)) := by
  have hswap : ∑ u : (ZMod q)ˣ, χ u *
        (∑ i ∈ s', c i * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q)))
      = ∑ i ∈ s', c i *
          ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q)) := by
    calc ∑ u : (ZMod q)ˣ, χ u *
          (∑ i ∈ s', c i * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q)))
        = ∑ u : (ZMod q)ˣ, ∑ i ∈ s',
            c i * (χ u * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q))) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ s', ∑ u : (ZMod q)ˣ,
            c i * (χ u * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q))) :=
          Finset.sum_comm
      _ = ∑ i ∈ s', c i *
            ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  rw [hswap]
  have hinner : ∀ i ∈ s',
      ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q))
        = χ⁻¹ ((nn i : ZMod q)) * gaussSum χ ZMod.stdAddChar := by
    intro i hi
    have h1 : ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q))
        = ∑ x : ZMod q, χ x * ZMod.stdAddChar ((nn i : ZMod q) * x) :=
      (sum_units_eq (fun x => χ x * ZMod.stdAddChar ((nn i : ZMod q) * x))
        (fun x hx => by rw [χ.map_nonunit hx, zero_mul])).symm
    have h2 : ∑ x : ZMod q, χ x * ZMod.stdAddChar ((nn i : ZMod q) * x)
        = gaussSum χ (ZMod.stdAddChar.mulShift ((nn i : ZMod q))) := rfl
    have hu := hcop i hi
    have h3 : gaussSum χ (ZMod.stdAddChar.mulShift ((nn i : ZMod q)))
        = χ⁻¹ ((nn i : ZMod q)) * gaussSum χ ZMod.stdAddChar := by
      have h4 := gaussSum_mulShift_eq χ ZMod.stdAddChar hu.unit
      rw [IsUnit.unit_spec] at h4
      exact h4
    rw [h1, h2, h3]
  have hfinal : ∑ i ∈ s', c i *
        ∑ u : (ZMod q)ˣ, χ u * ZMod.stdAddChar ((nn i : ZMod q) * (u : ZMod q))
      = ∑ i ∈ s', c i * (χ⁻¹ ((nn i : ZMod q)) * gaussSum χ ZMod.stdAddChar) :=
    Finset.sum_congr rfl fun i hi => by rw [hinner i hi]
  rw [hfinal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma parseval_units {q : ℕ} [NeZero q] (G : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * G u‖ ^ 2
      = q.totient * ∑ u : (ZMod q)ˣ, ‖G u‖ ^ 2 := by
  have hchar : ∀ u v : (ZMod q)ˣ,
      ∑ χ : DirichletCharacter ℂ q, (G u * conj (G v)) * (χ u * conj (χ v))
        = (G u * conj (G v)) * (if u = v then (q.totient : ℂ) else 0) := by
    intro u v
    rw [← Finset.mul_sum]
    have h := Carmichael.MeanValue.sum_char_mul_conj ((u : ZMod q)) ((v : ZMod q))
    rw [show (∑ χ : DirichletCharacter ℂ q, χ u * conj (χ v))
        = (if ((u : ZMod q) = (v : ZMod q) ∧ IsUnit ((v : ZMod q) : ZMod q))
          then ((q.totient : ℕ) : ℂ) else 0) from h]
    congr 1
    by_cases hp : u = v
    · rw [if_pos ⟨by rw [hp], v.isUnit⟩, if_pos hp]
    · rw [if_neg (fun h2 => hp (Units.ext h2.1)), if_neg hp]
  have hC : ∑ χ : DirichletCharacter ℂ q,
        (∑ u : (ZMod q)ˣ, χ u * G u) * conj (∑ v : (ZMod q)ˣ, χ v * G v)
      = (q.totient : ℂ) * ∑ u : (ZMod q)ˣ, G u * conj (G u) := by
    have hexp : ∀ χ : DirichletCharacter ℂ q,
        (∑ u : (ZMod q)ˣ, χ u * G u) * conj (∑ v : (ZMod q)ˣ, χ v * G v)
          = ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
              (G u * conj (G v)) * (χ u * conj (χ v)) := by
      intro χ
      rw [map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [map_mul]; ring
    rw [Finset.sum_congr rfl fun χ _ => hexp χ, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) => Finset.sum_comm]
    rw [Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) => hchar u v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · rw [if_pos rfl]
      ring
    · intro v _ hv
      rw [if_neg (Ne.symm hv), mul_zero]
    · intro hu
      exact absurd (Finset.mem_univ u) hu
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  calc ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * G u‖ ^ 2
      = ∑ χ : DirichletCharacter ℂ q,
          ((∑ u : (ZMod q)ˣ, χ u * G u) * conj (∑ v : (ZMod q)ˣ, χ v * G v)).re :=
        Finset.sum_congr rfl fun χ _ => norm_sq_eq_mul_conj_re _
    _ = ((q.totient : ℂ) * ∑ u : (ZMod q)ˣ, G u * conj (G u)).re := hre
    _ = q.totient * ∑ u : (ZMod q)ˣ, ‖G u‖ ^ 2 := by
        rw [Complex.mul_re]
        have h1 : (∑ u : (ZMod q)ˣ, G u * conj (G u)).im = 0 := by
          rw [Complex.im_sum]
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [Complex.mul_conj]
          simp
        have h2 : (∑ u : (ZMod q)ˣ, G u * conj (G u)).re
            = ∑ u : (ZMod q)ˣ, ‖G u‖ ^ 2 := by
          rw [Complex.re_sum]
          exact Finset.sum_congr rfl fun u _ => (norm_sq_eq_mul_conj_re _).symm
        rw [h1, h2]
        simp
noncomputable def eAt (ν : ℤ) (β : ℝ) : ℂ :=
  Complex.exp (((2 * π * ν) * β : ℝ) * Complex.I)
lemma continuous_eAt (ν : ℤ) : Continuous (eAt ν) := by
  unfold eAt
  fun_prop
lemma hasDerivAt_eAt (ν : ℤ) (β : ℝ) :
    HasDerivAt (eAt ν) ((((2 * π * ν : ℝ) : ℂ) * Complex.I) * eAt ν β) β :=
  MeanValue.hasDerivAt_exp_mul_I (2 * π * ν) β
lemma norm_eAt (ν : ℤ) (β : ℝ) : ‖eAt ν β‖ = 1 := by
  unfold eAt
  exact Complex.norm_exp_ofReal_mul_I _
lemma integral_eAt (ν : ℤ) (c : ℝ) :
    ∫ β in c..(c + 1), eAt ν β = if ν = 0 then 1 else 0 := by
  split_ifs with hν
  · subst hν
    have h1 : ∀ β : ℝ, eAt 0 β = 1 := by
      intro β
      unfold eAt
      norm_num
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℂ)) (fun β _ => h1 β)]
    simp
  · have hνR : (2 * π * (ν : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hν)
    have hc0 : (((2 * π * ν : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hνR) Complex.I_ne_zero
    have hF : ∀ β : ℝ, HasDerivAt (fun t => eAt ν t / (((2 * π * ν : ℝ) : ℂ) * Complex.I))
        (eAt ν β) β := by
      intro β
      have h2 := (hasDerivAt_eAt ν β).div_const (((2 * π * ν : ℝ) : ℂ) * Complex.I)
      have h3 : (((2 * π * ν : ℝ) : ℂ) * Complex.I) * eAt ν β
          / (((2 * π * ν : ℝ) : ℂ) * Complex.I) = eAt ν β := by
        field_simp
      rwa [h3] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun β _ => hF β)
      ((continuous_eAt ν).intervalIntegrable _ _)]
    have hper : eAt ν (c + 1) = eAt ν c := by
      unfold eAt
      rw [show (((2 * π * ν) * (c + 1) : ℝ) : ℂ) * Complex.I
          = ((2 * π * ν) * c : ℝ) * Complex.I + (ν : ℂ) * (2 * π * Complex.I) by
        push_cast; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]
lemma parseval_period {κ : Type*} (s' : Finset κ) (w : κ → ℂ) (ν : κ → ℤ)
    (hinj : ∀ i ∈ s', ∀ j ∈ s', ν i = ν j → i = j) (c : ℝ) :
    ∫ β in c..(c + 1), ‖∑ i ∈ s', w i * eAt (ν i) β‖ ^ 2 = ∑ i ∈ s', ‖w i‖ ^ 2 := by
  have hpt : ∀ β : ℝ, ((‖∑ i ∈ s', w i * eAt (ν i) β‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ s', ∑ j ∈ s', (w i * conj (w j)) * eAt (ν i - ν j) β := by
    intro β
    have h1 : ((‖∑ i ∈ s', w i * eAt (ν i) β‖ ^ 2 : ℝ) : ℂ)
        = (∑ i ∈ s', w i * eAt (ν i) β) * conj (∑ j ∈ s', w j * eAt (ν j) β) := by
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    rw [h1, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    have h2 : eAt (ν i) β * conj (eAt (ν j) β) = eAt (ν i - ν j) β := by
      unfold eAt
      rw [MeanValue.exp_mul_conj_exp]
      congr 2
      push_cast
      ring
    calc w i * eAt (ν i) β * (conj (w j) * conj (eAt (ν j) β))
        = (w i * conj (w j)) * (eAt (ν i) β * conj (eAt (ν j) β)) := by ring
      _ = (w i * conj (w j)) * eAt (ν i - ν j) β := by rw [h2]
  have hint1 : ∀ i j : κ,
      IntervalIntegrable (fun β => (w i * conj (w j)) * eAt (ν i - ν j) β)
        MeasureTheory.volume c (c + 1) :=
    fun i j => ((continuous_eAt _).const_mul _).intervalIntegrable _ _
  have hint2 : ∀ i : κ,
      IntervalIntegrable (fun β => ∑ j ∈ s', (w i * conj (w j)) * eAt (ν i - ν j) β)
        MeasureTheory.volume c (c + 1) :=
    fun i => (continuous_finsetSum _ fun j _ =>
      (continuous_eAt _).const_mul _).intervalIntegrable _ _
  have hC : ∫ β in c..(c + 1), ((‖∑ i ∈ s', w i * eAt (ν i) β‖ ^ 2 : ℝ) : ℂ)
      = ((∑ i ∈ s', ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr (fun β _ => hpt β)]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hint2 i)]
    have hone : ∀ i ∈ s',
        (∫ β in c..(c + 1), ∑ j ∈ s', (w i * conj (w j)) * eAt (ν i - ν j) β)
          = w i * conj (w i) := by
      intro i hi
      rw [intervalIntegral.integral_finsetSum (fun j _ => hint1 i j)]
      have hterm : ∀ j ∈ s', (∫ β in c..(c + 1), (w i * conj (w j)) * eAt (ν i - ν j) β)
          = if j = i then w i * conj (w i) else 0 := by
        intro j hj
        rw [intervalIntegral.integral_const_mul, integral_eAt]
        by_cases hji : j = i
        · subst hji
          rw [if_pos (sub_self (ν j)), if_pos rfl, mul_one]
        · rw [if_neg (fun h : ν i - ν j = 0 => hji (hinj j hj i hi (by omega))),
            if_neg hji, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s' i]
      rw [if_pos hi]
    rw [Finset.sum_congr rfl hone, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h3 : ((∫ β in c..(c + 1), ‖∑ i ∈ s', w i * eAt (ν i) β‖ ^ 2 : ℝ) : ℂ)
      = ((∑ i ∈ s', ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact hC
  exact_mod_cast h3
lemma sobolev_sq_le {f f' : ℝ → ℂ} (hderiv : ∀ β, HasDerivAt f (f' β) β)
    (hf : Continuous f) (hf' : Continuous f') {δ : ℝ} (hδ : 0 < δ) (α : ℝ) :
    ‖f α‖ ^ 2 ≤ (1 / δ) * (∫ β in (α - δ / 2)..(α + δ / 2), ‖f β‖ ^ 2)
      + ∫ β in (α - δ / 2)..(α + δ / 2), 2 * ‖f β‖ * ‖f' β‖ := by
  set g : ℝ → ℝ := fun β => ‖f β‖ ^ 2 with hgdef
  set g' : ℝ → ℝ := fun β => 2 * (f' β * conj (f β)).re with hg'def
  have hgc : Continuous g := (hf.norm.pow 2)
  have hg'c : Continuous g' := by
    have h1 : Continuous fun β => f' β * conj (f β) :=
      hf'.mul (Complex.continuous_conj.comp hf)
    exact (Complex.continuous_re.comp h1).const_mul 2
  have hgderiv : ∀ β, HasDerivAt g (g' β) β := by
    intro β
    have hconj : HasDerivAt (fun t => conj (f t)) (conj (f' β)) β := by
      simpa only [starRingEnd_apply] using (hderiv β).star
    have hprod : HasDerivAt (fun t => f t * conj (f t))
        (f' β * conj (f β) + f β * conj (f' β)) β := (hderiv β).mul hconj
    have hre : HasDerivAt (fun t => (f t * conj (f t)).re)
        ((f' β * conj (f β) + f β * conj (f' β)).re) β :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt β hprod)
    have heq : (fun t => (f t * conj (f t)).re) = g := by
      funext t
      rw [hgdef]
      exact (norm_sq_eq_mul_conj_re (f t)).symm
    have heq2 : (f' β * conj (f β) + f β * conj (f' β)).re = g' β := by
      rw [hg'def]
      have h2 : f β * conj (f' β) = conj (f' β * conj (f β)) := by
        rw [map_mul, Complex.conj_conj]
        ring
      rw [h2, Complex.add_re, Complex.conj_re]
      ring
    rw [← heq, ← heq2]
    exact hre
  have habs : ∀ β, |g' β| ≤ 2 * ‖f β‖ * ‖f' β‖ := by
    intro β
    rw [hg'def]
    have h1 : |(f' β * conj (f β)).re| ≤ ‖f' β * conj (f β)‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_conj] at h1
    rw [abs_mul, abs_two]
    calc 2 * |(f' β * conj (f β)).re| ≤ 2 * (‖f' β‖ * ‖f β‖) := by linarith
      _ = 2 * ‖f β‖ * ‖f' β‖ := by ring
  set a : ℝ := α - δ / 2 with hadef
  set b : ℝ := α + δ / 2 with hbdef
  have hab : a ≤ b := by rw [hadef, hbdef]; linarith
  have hg'int : IntervalIntegrable g' MeasureTheory.volume a b :=
    hg'c.intervalIntegrable _ _
  have hhint : IntervalIntegrable (fun β => 2 * ‖f β‖ * ‖f' β‖) MeasureTheory.volume a b :=
    ((hf.norm.const_mul 2).mul hf'.norm).intervalIntegrable _ _
  have hosc : ∀ β ∈ Set.Icc a b, g α ≤ g β + ∫ t in a..b, 2 * ‖f t‖ * ‖f' t‖ := by
    intro β hβ
    have hαJ : α ∈ Set.Icc a b := by
      constructor <;> [rw [hadef]; rw [hbdef]] <;> linarith
    have hftc : ∫ t in β..α, g' t = g α - g β :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgderiv t)
        (hg'c.intervalIntegrable _ _)
    have hmono : ∫ t in β..α, g' t ≤ ∫ t in a..b, 2 * ‖f t‖ * ‖f' t‖ := by
      have h2 : ∫ t in β..α, g' t ≤ |∫ t in β..α, g' t| := le_abs_self _
      have h3 : |∫ t in β..α, g' t| ≤ abs (∫ t in β..α, |g' t|) := by
        have := intervalIntegral.norm_integral_le_abs_integral_norm
          (f := g') (a := β) (b := α) (μ := MeasureTheory.volume)
        simpa [Real.norm_eq_abs] using this
      have h4 : abs (∫ t in β..α, |g' t|) ≤ ∫ t in a..b, |g' t| := by
        rcases le_total β α with hle | hle
        · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t _ => abs_nonneg _)]
          exact intervalIntegral.integral_mono_interval hβ.1 hle hαJ.2
            (Filter.Eventually.of_forall fun t => abs_nonneg _)
            (hg'c.abs.intervalIntegrable _ _)
        · rw [intervalIntegral.integral_symm α β, abs_neg,
            abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t _ => abs_nonneg _)]
          exact intervalIntegral.integral_mono_interval hαJ.1 hle hβ.2
            (Filter.Eventually.of_forall fun t => abs_nonneg _)
            (hg'c.abs.intervalIntegrable _ _)
      have h5 : ∫ t in a..b, |g' t| ≤ ∫ t in a..b, 2 * ‖f t‖ * ‖f' t‖ :=
        intervalIntegral.integral_mono_on hab (hg'c.abs.intervalIntegrable _ _)
          hhint fun t _ => habs t
      linarith
    linarith [hftc ▸ hmono]
  set C : ℝ := ∫ t in a..b, 2 * ‖f t‖ * ‖f' t‖ with hCdef
  have havg : δ * g α ≤ (∫ β in a..b, g β) + δ * C := by
    have h1 : ∫ (_ : ℝ) in a..b, g α = δ * g α := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      congr 1
      rw [hadef, hbdef]
      ring
    have h2 : (∫ β in a..b, (g β + C)) = (∫ β in a..b, g β) + δ * C := by
      rw [intervalIntegral.integral_add (hgc.intervalIntegrable _ _)
        (intervalIntegrable_const), intervalIntegral.integral_const, smul_eq_mul]
      congr 2
      rw [hadef, hbdef]
      ring
    have h3 : (∫ (_ : ℝ) in a..b, g α) ≤ ∫ β in a..b, (g β + C) := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        ((hgc.intervalIntegrable _ _).add intervalIntegrable_const) ?_
      intro β hβ
      exact hosc β hβ
    rw [h1] at h3
    rw [h2] at h3
    exact h3
  have hδ' : 0 < 1 / δ := by positivity
  have hfin := mul_le_mul_of_nonneg_left havg hδ'.le
  rw [← mul_assoc] at hfin
  rw [one_div_mul_cancel hδ.ne', one_mul] at hfin
  calc ‖f α‖ ^ 2 = g α := rfl
    _ ≤ 1 / δ * ((∫ β in a..b, g β) + δ * C) := hfin
    _ = (1 / δ) * (∫ β in a..b, g β) + C := by
        field_simp
    _ = (1 / δ) * (∫ β in (α - δ / 2)..(α + δ / 2), ‖f β‖ ^ 2)
        + ∫ β in (α - δ / 2)..(α + δ / 2), 2 * ‖f β‖ * ‖f' β‖ := rfl
lemma points_large_sieve {ι : Type*} (P : Finset ι) (α : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → δ ≤ |α i - α j|)
    (hrange : ∀ i ∈ P, 0 ≤ α i ∧ α i ≤ 1 - δ)
    {κ : Type*} (s' : Finset κ) (w : κ → ℂ) (ν : κ → ℤ)
    (hinj : ∀ i ∈ s', ∀ j ∈ s', ν i = ν j → i = j)
    {F : ℝ} (hF : 0 < F) (hνF : ∀ k ∈ s', |(ν k : ℝ)| ≤ F) :
    ∑ i ∈ P, ‖∑ k ∈ s', w k * eAt (ν k) (α i)‖ ^ 2
      ≤ (1 / δ + 4 * π * F) * ∑ k ∈ s', ‖w k‖ ^ 2 := by
  set f : ℝ → ℂ := fun β => ∑ k ∈ s', w k * eAt (ν k) β with hfdef
  set w' : κ → ℂ := fun k => w k * (((2 * π * (ν k) : ℝ) : ℂ) * Complex.I) with hw'def
  set f' : ℝ → ℂ := fun β => ∑ k ∈ s', w' k * eAt (ν k) β with hf'def
  set SW : ℝ := ∑ k ∈ s', ‖w k‖ ^ 2 with hSWdef
  have hSW0 : 0 ≤ SW := Finset.sum_nonneg fun k _ => by positivity
  have hderiv : ∀ β, HasDerivAt f (f' β) β := by
    intro β
    have h1 : HasDerivAt f
        (∑ k ∈ s', w k * ((((2 * π * (ν k) : ℝ)) : ℂ) * Complex.I * eAt (ν k) β)) β :=
      HasDerivAt.fun_sum (fun k _ => (hasDerivAt_eAt (ν k) β).const_mul (w k))
    have h2 : (∑ k ∈ s', w k * ((((2 * π * (ν k) : ℝ)) : ℂ) * Complex.I * eAt (ν k) β))
        = f' β := by
      rw [hf'def]
      exact Finset.sum_congr rfl fun k _ => by rw [hw'def]; ring
    rw [h2] at h1
    exact h1
  have hfc : Continuous f := by
    rw [hfdef]
    exact continuous_finsetSum _ fun k _ => (continuous_eAt (ν k)).const_mul (w k)
  have hf'c : Continuous f' := by
    rw [hf'def]
    exact continuous_finsetSum _ fun k _ => (continuous_eAt (ν k)).const_mul (w' k)
  have hdisj : ∀ h : ℝ → ℝ, Continuous h → (∀ β, 0 ≤ h β) →
      ∑ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), h β)
        ≤ ∫ β in (-(δ / 2))..(1 - δ / 2), h β := by
    intro h hc hnn
    have hIoc : ∀ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), h β)
        = ∫ β in Set.Ioc (α i - δ / 2) (α i + δ / 2), h β :=
      fun i _ => intervalIntegral.integral_of_le (by linarith)
    rw [Finset.sum_congr rfl hIoc]
    have hpair : (↑P : Set ι).Pairwise
        (Function.onFun Disjoint (fun i => Set.Ioc (α i - δ / 2) (α i + δ / 2))) := by
      intro i hi j hj hij
      have hs := hsep i (Finset.mem_coe.mp hi) j (Finset.mem_coe.mp hj) hij
      have hcase : δ ≤ α i - α j ∨ δ ≤ α j - α i := by
        rcases abs_cases (α i - α j) with ⟨he, _⟩ | ⟨he, _⟩
        · left; linarith
        · right; linarith
      rw [Function.onFun, Set.Ioc_disjoint_Ioc]
      rcases hcase with hcs | hcs
      · calc min (α i + δ / 2) (α j + δ / 2) ≤ α j + δ / 2 := min_le_right _ _
          _ ≤ α i - δ / 2 := by linarith
          _ ≤ max (α i - δ / 2) (α j - δ / 2) := le_max_left _ _
      · calc min (α i + δ / 2) (α j + δ / 2) ≤ α i + δ / 2 := min_le_left _ _
          _ ≤ α j - δ / 2 := by linarith
          _ ≤ max (α i - δ / 2) (α j - δ / 2) := le_max_right _ _
    rw [← MeasureTheory.integral_biUnion_finset P (fun i _ => measurableSet_Ioc) hpair
      (fun i _ => (hc.intervalIntegrable _ _).1)]
    have hsub : (⋃ i ∈ P, Set.Ioc (α i - δ / 2) (α i + δ / 2))
        ⊆ Set.Ioc (-(δ / 2)) (1 - δ / 2) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨i, hi, hx⟩ := hx
      obtain ⟨hr1, hr2⟩ := hrange i hi
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨by linarith, by linarith⟩
    rw [intervalIntegral.integral_of_le (by linarith : -(δ / 2) ≤ 1 - δ / 2)]
    exact MeasureTheory.setIntegral_mono_set ((hc.intervalIntegrable _ _).1)
      (Filter.Eventually.of_forall fun β => hnn β) hsub.eventuallyLE
  have hpars : (∫ β in (-(δ / 2))..(1 - δ / 2), ‖f β‖ ^ 2) = SW := by
    have h1 : (1 - δ / 2 : ℝ) = -(δ / 2) + 1 := by ring
    rw [hfdef, hSWdef, h1]
    exact parseval_period s' w ν hinj (-(δ / 2))
  have hpars' : (∫ β in (-(δ / 2))..(1 - δ / 2), ‖f' β‖ ^ 2)
      ≤ 4 * π ^ 2 * F ^ 2 * SW := by
    have h1 : (1 - δ / 2 : ℝ) = -(δ / 2) + 1 := by ring
    have h2 : (∫ β in (-(δ / 2))..(1 - δ / 2), ‖f' β‖ ^ 2) = ∑ k ∈ s', ‖w' k‖ ^ 2 := by
      rw [hf'def, h1]
      exact parseval_period s' w' ν hinj (-(δ / 2))
    rw [h2]
    have h3 : ∀ k ∈ s', ‖w' k‖ ^ 2 ≤ 4 * π ^ 2 * F ^ 2 * ‖w k‖ ^ 2 := by
      intro k hk
      rw [hw'def]
      have h4 : ‖w k * (((2 * π * (ν k) : ℝ) : ℂ) * Complex.I)‖
          = ‖w k‖ * |2 * π * (ν k : ℝ)| := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      rw [h4, mul_pow, sq_abs]
      have h5 : (2 * π * (ν k : ℝ)) ^ 2 ≤ 4 * π ^ 2 * F ^ 2 := by
        have h6 := hνF k hk
        have h7 : (ν k : ℝ) ^ 2 ≤ F ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h6 2
        nlinarith [Real.pi_pos]
      nlinarith [norm_nonneg (w k), sq_nonneg (‖w k‖)]
    calc ∑ k ∈ s', ‖w' k‖ ^ 2 ≤ ∑ k ∈ s', 4 * π ^ 2 * F ^ 2 * ‖w k‖ ^ 2 :=
          Finset.sum_le_sum h3
      _ = 4 * π ^ 2 * F ^ 2 * SW := by rw [hSWdef, Finset.mul_sum]
  have hsob : ∑ i ∈ P, ‖f (α i)‖ ^ 2
      ≤ (1 / δ) * ∑ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), ‖f β‖ ^ 2)
        + ∑ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), 2 * ‖f β‖ * ‖f' β‖) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => sobolev_sq_le hderiv hfc hf'c hδ (α i)
  set θ : ℝ := 2 * π * F with hθdef
  have hθ : 0 < θ := by
    rw [hθdef]
    positivity
  have hAMGM : (∫ β in (-(δ / 2))..(1 - δ / 2), 2 * ‖f β‖ * ‖f' β‖)
      ≤ θ * SW + θ⁻¹ * (4 * π ^ 2 * F ^ 2 * SW) := by
    have hpt : ∀ β, 2 * ‖f β‖ * ‖f' β‖ ≤ θ * ‖f β‖ ^ 2 + θ⁻¹ * ‖f' β‖ ^ 2 := by
      intro β
      have h1 := sq_nonneg (θ * ‖f β‖ - ‖f' β‖)
      have h2 : 0 < θ⁻¹ := inv_pos.mpr hθ
      have h3 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ hθ.ne'
      nlinarith [h1, h2, h3, sq_nonneg (‖f' β‖)]
    have hi1 : IntervalIntegrable (fun β => θ * ‖f β‖ ^ 2)
        MeasureTheory.volume (-(δ / 2)) (1 - δ / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun β => θ⁻¹ * ‖f' β‖ ^ 2)
        MeasureTheory.volume (-(δ / 2)) (1 - δ / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h4 : (∫ β in (-(δ / 2))..(1 - δ / 2), 2 * ‖f β‖ * ‖f' β‖)
        ≤ ∫ β in (-(δ / 2))..(1 - δ / 2), (θ * ‖f β‖ ^ 2 + θ⁻¹ * ‖f' β‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (hi1.add hi2) ?_
      intro β _
      exact hpt β
    have h5 : (∫ β in (-(δ / 2))..(1 - δ / 2), (θ * ‖f β‖ ^ 2 + θ⁻¹ * ‖f' β‖ ^ 2))
        = θ * (∫ β in (-(δ / 2))..(1 - δ / 2), ‖f β‖ ^ 2)
          + θ⁻¹ * (∫ β in (-(δ / 2))..(1 - δ / 2), ‖f' β‖ ^ 2) := by
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [h5, hpars] at h4
    refine h4.trans ?_
    have h6 : (∫ β in (-(δ / 2))..(1 - δ / 2), ‖f' β‖ ^ 2) ≤ 4 * π ^ 2 * F ^ 2 * SW :=
      hpars'
    have h7 : 0 < θ⁻¹ := inv_pos.mpr hθ
    nlinarith [h6, h7]
  have hsum1 : ∑ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), ‖f β‖ ^ 2) ≤ SW := by
    rw [← hpars]
    exact hdisj _ (hfc.norm.pow 2) (fun β => by positivity)
  have hsum2 : ∑ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), 2 * ‖f β‖ * ‖f' β‖)
      ≤ θ * SW + θ⁻¹ * (4 * π ^ 2 * F ^ 2 * SW) := by
    refine le_trans (hdisj _ ((hfc.norm.const_mul 2).mul hf'c.norm)
      (fun β => by positivity)) hAMGM
  have hθterm : θ * SW + θ⁻¹ * (4 * π ^ 2 * F ^ 2 * SW) = 4 * π * F * SW := by
    rw [hθdef]
    have hπF : (2 * π * F) ≠ 0 := by positivity
    field_simp
    ring
  have hnn1 : ∀ i ∈ P, (0 : ℝ) ≤ ∫ β in (α i - δ / 2)..(α i + δ / 2), ‖f β‖ ^ 2 :=
    fun i _ => intervalIntegral.integral_nonneg (by linarith) fun β _ => by positivity
  have hδinv : (0 : ℝ) < 1 / δ := by positivity
  calc ∑ i ∈ P, ‖f (α i)‖ ^ 2
      ≤ (1 / δ) * ∑ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), ‖f β‖ ^ 2)
        + ∑ i ∈ P, (∫ β in (α i - δ / 2)..(α i + δ / 2), 2 * ‖f β‖ * ‖f' β‖) := hsob
    _ ≤ (1 / δ) * SW + (θ * SW + θ⁻¹ * (4 * π ^ 2 * F ^ 2 * SW)) := by
        have h8 := mul_le_mul_of_nonneg_left hsum1 hδinv.le
        linarith [hsum2]
    _ = (1 / δ + 4 * π * F) * SW := by
        rw [hθterm]
        ring
lemma farey_sep_abs {q q' a a' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hg : Nat.gcd a q = 1) (hg' : Nat.gcd a' q' = 1)
    (hne : ¬(q = q' ∧ a = a')) :
    1 / ((q : ℝ) * q') ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hnum : (a : ℤ) * q' - a' * q ≠ 0 := by
    intro h
    have h1 : a * q' = a' * q := by exact_mod_cast sub_eq_zero.mp h
    have h2 : q ∣ q' := by
      have h3 : q ∣ a * q' := ⟨a', by linarith⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hg) h3)
    have h4 : q' ∣ q := by
      have h5 : q' ∣ a' * q := ⟨a, by linarith⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hg') h5)
    have h6 : q = q' := Nat.dvd_antisymm h2 h4
    subst h6
    have h7 : a = a' := by
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h1
      omega
    exact hne ⟨rfl, h7⟩
  have habs : (1 : ℝ) ≤ |((a : ℤ) * q' - a' * q : ℤ)| := by
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hnum)
  have heq : (a : ℝ) / q - (a' : ℝ) / q' = (((a : ℤ) * q' - a' * q : ℤ) : ℝ) / (q * q') := by
    push_cast
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) * q')]
  gcongr
  rw [← Int.cast_abs]
  exact habs
lemma radd_squarefree (j : ℕ) : Squarefree (radd j) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q' hq' hpq => ?_)
    fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq')).mpr hpq
lemma coprime_harmonic_ge' {K : ℕ} (hK : K ≠ 0) (w : ℕ) :
    (Nat.totient K : ℝ) / (K : ℝ) * Real.log (w + 1)
      ≤ ∑ i ∈ coprimeSetM K w, (i : ℝ)⁻¹ := by
  set L : ℝ := ∑ i ∈ coprimeSetM K w, (i : ℝ)⁻¹ with hLdef
  have hLnn : 0 ≤ L := Finset.sum_nonneg fun i _ => by positivity
  have hφpos : (0 : ℝ) < (Nat.totient K : ℝ) / (K : ℝ) := by
    have h1 : 0 < Nat.totient K := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hK)
    have h2 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    have h3 : (0 : ℝ) < (Nat.totient K : ℝ) := by exact_mod_cast h1
    positivity
  have hH : Real.log (w + 1) ≤ ∑ n ∈ Finset.Icc 1 w, (n : ℝ)⁻¹ := by
    have h1 : ∑ n ∈ Finset.Icc 1 w, (n : ℝ)⁻¹ = ((harmonic w : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [h1]
    have h2 := log_add_one_le_harmonic w
    calc Real.log (w + 1) = Real.log ((w : ℝ) + 1) := by norm_num
      _ ≤ _ := by exact_mod_cast h2
  set Qs := K.primeFactors with hQdef
  have hQp : ∀ p ∈ Qs, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set A := (Finset.Icc 1 w).filter (fun a => a.primeFactors ⊆ Qs) with hA
  have hkey : ∑ n ∈ Finset.Icc 1 w, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * L := by
    have hφmem : ∀ n ∈ Finset.Icc 1 w,
        (smoothPartM K n, n / smoothPartM K n) ∈ A ×ˢ coprimeSetM K w := by
      intro n hn
      obtain ⟨hn1, hnw⟩ := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hdvd := smoothPartM_dvd K hn0
      rw [Finset.mem_product]
      constructor
      · rw [hA, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.pos_of_ne_zero (smoothPartM_ne_zero K n),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hnw⟩,
          smoothPartM_primeFactors_subset K n⟩
      · rw [mem_coprimeSetM]
        have hbdvd : n / smoothPartM K n ∣ n := Nat.div_dvd_of_dvd hdvd
        have hb0 : n / smoothPartM K n ≠ 0 := by
          have h1 : smoothPartM K n ≤ n := Nat.le_of_dvd (by omega) hdvd
          have h2 := Nat.div_pos h1 (Nat.pos_of_ne_zero (smoothPartM_ne_zero K n))
          omega
        exact ⟨⟨Nat.pos_of_ne_zero hb0,
          le_trans (Nat.le_of_dvd (by omega) hbdvd) hnw⟩,
          coprime_div_smoothPartM hK hn0⟩
    have hinj : ∀ n₁ ∈ Finset.Icc 1 w, ∀ n₂ ∈ Finset.Icc 1 w,
        (smoothPartM K n₁, n₁ / smoothPartM K n₁)
          = (smoothPartM K n₂, n₂ / smoothPartM K n₂) → n₁ = n₂ := by
      intro n₁ h₁ n₂ h₂ he
      have hn₁ : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp h₁).1; omega
      have hn₂ : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp h₂).1; omega
      have e1 : smoothPartM K n₁ = smoothPartM K n₂ := congrArg Prod.fst he
      have e2 : n₁ / smoothPartM K n₁ = n₂ / smoothPartM K n₂ := congrArg Prod.snd he
      calc n₁ = smoothPartM K n₁ * (n₁ / smoothPartM K n₁) :=
            (Nat.mul_div_cancel' (smoothPartM_dvd K hn₁)).symm
        _ = smoothPartM K n₂ * (n₂ / smoothPartM K n₂) := by rw [e2, e1]
        _ = n₂ := Nat.mul_div_cancel' (smoothPartM_dvd K hn₂)
    calc ∑ n ∈ Finset.Icc 1 w, (n : ℝ)⁻¹
        = ∑ n ∈ Finset.Icc 1 w, ((smoothPartM K n : ℕ) : ℝ)⁻¹
            * ((n / smoothPartM K n : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
          rw [← mul_inv, ← Nat.cast_mul,
            Nat.mul_div_cancel' (smoothPartM_dvd K hn0)]
      _ = ∑ qp ∈ (Finset.Icc 1 w).image
            (fun n => (smoothPartM K n, n / smoothPartM K n)),
            ((qp.1 : ℕ) : ℝ)⁻¹ * ((qp.2 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ qp ∈ A ×ˢ coprimeSetM K w, ((qp.1 : ℕ) : ℝ)⁻¹ * ((qp.2 : ℕ) : ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · rw [Finset.image_subset_iff]
            exact hφmem
          · intro qp _ _
            positivity
      _ = (∑ a ∈ A, (a : ℝ)⁻¹) * L := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_product' _ _ (fun i j : ℕ => ((i : ℕ) : ℝ)⁻¹ * ((j : ℕ) : ℝ)⁻¹)
  have hAle : ∑ a ∈ A, (a : ℝ)⁻¹ ≤ ∏ p ∈ Qs, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine le_trans (sum_le_prod_sum_pow Qs (Finset.range (w + 1))
      (fun n : ℕ => (n : ℝ)⁻¹) (fun n => by positivity) (by simp)
      (fun a b => by push_cast; rw [mul_inv]) A ?_ ?_ ?_) ?_
    · intro a ha
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      omega
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
    · intro a ha p _
      have ha0 : a ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        omega
      have haw := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      rw [Finset.mem_range]
      have := Nat.factorization_lt p ha0
      omega
    · apply Finset.prod_le_prod
      · intro p _
        exact Finset.sum_nonneg fun k _ => by positivity
      · intro p hp
        have hp2 : 2 ≤ p := (hQp p hp).two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by
          have : 0 < p := by omega
          exact_mod_cast this
        have hx1 : ((p : ℝ))⁻¹ < 1 := by
          rw [inv_lt_one₀ hp0]
          exact_mod_cast (by omega : 1 < p)
        calc ∑ k ∈ Finset.range (w + 1), (((p ^ k : ℕ) : ℝ))⁻¹
            = ∑ k ∈ Finset.range (w + 1), ((p : ℝ)⁻¹) ^ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Nat.cast_pow, inv_pow]
          _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := geom_sum_range_le (by positivity) hx1 _
  have hprod : ∏ p ∈ Qs, (1 - (p : ℝ)⁻¹)⁻¹
      = ((Nat.totient K : ℝ) / (K : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib, prod_one_sub_inv_primeFactors hK]
  have hHL : ∑ n ∈ Finset.Icc 1 w, (n : ℝ)⁻¹
      ≤ ((Nat.totient K : ℝ) / (K : ℝ))⁻¹ * L := by
    calc ∑ n ∈ Finset.Icc 1 w, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * L := hkey
      _ ≤ ((Nat.totient K : ℝ) / (K : ℝ))⁻¹ * L :=
          mul_le_mul_of_nonneg_right (hAle.trans_eq hprod) hLnn
  calc (Nat.totient K : ℝ) / (K : ℝ) * Real.log (w + 1)
      ≤ (Nat.totient K : ℝ) / (K : ℝ)
          * (((Nat.totient K : ℝ) / (K : ℝ))⁻¹ * L) :=
        mul_le_mul_of_nonneg_left (le_trans hH hHL) hφpos.le
    _ = L := by
        rw [← mul_assoc, mul_inv_cancel₀ hφpos.ne', one_mul]
lemma fiber_inv_sum_le {f X r : ℕ} (hr : Squarefree r) :
    ∑ j ∈ (coprimeSetM f X).filter (fun j => radd j = r), (j : ℝ)⁻¹
      ≤ ((r.totient : ℝ))⁻¹ := by
  have hrp : ∀ p ∈ r.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have h1 : ∑ j ∈ (coprimeSetM f X).filter (fun j => radd j = r), (j : ℝ)⁻¹
      ≤ ∏ p ∈ r.primeFactors, ∑ k ∈ Finset.Icc 1 X, ((p ^ k : ℕ) : ℝ)⁻¹ := by
    refine sum_le_prod_sum_pow r.primeFactors (Finset.Icc 1 X) (fun n : ℕ => (n : ℝ)⁻¹)
      (fun n => by positivity) (by simp) (fun a b => by push_cast; rw [mul_inv])
      ((coprimeSetM f X).filter (fun j => radd j = r)) ?_ ?_ ?_
    · intro j hj
      have := (mem_coprimeSetM.mp (Finset.mem_filter.mp hj).1).1.1
      omega
    · intro j hj
      obtain ⟨-, hrad⟩ := Finset.mem_filter.mp hj
      rw [← hrad, primeFactors_radd]
    · intro j hj p hp
      obtain ⟨hjJ, hrad⟩ := Finset.mem_filter.mp hj
      obtain ⟨⟨hj1, hjX⟩, -⟩ := mem_coprimeSetM.mp hjJ
      rw [← hrad, primeFactors_radd] at hp
      rw [Finset.mem_Icc]
      constructor
      · exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          (by omega) (Nat.dvd_of_mem_primeFactors hp)
      · have := Nat.factorization_lt p (show j ≠ 0 by omega)
        omega
  have h2 : ∏ p ∈ r.primeFactors, ∑ k ∈ Finset.Icc 1 X, ((p ^ k : ℕ) : ℝ)⁻¹
      ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := by
    apply Finset.prod_le_prod
    · intro p _
      exact Finset.sum_nonneg fun k _ => by positivity
    · intro p hp
      have hp2 : 2 ≤ p := (hrp p hp).two_le
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have : 0 < p := by omega
        exact_mod_cast this
      have hx1 : ((p : ℝ))⁻¹ < 1 := by
        rw [inv_lt_one₀ hp0]
        exact_mod_cast (by omega : 1 < p)
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      calc ∑ k ∈ Finset.Icc 1 X, ((p ^ k : ℕ) : ℝ)⁻¹
          = ∑ k ∈ Finset.Icc 1 X, ((p : ℝ)⁻¹) ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Nat.cast_pow, inv_pow]
        _ ≤ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := geom_sum_Icc_le (by positivity) hx1 X
        _ = ((p : ℝ) - 1)⁻¹ := by
            rw [← mul_inv]
            congr 1
            field_simp
  have h3 : ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ = ((r.totient : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    have h4 : ((Nat.totient (∏ p ∈ r.primeFactors, p) : ℕ) : ℝ)
        = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := totient_prod_primes_real _ hrp
    rw [← h4, Nat.prod_primeFactors_of_squarefree hr]
  calc ∑ j ∈ (coprimeSetM f X).filter (fun j => radd j = r), (j : ℝ)⁻¹
      ≤ ∏ p ∈ r.primeFactors, ∑ k ∈ Finset.Icc 1 X, ((p ^ k : ℕ) : ℝ)⁻¹ := h1
    _ ≤ ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := h2
    _ = ((r.totient : ℝ))⁻¹ := h3
lemma sum_inv_totient_ge {f : ℕ} (hf : f ≠ 0) (X : ℕ) :
    (f.totient : ℝ) / f * Real.log (X + 1)
      ≤ ∑ r ∈ (Finset.Icc 1 X).filter (fun r => Squarefree r ∧ Nat.Coprime r f),
          ((r.totient : ℝ))⁻¹ := by
  have hmaps : ∀ j ∈ coprimeSetM f X,
      radd j ∈ (Finset.Icc 1 X).filter (fun r => Squarefree r ∧ Nat.Coprime r f) := by
    intro j hj
    obtain ⟨⟨hj1, hjX⟩, hcop⟩ := mem_coprimeSetM.mp hj
    have hj0 : j ≠ 0 := by omega
    have hd := radd_dvd_self j
    have hr0 : 0 < radd j := Nat.pos_of_dvd_of_pos hd (by omega)
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hr0, le_trans (Nat.le_of_dvd (by omega) hd) hjX⟩,
      radd_squarefree j, Nat.Coprime.coprime_dvd_left hd hcop⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun j : ℕ => (j : ℝ)⁻¹)
  calc (f.totient : ℝ) / f * Real.log (X + 1)
      ≤ ∑ j ∈ coprimeSetM f X, (j : ℝ)⁻¹ := coprime_harmonic_ge' hf X
    _ = ∑ r ∈ (Finset.Icc 1 X).filter (fun r => Squarefree r ∧ Nat.Coprime r f),
          ∑ j ∈ (coprimeSetM f X).filter (fun j => radd j = r), (j : ℝ)⁻¹ := hfib.symm
    _ ≤ ∑ r ∈ (Finset.Icc 1 X).filter (fun r => Squarefree r ∧ Nat.Coprime r f),
          ((r.totient : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact fiber_inv_sum_le (Finset.mem_filter.mp hr).2.1
lemma tri_mul_eq {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    δ * MeanValue.tri δ y = max 0 (δ - |y|) := by
  unfold MeanValue.tri
  rw [mul_max_of_nonneg _ _ hδ.le, mul_zero]
  congr 1
  field_simp
lemma tri_bilinear_eq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
        * ((MeanValue.tri δ (lam i - lam j) : ℝ) : ℂ)).re
      = (1 / δ) * ∫ x : ℝ, ‖∑ i ∈ s.filter (fun i => |lam i - x| ≤ δ / 2), c i‖ ^ 2 := by
  set I : ι → Set ℝ := fun i => Set.Icc (lam i - δ / 2) (lam i + δ / 2) with hIdef
  set U : ℝ → ℂ := fun x => ∑ i ∈ s, Set.indicator (I i) (fun _ => c i) x with hUdef
  have hmem : ∀ (i : ι) (x : ℝ), x ∈ I i ↔ |lam i - x| ≤ δ / 2 := by
    intro i x
    rw [hIdef]
    simp only [Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hU : ∀ x : ℝ, (∑ i ∈ s.filter (fun i => |lam i - x| ≤ δ / 2), c i) = U x := by
    intro x
    rw [hUdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.indicator_apply]
    by_cases h : x ∈ I i
    · rw [if_pos ((hmem i x).mp h), if_pos h]
    · rw [if_neg (fun hc => h ((hmem i x).mpr hc)), if_neg h]
  have hprod : ∀ (i j : ι) (x : ℝ),
      Set.indicator (I i) (fun _ => c i) x * conj (Set.indicator (I j) (fun _ => c j) x)
        = Set.indicator (I i ∩ I j) (fun _ => c i * conj (c j)) x := by
    intro i j x
    by_cases h1 : x ∈ I i <;> by_cases h2 : x ∈ I j <;>
      simp [h1, h2]
  have hvol : ∀ i j : ι, (MeasureTheory.volume (I i ∩ I j)).toReal
      = δ * MeanValue.tri δ (lam i - lam j) := by
    intro i j
    rw [hIdef]
    simp only
    rw [Set.Icc_inter_Icc, Real.volume_Icc]
    have harith : min (lam i + δ / 2) (lam j + δ / 2) - max (lam i - δ / 2) (lam j - δ / 2)
        = δ - |lam i - lam j| := by
      rcases le_total (lam i) (lam j) with h | h
      · rw [min_eq_left (by linarith), max_eq_right (by linarith),
          abs_of_nonpos (by linarith : lam i - lam j ≤ 0)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonneg (by linarith : 0 ≤ lam i - lam j)]
        ring
    rw [harith, tri_mul_eq hδ]
    rcases le_total 0 (δ - |lam i - lam j|) with h | h
    · rw [ENNReal.toReal_ofReal h, max_eq_right h]
    · rw [ENNReal.ofReal_eq_zero.mpr h, ENNReal.toReal_zero, max_eq_left h]
  have hIint : ∀ i j : ι, MeasureTheory.Integrable
      (fun x => Set.indicator (I i ∩ I j) (fun _ => c i * conj (c j)) x) := by
    intro i j
    rw [MeasureTheory.integrable_indicator_iff
      ((measurableSet_Icc).inter (measurableSet_Icc))]
    refine MeasureTheory.integrableOn_const ?_
    refine ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hCint : ∫ x : ℝ, (U x * conj (U x))
      = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
          * ((δ * MeanValue.tri δ (lam i - lam j) : ℝ) : ℂ) := by
    have hpt : ∀ x : ℝ, U x * conj (U x)
        = ∑ i ∈ s, ∑ j ∈ s, Set.indicator (I i ∩ I j) (fun _ => c i * conj (c j)) x := by
      intro x
      rw [hUdef]
      simp only
      rw [map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hprod i j x
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
    rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
      MeasureTheory.integrable_finsetSum _ (fun j _ => hIint i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => hIint i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator_const _
      ((measurableSet_Icc).inter (measurableSet_Icc))]
    rw [MeasureTheory.measureReal_def, hvol i j]
    rw [Complex.real_smul, mul_comm]
  have hreal : ∫ x : ℝ, ‖U x‖ ^ 2
      = (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
          * ((δ * MeanValue.tri δ (lam i - lam j) : ℝ) : ℂ)).re := by
    have h1 : ∀ x : ℝ, ((‖U x‖ ^ 2 : ℝ) : ℂ) = U x * conj (U x) := by
      intro x
      rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    have h2 : ∫ x : ℝ, ((‖U x‖ ^ 2 : ℝ) : ℂ)
        = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
            * ((δ * MeanValue.tri δ (lam i - lam j) : ℝ) : ℂ) := by
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)]
      exact hCint
    have h3 := congrArg Complex.re h2
    rwa [integral_complex_ofReal] at h3
  have hpull : (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
        * ((δ * MeanValue.tri δ (lam i - lam j) : ℝ) : ℂ))
      = (δ : ℂ) * ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
          * ((MeanValue.tri δ (lam i - lam j) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h4 : ∫ x : ℝ, ‖∑ i ∈ s.filter (fun i => |lam i - x| ≤ δ / 2), c i‖ ^ 2
      = ∫ x : ℝ, ‖U x‖ ^ 2 :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
      beta_reduce
      rw [hU x])
  rw [h4, hreal, hpull]
  rw [Complex.mul_re]
  have h5 : ((δ : ℂ)).im = 0 := by simp
  have h6 : ((δ : ℂ)).re = δ := by simp
  rw [h5, h6]
  field_simp
  ring
lemma t_integral_le {T : ℝ} (hT : 1 ≤ T) {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (lam : ι → ℝ) :
    (∫ t in (-T)..T, ‖∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I)‖ ^ 2)
      ≤ 48 * T ^ 2 / π
          * ∫ x : ℝ, ‖∑ i ∈ s.filter (fun i => |lam i - x| ≤ π / (8 * T)), c i‖ ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have h2T : (2 : ℝ) ≤ 2 * T := by linarith
  have hcont : Continuous fun t : ℝ =>
      ‖∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I)‖ ^ 2 := by
    refine Continuous.pow (Continuous.norm ?_) 2
    refine continuous_finsetSum _ fun i _ => Continuous.const_mul ?_ (c i)
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)
  have hmono : (∫ t in (-T)..T, ‖∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I)‖ ^ 2)
      ≤ ∫ t in (-(2 * T))..(2 * T),
          ‖∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => by positivity)
      (hcont.intervalIntegrable _ _)
  have hker := MeanValue.kernel_mvt (2 * T) h2T s c lam
  have htriarg : ∀ i j : ι,
      MeanValue.tri (1 / (4 * (2 * T))) ((lam i - lam j) / (2 * π))
        = MeanValue.tri (π / (4 * T)) (lam i - lam j) := by
    intro i j
    unfold MeanValue.tri
    congr 2
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    rw [div_div]
    congr 1
    field_simp
  have hδ : (0 : ℝ) < π / (4 * T) := by positivity
  have hbil := tri_bilinear_eq s c lam hδ
  have hfilter : ∀ x : ℝ, s.filter (fun i => |lam i - x| ≤ π / (4 * T) / 2)
      = s.filter (fun i => |lam i - x| ≤ π / (8 * T)) := by
    intro x
    refine Finset.filter_congr fun i _ => ?_
    rw [show π / (4 * T) / 2 = π / (8 * T) by ring]
  have hsum_eq : (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
        * ((MeanValue.tri (1 / (4 * (2 * T))) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)).re
      = (1 / (π / (4 * T)))
          * ∫ x : ℝ, ‖∑ i ∈ s.filter (fun i => |lam i - x| ≤ π / (8 * T)), c i‖ ^ 2 := by
    have h1 : (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
          * ((MeanValue.tri (1 / (4 * (2 * T))) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ))
        = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j)
            * ((MeanValue.tri (π / (4 * T)) (lam i - lam j) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [htriarg i j]
    rw [h1, hbil]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [hfilter x]
  have hgoal := hker.trans (le_of_eq (by rw [hsum_eq]))
  refine hmono.trans (hgoal.trans (le_of_eq ?_))
  rw [← mul_assoc]
  congr 1
  field_simp
  ring
lemma W_norm_eq {r f : ℕ} [NeZero r] [NeZero f] [NeZero (r * f)]
    (hsf : Squarefree r) (hco : Nat.Coprime r f)
    {ψ : DirichletCharacter ℂ f} (hψ : ψ.IsPrimitive)
    (w' : Finset ℕ) (a : ℕ → ℂ)
    (hcop : ∀ n ∈ w', IsUnit ((n : ZMod (r * f)))) :
    ‖∑ u : (ZMod (r * f))ˣ, (changeLevel (dvd_mul_left f r) ψ⁻¹) u
        * (∑ n ∈ w', a n * ZMod.stdAddChar ((n : ZMod (r * f)) * (u : ZMod (r * f))))‖ ^ 2
      = (f : ℝ) * ‖∑ n ∈ w', a n * ψ ((n : ZMod f))‖ ^ 2 := by
  set χ : DirichletCharacter ℂ (r * f) := changeLevel (dvd_mul_left f r) ψ⁻¹ with hχdef
  have htrans := char_twisted_sum_eq χ w' a (fun n => n) hcop
  rw [htrans, norm_mul, mul_pow]
  have hψinv : (ψ⁻¹).IsPrimitive := by
    rw [IsPrimitive, conductor_inv]
    exact hψ
  have hτ : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = f := by
    rw [hχdef]
    exact norm_sq_gaussSum_changeLevel hsf hco hψinv
  have hχinv : χ⁻¹ = changeLevel (dvd_mul_left f r) ψ := by
    rw [hχdef, ← map_inv, inv_inv]
  have heval : ∀ n ∈ w', χ⁻¹ ((n : ZMod (r * f))) = ψ ((n : ZMod f)) := by
    intro n hn
    rw [hχinv]
    have hu := hcop n hn
    have hspec : (hu.unit : ZMod (r * f)) = (n : ZMod (r * f)) := hu.unit_spec
    conv_lhs => rw [← hspec]
    rw [changeLevel_eq_cast_of_dvd ψ (dvd_mul_left f r) hu.unit, hspec,
      ZMod.cast_natCast (dvd_mul_left f r)]
  have hsum : ∑ n ∈ w', a n * χ⁻¹ ((n : ZMod (r * f)))
      = ∑ n ∈ w', a n * ψ ((n : ZMod f)) :=
    Finset.sum_congr rfl fun n hn => by rw [heval n hn]
  rw [hsum, hτ]
lemma eAt_add (mu nu : ℤ) (β : ℝ) : eAt (mu + nu) β = eAt mu β * eAt nu β := by
  unfold eAt
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma norm_eAt_center (w' : Finset ℕ) (a : ℕ → ℂ) (n₀ : ℕ) (α : ℝ) :
    ‖∑ n ∈ w', a n * eAt (n : ℤ) α‖
      = ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) α‖ := by
  have h1 : ∑ n ∈ w', a n * eAt (n : ℤ) α
      = eAt (n₀ : ℤ) α * ∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 : eAt (n : ℤ) α = eAt (n₀ : ℤ) α * eAt ((n : ℤ) - (n₀ : ℤ)) α := by
      rw [← eAt_add]
      congr 1
      ring
    rw [h2]
    ring
  rw [h1, norm_mul, norm_eAt, one_mul]
lemma fiber_block_le {Q₀ : ℕ} {q : ℕ} [NeZero q] (hqmem : q ∈ Finset.Icc 1 Q₀)
    (w' : Finset ℕ) (a : ℕ → ℂ) (n₀ : ℕ)
    (hcop : ∀ n ∈ w', Nat.Coprime n q) :
    ∑ p ∈ ((Finset.Icc 1 Q₀ ×ˢ Finset.Icc 1 Q₀).filter
        (fun p => p.2 * p.1 ≤ Q₀ ∧ Squarefree p.2 ∧ Nat.Coprime p.2 p.1)).filter
        (fun p => p.2 * p.1 = q),
      ((p.1 : ℝ) / (Nat.totient (p.2 * p.1)))
        * ∑ ψ ∈ primChars p.1, ‖∑ n ∈ w', a n * ψ ((n : ZMod p.1))‖ ^ 2
      ≤ ∑ v ∈ (Finset.range q).filter (fun v => Nat.gcd v q = 1),
          ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((v : ℝ) / q)‖ ^ 2 := by
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqmem).1
  have hunit : ∀ n ∈ w', IsUnit ((n : ZMod q)) := by
    intro n hn
    rw [ZMod.isUnit_iff_coprime]
    exact hcop n hn
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast q.totient_pos.mpr (by omega)
  set PPq := ((Finset.Icc 1 Q₀ ×ˢ Finset.Icc 1 Q₀).filter
      (fun p => p.2 * p.1 ≤ Q₀ ∧ Squarefree p.2 ∧ Nat.Coprime p.2 p.1)).filter
      (fun p => p.2 * p.1 = q) with hPPq
  set Tzu : (ZMod q)ˣ → ℂ := fun u =>
    ∑ n ∈ w', a n * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q)) with hTzu
  have hstep1 : ∑ p ∈ PPq,
      ((p.1 : ℝ) / (Nat.totient (p.2 * p.1)))
        * ∑ ψ ∈ primChars p.1, ‖∑ n ∈ w', a n * ψ ((n : ZMod p.1))‖ ^ 2
      = (q.totient : ℝ)⁻¹ * ∑ p ∈ PPq, (p.1 : ℝ)
          * ∑ ψ ∈ primChars p.1, ‖∑ n ∈ w', a n * ψ ((n : ZMod p.1))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hfib : p.2 * p.1 = q := (Finset.mem_filter.mp hp).2
    rw [hfib]
    ring
  rw [hstep1]
  have hsel : ∑ p ∈ PPq, (p.1 : ℝ)
        * ∑ ψ ∈ primChars p.1, ‖∑ n ∈ w', a n * ψ ((n : ZMod p.1))‖ ^ 2
      ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ u * Tzu u‖ ^ 2 := by
    have hSigma : ∑ p ∈ PPq, (p.1 : ℝ)
          * ∑ ψ ∈ primChars p.1, ‖∑ n ∈ w', a n * ψ ((n : ZMod p.1))‖ ^ 2
        = ∑ x ∈ PPq.sigma (fun p => primChars p.1),
            (x.1.1 : ℝ) * ‖∑ n ∈ w', a n * (x.2) ((n : ZMod x.1.1))‖ ^ 2 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
    rw [hSigma]
    set emb : ((p : ℕ × ℕ) × DirichletCharacter ℂ p.1) → DirichletCharacter ℂ q :=
      fun x => if h : x.1.1 ∣ q then changeLevel h (x.2)⁻¹ else 1 with hembdef
    have hmemfacts : ∀ x ∈ PPq.sigma (fun p => primChars p.1),
        x.1.2 * x.1.1 = q ∧ 1 ≤ x.1.1 ∧ 1 ≤ x.1.2 ∧ Squarefree x.1.2
          ∧ Nat.Coprime x.1.2 x.1.1 := by
      intro x hx
      rw [Finset.mem_sigma] at hx
      obtain ⟨hp, -⟩ := hx
      rw [hPPq, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_Icc] at hp
      exact ⟨hp.2, hp.1.1.1.1, hp.1.1.2.1, hp.1.2.2.1, hp.1.2.2.2⟩
    have hval : ∀ x ∈ PPq.sigma (fun p => primChars p.1),
        (x.1.1 : ℝ) * ‖∑ n ∈ w', a n * (x.2) ((n : ZMod x.1.1))‖ ^ 2
          = ‖∑ u : (ZMod q)ˣ, (emb x) u * Tzu u‖ ^ 2 := by
      intro x hx
      obtain ⟨hfib, hf1, hr1, hsf, hco⟩ := hmemfacts x hx
      have hψmem : x.2 ∈ primChars x.1.1 := (Finset.mem_sigma.mp hx).2
      obtain ⟨⟨f, r⟩, ψ⟩ := x
      simp only at hfib hf1 hr1 hsf hco hψmem ⊢
      have : NeZero f := ⟨by omega⟩
      have : NeZero r := ⟨by omega⟩
      have hψ : ψ.IsPrimitive := mem_primChars.mp hψmem
      subst hfib
      have : NeZero (r * f) := ⟨by positivity⟩
      have hdvd : f ∣ r * f := dvd_mul_left f r
      have hemb : emb ⟨(f, r), ψ⟩ = changeLevel hdvd ψ⁻¹ := by
        rw [hembdef]
        simp only
        rw [dif_pos hdvd]
      rw [hemb]
      exact (W_norm_eq hsf hco hψ w' a hunit).symm
    have hinj : ∀ x ∈ PPq.sigma (fun p => primChars p.1),
        ∀ y ∈ PPq.sigma (fun p => primChars p.1), emb x = emb y → x = y := by
      rintro ⟨⟨f, r⟩, ψ⟩ hx ⟨⟨f', r'⟩, ψ'⟩ hy hxy
      obtain ⟨hfibx, hf1x, hr1x, -, -⟩ := hmemfacts _ hx
      obtain ⟨hfiby, hf1y, hr1y, -, -⟩ := hmemfacts _ hy
      have hψx : ψ ∈ primChars f := (Finset.mem_sigma.mp hx).2
      have hψy : ψ' ∈ primChars f' := (Finset.mem_sigma.mp hy).2
      dsimp only at hfibx hf1x hr1x hfiby hf1y hr1y
      have : NeZero f := ⟨by omega⟩
      have : NeZero f' := ⟨by omega⟩
      have hdx : f ∣ q := Dvd.intro_left r hfibx
      have hdy : f' ∣ q := Dvd.intro_left r' hfiby
      have hex : emb ⟨(f, r), ψ⟩ = changeLevel hdx ψ⁻¹ := by
        rw [hembdef]; exact dif_pos hdx
      have hey : emb ⟨(f', r'), ψ'⟩ = changeLevel hdy ψ'⁻¹ := by
        rw [hembdef]; exact dif_pos hdy
      rw [hex, hey] at hxy
      have hcx : (changeLevel hdx ψ⁻¹).conductor = f := by
        rw [conductor_changeLevel, conductor_inv]
        exact mem_primChars.mp hψx
      have hcy : (changeLevel hdy ψ'⁻¹).conductor = f' := by
        rw [conductor_changeLevel, conductor_inv]
        exact mem_primChars.mp hψy
      have hff : f = f' := by rw [← hcx, ← hcy, hxy]
      subst hff
      have hrr : r = r' := by
        have h2 : r * f = r' * f := by rw [hfibx, hfiby]
        exact Nat.eq_of_mul_eq_mul_right (by omega) h2
      subst hrr
      have hψψ : ψ⁻¹ = ψ'⁻¹ := changeLevel_injective hdx hxy
      have h3 : ψ = ψ' := inv_injective hψψ
      subst h3
      rfl
    have himg : ∑ χ ∈ (PPq.sigma (fun p => primChars p.1)).image emb,
          ‖∑ u : (ZMod q)ˣ, χ u * Tzu u‖ ^ 2
        = ∑ x ∈ PPq.sigma (fun p => primChars p.1),
            ‖∑ u : (ZMod q)ˣ, (emb x) u * Tzu u‖ ^ 2 :=
      Finset.sum_image hinj
    rw [Finset.sum_congr rfl hval, ← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    intro χ _ _
    positivity
  have hpars := parseval_units Tzu
  have hbridge : ∀ u : (ZMod q)ˣ, ‖Tzu u‖
      = ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) (((u : ZMod q).val : ℝ) / q)‖ := by
    intro u
    have h1 : ∀ n ∈ w', ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))
        = eAt (n : ℤ) (((u : ZMod q).val : ℝ) / q) := by
      intro n _
      have h2 : (n : ZMod q) * (u : ZMod q) = ((n * (u : ZMod q).val : ℕ) : ZMod q) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [h2, show ((n * (u : ZMod q).val : ℕ) : ZMod q)
          = (((n * (u : ZMod q).val : ℕ) : ℤ) : ZMod q) by push_cast; ring,
        ZMod.stdAddChar_coe]
      unfold eAt
      congr 1
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    have h3 : Tzu u = ∑ n ∈ w', a n * eAt (n : ℤ) (((u : ZMod q).val : ℝ) / q) := by
      rw [hTzu]
      exact Finset.sum_congr rfl fun n hn => by rw [h1 n hn]
    rw [h3, norm_eAt_center]
  have hreidx : ∑ u : (ZMod q)ˣ, ‖Tzu u‖ ^ 2
      = ∑ v ∈ (Finset.range q).filter (fun v => Nat.gcd v q = 1),
          ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((v : ℝ) / q)‖ ^ 2 := by
    refine Finset.sum_nbij' (fun u => (u : ZMod q).val)
      (fun v => if h : Nat.gcd v q = 1 then ZMod.unitOfCoprime v h else 1) ?_ ?_ ?_ ?_ ?_
    · intro u _
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
    · intro v _
      exact Finset.mem_univ _
    · intro u _
      rw [dif_pos (ZMod.val_coe_unit_coprime u)]
      ext
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    · intro v hv
      rw [Finset.mem_filter, Finset.mem_range] at hv
      rw [dif_pos hv.2]
      simp only [ZMod.coe_unitOfCoprime]
      exact ZMod.val_cast_of_lt hv.1
    · intro u _
      rw [hbridge u]
  calc (q.totient : ℝ)⁻¹ * ∑ p ∈ PPq, (p.1 : ℝ)
        * ∑ ψ ∈ primChars p.1, ‖∑ n ∈ w', a n * ψ ((n : ZMod p.1))‖ ^ 2
      ≤ (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          ‖∑ u : (ZMod q)ˣ, χ u * Tzu u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsel (by positivity)
    _ = (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * ∑ u : (ZMod q)ˣ, ‖Tzu u‖ ^ 2) := by
        rw [hpars]
    _ = ∑ u : (ZMod q)ˣ, ‖Tzu u‖ ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hφpos.ne', one_mul]
    _ = ∑ v ∈ (Finset.range q).filter (fun v => Nat.gcd v q = 1),
          ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((v : ℝ) / q)‖ ^ 2 := hreidx
set_option maxHeartbeats 1000000 in
lemma window_sieve {Q : ℝ} (hQ : 2 ≤ Q) (w' : Finset ℕ) (a : ℕ → ℂ) (n₀ : ℕ)
    {F : ℝ} (hF : 0 < F)
    (hcop : ∀ n ∈ w', ∀ q : ℕ, 1 ≤ q → q ≤ ⌊Q⌋₊ → Nat.Coprime n q)
    (hνF : ∀ n ∈ w', |(n : ℝ) - (n₀ : ℝ)| ≤ F) :
    ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f)
        * ∑ ψ ∈ primChars f, ‖∑ n ∈ w', a n * ψ ((n : ZMod f))‖ ^ 2
      ≤ (Q ^ 2 + 4 * π * F) * ∑ n ∈ w', ‖a n‖ ^ 2 := by
  set Q₀ : ℕ := ⌊Q⌋₊ with hQ₀def
  have hQ₀2 : 2 ≤ Q₀ := Nat.le_floor (by exact_mod_cast hQ)
  have hQ₀R : (Q₀ : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hQ0 : (0 : ℝ) < Q := by linarith
  set Block : (f : ℕ) → ℝ := fun f =>
    ∑ ψ ∈ primChars f, ‖∑ n ∈ w', a n * ψ ((n : ZMod f))‖ ^ 2 with hBlockdef
  have hBlock0 : ∀ f, 0 ≤ Block f := fun f =>
    Finset.sum_nonneg fun ψ _ => by positivity
  have hstep1 : ∀ f ∈ Finset.Icc 1 Q₀, Real.log (Q / f) * Block f
      ≤ ∑ r ∈ (Finset.Icc 1 Q₀).filter
          (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f),
          ((f : ℝ) / (Nat.totient (r * f))) * Block f := by
    intro f hf
    obtain ⟨hf1, hfQ₀⟩ := Finset.mem_Icc.mp hf
    have hf0R : (0 : ℝ) < f := by exact_mod_cast hf1
    have hφf : (0 : ℝ) < f.totient := by
      exact_mod_cast f.totient_pos.mpr (by omega)
    set X : ℕ := Q₀ / f with hXdef
    have hX1 : 1 ≤ X := (Nat.one_le_div_iff (by omega)).mpr hfQ₀
    have hlogle : Q / f ≤ (X : ℝ) + 1 := by
      have h1 := Nat.div_add_mod Q₀ f
      have h2 := Nat.mod_lt Q₀ (show 0 < f by omega)
      have h3 : Q₀ + 1 ≤ f * X + f := by rw [hXdef]; omega
      have h4 : Q < (Q₀ : ℝ) + 1 := Nat.lt_floor_add_one Q
      have h5 : ((Q₀ : ℝ) + 1) ≤ (f : ℝ) * ((X : ℝ) + 1) := by
        have : ((Q₀ + 1 : ℕ) : ℝ) ≤ ((f * X + f : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at this
        linarith
      rw [div_le_iff₀ hf0R]
      nlinarith
    have hlog2 : Real.log (Q / f) ≤ Real.log ((X : ℝ) + 1) :=
      Real.log_le_log (by positivity) hlogle
    have htot := sum_inv_totient_ge (show f ≠ 0 by omega) X
    have hset : (Finset.Icc 1 X).filter (fun r => Squarefree r ∧ Nat.Coprime r f)
        = (Finset.Icc 1 Q₀).filter
            (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        have h5 : r * f ≤ Q₀ := (Nat.le_div_iff_mul_le (by omega)).mp h2
        have h6 : r ≤ Q₀ := le_trans (Nat.le_mul_of_pos_right r (by omega)) h5
        exact ⟨⟨h1, h6⟩, h5, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
        exact ⟨⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr h3⟩, h4, h5⟩
    have hw : Real.log (Q / f) ≤ (f : ℝ) / f.totient
        * ∑ r ∈ (Finset.Icc 1 Q₀).filter
            (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f),
            ((Nat.totient r : ℝ))⁻¹ := by
      rw [← hset]
      calc Real.log (Q / f) ≤ Real.log ((X : ℝ) + 1) := hlog2
        _ = ((f : ℝ) / f.totient) * ((f.totient : ℝ) / f * Real.log ((X : ℝ) + 1)) := by
            field_simp
        _ ≤ ((f : ℝ) / f.totient) * ∑ r ∈ (Finset.Icc 1 X).filter
              (fun r => Squarefree r ∧ Nat.Coprime r f), ((Nat.totient r : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast htot
    have hexpand : ∀ (R : Finset ℕ) (t : ℕ → ℝ) (A B : ℝ),
        (A * ∑ r ∈ R, t r) * B = ∑ r ∈ R, A * t r * B := by
      intro R t A B
      rw [Finset.mul_sum, Finset.sum_mul]
    calc Real.log (Q / f) * Block f
        ≤ ((f : ℝ) / f.totient
            * ∑ r ∈ (Finset.Icc 1 Q₀).filter
                (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f),
                ((Nat.totient r : ℝ))⁻¹) * Block f :=
          mul_le_mul_of_nonneg_right hw (hBlock0 f)
      _ = ∑ r ∈ (Finset.Icc 1 Q₀).filter
            (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f),
            (f : ℝ) / f.totient * ((Nat.totient r : ℝ))⁻¹ * Block f :=
          hexpand _ _ _ _
      _ = ∑ r ∈ (Finset.Icc 1 Q₀).filter
            (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f),
            ((f : ℝ) / (Nat.totient (r * f))) * Block f := by
          refine Finset.sum_congr rfl fun r hr => ?_
          obtain ⟨-, -, -, hco⟩ := Finset.mem_filter.mp hr
          have hφr : (0 : ℝ) < r.totient := by
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
            exact_mod_cast r.totient_pos.mpr (by omega)
          congr 1
          rw [Nat.totient_mul hco]
          push_cast
          field_simp
  set PP := (Finset.Icc 1 Q₀ ×ˢ Finset.Icc 1 Q₀).filter
      (fun p => p.2 * p.1 ≤ Q₀ ∧ Squarefree p.2 ∧ Nat.Coprime p.2 p.1) with hPPdef
  have hregroup : ∑ f ∈ Finset.Icc 1 Q₀,
        ∑ r ∈ (Finset.Icc 1 Q₀).filter
          (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f),
          ((f : ℝ) / (Nat.totient (r * f))) * Block f
      = ∑ p ∈ PP, ((p.1 : ℝ) / (Nat.totient (p.2 * p.1))) * Block p.1 := by
    rw [hPPdef, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_filter]
  have hfiber : ∑ p ∈ PP, ((p.1 : ℝ) / (Nat.totient (p.2 * p.1))) * Block p.1
      = ∑ q ∈ Finset.Icc 1 Q₀, ∑ p ∈ PP.filter (fun p => p.2 * p.1 = q),
          ((p.1 : ℝ) / (Nat.totient (p.2 * p.1))) * Block p.1 := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro p hp
    rw [hPPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    constructor
    · have h1 := hp.1.1.1
      have h2 := hp.1.2.1
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact hp.2.1
  have hstep3 : ∀ q ∈ Finset.Icc 1 Q₀,
      ∑ p ∈ PP.filter (fun p => p.2 * p.1 = q),
          ((p.1 : ℝ) / (Nat.totient (p.2 * p.1))) * Block p.1
        ≤ ∑ v ∈ (Finset.range q).filter (fun v => Nat.gcd v q = 1),
            ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((v : ℝ) / q)‖ ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ₀ : q ≤ Q₀ := (Finset.mem_Icc.mp hq).2
    have : NeZero q := ⟨by omega⟩
    have hcopq : ∀ n ∈ w', Nat.Coprime n q := fun n hn => hcop n hn q hq1 hqQ₀
    exact fiber_block_le hq w' a n₀ hcopq
  set FP := (Finset.Icc 1 Q₀ ×ˢ Finset.range Q₀).filter
      (fun p => p.2 < p.1 ∧ Nat.gcd p.2 p.1 = 1) with hFPdef
  have hsetq : ∀ q ∈ Finset.Icc 1 Q₀,
      (Finset.range Q₀).filter (fun v => v < q ∧ Nat.gcd v q = 1)
        = (Finset.range q).filter (fun v => Nat.gcd v q = 1) := by
    intro q hq
    have hqQ₀ : q ≤ Q₀ := (Finset.mem_Icc.mp hq).2
    ext v
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h2, h3⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1, h2⟩
  have hstep4 : ∑ q ∈ Finset.Icc 1 Q₀,
        ∑ v ∈ (Finset.range q).filter (fun v => Nat.gcd v q = 1),
          ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((v : ℝ) / q)‖ ^ 2
      = ∑ p ∈ FP, ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((p.2 : ℝ) / p.1)‖ ^ 2 := by
    rw [hFPdef, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Finset.sum_filter, hsetq q hq]
  have hδpos : (0 : ℝ) < 1 / Q ^ 2 := by positivity
  have hstep5 : ∑ p ∈ FP, ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((p.2 : ℝ) / p.1)‖ ^ 2
      ≤ (1 / (1 / Q ^ 2) + 4 * π * F) * ∑ n ∈ w', ‖a n‖ ^ 2 := by
    have hmemFP : ∀ p ∈ FP, 1 ≤ p.1 ∧ p.1 ≤ Q₀ ∧ p.2 < p.1 ∧ Nat.gcd p.2 p.1 = 1 := by
      intro p hp
      rw [hFPdef, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨hp.1.1.1, hp.1.1.2, hp.2.1, hp.2.2⟩
    refine points_large_sieve FP (fun p => (p.2 : ℝ) / p.1) hδpos ?_ ?_ w' a
      (fun n => (n : ℤ) - (n₀ : ℤ)) ?_ hF ?_
    ·
      intro p hp p' hp' hne
      obtain ⟨h1, h2, h3, h4⟩ := hmemFP p hp
      obtain ⟨h1', h2', h3', h4'⟩ := hmemFP p' hp'
      have hne2 : ¬(p.1 = p'.1 ∧ p.2 = p'.2) := by
        intro h
        exact hne (Prod.ext h.1 h.2)
      have hsep := farey_sep_abs h1 h1' h4 h4' hne2
      refine le_trans ?_ hsep
      have hq1 : (p.1 : ℝ) ≤ Q := le_trans (by exact_mod_cast h2) hQ₀R
      have hq2 : (p'.1 : ℝ) ≤ Q := le_trans (by exact_mod_cast h2') hQ₀R
      have hp1p : (0 : ℝ) < p.1 := by exact_mod_cast h1
      have hp2p : (0 : ℝ) < p'.1 := by exact_mod_cast h1'
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    ·
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := hmemFP p hp
      have hp1p : (0 : ℝ) < p.1 := by exact_mod_cast h1
      constructor
      · positivity
      · have h5 : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
          have : (p.2 + 1 : ℕ) ≤ p.1 := h3
          have := (Nat.cast_le (α := ℝ)).mpr this
          push_cast at this
          linarith
        have h6 : (p.2 : ℝ) / p.1 ≤ 1 - 1 / p.1 := by
          rw [div_le_iff₀ hp1p]
          field_simp
          linarith
        have h7 : 1 / Q ^ 2 ≤ 1 / (p.1 : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) hp1p
          nlinarith [hQ₀R, (show (p.1 : ℝ) ≤ Q₀ by exact_mod_cast h2)]
        linarith
    ·
      intro n _ m _ h
      omega
    ·
      intro n hn
      have := hνF n hn
      rw [show (((n : ℤ) - (n₀ : ℤ) : ℤ) : ℝ) = (n : ℝ) - (n₀ : ℝ) by push_cast; ring]
      exact this
  have hone : 1 / (1 / Q ^ 2) = Q ^ 2 := one_div_one_div _
  calc ∑ f ∈ Finset.Icc 1 Q₀, Real.log (Q / f) * Block f
      ≤ ∑ f ∈ Finset.Icc 1 Q₀,
          ∑ r ∈ (Finset.Icc 1 Q₀).filter
            (fun r => r * f ≤ Q₀ ∧ Squarefree r ∧ Nat.Coprime r f),
            ((f : ℝ) / (Nat.totient (r * f))) * Block f :=
        Finset.sum_le_sum hstep1
    _ = ∑ q ∈ Finset.Icc 1 Q₀, ∑ p ∈ PP.filter (fun p => p.2 * p.1 = q),
          ((p.1 : ℝ) / (Nat.totient (p.2 * p.1))) * Block p.1 := by
        rw [hregroup, hfiber]
    _ ≤ ∑ q ∈ Finset.Icc 1 Q₀,
          ∑ v ∈ (Finset.range q).filter (fun v => Nat.gcd v q = 1),
            ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((v : ℝ) / q)‖ ^ 2 :=
        Finset.sum_le_sum hstep3
    _ = ∑ p ∈ FP, ‖∑ n ∈ w', a n * eAt ((n : ℤ) - (n₀ : ℤ)) ((p.2 : ℝ) / p.1)‖ ^ 2 :=
        hstep4
    _ ≤ (1 / (1 / Q ^ 2) + 4 * π * F) * ∑ n ∈ w', ‖a n‖ ^ 2 := hstep5
    _ = (Q ^ 2 + 4 * π * F) * ∑ n ∈ w', ‖a n‖ ^ 2 := by rw [hone]
lemma window_integrable {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ)
    (d2 : ℝ) :
    MeasureTheory.Integrable
      (fun x : ℝ => ‖∑ i ∈ s.filter (fun i => |lam i - x| ≤ d2), c i‖ ^ 2) := by
  set I : ι → Set ℝ := fun i => Set.Icc (lam i - d2) (lam i + d2) with hIdef
  set U : ℝ → ℂ := fun x => ∑ i ∈ s, Set.indicator (I i) (fun _ => c i) x with hUdef
  have hmem : ∀ (i : ι) (x : ℝ), x ∈ I i ↔ |lam i - x| ≤ d2 := by
    intro i x
    rw [hIdef]
    simp only [Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hU : ∀ x : ℝ, (∑ i ∈ s.filter (fun i => |lam i - x| ≤ d2), c i) = U x := by
    intro x
    rw [hUdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Set.indicator_apply]
    by_cases h : x ∈ I i
    · rw [if_pos ((hmem i x).mp h), if_pos h]
    · rw [if_neg (fun hc => h ((hmem i x).mpr hc)), if_neg h]
  have hprod : ∀ (i j : ι) (x : ℝ),
      Set.indicator (I i) (fun _ => c i) x * conj (Set.indicator (I j) (fun _ => c j) x)
        = Set.indicator (I i ∩ I j) (fun _ => c i * conj (c j)) x := by
    intro i j x
    by_cases h1 : x ∈ I i <;> by_cases h2 : x ∈ I j <;>
      simp [h1, h2]
  have hIint : ∀ i j : ι, MeasureTheory.Integrable
      (fun x => Set.indicator (I i ∩ I j) (fun _ => c i * conj (c j)) x) := by
    intro i j
    rw [MeasureTheory.integrable_indicator_iff
      ((measurableSet_Icc).inter (measurableSet_Icc))]
    refine MeasureTheory.integrableOn_const ?_
    refine ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hCint : MeasureTheory.Integrable (fun x => U x * conj (U x)) := by
    have hpt : ∀ x : ℝ, U x * conj (U x)
        = ∑ i ∈ s, ∑ j ∈ s, Set.indicator (I i ∩ I j) (fun _ => c i * conj (c j)) x := by
      intro x
      rw [hUdef]
      simp only
      rw [map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hprod i j x
    refine MeasureTheory.Integrable.congr ?_
      (Filter.Eventually.of_forall fun x => (hpt x).symm)
    exact MeasureTheory.integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => hIint i j
  have hre := hCint.re
  refine MeasureTheory.Integrable.congr hre
    (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [hU x]
  exact (norm_sq_eq_mul_conj_re (U x)).symm
lemma coprime_of_minFac {Q : ℝ} {n : ℕ} (h : Q < (n.minFac : ℝ)) {q : ℕ}
    (h1 : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q) : Nat.Coprime n q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h2
  set g : ℕ := Nat.gcd n q with hgdef
  have hg1 : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
  have hg2 : 2 ≤ g := by omega
  set p : ℕ := g.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left n q)
  have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right n q)
  have h3 : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
  have h4 : p ≤ q := Nat.le_of_dvd (by omega) hpq
  have h5 : (n.minFac : ℝ) ≤ q := by exact_mod_cast le_trans h3 h4
  linarith
lemma exp_ratio_bound {T : ℝ} (hT : 1 ≤ T) :
    24 * π * T * (Real.exp (π / (4 * T)) - 1) ≤ 91 := by
  have hT0 : (0 : ℝ) < T := by linarith
  set u : ℝ := π / (4 * T) with hudef
  have hu0 : 0 < u := by positivity
  have huπ4 : u ≤ π / 4 := by
    rw [hudef]
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    linarith
  have hπ : π < 3.1416 := Real.pi_lt_d4
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_pos hu0]
    nlinarith
  have hexp := Real.exp_bound hu1 (by norm_num : 0 < 3)
  have hsum : ∑ i ∈ Finset.range 3, u ^ i / (Nat.factorial i) = 1 + u + u ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  rw [hsum] at hexp
  have hcube2 : Real.exp u - 1 ≤ u + u ^ 2 / 2 + (2 / 9) * u ^ 3 := by
    have h5 := le_trans (le_abs_self _) hexp
    rw [abs_of_pos hu0] at h5
    norm_num [Nat.factorial] at h5
    nlinarith [h5]
  have hTu : T * u = π / 4 := by
    rw [hudef]
    field_simp
  have hexpand : 24 * π * T * (u + u ^ 2 / 2 + (2 / 9) * u ^ 3)
      = 6 * π ^ 2 + 3 * π ^ 2 * u + (4 * π ^ 2 / 3) * u ^ 2 := by
    have h1 : 24 * π * T * u = 6 * π ^ 2 := by
      rw [show 24 * π * T * u = 24 * π * (T * u) by ring, hTu]
      ring
    have h2 : 24 * π * T * (u ^ 2 / 2) = 3 * π ^ 2 * u := by
      rw [show 24 * π * T * (u ^ 2 / 2) = 12 * π * (T * u) * u by ring, hTu]
      ring
    have h3 : 24 * π * T * ((2 / 9) * u ^ 3) = (4 * π ^ 2 / 3) * u ^ 2 := by
      rw [show 24 * π * T * ((2 / 9) * u ^ 3) = (16 / 3) * π * (T * u) * u ^ 2 by ring, hTu]
      ring
    linarith [h1, h2, h3]
  have hbound : 24 * π * T * (Real.exp u - 1)
      ≤ 6 * π ^ 2 + 3 * π ^ 2 * u + (4 * π ^ 2 / 3) * u ^ 2 := by
    rw [← hexpand]
    refine mul_le_mul_of_nonneg_left hcube2 (by positivity)
  have hufin : 3 * π ^ 2 * u + (4 * π ^ 2 / 3) * u ^ 2
      ≤ 3 * π ^ 2 * (π / 4) + (4 * π ^ 2 / 3) * (π / 4) ^ 2 := by
    have h1 : u ^ 2 ≤ (π / 4) ^ 2 := by nlinarith
    nlinarith [Real.pi_pos, sq_nonneg π]
  have hnum : 6 * π ^ 2 + 3 * π ^ 2 * (π / 4) + (4 * π ^ 2 / 3) * (π / 4) ^ 2 ≤ 91 := by
    have hπ0 : (3 : ℝ) < π := Real.pi_gt_three
    have h2 : π ^ 2 < 9.8697 := by nlinarith
    have h3 : π ^ 3 < 31.007 := by nlinarith
    have h4 : π ^ 4 < 97.42 := by nlinarith
    nlinarith [h2, h3, h4]
  linarith
lemma pointwise_window_bound {Q T : ℝ} (hQ : 2 ≤ Q) (hT : 1 ≤ T)
    (s : Finset ℕ) (a : ℕ → ℂ) (hsift : ∀ n ∈ s, Q < (n.minFac : ℝ)) (x : ℝ) :
    ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f)
        * ∑ ψ ∈ primChars f,
            ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
              a n * ψ ((n : ZMod f))‖ ^ 2
      ≤ ∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
          (Q ^ 2 + 2 * π * (Real.exp (π / (4 * T)) - 1) * n + 4 * π) * ‖a n‖ ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  set δ2 : ℝ := π / (8 * T) with hδ2def
  set W : Finset ℕ := s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ δ2) with hWdef
  have hn2 : ∀ n ∈ W, 2 ≤ n := by
    intro n hn
    have hns : n ∈ s := Finset.mem_of_mem_filter n hn
    have h1 := hsift n hns
    by_contra h2
    interval_cases n
    · rw [Nat.minFac_zero] at h1
      norm_num at h1
      linarith
    · rw [Nat.minFac_one] at h1
      norm_num at h1
      linarith
  rcases W.eq_empty_or_nonempty with hW | hW
  · rw [hW]
    simp only [Finset.sum_empty, norm_zero]
    rw [show (0 : ℝ) = ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) * ∑ _ψ ∈ primChars f,
        ((0 : ℝ) ^ 2) from by simp]
    simp
  · set A : ℕ := W.min' hW with hAdef
    set B : ℕ := W.max' hW with hBdef
    set n₀ : ℕ := (A + B) / 2 with hn₀def
    set F : ℝ := ((B : ℝ) - A) / 2 + 1 with hFdef
    have hAB : A ≤ B := W.min'_le _ (W.max'_mem hW)
    have hABR : (A : ℝ) ≤ B := by exact_mod_cast hAB
    have hF : 0 < F := by rw [hFdef]; linarith
    have hwin : ∀ n ∈ W, Real.exp (-x - δ2) ≤ (n : ℝ)
        ∧ (n : ℝ) ≤ Real.exp (-x + δ2) := by
      intro n hn
      have h1 : |(-Real.log n) - x| ≤ δ2 := (Finset.mem_filter.mp hn).2
      have h2 : 2 ≤ n := hn2 n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [abs_le] at h1
      constructor
      · calc Real.exp (-x - δ2) ≤ Real.exp (Real.log n) :=
            Real.exp_le_exp.mpr (by linarith [h1.2])
          _ = n := Real.exp_log hn0
      · calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
          _ ≤ Real.exp (-x + δ2) := Real.exp_le_exp.mpr (by linarith [h1.1])
    have hAlow : Real.exp (-x - δ2) ≤ (A : ℝ) := (hwin A (W.min'_mem hW)).1
    have hBhigh : (B : ℝ) ≤ Real.exp (-x + δ2) := (hwin B (W.max'_mem hW)).2
    have hn₀bounds : 2 * n₀ ≤ A + B ∧ A + B ≤ 2 * n₀ + 1 := by
      rw [hn₀def]
      omega
    have hνF : ∀ n ∈ W, |(n : ℝ) - (n₀ : ℝ)| ≤ F := by
      intro n hn
      have h1 : A ≤ n := W.min'_le n hn
      have h2 : n ≤ B := W.le_max' n hn
      have h1R : (A : ℝ) ≤ n := by exact_mod_cast h1
      have h2R : (n : ℝ) ≤ B := by exact_mod_cast h2
      have h3 : (2 * n₀ : ℝ) ≤ A + B := by exact_mod_cast hn₀bounds.1
      have h4 : ((A : ℝ) + B) ≤ 2 * n₀ + 1 := by exact_mod_cast hn₀bounds.2
      rw [abs_le, hFdef]
      constructor <;> linarith
    have hcop : ∀ n ∈ W, ∀ q : ℕ, 1 ≤ q → q ≤ ⌊Q⌋₊ → Nat.Coprime n q := by
      intro n hn q hq1 hq2
      have hns : n ∈ s := Finset.mem_of_mem_filter n hn
      refine coprime_of_minFac (hsift n hns) hq1 ?_
      calc (q : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by exact_mod_cast hq2
        _ ≤ Q := Nat.floor_le (by linarith)
    have hmain := window_sieve hQ W a n₀ hF hcop hνF
    set ρ : ℝ := Real.exp (π / (4 * T)) - 1 with hρdef
    have hρ0 : 0 ≤ ρ := by
      rw [hρdef]
      have := Real.one_le_exp (show (0 : ℝ) ≤ π / (4 * T) by positivity)
      linarith
    have hBA : ∀ n ∈ W, (B : ℝ) - A ≤ ρ * n := by
      intro n hn
      have h1 : (A : ℝ) ≤ n := by exact_mod_cast W.min'_le n hn
      have h2 : Real.exp (-x + δ2) = Real.exp (-x - δ2) * Real.exp (π / (4 * T)) := by
        rw [← Real.exp_add]
        congr 1
        rw [hδ2def]
        field_simp
        ring
      have h3 : (B : ℝ) - A ≤ Real.exp (-x - δ2) * ρ := by
        rw [hρdef]
        nlinarith [hAlow, hBhigh, h2, Real.exp_pos (-x - δ2)]
      calc (B : ℝ) - A ≤ Real.exp (-x - δ2) * ρ := h3
        _ ≤ (n : ℝ) * ρ := by
            refine mul_le_mul_of_nonneg_right ?_ hρ0
            linarith [hAlow]
        _ = ρ * n := by ring
    have hweight : ∀ n ∈ W, (Q ^ 2 + 4 * π * F) * ‖a n‖ ^ 2
        ≤ (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2 := by
      intro n hn
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 := hBA n hn
      rw [hFdef]
      have hπ0 := Real.pi_pos
      nlinarith [h1]
    calc ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f)
          * ∑ ψ ∈ primChars f, ‖∑ n ∈ W, a n * ψ ((n : ZMod f))‖ ^ 2
        ≤ (Q ^ 2 + 4 * π * F) * ∑ n ∈ W, ‖a n‖ ^ 2 := hmain
      _ = ∑ n ∈ W, (Q ^ 2 + 4 * π * F) * ‖a n‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ W, (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2 :=
          Finset.sum_le_sum hweight
lemma integral_window_weight {T : ℝ} (hT : 1 ≤ T) (s : Finset ℕ) (g : ℕ → ℝ) :
    ∫ x : ℝ, ∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)), g n
      = (π / (4 * T)) * ∑ n ∈ s, g n := by
  have hT0 : (0 : ℝ) < T := by linarith
  set δ2 : ℝ := π / (8 * T) with hδ2def
  have hδ2 : 0 < δ2 := by rw [hδ2def]; positivity
  set I : ℕ → Set ℝ := fun n => Set.Icc (-Real.log n - δ2) (-Real.log n + δ2) with hIdef
  have hmem : ∀ (n : ℕ) (x : ℝ), x ∈ I n ↔ |(-Real.log n) - x| ≤ δ2 := by
    intro n x
    rw [hIdef]
    simp only [Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hpt : ∀ x : ℝ, ∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ δ2), g n
      = ∑ n ∈ s, Set.indicator (I n) (fun _ => g n) x := by
    intro x
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Set.indicator_apply]
    by_cases h : x ∈ I n
    · rw [if_pos ((hmem n x).mp h), if_pos h]
    · rw [if_neg (fun hc => h ((hmem n x).mpr hc)), if_neg h]
  have hIint : ∀ n : ℕ, MeasureTheory.Integrable
      (fun x => Set.indicator (I n) (fun _ => g n) x) := by
    intro n
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
    refine MeasureTheory.integrableOn_const ?_
    refine ne_of_lt ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  rw [MeasureTheory.integral_finsetSum _ (fun n _ => hIint n)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc,
    MeasureTheory.measureReal_def]
  rw [Real.volume_Icc, smul_eq_mul]
  have h1 : (-Real.log n + δ2) - (-Real.log n - δ2) = 2 * δ2 := by ring
  rw [h1, ENNReal.toReal_ofReal (by positivity)]
  rw [hδ2def]
  congr 1
  field_simp
  ring
lemma window_sum_integrable (s : Finset ℕ) (g : ℕ → ℝ) (lam : ℕ → ℝ) (d2 : ℝ) :
    MeasureTheory.Integrable
      (fun x : ℝ => ∑ n ∈ s.filter (fun n : ℕ => |lam n - x| ≤ d2), g n) := by
  set I : ℕ → Set ℝ := fun n => Set.Icc (lam n - d2) (lam n + d2) with hIdef
  have hmem : ∀ (n : ℕ) (x : ℝ), x ∈ I n ↔ |lam n - x| ≤ d2 := by
    intro n x
    rw [hIdef]
    simp only [Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hpt : ∀ x : ℝ, ∑ n ∈ s.filter (fun n : ℕ => |lam n - x| ≤ d2), g n
      = ∑ n ∈ s, Set.indicator (I n) (fun _ => g n) x := by
    intro x
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Set.indicator_apply]
    by_cases h : x ∈ I n
    · rw [if_pos ((hmem n x).mp h), if_pos h]
    · rw [if_neg (fun hc => h ((hmem n x).mpr hc)), if_neg h]
  refine MeasureTheory.Integrable.congr ?_ (Filter.Eventually.of_forall fun x => (hpt x).symm)
  refine MeasureTheory.integrable_finsetSum _ fun n _ => ?_
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
  refine MeasureTheory.integrableOn_const (ne_of_lt ?_)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top
set_option maxHeartbeats 2000000 in
theorem presifted_large_sieve {Q T : ℝ} (hQ : 2 ≤ Q) (hT : 1 ≤ T)
    (s : Finset ℕ) (a : ℕ → ℂ)
    (hsift : ∀ n ∈ s, Q < (n.minFac : ℝ)) :
    ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
      ∑ ψ ∈ primChars f,
        ∫ t in (-T)..T,
          ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
    ≤ 100 * ∑ n ∈ s, ((n : ℝ) + Q ^ 2 * T) * ‖a n‖ ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hπ0 := Real.pi_pos
  have hn2 : ∀ n ∈ s, 2 ≤ n := by
    intro n hn
    have h1 := hsift n hn
    by_contra h2
    interval_cases n
    · rw [Nat.minFac_zero] at h1
      norm_num at h1
      linarith
    · rw [Nat.minFac_one] at h1
      norm_num at h1
      linarith
  set ρ : ℝ := Real.exp (π / (4 * T)) - 1 with hρdef
  have hA : ∀ f ∈ Finset.Icc 1 ⌊Q⌋₊, ∀ ψ ∈ primChars f,
      (∫ t in (-T)..T, ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
        ≤ 48 * T ^ 2 / π * ∫ x : ℝ,
            ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
              (a n * ψ ((n : ZMod f)))‖ ^ 2 := by
    intro f _ ψ _
    have hconv : ∀ t : ℝ, (∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))
        = ∑ n ∈ s, (a n * ψ ((n : ZMod f)))
            * Complex.exp (((-Real.log n) * t : ℝ) * Complex.I) := by
      intro t
      refine Finset.sum_congr rfl fun n hn => ?_
      have h2 : 2 ≤ n := hn2 n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      congr 1
      rw [Complex.cpow_def_of_ne_zero hn0]
      congr 1
      rw [show ((n : ℕ) : ℂ) = (((n : ℕ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (Nat.cast_nonneg n)]
      push_cast
      ring
    have hcong : (∫ t in (-T)..T, ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2)
        = ∫ t in (-T)..T, ‖∑ n ∈ s, (a n * ψ ((n : ZMod f)))
            * Complex.exp (((-Real.log n) * t : ℝ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by rw [hconv t]
    rw [hcong]
    exact t_integral_le hT s (fun n => a n * ψ ((n : ZMod f))) (fun n => -Real.log n)
  have hlognn : ∀ f ∈ Finset.Icc 1 ⌊Q⌋₊, 0 ≤ Real.log (Q / f) := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := Finset.mem_Icc.mp hf
    have hfR : (f : ℝ) ≤ Q := le_trans (by exact_mod_cast hf2) (Nat.floor_le (by linarith))
    have hf0 : (0 : ℝ) < f := by exact_mod_cast hf1
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hf0]
    linarith
  have hB : ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
        ∑ ψ ∈ primChars f,
          ∫ t in (-T)..T, ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
      ≤ ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
          ∑ ψ ∈ primChars f, 48 * T ^ 2 / π * ∫ x : ℝ,
            ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
              (a n * ψ ((n : ZMod f)))‖ ^ 2 := by
    refine Finset.sum_le_sum fun f hf => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hlognn f hf)
    exact Finset.sum_le_sum fun ψ hψ => hA f hf ψ hψ
  have hWint : ∀ (f : ℕ) (ψ : DirichletCharacter ℂ f), MeasureTheory.Integrable
      (fun x : ℝ => ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
        (a n * ψ ((n : ZMod f)))‖ ^ 2) :=
    fun f ψ => window_integrable s (fun n => a n * ψ ((n : ZMod f)))
      (fun n => -Real.log n) (π / (8 * T))
  have hswap : ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
        ∑ ψ ∈ primChars f, 48 * T ^ 2 / π * ∫ x : ℝ,
          ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
            (a n * ψ ((n : ZMod f)))‖ ^ 2
      = 48 * T ^ 2 / π * ∫ x : ℝ, ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
          ∑ ψ ∈ primChars f,
            ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
              (a n * ψ ((n : ZMod f)))‖ ^ 2 := by
    have h1 : ∀ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
          ∑ ψ ∈ primChars f, 48 * T ^ 2 / π * ∫ x : ℝ,
            ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
              (a n * ψ ((n : ZMod f)))‖ ^ 2
        = 48 * T ^ 2 / π * ∫ x : ℝ, Real.log (Q / f) *
            ∑ ψ ∈ primChars f,
              ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
                (a n * ψ ((n : ZMod f)))‖ ^ 2 := by
      intro f _
      rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum _ (fun ψ _ => hWint f ψ),
        MeasureTheory.integral_const_mul]
      ring
    have h2 : ∀ f : ℕ, MeasureTheory.Integrable (fun x : ℝ => Real.log (Q / f) *
        ∑ ψ ∈ primChars f,
          ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
            (a n * ψ ((n : ZMod f)))‖ ^ 2) := fun f =>
      (MeasureTheory.integrable_finsetSum _ (fun ψ _ => hWint f ψ)).const_mul _
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      ← MeasureTheory.integral_finsetSum _ (fun f _ => h2 f)]
  have hHint : MeasureTheory.Integrable (fun x : ℝ =>
      ∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
        (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2) :=
    window_sum_integrable s _ _ _
  have hC : (∫ x : ℝ, ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
        ∑ ψ ∈ primChars f,
          ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
            (a n * ψ ((n : ZMod f)))‖ ^ 2)
      ≤ ∫ x : ℝ, ∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
          (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2 := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hHint ?_
    · refine Filter.Eventually.of_forall fun x => ?_
      refine Finset.sum_nonneg fun f hf => ?_
      exact mul_nonneg (hlognn f hf) (Finset.sum_nonneg fun ψ _ => by positivity)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact pointwise_window_bound hQ hT s a hsift x
  have hD : (∫ x : ℝ, ∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
        (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2)
      = (π / (4 * T)) * ∑ n ∈ s, (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2 :=
    integral_window_weight hT s _
  have hconst : 48 * T ^ 2 / π * (π / (4 * T)) = 12 * T := by
    field_simp
    ring
  have hnum : ∀ n ∈ s, 12 * T * ((Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2)
      ≤ 100 * (((n : ℝ) + Q ^ 2 * T) * ‖a n‖ ^ 2) := by
    intro n _
    have h91 := exp_ratio_bound hT
    have hρ0 : 0 ≤ ρ := by
      rw [hρdef]
      have := Real.one_le_exp (show (0 : ℝ) ≤ π / (4 * T) by positivity)
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hQ4 : (4 : ℝ) ≤ Q ^ 2 := by nlinarith
    have hπd4 : π < 3.1416 := Real.pi_lt_d4
    have e1 : 12 * T * (2 * π * ρ) * n ≤ 91 * n := by
      have h2 : 24 * π * T * ρ ≤ 91 := by
        rw [hρdef]
        exact h91
      nlinarith [mul_le_mul_of_nonneg_right h2 hn0]
    have e2 : 12 * T * (4 * π) ≤ 12 * π * (Q ^ 2 * T) := by
      have h4 : (0 : ℝ) ≤ 12 * π * ((Q ^ 2 - 4) * T) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) hT0.le)
      nlinarith [h4]
    have e3 : 12 * π * (Q ^ 2 * T) ≤ 38 * (Q ^ 2 * T) := by
      have h3 : (0 : ℝ) ≤ Q ^ 2 * T := by positivity
      nlinarith
    have hcoef : 12 * T * (Q ^ 2 + 2 * π * ρ * n + 4 * π)
        ≤ 100 * ((n : ℝ) + Q ^ 2 * T) := by
      nlinarith [e1, e2, e3]
    have ha0 : (0 : ℝ) ≤ ‖a n‖ ^ 2 := by positivity
    calc 12 * T * ((Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2)
        = (12 * T * (Q ^ 2 + 2 * π * ρ * n + 4 * π)) * ‖a n‖ ^ 2 := by ring
      _ ≤ (100 * ((n : ℝ) + Q ^ 2 * T)) * ‖a n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef ha0
      _ = 100 * (((n : ℝ) + Q ^ 2 * T) * ‖a n‖ ^ 2) := by ring
  calc ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
        ∑ ψ ∈ primChars f,
          ∫ t in (-T)..T, ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
      ≤ ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
          ∑ ψ ∈ primChars f, 48 * T ^ 2 / π * ∫ x : ℝ,
            ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
              (a n * ψ ((n : ZMod f)))‖ ^ 2 := hB
    _ = 48 * T ^ 2 / π * ∫ x : ℝ, ∑ f ∈ Finset.Icc 1 ⌊Q⌋₊, Real.log (Q / f) *
          ∑ ψ ∈ primChars f,
            ‖∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
              (a n * ψ ((n : ZMod f)))‖ ^ 2 := hswap
    _ ≤ 48 * T ^ 2 / π * ∫ x : ℝ,
          ∑ n ∈ s.filter (fun n : ℕ => |(-Real.log n) - x| ≤ π / (8 * T)),
            (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 48 * T ^ 2 / π * ((π / (4 * T)) * ∑ n ∈ s,
          (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2) := by rw [hD]
    _ = 12 * T * ∑ n ∈ s, (Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2 := by
        rw [← mul_assoc, hconst]
    _ = ∑ n ∈ s, 12 * T * ((Q ^ 2 + 2 * π * ρ * n + 4 * π) * ‖a n‖ ^ 2) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ s, 100 * (((n : ℝ) + Q ^ 2 * T) * ‖a n‖ ^ 2) :=
        Finset.sum_le_sum hnum
    _ = 100 * ∑ n ∈ s, ((n : ℝ) + Q ^ 2 * T) * ‖a n‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
end LargeSieve
end Carmichael
end
section
open Complex Finset MeasureTheory Set
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael.CensusMid
lemma sum_log_sq_div_le {X₂ : ℝ} (hX₂ : Real.exp 20 ≤ X₂) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ (p : ℝ) ≤ X₂) :
    ∑ p ∈ s, (Real.log p) ^ 2 / (p : ℝ)
      ≤ 3 * Real.exp 1 ^ 2 * (Real.log X₂) ^ 2 := by
  have hX₂pos : 0 < X₂ := lt_of_lt_of_le (Real.exp_pos _) hX₂
  have hℓ : 20 ≤ Real.log X₂ := by
    have := Real.log_le_log (Real.exp_pos 20) hX₂
    rwa [Real.log_exp] at this
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = Real.log X₂ := ⟨_, rfl⟩
  rw [← hℓdef] at hℓ ⊢
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = 1 / ℓ := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hu20 : u ≤ 1/20 := by
    rw [hudef, div_le_div_iff₀ hℓ0 (by norm_num)]
    linarith
  have huℓ : u * ℓ = 1 := by rw [hudef]; field_simp
  set f : ℕ → ℝ := fun n =>
    vonMangoldt n * (Real.log n) ^ 1 * (n : ℝ) ^ (-(1 + u)) with hf
  have hfnonneg : ∀ n, 0 ≤ f n := by
    intro n
    simp only [hf]
    have h1 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have h2 := Real.log_natCast_nonneg n
    have h3 : (0:ℝ) ≤ (n : ℝ) ^ (-(1 + u)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  have hsum : Summable f := summable_vonMangoldt_log_pow_rpow hu0 1
  have htsum : ∑' n, f n ≤ (Nat.factorial 1 : ℝ) * Real.exp 1 * ((1 : ℕ) + 2) / u ^ (1 + 1) :=
    tsum_vonMangoldt_log_pow_rpow_le' hu0 hu20 1
  have hpart : ∑ p ∈ s, f p ≤ ∑' n, f n :=
    hsum.sum_le_tsum s (fun n _ => hfnonneg n)
  have hterm : ∀ p ∈ s, (Real.log p) ^ 2 / (p : ℝ) ≤ Real.exp 1 * f p := by
    intro p hp
    obtain ⟨hprime, hpX⟩ := hs p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hΛ : vonMangoldt p = Real.log p := ArithmeticFunction.vonMangoldt_apply_prime hprime
    have hpu : (p : ℝ) ^ u ≤ Real.exp 1 := by
      calc (p : ℝ) ^ u ≤ X₂ ^ u := Real.rpow_le_rpow hp0.le hpX hu0.le
        _ = Real.exp (Real.log X₂ * u) := Real.rpow_def_of_pos hX₂pos u
        _ = Real.exp 1 := by rw [← hℓdef, mul_comm, huℓ]
    have hpu0 : 0 < (p : ℝ) ^ u := Real.rpow_pos_of_pos hp0 u
    have hsplit : (p : ℝ) ^ (-(1 + u)) = (p : ℝ)⁻¹ * ((p : ℝ) ^ u)⁻¹ := by
      rw [show -(1 + u) = (-1) + (-u) by ring, Real.rpow_add hp0, Real.rpow_neg_one,
        Real.rpow_neg hp0.le]
    simp only [hf, hΛ, pow_one, hsplit]
    have hlog0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hkey : 1 ≤ Real.exp 1 * ((p : ℝ) ^ u)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpu0]
      linarith
    have hL2 : 0 ≤ (Real.log p) ^ 2 / (p : ℝ) := by positivity
    calc (Real.log p) ^ 2 / (p : ℝ) = (Real.log p) ^ 2 / (p : ℝ) * 1 := by ring
      _ ≤ (Real.log p) ^ 2 / (p : ℝ) * (Real.exp 1 * ((p : ℝ) ^ u)⁻¹) :=
          mul_le_mul_of_nonneg_left hkey hL2
      _ = Real.exp 1 * (Real.log p * Real.log p * ((p : ℝ)⁻¹ * ((p : ℝ) ^ u)⁻¹)) := by
          field_simp
  calc ∑ p ∈ s, (Real.log p) ^ 2 / (p : ℝ)
      ≤ ∑ p ∈ s, Real.exp 1 * f p := Finset.sum_le_sum hterm
    _ = Real.exp 1 * ∑ p ∈ s, f p := by rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * ∑' n, f n :=
        mul_le_mul_of_nonneg_left hpart (Real.exp_pos _).le
    _ ≤ Real.exp 1 * ((Nat.factorial 1 : ℝ) * Real.exp 1 * ((1 : ℕ) + 2) / u ^ (1 + 1)) :=
        mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
    _ = 3 * Real.exp 1 ^ 2 * ℓ ^ 2 := by
        have hℓne : ℓ ≠ 0 := hℓ0.ne'
        have h1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num [Nat.factorial]
        have h2 : ((1 : ℕ) : ℝ) + 2 = 3 := by norm_num
        rw [h1, h2, hudef, div_pow, one_pow]
        rw [div_div_eq_mul_div]
        ring
lemma card_badChars_one (σ ν : ℝ) : (Census.badChars σ ν 1).card ≤ 1 := by
  have h1 : (Census.badChars σ ν 1).card
      ≤ (univ : Finset (DirichletCharacter ℂ 1)).card := by
    rw [Census.badChars, dif_neg (by norm_num : (1:ℕ) ≠ 0)]
    exact Finset.card_filter_le _ _
  have h2 : (univ : Finset (DirichletCharacter ℂ 1)).card = 1 := by
    have h3 := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 1
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h3, Nat.totient_one]
  omega
lemma exp_one_sq_lt : Real.exp 1 ^ 2 < 7.39 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith
lemma const_le_exp_43 : (1870000000000000000 : ℝ) ≤ Real.exp 43 := by
  have h := Real.exp_one_gt_d9
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  have hpow : (2.7 : ℝ) ^ 43 ≤ Real.exp 1 ^ 43 :=
    pow_le_pow_left₀ (by norm_num) h27 43
  rw [Real.exp_one_pow] at hpow
  have h43 : ((43 : ℕ) : ℝ) = 43 := by norm_num
  rw [h43] at hpow
  have hnum : (1870000000000000000 : ℝ) ≤ (2.7 : ℝ) ^ 43 := by norm_num
  linarith
lemma pow_four_le_exp (M : ℝ) (hM : 0 ≤ M) :
    M ^ 4 ≤ 2400000000 * Real.exp (M / 100) := by
  have h := pow_le_factorial_mul_exp (x := M / 100) (by positivity) 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  have : (M / 100) ^ 4 = M ^ 4 / 100000000 := by ring
  rw [this] at h
  linarith
lemma budget_close {σ L η₀ η : ℝ} {R : ℕ} (hσ1 : σ ≤ 1) (hL : 500 < L)
    (hη₀ : η₀ = max (1 - σ) (1 / (12 * L))) (hη : η = 101 / 100 * η₀)
    (h : 2 * (7 / 50 * η₀) * (R : ℝ) * L
      ≤ 2457600 * Real.exp 1 ^ 2 * (Mdet η L : ℝ) ^ 4
          * Real.exp (6 * (Mdet η L : ℝ))) :
    (R : ℝ) ≤ Real.exp (118000000 + 1190000000 * (1 - σ) * L) := by
  have hL0 : 0 < L := by linarith
  have hσ0 : 0 ≤ 1 - σ := by linarith
  have hclamp : 1 / 12 ≤ η₀ * L := by
    have h1 : 1 / (12 * L) ≤ η₀ := by rw [hη₀]; exact le_max_right _ _
    calc 1 / 12 = 1 / (12 * L) * L := by field_simp
      _ ≤ η₀ * L := mul_le_mul_of_nonneg_right h1 hL0.le
  have hη₀0 : 0 ≤ η₀ := by
    rw [hη₀]; exact le_trans hσ0 (le_max_left _ _)
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (1 - σ) * L := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hfold : η₀ * L ≤ P + 1 / 12 := by
    have h1 : η₀ ≤ (1 - σ) + 1 / (12 * L) := by
      rw [hη₀]
      apply max_le
      · have : 0 ≤ 1 / (12 * L) := by positivity
        linarith
      · linarith
    calc η₀ * L ≤ ((1 - σ) + 1 / (12 * L)) * L := mul_le_mul_of_nonneg_right h1 hL0.le
      _ = P + 1 / 12 := by rw [hP]; field_simp
  have hηL : η * L ≤ 101 / 100 * (P + 1 / 12) := by
    rw [hη]
    calc 101 / 100 * η₀ * L = 101 / 100 * (η₀ * L) := by ring
      _ ≤ 101 / 100 * (P + 1 / 12) := by
          apply mul_le_mul_of_nonneg_left hfold (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Ndet η L := ⟨_, rfl⟩
  have hM : (Mdet η L : ℝ) = 6 * (N : ℝ) := by rw [Mdet_eq, hN]; push_cast; ring
  have hNlt : (N : ℝ) < 7 + 28800000 * η * L := by rw [hN]; exact Ndet_cast_lt η L hη0 hL0.le
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [hM] at h
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (6 * (6 * (N : ℝ))) := ⟨_, rfl⟩
  rw [← hX] at h
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  have hR1 : (7 / 300 : ℝ) * R ≤ 2457600 * Real.exp 1 ^ 2 * (6 * (N : ℝ)) ^ 4 * X := by
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have h2 : (7 / 300 : ℝ) * R ≤ 2 * (7 / 50 * η₀) * (R : ℝ) * L := by
      have : (2 : ℝ) * (7 / 50 * η₀) * (R : ℝ) * L = (7 / 25) * (η₀ * L) * R := by ring
      rw [this]
      have h3 : (7 / 25 : ℝ) * (1 / 12) ≤ (7 / 25) * (η₀ * L) :=
        mul_le_mul_of_nonneg_left hclamp (by norm_num)
      nlinarith
    linarith
  have hM4 := pow_four_le_exp (6 * (N : ℝ)) (by positivity)
  have he2 := exp_one_sq_lt
  have he2_0 : 0 ≤ Real.exp 1 ^ 2 := by positivity
  have hE0 : 0 < Real.exp (6 * (N : ℝ) / 100) := Real.exp_pos _
  have hM4_0 : 0 ≤ (6 * (N : ℝ)) ^ 4 := by positivity
  have hR2 : (7 / 300 : ℝ) * R
      ≤ 2457600 * 7.39 * (2400000000 * Real.exp (6 * (N : ℝ) / 100)) * X := by
    calc (7 / 300 : ℝ) * R ≤ 2457600 * Real.exp 1 ^ 2 * (6 * (N : ℝ)) ^ 4 * X := hR1
      _ ≤ 2457600 * 7.39 * (6 * (N : ℝ)) ^ 4 * X := by
          apply mul_le_mul_of_nonneg_right _ hX0.le
          apply mul_le_mul_of_nonneg_right _ hM4_0
          apply mul_le_mul_of_nonneg_left he2.le (by norm_num)
      _ ≤ 2457600 * 7.39 * (2400000000 * Real.exp (6 * (N : ℝ) / 100)) * X := by
          apply mul_le_mul_of_nonneg_right _ hX0.le
          apply mul_le_mul_of_nonneg_left hM4 (by norm_num)
  have hR3 : (R : ℝ) ≤ Real.exp 43 * (Real.exp (6 * (N : ℝ) / 100) * X) := by
    have hc := const_le_exp_43
    have hEX : 0 ≤ Real.exp (6 * (N : ℝ) / 100) * X := by positivity
    have h1 : (R : ℝ) ≤ (300 / 7) * (2457600 * 7.39 * 2400000000)
        * (Real.exp (6 * (N : ℝ) / 100) * X) := by
      have := hR2
      nlinarith
    have h2 : (300 / 7 : ℝ) * (2457600 * 7.39 * 2400000000) ≤ 1870000000000000000 := by
      norm_num
    calc (R : ℝ) ≤ (300 / 7) * (2457600 * 7.39 * 2400000000)
          * (Real.exp (6 * (N : ℝ) / 100) * X) := h1
      _ ≤ 1870000000000000000 * (Real.exp (6 * (N : ℝ) / 100) * X) :=
          mul_le_mul_of_nonneg_right h2 hEX
      _ ≤ Real.exp 43 * (Real.exp (6 * (N : ℝ) / 100) * X) :=
          mul_le_mul_of_nonneg_right hc hEX
  rw [hX, ← Real.exp_add, ← Real.exp_add] at hR3
  refine hR3.trans (Real.exp_le_exp.mpr ?_)
  have hslope : 1190000000 * (1 - σ) * L = 1190000000 * P := by rw [hP]; ring
  rw [hslope]
  nlinarith [hNlt, hηL, hP0, hN0]
section Window
variable {q : ℕ}
lemma measurable_uncurry_primeWindowSum (χ : DirichletCharacter ℂ q) (X : ℝ) :
    Measurable (fun p : ℝ × ℝ => primeWindowSum χ p.1 X p.2) := by
  have hH : Measurable (fun p : ℝ × ℕ =>
      ∑ n ∈ (Finset.Icc 1 p.2).filter (fun n : ℕ => n.Prime ∧ X < (n : ℝ)),
        χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (p.1 : ℂ) * Complex.I)) := by
    refine measurable_from_prod_countable_left fun m => ?_
    show Measurable (fun τ : ℝ =>
      ∑ n ∈ (Finset.Icc 1 m).filter (fun n : ℕ => n.Prime ∧ X < (n : ℝ)),
        χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (τ : ℂ) * Complex.I))
    refine Continuous.measurable ?_
    refine continuous_finsetSum _ fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine Continuous.mul continuous_const ?_
    refine Continuous.const_cpow ?_ (Or.inl hn0)
    fun_prop
  have hfl : Measurable (fun p : ℝ × ℝ => (p.1, ⌊p.2⌋₊)) :=
    measurable_fst.prodMk (Nat.measurable_floor.comp measurable_snd)
  have hcomp : (fun p : ℝ × ℝ => primeWindowSum χ p.1 X p.2)
      = (fun p : ℝ × ℕ =>
      ∑ n ∈ (Finset.Icc 1 p.2).filter (fun n : ℕ => n.Prime ∧ X < (n : ℝ)),
        χ n * (Real.log n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - (p.1 : ℂ) * Complex.I))
        ∘ (fun p : ℝ × ℝ => (p.1, ⌊p.2⌋₊)) := by
    funext p
    simp only [Function.comp, primeWindowSum]
  rw [hcomp]
  exact hH.comp hfl
lemma measurable_normSq_div (χ : DirichletCharacter ℂ q) (X : ℝ) :
    Measurable (Function.uncurry fun τ u : ℝ => ‖primeWindowSum χ τ X u‖ ^ 2 / u) :=
  ((measurable_uncurry_primeWindowSum χ X).norm.pow_const 2).div measurable_snd
lemma integrable_normSq_div (χ : DirichletCharacter ℂ q) {X₁ X₂ T : ℝ}
    (hX₁ : 0 < X₁) (hX₂ : Real.exp 20 ≤ X₂) :
    Integrable (Function.uncurry fun τ u : ℝ => ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u)
      ((volume.restrict (Ioc (-T) T)).prod (volume.restrict (Ioc X₁ X₂))) := by
  rw [Measure.prod_restrict]
  refine IntegrableOn.of_bound ?_ (measurable_normSq_div χ X₁).aestronglyMeasurable
    ((Real.exp 1 * (Real.log X₂ + 2)) ^ 2 / X₁) ?_
  · rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) ?_
    rintro ⟨τ, u⟩ ⟨_, hu⟩
    simp only [Function.uncurry_apply_pair]
    have hu0 : 0 < u := lt_trans hX₁ hu.1
    have hS := norm_primeWindowSum_le χ τ X₁ hX₂ hu.2
    have hB0 : 0 ≤ Real.exp 1 * (Real.log X₂ + 2) := le_trans (norm_nonneg _) hS
    have hnn : 0 ≤ ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u
        ≤ (Real.exp 1 * (Real.log X₂ + 2)) ^ 2 / u :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hS 2) hu0.le
      _ ≤ (Real.exp 1 * (Real.log X₂ + 2)) ^ 2 / X₁ :=
          div_le_div_of_nonneg_left (by positivity) hX₁ hu.1.le
end Window
lemma thirtysix_le_Mdet {η L : ℝ} (hη : 0 ≤ η) (hL : 0 ≤ L) :
    (36 : ℝ) ≤ (Mdet η L : ℝ) := by
  have h := six_le_Ndet η L hη hL
  rw [Mdet_eq]
  exact_mod_cast (by omega : 36 ≤ 6 * Ndet η L)
lemma exp_twenty_le_Xtwo {η L : ℝ} (hη0 : 0 < η) (hηup : η ≤ 1/5000) (hL : 0 ≤ L) :
    Real.exp 20 ≤ Xtwo η L := by
  have hM := thirtysix_le_Mdet hη0.le hL
  rw [Xtwo]
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ hη0]
  nlinarith
lemma perchar_window {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    {σ ν W L η r : ℝ}
    (hχ : χ ∈ Census.badChars σ ν d) (hd : 2 ≤ d)
    (hL : L = Real.log W) (hW : Real.exp 500 ≤ W)
    (hdW : (d : ℝ) ≤ W) (hνW : ν + 3 ≤ W)
    (hη0 : 0 < η) (hηup : η ≤ 1/5000) (hηlow : 1 ≤ 12 * η * L)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hσ1 : σ ≤ 1) (hdist : (1 - σ) ^ 2 + r ^ 2 ≤ η ^ 2) :
    2 * r ≤ η ^ 3 * (Mdet η L : ℝ) * Real.exp (6 * (Mdet η L : ℝ)) *
      ∫ u in Ioc (Xone η L) (Xtwo η L), ∫ τ in Ioc (-(ν + 1)) (ν + 1),
        ‖primeWindowSum χ τ (Xone η L) u‖ ^ 2 / u := by
  classical
  obtain ⟨hprim, hne⟩ := Census.mem_badChars.mp hχ
  obtain ⟨ρ, hρ⟩ := hne
  rw [mem_zeroFinset] at hρ
  obtain ⟨hρσ, hρ1, hρim, -, hρ0⟩ := hρ
  have hL500 : 500 ≤ L := by
    rw [hL]
    have := Real.log_le_log (Real.exp_pos 500) hW
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ, X₁ = Xone η L := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ, X₂ = Xtwo η L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η ^ 3 * (Mdet η L : ℝ) * Real.exp (6 * (Mdet η L : ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ν + 1 := ⟨_, rfl⟩
  rw [← hX₁, ← hX₂, ← hc, ← hT]
  have hX₁pos : 0 < X₁ := by rw [hX₁]; exact Xone_pos _ _
  have hX₁X₂ : X₁ ≤ X₂ := by rw [hX₁, hX₂]; exact (Xone_lt_Xtwo hη0 hL0.le).le
  have hX₂20 : Real.exp 20 ≤ X₂ := by rw [hX₂]; exact exp_twenty_le_Xtwo hη0 hηup hL0.le
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hint : Integrable (Function.uncurry fun τ u : ℝ => ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u)
      ((volume.restrict (Ioc (-T) T)).prod (volume.restrict (Ioc X₁ X₂))) :=
    integrable_normSq_div χ hX₁pos hX₂20
  have hGint : IntegrableOn
      (fun τ => ∫ u in Ioc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u) (Ioc (-T) T) :=
    hint.integral_prod_left
  have hGnn : ∀ τ, 0 ≤ ∫ u in Ioc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    intro τ
    refine setIntegral_nonneg measurableSet_Ioc fun u hu => ?_
    exact div_nonneg (by positivity) (le_of_lt (lt_trans hX₁pos hu.1))
  have hdet : ∀ τ ∈ Ioc (ρ.im - r) (ρ.im + r),
      (1 : ℝ) ≤ c * ∫ u in Ioc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    intro τ hτ
    have hτγ : |τ - ρ.im| ≤ r := by
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    have hτW : |τ| + 2 ≤ W := by
      have h1 : |τ| ≤ |ρ.im| + |τ - ρ.im| := by
        calc |τ| = |ρ.im + (τ - ρ.im)| := by ring_nf
          _ ≤ |ρ.im| + |τ - ρ.im| := abs_add_le _ _
      linarith
    have hdistρ : dist ρ (1 + τ * Complex.I) ≤ η := by
      have hd2 : dist ρ (1 + τ * Complex.I) ^ 2 ≤ η ^ 2 := by
        rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        have h1 : (ρ.re - 1) * (ρ.re - 1) ≤ (1 - σ) ^ 2 := by nlinarith
        have h2 := abs_le.mp hτγ
        have h3 : (ρ.im - τ) * (ρ.im - τ) ≤ r ^ 2 := by nlinarith
        nlinarith
      have hd0 : 0 ≤ dist ρ (1 + τ * Complex.I) := dist_nonneg
      nlinarith
    have hzero : ∃ ρ' : ℂ, DirichletCharacter.LFunction χ ρ' = 0 ∧
        dist ρ' (1 + τ * Complex.I) ≤ η := ⟨ρ, hρ0, hdistρ⟩
    have hηlow' : 1 ≤ 12 * η * Real.log W := by rw [← hL]; exact hηlow
    have := kderiv_detection hprim hd hdW hτW hW hη0 hηup hηlow' hzero
    rw [← hL, ← hX₁, ← hX₂, ← hc, intervalIntegral.integral_of_le hX₁X₂] at this
    exact this
  have hJsub : Ioc (ρ.im - r) (ρ.im + r) ⊆ Ioc (-T) T := by
    intro τ hτ
    rw [hT]
    have := abs_le.mp hρim
    constructor <;> linarith [hτ.1, hτ.2]
  have h1 : ∫ τ in Ioc (ρ.im - r) (ρ.im + r), (1 : ℝ)
      ≤ ∫ τ in Ioc (ρ.im - r) (ρ.im + r),
          c * ∫ u in Ioc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    refine setIntegral_mono_on (integrableOn_const ?_)
      ((hGint.mono_set hJsub).const_mul c) measurableSet_Ioc hdet
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have h2 : ∫ τ in Ioc (ρ.im - r) (ρ.im + r),
        c * ∫ u in Ioc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u
      ≤ ∫ τ in Ioc (-T) T,
        c * ∫ u in Ioc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    refine setIntegral_mono_set (hGint.const_mul c)
      (Filter.Eventually.of_forall fun τ => mul_nonneg hc0 (hGnn τ))
      (Filter.Eventually.of_forall fun τ hτ => hJsub hτ)
  have h3 : ∫ τ in Ioc (ρ.im - r) (ρ.im + r), (1 : ℝ) = 2 * r := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  have h4 : ∫ τ in Ioc (-T) T,
        c * ∫ u in Ioc X₁ X₂, ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u
      = c * ∫ u in Ioc X₁ X₂, ∫ τ in Ioc (-T) T,
          ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    rw [integral_const_mul]
    congr 1
    exact integral_integral_swap hint
  calc 2 * r = ∫ τ in Ioc (ρ.im - r) (ρ.im + r), (1 : ℝ) := h3.symm
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := h4
lemma sieve_at_u {σ ν W L X₁ X₂ : ℝ} {K : ℕ}
    (hL : L = Real.log W) (hW : Real.exp 500 ≤ W) (hν : 1 ≤ ν)
    (hKW : (K : ℝ) ≤ W) (hνW : ν + 3 ≤ W) (hX₁ : W ^ 5 ≤ X₁)
    (hX₂ : Real.exp 20 ≤ X₂) {u : ℝ} (hu : u ∈ Ioc X₁ X₂) :
    L * ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
        ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2
      ≤ 600 * Real.exp 1 ^ 2 * (Real.log X₂) ^ 2 := by
  classical
  have hW0 : 0 < W := lt_of_lt_of_le (Real.exp_pos _) hW
  have hW2 : 2 ≤ W := by
    have := Real.add_one_le_exp (500 : ℝ)
    linarith
  have hW1 : 1 ≤ W := by linarith
  have hL500 : 500 ≤ L := by
    rw [hL]
    have := Real.log_le_log (Real.exp_pos 500) hW
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  have hT : 1 ≤ ν + 1 := by linarith
  have hQ : 2 ≤ W ^ 2 := by nlinarith
  have hW5 : 0 < W ^ 5 := by positivity
  have hX₁pos : 0 < X₁ := lt_of_lt_of_le hW5 hX₁
  have hu0 : 0 < u := lt_trans hX₁pos hu.1
  set s : Finset ℕ :=
    (Finset.Icc 1 ⌊u⌋₊).filter (fun p : ℕ => p.Prime ∧ X₁ < (p : ℝ)) with hs
  set a : ℕ → ℂ := fun n => ((Real.log n / n : ℝ) : ℂ) with ha
  have hsmem : ∀ p ∈ s, p.Prime ∧ X₁ < (p : ℝ) ∧ (p : ℝ) ≤ u := by
    intro p hp
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hp
    refine ⟨hp.2.1, hp.2.2, ?_⟩
    have h1 : (p : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hp.1.2
    exact le_trans h1 (Nat.floor_le hu0.le)
  have hsift : ∀ n ∈ s, W ^ 2 < (n.minFac : ℝ) := by
    intro n hn
    obtain ⟨hp, hX, -⟩ := hsmem n hn
    rw [hp.minFac_eq]
    have : W ^ 2 ≤ W ^ 5 := pow_le_pow_right₀ hW1 (by norm_num)
    linarith
  have hsieve := LargeSieve.presifted_large_sieve hQ hT s a hsift
  have hid : ∀ (f : ℕ) (ψ : DirichletCharacter ℂ f) (t : ℝ),
      ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2
        = ‖primeWindowSum ψ t X₁ u‖ ^ 2 := by
    intro f ψ t
    have hsum_eq : ∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
        = primeWindowSum ψ t X₁ u := by
      unfold primeWindowSum
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hprime, -, -⟩ := hsmem p hp
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
      rw [show (-(1 : ℂ) - (t : ℂ) * Complex.I) = (-1) + (-(t : ℂ) * Complex.I) by ring,
        Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
      simp only [ha]
      push_cast
      ring
    rw [hsum_eq]
  have hlhs : L * ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
        ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2
      ≤ ∑ f ∈ Finset.Icc 1 ⌊W ^ 2⌋₊, Real.log (W ^ 2 / f) *
          ∑ ψ ∈ LargeSieve.primChars f, ∫ t in (-(ν + 1))..(ν + 1),
            ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hnn : ∀ f ∈ Finset.Icc 1 ⌊W ^ 2⌋₊, 0 ≤ Real.log (W ^ 2 / f) *
        ∑ ψ ∈ LargeSieve.primChars f, ∫ t in (-(ν + 1))..(ν + 1),
          ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
      intro f hf
      apply mul_nonneg
      · apply Real.log_nonneg
        rw [Finset.mem_Icc] at hf
        have hf1 : (1:ℝ) ≤ f := by exact_mod_cast hf.1
        have hfQ : (f : ℝ) ≤ W ^ 2 :=
          le_trans (by exact_mod_cast hf.2) (Nat.floor_le (by positivity))
        rw [le_div_iff₀ (by linarith)]
        linarith
      · apply Finset.sum_nonneg
        intro ψ _
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t _
        positivity
    have hsub : Finset.Icc 2 K ⊆ Finset.Icc 1 ⌊W ^ 2⌋₊ := by
      intro f hf
      rw [Finset.mem_Icc] at hf ⊢
      refine ⟨by omega, ?_⟩
      have h1 : (f : ℝ) ≤ W := le_trans (by exact_mod_cast hf.2) hKW
      have h2 : (f : ℝ) ≤ W ^ 2 := by nlinarith
      exact Nat.le_floor h2
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf _ => hnn f hf))
    refine Finset.sum_le_sum fun f hf => ?_
    rw [Finset.mem_Icc] at hf
    have : NeZero f := ⟨by omega⟩
    have hf0 : (0 : ℝ) < f := by exact_mod_cast (by omega : 0 < f)
    have hwt : L ≤ Real.log (W ^ 2 / f) := by
      rw [hL]
      apply Real.log_le_log hW0
      rw [le_div_iff₀ hf0]
      have hfW : (f : ℝ) ≤ W := le_trans (by exact_mod_cast hf.2) hKW
      nlinarith
    have hlog0 : 0 ≤ Real.log (W ^ 2 / f) := le_trans hL0.le hwt
    have hinner : ∑ χ ∈ Census.badChars σ ν f,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2
        ≤ ∑ ψ ∈ LargeSieve.primChars f, ∫ t in (-(ν + 1))..(ν + 1),
            ‖∑ n ∈ s, a n * ψ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
      have hsub' : Census.badChars σ ν f ⊆ LargeSieve.primChars f := by
        intro ψ hψ
        exact LargeSieve.mem_primChars.mpr (Census.mem_badChars.mp hψ).1
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub' ?_)
      · refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [intervalIntegral.integral_of_le (by linarith)]
        simp only [hid]
      · intro ψ _ _
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t _
        positivity
    have hinner0 : 0 ≤ ∑ χ ∈ Census.badChars σ ν f,
        ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2 := by
      apply Finset.sum_nonneg
      intro χ _
      apply setIntegral_nonneg measurableSet_Ioc
      intro t _
      positivity
    calc L * ∑ χ ∈ Census.badChars σ ν f,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2
        ≤ Real.log (W ^ 2 / f) * ∑ χ ∈ Census.badChars σ ν f,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwt hinner0
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner hlog0
  have hrhs : 100 * ∑ n ∈ s, ((n : ℝ) + (W ^ 2) ^ 2 * (ν + 1)) * ‖a n‖ ^ 2
      ≤ 600 * Real.exp 1 ^ 2 * (Real.log X₂) ^ 2 := by
    have h1 : ∀ n ∈ s, ((n : ℝ) + (W ^ 2) ^ 2 * (ν + 1)) * ‖a n‖ ^ 2
        ≤ 2 * ((Real.log n) ^ 2 / n) := by
      intro n hn
      obtain ⟨hp, hX, -⟩ := hsmem n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hp.pos
      have hnorm : ‖a n‖ ^ 2 = (Real.log n / n) ^ 2 := by
        simp only [ha]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hQT : (W ^ 2) ^ 2 * (ν + 1) ≤ (n : ℝ) := by
        have h5 : (W ^ 2) ^ 2 * (ν + 1) ≤ W ^ 5 := by
          have e1 : (W ^ 2) ^ 2 * (ν + 1) = W ^ 4 * (ν + 1) := by ring
          have e2 : W ^ 5 = W ^ 4 * W := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      rw [hnorm]
      calc ((n : ℝ) + (W ^ 2) ^ 2 * (ν + 1)) * (Real.log n / n) ^ 2
          ≤ ((n : ℝ) + n) * (Real.log n / n) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * ((Real.log n) ^ 2 / n) := by
            field_simp
            ring
    have h2 : ∑ n ∈ s, (Real.log n) ^ 2 / (n : ℝ) ≤ 3 * Real.exp 1 ^ 2 * (Real.log X₂) ^ 2 :=
      sum_log_sq_div_le hX₂ s (fun p hp => ⟨(hsmem p hp).1, le_trans (hsmem p hp).2.2 hu.2⟩)
    calc 100 * ∑ n ∈ s, ((n : ℝ) + (W ^ 2) ^ 2 * (ν + 1)) * ‖a n‖ ^ 2
        ≤ 100 * ∑ n ∈ s, 2 * ((Real.log n) ^ 2 / n) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by norm_num)
      _ = 200 * ∑ n ∈ s, (Real.log n) ^ 2 / (n : ℝ) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ 200 * (3 * Real.exp 1 ^ 2 * (Real.log X₂) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 600 * Real.exp 1 ^ 2 * (Real.log X₂) ^ 2 := by ring
  linarith [hlhs, hsieve, hrhs]
lemma family_bound {σ ν W L η r : ℝ} {K : ℕ}
    (hL : L = Real.log W) (hW : Real.exp 500 ≤ W) (hν : 1 ≤ ν)
    (hKW : (K : ℝ) ≤ W) (hνW : ν + 3 ≤ W)
    (hη0 : 0 < η) (hηup : η ≤ 1/5000) (hηlow : 1 ≤ 12 * η * L)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hσ1 : σ ≤ 1) (hdist : (1 - σ) ^ 2 + r ^ 2 ≤ η ^ 2)
    (hX₁ : W ^ 5 ≤ Xone η L) :
    2 * r * (∑ d ∈ Finset.Icc 2 K, (Census.badChars σ ν d).card : ℝ) * L
      ≤ 600 * Real.exp 1 ^ 2 * (η ^ 3 * (Mdet η L : ℝ) * Real.exp (6 * (Mdet η L : ℝ)))
          * (Real.log (Xtwo η L)) ^ 2 * (Real.log (Xtwo η L) - Real.log (Xone η L)) := by
  classical
  have hL500 : 500 ≤ L := by
    rw [hL]
    have := Real.log_le_log (Real.exp_pos 500) hW
    rwa [Real.log_exp] at this
  have hL0 : 0 < L := by linarith
  obtain ⟨X₁, hX₁d⟩ : ∃ X₁ : ℝ, X₁ = Xone η L := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂d⟩ : ∃ X₂ : ℝ, X₂ = Xtwo η L := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = η ^ 3 * (Mdet η L : ℝ) * Real.exp (6 * (Mdet η L : ℝ)) :=
    ⟨_, rfl⟩
  rw [← hX₁d, ← hX₂d, ← hc]
  rw [← hX₁d] at hX₁
  have hX₁pos : 0 < X₁ := by rw [hX₁d]; exact Xone_pos _ _
  have hX₁X₂ : X₁ < X₂ := by rw [hX₁d, hX₂d]; exact Xone_lt_Xtwo hη0 hL0.le
  have hX₂20 : Real.exp 20 ≤ X₂ := by rw [hX₂d]; exact exp_twenty_le_Xtwo hη0 hηup hL0.le
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 600 * Real.exp 1 ^ 2 * (Real.log X₂) ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hper : ∀ d ∈ Finset.Icc 2 K, ∀ χ ∈ Census.badChars σ ν d,
      2 * r ≤ c * ∫ u in Ioc X₁ X₂, ∫ τ in Ioc (-(ν + 1)) (ν + 1),
        ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    intro d hd χ hχ
    rw [Finset.mem_Icc] at hd
    have : NeZero d := ⟨by omega⟩
    have hdW : (d : ℝ) ≤ W := le_trans (by exact_mod_cast hd.2) hKW
    have := perchar_window hχ hd.1 hL hW hdW hνW hη0 hηup hηlow hr0 hr1 hσ1 hdist
    rw [← hX₁d, ← hX₂d, ← hc] at this
    exact this
  have hGint : ∀ d ∈ Finset.Icc 2 K, ∀ χ ∈ Census.badChars σ ν d,
      IntegrableOn (fun u => ∫ τ in Ioc (-(ν + 1)) (ν + 1),
        ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u) (Ioc X₁ X₂) := by
    intro d _ χ _
    exact (integrable_normSq_div χ (T := ν + 1) hX₁pos hX₂20).integral_prod_right
  have hsum : 2 * r * (∑ d ∈ Finset.Icc 2 K, (Census.badChars σ ν d).card : ℝ)
      ≤ c * ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
          ∫ u in Ioc X₁ X₂, ∫ τ in Ioc (-(ν + 1)) (ν + 1),
            ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ hχ
    simpa using hper d hd χ hχ
  have hswap : ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
        ∫ u in Ioc X₁ X₂, ∫ τ in Ioc (-(ν + 1)) (ν + 1),
          ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u
      = ∫ u in Ioc X₁ X₂, ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
    rw [integral_finsetSum _ (fun d hd => integrable_finsetSum _ (fun χ hχ => hGint d hd χ hχ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [integral_finsetSum _ (fun χ hχ => hGint d hd χ hχ)]
  have hpt : ∀ u ∈ Ioc X₁ X₂,
      ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u
        ≤ B / L * (1 / u) := by
    intro u hu
    have hu0 : 0 < u := lt_trans hX₁pos hu.1
    have h1 : ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u
        = (∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2) / u := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun χ _ => ?_
      exact integral_div u _
    rw [h1]
    have h2 := sieve_at_u (σ := σ) (K := K) hL hW hν hKW hνW hX₁ hX₂20 hu
    rw [← hB] at h2
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ hL0]
    linarith
  have hint2 : ∫ u in Ioc X₁ X₂, ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
        ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u
      ≤ ∫ u in Ioc X₁ X₂, B / L * (1 / u) := by
    refine setIntegral_mono_on
      (integrable_finsetSum _ (fun d hd => integrable_finsetSum _ (fun χ hχ => hGint d hd χ hχ)))
      ?_ measurableSet_Ioc hpt
    have h0 : ∀ x ∈ Set.uIcc X₁ X₂, x ≠ 0 := by
      intro x hx
      rw [Set.uIcc_of_le hX₁X₂.le] at hx
      exact (lt_of_lt_of_le hX₁pos hx.1).ne'
    have hii : IntervalIntegrable (fun x : ℝ => B / L * (1 / x)) volume X₁ X₂ :=
      (intervalIntegral.intervalIntegrable_one_div h0 continuousOn_id).const_mul _
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hX₁X₂.le).mp hii
  have hval : ∫ u in Ioc X₁ X₂, B / L * (1 / u) = B / L * (Real.log X₂ - Real.log X₁) := by
    rw [← intervalIntegral.integral_of_le hX₁X₂.le, intervalIntegral.integral_const_mul]
    have h0 : (0 : ℝ) ∉ Set.uIcc X₁ X₂ := by
      rw [Set.uIcc_of_le hX₁X₂.le]
      intro h
      linarith [h.1]
    rw [integral_one_div h0, Real.log_div (by linarith) hX₁pos.ne']
  have hfin : 2 * r * (∑ d ∈ Finset.Icc 2 K, (Census.badChars σ ν d).card : ℝ)
      ≤ c * (B / L * (Real.log X₂ - Real.log X₁)) := by
    calc 2 * r * (∑ d ∈ Finset.Icc 2 K, (Census.badChars σ ν d).card : ℝ)
        ≤ _ := hsum
      _ = c * ∫ u in Ioc X₁ X₂, ∑ d ∈ Finset.Icc 2 K, ∑ χ ∈ Census.badChars σ ν d,
          ∫ τ in Ioc (-(ν + 1)) (ν + 1), ‖primeWindowSum χ τ X₁ u‖ ^ 2 / u := by
          rw [hswap]
      _ ≤ c * ∫ u in Ioc X₁ X₂, B / L * (1 / u) := mul_le_mul_of_nonneg_left hint2 hc0
      _ = c * (B / L * (Real.log X₂ - Real.log X₁)) := by rw [hval]
  have hL' : L ≠ 0 := hL0.ne'
  calc 2 * r * (∑ d ∈ Finset.Icc 2 K, (Census.badChars σ ν d).card : ℝ) * L
      ≤ c * (B / L * (Real.log X₂ - Real.log X₁)) * L :=
        mul_le_mul_of_nonneg_right hfin hL0.le
    _ = 600 * Real.exp 1 ^ 2 * c * (Real.log X₂) ^ 2 * (Real.log X₂ - Real.log X₁) := by
        rw [hB]
        field_simp
set_option maxHeartbeats 1000000 in
theorem censusCount_le_machine {σ ν Z : ℝ}
    (hσ : 39/40 ≤ σ) (hσ1 : σ ≤ 1) (hν : 1 ≤ ν) (hZ : 2 ≤ Z)
    (hwin : 1 - σ < 2/Census.censusC₃)
    (hfloor : 1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2))) :
    (Census.censusCount σ ν ⌊Z⌋₊ : ℝ)
      ≤ Real.exp (120000000 + 1200000000 * (1 - σ) * Real.log (Z * (ν + 2))) := by
  classical
  have hwin' : 1 - σ < 2 / 1000000000000 := by
    have h := hwin
    rw [Census.censusC₃] at h
    norm_num at h ⊢
    linarith
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = Z * (ν + 2) := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = Real.log W := ⟨_, rfl⟩
  rw [← hWd, ← hLd] at hfloor ⊢
  have hσ0 : 0 ≤ 1 - σ := by linarith
  have hL500 : 500 < L := by
    by_contra h
    push Not at h
    have h1 : (1 - σ) * L ≤ (1 - σ) * 500 := mul_le_mul_of_nonneg_left h hσ0
    have h2 : (1 - σ) * 500 < 2 / 1000000000000 * 500 :=
      mul_lt_mul_of_pos_right hwin' (by norm_num)
    norm_num at h2
    linarith
  have hL0 : 0 < L := by linarith
  have hν2 : 0 < ν + 2 := by linarith
  have hW0 : 0 < W := by rw [hWd]; positivity
  have hW : Real.exp 500 ≤ W := by
    rw [← Real.exp_log hW0, ← hLd]
    exact Real.exp_le_exp.mpr hL500.le
  have hνW : ν + 3 ≤ W := by rw [hWd]; nlinarith
  have hKW : (⌊Z⌋₊ : ℝ) ≤ W := by
    have h1 : (⌊Z⌋₊ : ℝ) ≤ Z := Nat.floor_le (by linarith)
    rw [hWd]
    nlinarith
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ℝ, η₀ = max (1 - σ) (1 / (12 * L)) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 101 / 100 * η₀ := ⟨_, rfl⟩
  have hη₀pos : 0 < η₀ := by
    rw [hη₀]
    exact lt_max_of_lt_right (by positivity)
  have hη₀le : η₀ ≤ 1 / 6000 := by
    rw [hη₀]
    apply max_le
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηup : η ≤ 1/5000 := by rw [hη]; linarith
  have hηlow : 1 ≤ 12 * η * L := by
    have h1 : 1 / (12 * L) ≤ η₀ := by rw [hη₀]; exact le_max_right _ _
    have h2 : 1 / (12 * L) * (12 * L) = 1 := by field_simp
    have h3 : 1 / (12 * L) * (12 * L) ≤ η₀ * (12 * L) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [hη]
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 7 / 50 * η₀ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  have hdist : (1 - σ) ^ 2 + r ^ 2 ≤ η ^ 2 := by
    have h1 : 1 - σ ≤ η₀ := by rw [hη₀]; exact le_max_left _ _
    rw [hr, hη]
    nlinarith
  have hX₁ : W ^ 5 ≤ Xone η L := by
    have hW5 : W ^ 5 = Real.exp (5 * L) := by
      rw [hLd, show (5:ℝ) * Real.log W = ((5:ℕ):ℝ) * Real.log W by norm_num,
        Real.exp_nat_mul, Real.exp_log hW0]
    rw [hW5, Xone]
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    have hN := le_Ndet_cast η L
    have hMdet : (Mdet η L : ℝ) = 6 * (Ndet η L : ℝ) := by rw [Mdet_eq]; push_cast; ring
    rw [hMdet]
    nlinarith
  have hfam := family_bound (σ := σ) (K := ⌊Z⌋₊) hLd hW hν hKW hνW hη0 hηup hηlow
    hr0 hr1 hσ1 hdist hX₁
  have hlogX₂ : Real.log (Xtwo η L) = 16 * (Mdet η L : ℝ) / η := by rw [Xtwo, Real.log_exp]
  have hlogX₁ : Real.log (Xone η L) = (Mdet η L : ℝ) / (16 * η) := by rw [Xone, Real.log_exp]
  rw [hlogX₂, hlogX₁] at hfam
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Mdet η L : ℝ) := ⟨_, rfl⟩
  rw [← hM] at hfam
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ∑ d ∈ Finset.Icc 2 ⌊Z⌋₊, (Census.badChars σ ν d).card :=
    ⟨_, rfl⟩
  have hRcast : (R : ℝ) = ∑ d ∈ Finset.Icc 2 ⌊Z⌋₊, ((Census.badChars σ ν d).card : ℝ) := by
    rw [hR]
    push_cast
    rfl
  rw [← hRcast] at hfam
  have hfam' : 2 * (7 / 50 * η₀) * (R : ℝ) * L
      ≤ 2457600 * Real.exp 1 ^ 2 * M ^ 4 * Real.exp (6 * M) := by
    rw [hr] at hfam
    have h1 : 16 * M / η - M / (16 * η) ≤ 16 * M / η := by
      have : 0 ≤ M / (16 * η) := by positivity
      linarith
    have h2 : 600 * Real.exp 1 ^ 2 * (η ^ 3 * M * Real.exp (6 * M)) * (16 * M / η) ^ 2
          * (16 * M / η - M / (16 * η))
        ≤ 600 * Real.exp 1 ^ 2 * (η ^ 3 * M * Real.exp (6 * M)) * (16 * M / η) ^ 2
          * (16 * M / η) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 600 * Real.exp 1 ^ 2 * (η ^ 3 * M * Real.exp (6 * M)) * (16 * M / η) ^ 2
          * (16 * M / η)
        = 2457600 * Real.exp 1 ^ 2 * M ^ 4 * Real.exp (6 * M) := by
      field_simp
      ring
    linarith
  rw [hM] at hfam'
  have hRexp := budget_close (R := R) hσ1 hL500 hη₀ hη hfam'
  have hK2 : 2 ≤ ⌊Z⌋₊ := Nat.le_floor (by exact_mod_cast hZ : ((2:ℕ):ℝ) ≤ Z)
  have hIcc : Finset.Icc 1 ⌊Z⌋₊ = insert 1 (Finset.Icc 2 ⌊Z⌋₊) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1notin : (1:ℕ) ∉ Finset.Icc 2 ⌊Z⌋₊ := by
    simp only [Finset.mem_Icc]
    omega
  have hdecomp : Census.censusCount σ ν ⌊Z⌋₊ = (Census.badChars σ ν 1).card + R := by
    rw [Census.censusCount, hIcc, Finset.sum_insert h1notin, hR]
  have hone := card_badChars_one σ ν
  have hcount : (Census.censusCount σ ν ⌊Z⌋₊ : ℝ) ≤ 1 + R := by
    rw [hdecomp]
    push_cast
    have : ((Census.badChars σ ν 1).card : ℝ) ≤ 1 := by exact_mod_cast hone
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 118000000 + 1190000000 * (1 - σ) * L := ⟨_, rfl⟩
  rw [← hA] at hRexp
  have hP0 : 0 ≤ (1 - σ) * L := mul_nonneg hσ0 hL0.le
  have hA0 : 0 ≤ A := by rw [hA]; nlinarith
  have hexpA1 : 1 ≤ Real.exp A := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hA0
  have hfinal : (1:ℝ) + Real.exp A ≤ Real.exp (A + 1) := by
    rw [Real.exp_add]
    have he : 2 ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    nlinarith
  calc (Census.censusCount σ ν ⌊Z⌋₊ : ℝ) ≤ 1 + R := hcount
    _ ≤ 1 + Real.exp A := by linarith
    _ ≤ Real.exp (A + 1) := hfinal
    _ ≤ Real.exp (120000000 + 1200000000 * (1 - σ) * L) := by
        apply Real.exp_le_exp.mpr
        rw [hA]
        nlinarith
lemma exp_le_tower : Real.exp 120000000 ≤ (10 : ℝ) ^ (1000000000 : ℕ) := by
  have h1 : Real.exp (120000000 : ℝ) ≤ Real.exp ((1000000000 : ℕ) : ℝ) := by
    apply Real.exp_le_exp.mpr
    norm_num
  have h2 : Real.exp ((1000000000 : ℕ) : ℝ) = Real.exp 1 ^ (1000000000 : ℕ) :=
    (Real.exp_one_pow _).symm
  have h3 : Real.exp 1 ^ (1000000000 : ℕ) ≤ (10 : ℝ) ^ (1000000000 : ℕ) := by
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    have := Real.exp_one_lt_d9
    linarith
  calc Real.exp 120000000 ≤ Real.exp ((1000000000 : ℕ) : ℝ) := h1
    _ = _ := h2
    _ ≤ _ := h3
theorem midCensusHyp : Census.MidCensusHyp := by
  unfold Census.MidCensusHyp
  intro σ ν Z hσ hσ1 hν hZ hwin hfloor
  have hmach := censusCount_le_machine hσ hσ1 hν hZ hwin hfloor
  have htower := exp_le_tower
  obtain ⟨Tw, hTw⟩ : ∃ Tw : ℝ, Tw = (10 : ℝ) ^ (1000000000 : ℕ) := ⟨_, rfl⟩
  rw [Census.censusC₂, ← hTw]
  rw [← hTw] at htower
  clear hTw
  have hwin' : 1 - σ < 2 / 1000000000000 := by
    have h := hwin
    rw [Census.censusC₃] at h
    norm_num at h ⊢
    linarith
  have hZ0 : 0 < Z := by linarith
  have hν2 : 0 < ν + 2 := by linarith
  have hσ0 : 0 ≤ 1 - σ := by linarith
  have hsplit : Real.exp (120000000 + 1200000000 * (1 - σ) * Real.log (Z * (ν + 2)))
      = Real.exp 120000000
        * (Z ^ (1200000000 * (1 - σ)) * (ν + 2) ^ (1200000000 * (1 - σ))) := by
    rw [Real.log_mul hZ0.ne' hν2.ne', Real.rpow_def_of_pos hZ0, Real.rpow_def_of_pos hν2,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hZpow : Z ^ (1200000000 * (1 - σ)) ≤ Z ^ (Census.censusC₃ * (1 - σ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [Census.censusC₃]
    have : (1200000000 : ℝ) ≤ 10 ^ 12 := by norm_num
    exact mul_le_mul_of_nonneg_right this hσ0
  have hνpow : (ν + 2) ^ (1200000000 * (1 - σ)) ≤ ν + 2 := by
    have h1 : 1200000000 * (1 - σ) ≤ 1 := by linarith
    calc (ν + 2) ^ (1200000000 * (1 - σ)) ≤ (ν + 2) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) h1
      _ = ν + 2 := Real.rpow_one _
  have hZpow0 : 0 ≤ Z ^ (1200000000 * (1 - σ)) := Real.rpow_nonneg hZ0.le _
  have hνpow0 : 0 ≤ (ν + 2) ^ (1200000000 * (1 - σ)) := Real.rpow_nonneg hν2.le _
  have hZpow0' : 0 ≤ Z ^ (Census.censusC₃ * (1 - σ)) := Real.rpow_nonneg hZ0.le _
  have hTw0 : 0 ≤ Tw := le_trans (Real.exp_pos _).le htower
  calc (Census.censusCount σ ν ⌊Z⌋₊ : ℝ)
      ≤ Real.exp (120000000 + 1200000000 * (1 - σ) * Real.log (Z * (ν + 2))) := hmach
    _ = Real.exp 120000000
        * (Z ^ (1200000000 * (1 - σ)) * (ν + 2) ^ (1200000000 * (1 - σ))) := hsplit
    _ ≤ Tw * (Z ^ (Census.censusC₃ * (1 - σ)) * (ν + 2)) := by
        apply mul_le_mul htower _ (mul_nonneg hZpow0 hνpow0) hTw0
        exact mul_le_mul hZpow hνpow hνpow0 hZpow0'
    _ = Tw * (ν + 2) * Z ^ (Census.censusC₃ * (1 - σ)) := by ring
end Carmichael.CensusMid
end
namespace Carmichael
open Classical in
lemma censusCount_eq' (σ ν : ℝ) (K : ℕ) :
    Census.censusCount σ ν K = ∑ d ∈ Finset.Icc 1 K,
        (if h : d = 0 then 0 else
          haveI : NeZero d := ⟨h⟩
          ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧
            {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ ν ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0}.Nonempty)).card) := by
  unfold Census.censusCount
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h : d = 0
  · subst h
    simp [Census.badChars]
  · haveI : NeZero d := ⟨h⟩
    rw [dif_neg h, Census.badChars, dif_neg h]
    congr 1
    apply Finset.filter_congr
    intro χ _
    rw [zeroFinset, Set.Finite.toFinset_nonempty]
    rfl
end Carmichael
open Classical in
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1.H4 := by
  intro σ ν Z hσ hσ1 hν hZ hw hf
  have h' := Carmichael.CensusMid.midCensusHyp σ ν Z hσ hσ1 hν hZ hw hf
  rw [Carmichael.censusCount_eq'] at h'
  exact h'
