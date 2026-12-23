import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1

/-!
# Reduction of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1` (log-free zero density)

`H1` is the logged zero-density estimate on `σ ∈ [39/50, 1]`; `H2` bounds, for some constant `C ≥ 1`,
the number of representatives of a parity system of zeros near `σ = 1` (Gram-matrix large sieve).
`main` derives the log-free zero-density estimate on `σ ∈ [9/10, 1]`: the logged estimate handles
moderate heights, the parity-system count and a Mertens bound the rest, and the `ζ` zero-free region
the trivial character.

Attribution: the mathematics and nearly all of the Lean code below are the work of the GitHub
user jdb19937, repository https://github.com/jdb19937/carmichael (commit 90765b6f, module
ZeroDensity and its dependencies), used with the author permission. For this file its definitions
are expanded inline (reductions declare only the hypotheses) and stated after the lemmas they use;
the constant `Ctau` is replaced by the constant `C` of `H2`; the conversion `zcb_eq_finsumF` and the
step `logfree_of` were added by the submitter.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1

open Classical

section
namespace Carmichael
namespace Detector
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
end LSeriesFactorisation
end Detector
end Carmichael
end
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
  have hcast2 : ((k:ℝ) : ℂ) = ((k : ℕ) : ℂ) := by push_cast; ring
  calc ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
      = ‖(((k:ℝ) + 1 : ℝ) : ℂ) ^ (-s) - ((k:ℝ) : ℂ) ^ (-s)‖ := by
        rw [hcast, hcast2, norm_sub_rev]
    _ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) * ‖((k:ℝ) + 1) - (k:ℝ)‖ := key
    _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by norm_num
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
private lemma sum_range_zmod (φ : ZMod N → ℂ) :
    ∑ j ∈ range N, φ ((j : ℕ) : ZMod N) = ∑ x : ZMod N, φ x := by
  refine Finset.sum_nbij' (i := fun j => ((j : ℕ) : ZMod N)) (j := fun x => x.val)
    (fun a _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => rfl)
  have := Finset.mem_range.mp ha
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt this]
private lemma charSum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ k₉ ∈ Finset.range ((n + N) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = (∑ k₉ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) := by
  try beta_reduce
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
    (∑ k₉ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = (∑ k₉ ∈ Finset.range ((n % N) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      rw [charSum_add_period χ hχ, ih m (by omega), Nat.add_mod_right]
lemma norm_charSum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ‖(∑ k₉ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ)‖ ≤ N := by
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
omit [NeZero N] in
private lemma abel_identity_m1 (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) + (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := (fun (k : ℕ) => ((∑ k₉ ∈ Finset.range ((k + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)))]
      have hcs : (∑ k₉ ∈ Finset.range ((M + 2) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) + χ ((M + 1 : ℕ) : ZMod N) := by
        try beta_reduce; rw [Finset.sum_range_succ]
      rw [hcs]
      ring
private lemma norm_Aterm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (k : ℕ) :
    ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ ≤ (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : (∑ k₉ ∈ Finset.range (1 : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = 0 := by
      try beta_reduce; rw [Finset.sum_range_one, char_zero_val χ hχ]
    rw [h0, zero_mul, norm_zero, Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re - 1 ≠ 0), mul_zero]
  · rw [norm_mul]
    have h1 := norm_charSum_le χ hχ (k + 1)
    have h2 := norm_cpow_sub_cpow_le hs hk
    calc ‖(∑ k₉ ∈ Finset.range ((k + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg N)
      _ = (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_majorant {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    Summable fun k : ℕ => c * (k : ℝ) ^ (-s.re - 1) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left c
private lemma summable_norm_Aterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : Summable fun k => ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Aterm_le χ hχ hs)
    (summable_majorant hs _)
private lemma norm_Afun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖(∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_Aterm χ hχ hs
  calc ‖(∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ∑' k, ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_Aterm_le χ hχ hs) (summable_majorant hs _)
    _ = (N : ℝ) * ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (N:ℝ) * ‖s‖)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
private lemma LSeries_eq_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeries (χ ·) s = (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) := by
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
  have h3 : Tendsto (fun M => (∑ k ∈ range M, ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) +
      (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (χ ·) s)) := by
    refine h2.congr fun M => ?_
    exact abel_identity_m1 χ s M
  have h4 : Tendsto (fun M => ∑ k ∈ range M, ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) atTop (𝓝 ((∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) :=
    ((summable_norm_Aterm χ hχ hs0).of_norm).hasSum.tendsto_sum_nat
  have h5 : Tendsto (fun M => (∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖(∑ k₉ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
        rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero, norm_zero, Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re ≠ 0), mul_zero]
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
    DifferentiableOn ℂ ((fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ ((fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) (Metric.ball s₀ r) by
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
    · have h0 : (fun s : ℂ => ((∑ k₉ ∈ Finset.range (((0 : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((0 : ℕ) : ℂ) ^ (-(s : ℂ)) - (((0 : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) = fun _ => 0 := by
        funext w
        have : (∑ k₉ ∈ Finset.range (1 : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) = 0 := by
          try beta_reduce; rw [Finset.sum_range_one, char_zero_val χ hχ]
        rw [this, zero_mul]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => ((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) := by
        try beta_reduce
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖((∑ k₉ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(w : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(w : ℂ))) : ℂ)‖ ≤ (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_Aterm_le χ hχ hwre k
      _ ≤ (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0), Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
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
    Set.EqOn (DirichletCharacter.LFunction χ) ((fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := by
    have : {s : ℂ | 0 < s.re} = Complex.re ⁻¹' (Set.Ioi 0) := rfl
    rw [this]
    exact isOpen_Ioi.preimage Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := DirichletCharacter.LFunction χ) (g := (fun (s : ℂ) => (∑' k₉, ((∑ k₉ ∈ Finset.range (((k₉ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₉ : ZMod _) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) (z₀ := (2 : ℂ)) ?_ ?_ ?_ ?_ ?_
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
open Complex Finset Filter Set
open scoped Real Topology
section Helpers
end Helpers
section GaussModulus
variable {N : ℕ} [NeZero N]
end GaussModulus
section RightEdge
variable {N : ℕ} [NeZero N]
end RightEdge
section GammaLineOne
end GammaLineOne
section Growth
end Growth
section GammaInterp
end GammaInterp
section LeftEdge
variable {N : ℕ} [NeZero N]
end LeftEdge
section Convexity
variable {N : ℕ} [NeZero N]
end Convexity
end Carmichael
end
section
namespace Carmichael
open Complex Finset
open scoped Real
namespace Detector
lemma mem_primesLe {R : ℝ} {p : ℕ} : p ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ) ↔ p.Prime ∧ p ≤ ⌊R⌋₊ := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h2⟩, hp⟩; exact ⟨hp, h2⟩
  · rintro ⟨hp, h2⟩; exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex
open scoped Real
namespace GammaStrip
lemma CGamma_def : (5184 : ℝ) = 5184 := rfl
lemma CGamma_pos : 0 < (5184 : ℝ) := by rw [CGamma_def]; norm_num
end GammaStrip
end Carmichael
end
section
namespace Carmichael
open Complex Set intervalIntegral
open scoped Real Topology Interval
section Helpers
end Helpers
section RectInt
end RectInt
section Winding
end Winding
section CauchyFormula
end CauchyFormula
section PerronKernel
end PerronKernel
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
end EulerFactors
section DivisorBound
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
end Imprimitive
section ZetaRep
open MeasureTheory intervalIntegral
end ZetaRep
section ZetaHelpers
end ZetaHelpers
section ZetaEdges
end ZetaEdges
section ZetaConvexity
end ZetaConvexity
section Principal
variable {N : ℕ} [NeZero N]
end Principal
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace DetectionShift
open Detector
end DetectionShift
end Carmichael
end
section
namespace Carmichael
namespace GramFunction
open Complex MeasureTheory Detector DetectionShift
open scoped Real ComplexConjugate
lemma C7_def : (1608 * (1 + (5184 : ℝ)) : ℝ) = 1608 * (1 + (5184 : ℝ)) := rfl
lemma C7_pos : 0 < (1608 * (1 + (5184 : ℝ)) : ℝ) := by rw [C7_def, GammaStrip.CGamma_def]; norm_num
end GramFunction
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
lemma norm_le_of_sq_le {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : z.re ^ 2 + z.im ^ 2 ≤ a ^ 2) :
    ‖z‖ ≤ a := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z]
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
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA138 hρ, ← Nat.cast_analyticOrderNatAt (hne_top ρ (hsub hρ))]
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
lemma differentiable_eulerFactor (N : ℕ) : Differentiable ℂ ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) := by
  have heq : (fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ)) = ∏ p ∈ N.primeFactors, fun s : ℂ => (1 - (p : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply]
  rw [heq]
  apply Differentiable.finsetProd
  intro p _
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).ne_zero
  exact (differentiable_const 1).sub ((differentiable_id.neg).const_cpow (Or.inl hp0))
lemma eulerFactor_ne_zero {N : ℕ} {s : ℂ} (hs : 0 < s.re) : (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0:ℝ) < (p:ℝ) := by positivity
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [show ((p:ℕ):ℂ) = ((p:ℝ):ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp2.trans_lt' one_lt_two
    · simpa using hs
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hnorm
  simp at hnorm
theorem finite_LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (({s₉ : ℂ | (σ : ℝ) ≤ s₉.re ∧ s₉.re ≤ 1 ∧ |s₉.im| ≤ (T : ℝ) ∧ s₉ ≠ 1 ∧ DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite := by
  have hbox := isCompact_box σ T
  by_cases hχ : χ = 1
  ·
    subst hχ
    have hE : {s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} | (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) = 0}.Finite :=
      finite_zeros_inter_compact (differentiable_eulerFactor N)
        (w := 2) (eulerFactor_ne_zero (by norm_num)) hbox
    have hZ : ({s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite :=
      hbox.inter_riemannZetaZeros_finite
    apply (hE.union hZ).subset
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hLs : (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s = 0 := by
      rw [← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4]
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
@[simp] lemma mem_zeroFinset {χ : DirichletCharacter ℂ N} {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) ↔
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧ ρ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [Set.Finite.mem_toFinset]
  rfl
lemma zeroCountBox_mono {χ : DirichletCharacter ℂ N} {σ σ' T : ℝ} (h : σ ≤ σ') :
    (∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ' : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) ≤ (∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) := by
  apply Finset.sum_le_sum_of_subset
  intro ρ hρ
  rw [mem_zeroFinset] at hρ ⊢
  exact ⟨le_trans h hρ.1, hρ.2⟩
end ZeroBox
section Eta
private lemma norm_etaTerm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_mod, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  · have h1 : ‖((k % 2 : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num))
    calc ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖
        = ‖((k % 2 : ℕ) : ℂ)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ :=
          norm_mul _ _
      _ ≤ 1 * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul h1 (norm_cpow_sub_cpow_le hs hk) (norm_nonneg _) (by norm_num)
      _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_norm_etaTerm {s : ℂ} (hs : 0 < s.re) :
    Summable fun k => ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_etaTerm_le hs)
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
lemma norm_etaFun_le {s : ℂ} (hs : 0 < s.re) : ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_etaTerm hs
  calc ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ∑' k, ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_etaTerm_le hs)
          ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
    _ = ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
lemma norm_etaFun_le_of_one_quarter_le_re {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ 5 * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  have h2 := norm_etaFun_le hs0
  nlinarith [norm_nonneg s, norm_nonneg ((∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))]
private lemma eta_abel {s : ℂ} (hs : s ≠ 0) (M : ℕ) :
    ∑ n ∈ range (M + 1), (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) + ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero =>
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs)]
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := (fun (k : ℕ) => (((k % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)))]
      rcases Nat.even_or_odd M with hM | hM
      · have h1 : M % 2 = 0 := Nat.even_iff.mp hM
        have h2 : (M + 1) % 2 = 1 := by omega
        have h3 : (-1 : ℂ) ^ (M + 1 + 1) = 1 :=
          Even.neg_one_pow (Nat.even_iff.mpr (by omega))
        rw [h1, h2, h3]
        push_cast
        ring
      · have h1 : M % 2 = 1 := Nat.odd_iff.mp hM
        have h2 : (M + 1) % 2 = 0 := by omega
        have h3 : (-1 : ℂ) ^ (M + 1 + 1) = -1 :=
          Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [h1, h2, h3]
        push_cast
        ring
private lemma etaFun_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) = (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  have hsummable : Summable (fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) := by
    have h := Complex.summable_one_div_nat_cpow.mpr hs
    refine h.congr fun n => ?_
    rw [Complex.cpow_neg, one_div]
  have hzeta : HasSum (fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    have h1 : riemannZeta s = ∑' n : ℕ, ((n : ℕ) : ℂ) ^ (-s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs]
      exact tsum_congr fun n => by rw [Complex.cpow_neg, one_div]
    rw [h1]
    exact hsummable.hasSum
  set Z := riemannZeta s with hZ
  set w := (2:ℂ) ^ (-s) with hw
  have heven : HasSum (fun k : ℕ => ((2 * k : ℕ) : ℂ) ^ (-s)) (w * Z) := by
    have h := hzeta.mul_left w
    have heq : (fun k : ℕ => w * ((k : ℕ) : ℂ) ^ (-s))
        = fun k : ℕ => ((2 * k : ℕ) : ℂ) ^ (-s) := by
      funext k
      have hcast : ((2 * k : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, natCast_mul_natCast_cpow]
      norm_num [hw]
    rwa [heq] at h
  have hoddsummable : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h
      simp only at h
      omega
    exact (hsummable.comp_injective hinj).congr fun k => rfl
  have hodd : HasSum (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) (Z - w * Z) := by
    have h := hoddsummable.hasSum
    have hcomb := HasSum.even_add_odd (f := fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) heven h
    have huniq := hzeta.unique hcomb
    have hO : ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s) = Z - w * Z := by
      linear_combination -huniq
    rwa [hO] at h
  have hetasum : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s))
      ((1 - 2 * w) * Z) := by
    have he2 : HasSum (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-s))
        (-(w * Z)) := by
      have h := heven.neg
      have heq : (fun k : ℕ => -(((2 * k : ℕ) : ℂ) ^ (-s)))
          = fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-s) := by
        funext k
        have hp : (-1 : ℂ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, by ring⟩
        rw [hp]; ring
      rwa [heq] at h
    have ho2 : HasSum (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1 + 1) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s))
        (Z - w * Z) := by
      have h := hodd
      have heq : (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s))
          = fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1 + 1) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s) := by
        funext k
        have hp : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
        rw [hp]; ring
      rwa [heq] at h
    have h := HasSum.even_add_odd
      (f := fun n : ℕ => (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s)) he2 ho2
    have heq : -(w * Z) + (Z - w * Z) = (1 - 2 * w) * Z := by ring
    rwa [heq] at h
  have h1 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 ((1 - 2 * w) * Z)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hetasum.tendsto_sum_nat
  have h2 : Tendsto (fun M : ℕ => (∑ k ∈ range M, ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ))
      + ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 ((1 - 2 * w) * Z)) := by
    refine h1.congr fun M => ?_
    exact eta_abel hsne M
  have h3 : Tendsto (fun M : ℕ => ∑ k ∈ range M, ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) atTop (𝓝 ((∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) :=
    ((summable_norm_etaTerm hs0).of_norm).hasSum.tendsto_sum_nat
  have h4 : Tendsto (fun M : ℕ => ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)‖ ≤ (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp [Complex.zero_cpow (neg_ne_zero.mpr hsne), Real.zero_rpow (ne_of_lt (by linarith : -s.re < 0))]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0, Complex.neg_re]
        rw [hnn]
        have h1' : ‖((M % 2 : ℕ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_natCast]
          exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt M (by norm_num))
        nlinarith [Real.rpow_nonneg hM0.le (-s.re)]
    have htend : Tendsto (fun M : ℕ => (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      exact hbase.comp tendsto_natCast_atTop_atTop
    exact squeeze_zero_norm hb htend
  have h5 := h3.add h4
  rw [add_zero] at h5
  have hfinal := tendsto_nhds_unique h2 h5
  have h2pow : (2:ℂ) ^ ((1:ℂ) - s) = 2 * w := by
    rw [hw, show (1:ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one]
  rw [h2pow]
  exact hfinal.symm
private lemma differentiableOn_etaFun :
    DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => ((((0 : ℕ) % 2 : ℕ) : ℂ) * (((0 : ℕ) : ℂ) ^ (-(s : ℂ)) - (((0 : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) = fun _ => 0 := by
        funext w
        simp
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) := by
        try beta_reduce
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(w : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(w : ℂ))) : ℂ)‖ ≤ ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_etaTerm_le hwre k
      _ ≤ (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0), Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            exact mul_le_mul (hnorm w hw) hrw h3 h4
lemma isPreconnected_rePos_compl_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hA : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hD : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im})) := by
    apply IsPreconnected.union ((1/2 : ℂ) + (1/2) * I) _ _ hC hA
    · exact ⟨by simp, by simp; norm_num⟩
    · exact ⟨by simp, by simp⟩
  have hCAB : IsPreconnected ((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) := by
    apply IsPreconnected.union ((1/2 : ℂ) - (1/2) * I) _ _ hCA hB
    · apply Set.mem_union_left
      exact ⟨by simp, by simp; norm_num⟩
    · exact ⟨by simp, by simp⟩
  have hAll : IsPreconnected (((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) ∪ {s : ℂ | 1 < s.re}) := by
    apply IsPreconnected.union ((2 : ℂ) + I) _ _ hCAB hD
    · apply Set.mem_union_left
      apply Set.mem_union_right
      exact ⟨by simp, by simp⟩
    · show (1:ℝ) < ((2:ℂ) + I).re
      simp
  have hset : {s : ℂ | 0 < s.re ∧ s ≠ 1}
      = ((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
        ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
        ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) ∪ {s : ℂ | 1 < s.re} := by
    ext s
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨h1, him⟩)
      · rcases lt_trichotomy s.re 1 with hre | hre | hre
        · exact Or.inl (Or.inl (Or.inl ⟨h1, hre⟩))
        · exact absurd (Complex.ext hre him) h2
        · exact Or.inr hre
      · exact Or.inl (Or.inl (Or.inr ⟨h1, him⟩))
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1)
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨by linarith, fun h => by rw [h] at h1; simp at h1⟩
  rw [hset]
  exact hAll
lemma etaFun_eqOn :
    Set.EqOn (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s)
      {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    have hset : {s : ℂ | 0 < s.re ∧ s ≠ 1} = {s : ℂ | 0 < s.re} ∩ {s : ℂ | s ≠ 1} := rfl
    rw [hset]
    exact hopen0.inter h2
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2:ℂ))
    ?_ ?_ isPreconnected_rePos_compl_one ?_ ?_
  · exact (differentiableOn_etaFun.analyticOnNhd hopen0).mono (fun s hs => hs.1)
  · apply DifferentiableOn.analyticOnNhd _ hopen
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) s := by
      have h := ((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow
        (Or.inl (by norm_num : (2:ℂ) ≠ 0))
      exact (differentiableAt_const 1).sub (h s)
    exact (h1.mul (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
  · constructor
    · show (0:ℝ) < (2:ℂ).re
      norm_num
    · norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) := by
      have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      apply ho.mem_nhds
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    exact etaFun_eq_of_one_lt_re hz
lemma etaFun_two_ne_zero : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(2 : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(2 : ℂ))) : ℂ) : ℂ) ≠ 0 := by
  have h2 : (1:ℝ) < (2:ℂ).re := by norm_num
  rw [etaFun_eq_of_one_lt_re h2]
  apply mul_ne_zero
  · have h : (1:ℂ) - 2 = -1 := by norm_num
    rw [h, Complex.cpow_neg_one]
    norm_num
  · intro h
    have h13 := one_third_le_norm_LFunction_of_two_le_re (N := 1)
      (1 : DirichletCharacter ℂ 1) (s := 2) (by norm_num)
    rw [DirichletCharacter.LFunction_modOne_eq, h, norm_zero] at h13
    linarith
lemma analyticOrderAt_etaFun_ne_top {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ ≠ ⊤ := by
  intro htop
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) {s : ℂ | 0 < s.re} :=
    differentiableOn_etaFun.analyticOnNhd hopen0
  have hev : (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) =ᶠ[𝓝 ρ] 0 := by
    filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
  have hEq : Set.EqOn (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) 0 {s : ℂ | 0 < s.re} :=
    hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt 0).isPreconnected hρ hev
  have h2mem : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  exact etaFun_two_ne_zero (hEq h2mem)
private lemma analyticOrderAt_etaFun_decomp {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ
      = analyticOrderAt (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) ρ
        + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    exact h1.inter h2
  have hmem : ρ ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := ⟨hρ, hρ1⟩
  have hev : (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) =ᶠ[𝓝 ρ] fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact etaFun_eqOn hz
  have hfac : AnalyticAt ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) ρ := by
    have h : Differentiable ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) :=
      (differentiable_const 1).sub
        (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow
          (Or.inl (by norm_num : (2:ℂ) ≠ 0)))
    exact h.analyticAt ρ
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hopen1 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (hopen1.mem_nhds hρ1)
  rw [analyticOrderAt_congr hev]
  have hprod : (fun s : ℂ => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s)
      = (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta := rfl
  rw [hprod]
  exact analyticOrderAt_mul hfac hζ
lemma analyticOrderNatAt_zeta_le_etaFun {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ := by
  have hle : analyticOrderAt riemannZeta ρ ≤ analyticOrderAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ := by
    rw [analyticOrderAt_etaFun_decomp hρ hρ1]
    exact le_add_self
  exact ENat.toNat_le_toNat hle (analyticOrderAt_etaFun_ne_top hρ)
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
theorem sum_ord_etaFun_disk_le (t₀ : ℝ) {F : Finset ℂ}
    (hF : ∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) ≤ 112 * Real.log (|t₀| + 2) := by
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ |t₀| + 2 := by linarith
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) := by
    apply (differentiableOn_etaFun.analyticOnNhd hopen0).mono
    intro z hz
    have := disk_re_ge hz
    show (0:ℝ) < z.re
    linarith
  have hM : (1:ℝ) ≤ 15 * (|t₀| + 2) := by nlinarith
  have hlow : 1/6 ≤ ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(((2:ℂ) + t₀ * I) : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(((2:ℂ) + t₀ * I) : ℂ))) : ℂ) : ℂ)‖ := by
    have hre1 : (1:ℝ) < ((2:ℂ) + t₀ * I).re := by rw [re_center]; norm_num
    rw [etaFun_eq_of_one_lt_re hre1, norm_mul]
    have hζ : 1/3 ≤ ‖riemannZeta ((2:ℂ) + t₀ * I)‖ := by
      have h13 := one_third_le_norm_LFunction_of_two_le_re (N := 1)
        (1 : DirichletCharacter ℂ 1) (s := (2:ℂ) + t₀ * I) (by rw [re_center])
      rwa [DirichletCharacter.LFunction_modOne_eq] at h13
    have hfac : 1/2 ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by
      have hnorm : ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ = 1/2 := by
        have hb : (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))
            = ((2:ℝ):ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I)) := by norm_num
        have hre : ((1:ℂ) - ((2:ℂ) + t₀ * I)).re = -1 := by
          simp
          norm_num
        rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2), hre, Real.rpow_neg_one]
        norm_num
      calc (1/2 : ℝ) = ‖(1:ℂ)‖ - 1/2 := by simp; norm_num
        _ = ‖(1:ℂ)‖ - ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by rw [hnorm]
        _ ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := norm_sub_norm_le _ _
    nlinarith [norm_nonneg (1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))), norm_nonneg (riemannZeta ((2:ℂ) + t₀ * I))]
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ), ‖(∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(z : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(z : ℂ))) : ℂ) : ℂ)‖ ≤ 15 * (|t₀| + 2) := by
    intro z hz
    have hz' : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) := sphere_subset_closedBall hz
    have h1 := norm_etaFun_le_of_one_quarter_le_re (disk_re_ge hz')
    have h2 := disk_norm_le hz'
    nlinarith
  have key := sum_analyticOrderNatAt_le hA hM hlow hbd hF
  have hlog : Real.log (6 * (15 * (|t₀| + 2))) ≤ 8 * Real.log (|t₀| + 2) := by
    have h : (6:ℝ) * (15 * (|t₀| + 2)) = 90 * (|t₀| + 2) := by ring
    rw [h]
    exact log_ninety_mul_le hX2
  linarith
end Disks
section BoxCount
private lemma round_mem_Icc {T : ℝ} (_hT : 1 ≤ T) {γ : ℝ} (hγ : |γ| ≤ T) :
    round γ ∈ Finset.Icc (-⌈T⌉) ⌈T⌉ := by
  have h1 : |γ - round γ| ≤ 1/2 := abs_sub_round γ
  have h2 : |(round γ : ℝ)| ≤ T + 1/2 := by
    have h0 : (round γ : ℝ) = γ - (γ - round γ) := by ring
    rw [h0]
    calc |γ - (γ - (round γ : ℝ))| ≤ |γ| + |γ - (round γ : ℝ)| := abs_sub _ _
      _ ≤ T + 1/2 := add_le_add hγ h1
  have hceil : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
  rw [Finset.mem_Icc]
  constructor
  · have hlow : -(T + 1/2) ≤ (round γ : ℝ) := neg_le_of_abs_le h2
    have hlt : (-(⌈T⌉ : ℝ)) - 1 < (round γ : ℝ) := by linarith
    have hz : -⌈T⌉ - 1 < round γ := by exact_mod_cast hlt
    omega
  · have hup : (round γ : ℝ) ≤ T + 1/2 := le_of_abs_le h2
    have hlt : (round γ : ℝ) < (⌈T⌉ : ℝ) + 1 := by linarith
    have hz : round γ < ⌈T⌉ + 1 := by exact_mod_cast hlt
    omega
private lemma mem_fiber_ball {ρ : ℂ} (h1 : 1/2 ≤ ρ.re) (h2 : ρ.re ≤ 1) :
    ρ ∈ closedBall ((2:ℂ) + (round ρ.im : ℝ) * I) (13/8 : ℝ) := by
  rw [mem_closedBall, Complex.dist_eq]
  apply norm_le_of_sq_le (by norm_num)
  have hre : (ρ - ((2:ℂ) + (round ρ.im : ℝ) * I)).re = ρ.re - 2 := by simp
  have him : (ρ - ((2:ℂ) + (round ρ.im : ℝ) * I)).im = ρ.im - round ρ.im := by simp
  rw [hre, him]
  have ha : |ρ.im - round ρ.im| ≤ 1/2 := abs_sub_round ρ.im
  have hb : (ρ.im - (round ρ.im : ℝ)) ^ 2 ≤ (1/2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  nlinarith
private lemma box_count_core {f : ℂ → ℂ} {A : ℝ} (hA : 1 ≤ A)
    (hdisk : ∀ t₀ : ℝ, ∀ F : Finset ℂ,
      (∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) →
      (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ) ≤ 112 * Real.log (A * (|t₀| + 2)))
    {T : ℝ} (hT : 1 ≤ T) {G : Finset ℂ}
    (hG : ∀ ρ ∈ G, 1/2 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) :
    (∑ ρ ∈ G, analyticOrderNatAt f ρ : ℝ) ≤ 1120 * T * Real.log (A * (T + 2)) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hA2 : (2:ℝ) ≤ A * (T + 2) := by nlinarith
  have hlogpos : (0:ℝ) ≤ Real.log (A * (T + 2)) := Real.log_nonneg (by linarith)
  have hmaps : ∀ ρ ∈ G, round ρ.im ∈ Finset.Icc (-⌈T⌉) ⌈T⌉ := fun ρ hρ =>
    round_mem_Icc hT (hG ρ hρ).2.2
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun ρ => (analyticOrderNatAt f ρ : ℝ))
  rw [← hfib]
  have hfiber : ∀ k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉,
      (∑ ρ ∈ G.filter (fun ρ => round ρ.im = k), (analyticOrderNatAt f ρ : ℝ))
        ≤ 224 * Real.log (A * (T + 2)) := by
    intro k hk
    have hin : ∀ ρ ∈ G.filter (fun ρ => round ρ.im = k),
        ρ ∈ closedBall ((2:ℂ) + (k : ℝ) * I) (13/8 : ℝ) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hmem := mem_fiber_ball (hG ρ hρ.1).1 (hG ρ hρ.1).2.1
      rwa [hρ.2] at hmem
    have hd := hdisk (k : ℝ) _ hin
    have hkT : |(k : ℝ)| ≤ T + 1 := by
      rw [Finset.mem_Icc] at hk
      have hu : (k : ℝ) ≤ (⌈T⌉ : ℝ) := by exact_mod_cast hk.2
      have hl : (-(⌈T⌉ : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hc : (⌈T⌉ : ℝ) < T + 1 := Int.ceil_lt_add_one T
      rw [abs_le]
      constructor <;> linarith
    have harg0 : (0:ℝ) < A * (|(k : ℝ)| + 2) := by
      nlinarith [abs_nonneg (k : ℝ)]
    have hlog1 : Real.log (A * (|(k : ℝ)| + 2)) ≤ Real.log (2 * (A * (T + 2))) := by
      apply Real.log_le_log harg0
      nlinarith [abs_nonneg (k : ℝ)]
    have hlog2 : Real.log (2 * (A * (T + 2))) = Real.log 2 + Real.log (A * (T + 2)) :=
      Real.log_mul (by norm_num) (by nlinarith)
    have hlog3 : Real.log 2 ≤ Real.log (A * (T + 2)) :=
      Real.log_le_log (by norm_num) hA2
    linarith
  calc ∑ k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉,
        ∑ ρ ∈ G.filter (fun ρ => round ρ.im = k), (analyticOrderNatAt f ρ : ℝ)
      ≤ ∑ _k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉, (224 * Real.log (A * (T + 2))) :=
        Finset.sum_le_sum hfiber
    _ = ((Finset.Icc (-⌈T⌉) ⌈T⌉).card : ℝ) * (224 * Real.log (A * (T + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * T) * (224 * Real.log (A * (T + 2))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hnn : (0:ℤ) ≤ 2 * ⌈T⌉ + 1 := by
          have : (1:ℤ) ≤ ⌈T⌉ := by exact_mod_cast (le_trans hT (Int.le_ceil T) : (1:ℝ) ≤ ⌈T⌉)
          omega
        have hcardeq : (Finset.Icc (-⌈T⌉) ⌈T⌉).card = (2 * ⌈T⌉ + 1).toNat := by
          rw [Int.card_Icc]
          congr 1
          ring
        have h0 : ((2 * ⌈T⌉ + 1).toNat : ℤ) = 2 * ⌈T⌉ + 1 := Int.toNat_of_nonneg hnn
        have h2 : ((2 * ⌈T⌉ + 1).toNat : ℝ) = 2 * (⌈T⌉ : ℝ) + 1 := by
          exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h0
        rw [hcardeq, h2]
        have hc : (⌈T⌉ : ℝ) < T + 1 := Int.ceil_lt_add_one T
        linarith
    _ = 1120 * T * Real.log (A * (T + 2)) := by ring
theorem zeroCountBox_le_of_ne_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ 1120 * T * Real.log (N * (T + 2)) := by
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hcast : ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      = ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  refine box_count_core hN1 (fun t₀ F hF => sum_ord_LFunction_disk_le χ hχ t₀ hF) hT ?_
  intro ρ hρ
  rw [mem_zeroFinset] at hρ
  exact ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩
private lemma analyticOrderAt_trivChar_decomp {N : ℕ} [NeZero N] {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ρ
      = analyticOrderAt ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
  have hev : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
      =ᶠ[𝓝 ρ] fun s => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s := by
    filter_upwards [hopen.mem_nhds hρ1] with z hz
    have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hz
    simpa [DirichletCharacter.LFunctionTrivChar] using h
  have hE : AnalyticAt ℂ ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hρ1)
  rw [analyticOrderAt_congr hev]
  have hprod : (fun s : ℂ => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s)
      = (fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ)) * riemannZeta := rfl
  rw [hprod]
  exact analyticOrderAt_mul hE hζ
lemma analyticOrderNatAt_trivChar_eq {N : ℕ} [NeZero N] {ρ : ℂ}
    (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ρ
      = analyticOrderNatAt riemannZeta ρ := by
  have hE : AnalyticAt ℂ ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hE0 : analyticOrderAt ((fun (s : ℂ) => (∏ p₉ ∈ (N : ℕ).primeFactors, (1 - (p₉ : ℂ) ^ (-s)) : ℂ))) ρ = 0 :=
    hE.analyticOrderAt_eq_zero.mpr (eulerFactor_ne_zero hρ)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_trivChar_decomp hρ1, hE0, zero_add]
theorem zeroCountBox_one_le {T : ℝ} (hT : 1 ≤ T) :
    ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  have hcast : ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      = ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hstep : ∀ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ)
        ≤ (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) := by
    intro ρ hρ
    rw [mem_zeroFinset] at hρ
    have hρre : 0 < ρ.re := by linarith [hρ.1]
    have hord : analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
        = analyticOrderNatAt riemannZeta ρ := by
      rw [DirichletCharacter.LFunction_modOne_eq]
    rw [hord]
    exact_mod_cast analyticOrderNatAt_zeta_le_etaFun hρre hρ.2.2.2.1
  have hbound : (∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
      (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ)) ≤ 1120 * T * Real.log (1 * (T + 2)) := by
    refine box_count_core le_rfl (fun t₀ F hF => ?_) hT ?_
    · have h := sum_ord_etaFun_disk_le t₀ hF
      rw [one_mul]
      exact h
    · intro ρ hρ
      rw [mem_zeroFinset] at hρ
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩
  rw [one_mul] at hbound
  exact le_trans (Finset.sum_le_sum hstep) hbound
lemma zeroCountBox_trivChar_eq (N : ℕ) [NeZero N] {σ T : ℝ} (hσ : 0 < σ) :
    (∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _)) ρ₉ : ℕ)
      = (∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) := by
  have hsets : ((finite_LZerosBox ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ)
      = ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) := by
    ext ρ
    rw [mem_zeroFinset, mem_zeroFinset]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [DirichletCharacter.LFunction_modOne_eq]
      have hρre : 0 < ρ.re := lt_of_lt_of_le hσ h1
      have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ
          = (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) h4
      rw [hfact] at h5
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h (by simpa using eulerFactor_ne_zero (N := N) hρre)
      · exact h
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [DirichletCharacter.LFunction_modOne_eq] at h5
      have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ
          = (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) h4
      rw [hfact, h5, mul_zero]
  rw [hsets]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [mem_zeroFinset] at hρ
  have hρre : 0 < ρ.re := lt_of_lt_of_le hσ hρ.1
  rw [analyticOrderNatAt_trivChar_eq hρre hρ.2.2.2.1, DirichletCharacter.LFunction_modOne_eq]
theorem zeroCountBox_trivChar_le {N : ℕ} [NeZero N] {T : ℝ} (hT : 1 ≤ T) :
    ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  rw [zeroCountBox_trivChar_eq N (by norm_num : (0:ℝ) < 1/2)]
  exact zeroCountBox_one_le hT
end BoxCount
section Interface
theorem sum_zeroCountBox_le (d : ℕ) [NeZero d] {t : ℝ} (ht : 1 ≤ t) :
    ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 1120 * t * d * Real.log (d * (t + 2)) := by
  have hd1 : (1:ℝ) ≤ d := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have ht2 : (0:ℝ) < t + 2 := by linarith
  have hlogpos : (0:ℝ) ≤ Real.log (d * (t + 2)) := Real.log_nonneg (by nlinarith)
  have hper : ∀ χ : DirichletCharacter ℂ d,
      ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ 1120 * t * Real.log (d * (t + 2)) := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      calc ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) ((1/2) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
          ≤ 1120 * t * Real.log (t + 2) := zeroCountBox_trivChar_le ht
        _ ≤ 1120 * t * Real.log (d * (t + 2)) := by
            have h1 : Real.log (t + 2) ≤ Real.log (d * (t + 2)) :=
              Real.log_le_log (by linarith) (by nlinarith)
            nlinarith
    · exact zeroCountBox_le_of_ne_one χ hχ ht
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ d)).card : ℝ) ≤ d := by
    have h1 : Nat.card (DirichletCharacter ℂ d) = d.totient :=
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h1]
    rw [h2]
    exact_mod_cast Nat.totient_le d
  have hconst : (0:ℝ) ≤ 1120 * t * Real.log (d * (t + 2)) := by
    have h0 : (0:ℝ) ≤ 1120 * t := by linarith
    exact mul_nonneg h0 hlogpos
  calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ ∑ _χ : DirichletCharacter ℂ d, (1120 * t * Real.log (d * (t + 2))) :=
        Finset.sum_le_sum fun χ _ => hper χ
    _ = ((Finset.univ : Finset (DirichletCharacter ℂ d)).card : ℝ)
        * (1120 * t * Real.log (d * (t + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (1120 * t * Real.log (d * (t + 2))) :=
        mul_le_mul_of_nonneg_right hcard hconst
    _ = 1120 * t * d * Real.log (d * (t + 2)) := by ring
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
lemma LFunction_two_ne_zero (χ : DirichletCharacter ℂ N) :
    DirichletCharacter.LFunction χ 2 ≠ 0 := by
  intro h
  have h13 := one_third_le_norm_LFunction_of_two_le_re χ (s := 2) (by norm_num)
  rw [h, norm_zero] at h13
  linarith
lemma finite_LZerosDisk (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t₀ : ℝ) :
    (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite :=
  finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
    (LFunction_two_ne_zero χ) (isCompact_closedBall _ _)
open scoped Classical in
lemma mem_zeroDiskFinset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {t₀ : ℝ} {ρ : ℂ} :
    ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ) ↔
      ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)
        ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [dif_pos (finite_LZerosDisk χ hχ t₀), Set.Finite.mem_toFinset]
  rfl
lemma sum_ord_zeroDiskFinset_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t₀ : ℝ) :
    (∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
          = (∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu, ← Nat.cast_analyticOrderNatAt (hordU u hu)]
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
  have hKsubZ : ∀ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ), ρ ∈ Z := by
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
  have hZ13 : ∀ u ∈ Z, u ∈ closedBall c (13/8 : ℝ) → u ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ) :=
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
  have hKZ : (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ) ⊆ Z := fun ρ hρ => hKsubZ ρ hρ
  refine ⟨fun z => (∏ u ∈ Z \ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ), (z - u) ^ (m u)) * g z, ?_, ?_, ?_⟩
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
    rw [h0, hFc, Complex.exp_neg, Complex.exp_log (hne c hcball), mul_inv_cancel₀ (hne c hcball)]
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
      - ∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
  set n : ℕ := ∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
    have hPz : ((1:ℝ)/8)^n ≤ ‖∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
          ≤ ‖∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
  have hPc : ‖∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
        = ‖∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
            (c - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ‖ * ‖h c‖ := by
      rw [hh_fac c hcU, norm_mul]
    have hhalf : ((1/2:ℝ))^n * 2^n = 1 := by
      rw [← mul_pow]
      norm_num
    have h2n : (0:ℝ) < (2:ℝ)^n := by positivity
    have h1 : 1/3 ≤ 2^n * ‖h c‖ := by
      have h2 : ‖∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hX0), Real.log_pow]
    have h4 : Real.log ((1/3:ℝ) * (1/2)^n)
        = -Real.log 3 - n * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv, one_div, Real.log_inv]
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
  have hPdiff : Differentiable ℂ (fun z => ∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) := by
    have hrw : (fun z => ∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
        = ∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
          fun z => (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
      funext z
      rw [Finset.prod_apply]
    rw [hrw]
    apply Differentiable.finsetProd
    intro u _
    exact (differentiable_id.sub_const u).pow _
  have hPs_ne : (∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
      fun z => (∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z := by
    filter_upwards [isOpen_ball.mem_nhds hs13] with z hz
    exact hh_fac z (hball13_sub hz)
  have hd1 : deriv (DirichletCharacter.LFunction χ) s
      = deriv (fun z => (∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
          (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) s :=
    hnb.deriv_eq
  have hval : DirichletCharacter.LFunction χ s
      = (∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
          (s - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h s :=
    hh_fac s hsU
  have hld : logDeriv (fun z => (∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) s
      = logDeriv (fun z => ∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
          (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
        + logDeriv h s :=
    logDeriv_mul s hPs_ne hhs_ne (hPdiff s) hh_diffAt
  have hPld : logDeriv (fun z => ∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
      = ∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ) := by
    have h1 : logDeriv (fun z => ∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
        = ∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
      - ∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)
      = deriv h s / h s := by
    have hLD : deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s
        = logDeriv (fun z => (∏ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
          ≤ u * ((i+1 : ℕ):ℝ) ^ (-(1+u)) := by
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
          ≤ u * ∑ i ∈ range N, ((i+1 : ℕ):ℝ) ^ (-(1+u)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hstep
    have hinj : ∀ x ∈ range N, ∀ y ∈ range N, x + 1 = y + 1 → x = y := by
      intro a _ b _ h; omega
    have himg : ∑ n ∈ (range N).image (fun i : ℕ => i + 1), (n:ℝ) ^ (-(1+u))
        = ∑ i ∈ range N, ((i+1 : ℕ):ℝ) ^ (-(1+u)) := Finset.sum_image hinj
    have hle_T : ∑ n ∈ (range N).image (fun i : ℕ => i + 1),
        (n:ℝ) ^ (-(1+u)) ≤ T :=
      Summable.sum_le_tsum _ (fun n _ => hnonneg n) hsum
    have h01 : (((0:ℕ):ℝ)+1) ^ (-u) = 1 := by
      norm_num
    have hfin : ∑ i ∈ range N, ((i+1 : ℕ):ℝ) ^ (-(1+u)) ≤ T := by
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
        rw [mul_assoc, ← Real.rpow_add h0, show u/2 + -(1+u) = -(1+u/2) from by ring]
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
    rw [show (-u - 1 : ℝ) = -u + (-1) from by ring, Real.rpow_add ht, Real.rpow_neg_one]
  have e2 : t ^ (-(1+u)) = t ^ (-u) * t⁻¹ := by
    rw [show (-(1 + u) : ℝ) = -u + (-1) from by ring, Real.rpow_add ht, Real.rpow_neg_one]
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
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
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
  · rw [LSeries.term_zero, norm_zero, show vonMangoldt 0 = 0 from ArithmeticFunction.map_zero]
    simp
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    simp only [Pi.mul_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := DirichletCharacter.norm_le_one χ ((n : ZMod N))
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n), norm_nonneg (χ ((n : ZMod N)))]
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
    ((∑ ρ ∈ ((if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ)).filter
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
  have hzre : ∀ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ), ρ.re < 1 := by
    intro ρ hρ
    by_contra hcon
    push Not at hcon
    exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon)
      ((mem_zeroDiskFinset hχ).mp hρ).2
  have hnonneg : ∀ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
      0 ≤ ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
        / (((1 + w : ℝ) : ℂ) + τ * I - ρ)).re := by
    intro ρ hρ
    apply Census.re_natCast_div_nonneg
    rw [Complex.sub_re, hs₀re]
    linarith [hzre ρ hρ]
  have hstrong : ∀ ρ ∈ ((if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ)).filter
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
  have hchain : (∑ ρ ∈ ((if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ)).filter
        (fun ρ => dist ρ (1 + τ * Complex.I) ≤ w),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) / (4 * w)
      ≤ (∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
            / (((1 + w : ℝ) : ℂ) + τ * I - ρ)).re := by
    rw [Finset.sum_div, Complex.re_sum]
    refine le_trans (Finset.sum_le_sum hstrong) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ρ hρ _ => hnonneg ρ hρ)
  have hPFside : (∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ)
        / (((1 + w : ℝ) : ℂ) + τ * I - ρ)).re
      ≤ (1/w + 2) + 520000 * Real.log ((N : ℝ) * (|τ| + 2)) := by
    have hnormLD := norm_logDeriv_le_of_re_eq (χ := χ) hw0 hw hs₀re
    have habs := Complex.abs_re_le_norm
      (deriv (DirichletCharacter.LFunction χ) (((1 + w : ℝ) : ℂ) + τ * I)
          / DirichletCharacter.LFunction χ (((1 + w : ℝ) : ℂ) + τ * I)
        - ∑ ρ ∈ (if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ),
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
namespace Carmichael
open Complex Finset Set Metric intervalIntegral MeasureTheory Filter
open scoped Real Topology Interval
namespace EF
section Elementary
end Elementary
section IntegralHelpers
end IntegralHelpers
section Pigeonhole
end Pigeonhole
section SeriesSide
variable {N : ℕ}
section KerErrBounds
variable {y c T : ℝ}
end KerErrBounds
end SeriesSide
section Interchange
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end Interchange
section GenericDisk
lemma finite_zeros_inter_compact' {f : ℂ → ℂ} {U : Set ℂ}
    (hUc : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U) {w : ℂ} (hwU : w ∈ U)
    (hw : f w ≠ 0) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    {s ∈ K | f s = 0}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨x, hxK, hacc⟩ := hinf.exists_accPt_of_subset_isCompact hK
    (fun s hs => hs.1)
  have hx : AnalyticAt ℂ f x := hf x (hKU hxK)
  have hfreq : ∃ᶠ z in 𝓝[≠] x, f z = 0 := by
    have h1 := accPt_iff_frequently.mp hacc
    rw [frequently_nhdsWithin_iff]
    exact h1.mono (fun z hz => ⟨hz.2.2, hz.1⟩)
  have hev : ∀ᶠ z in 𝓝 x, f z = 0 :=
    hx.frequently_zero_iff_eventually_zero.mp hfreq
  have hEq : Set.EqOn f 0 U :=
    hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hKU hxK) hev
  exact hw (hEq hwU)
namespace DiskData
variable {f : ℂ → ℂ} {A : ℝ}
lemma scale_two_le (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) (t₀ : ℝ) : 2 ≤ A * (|t₀| + 2) := by
  have h1 := hf.1
  have h2 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  nlinarith
lemma center_ne_zero (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) (t₀ : ℝ) :
    f ((2:ℂ) + t₀ * I) ≠ 0 := by
  intro h
  have h6 := hf.2.2.1 t₀
  rw [h, norm_zero] at h6
  linarith
lemma finite_diskZeroSet (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) (t₀ : ℝ) :
    {s ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ) | f s = 0}.Finite := by
  apply finite_zeros_inter_compact' (U := closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ))
    (convex_closedBall _ _).isPreconnected (hf.2.1 t₀)
    (mem_closedBall_self (by norm_num)) ((DiskData.center_ne_zero hf) t₀)
    (isCompact_closedBall _ _)
    (closedBall_subset_closedBall (by norm_num))
end DiskData
open scoped Classical in
lemma mem_diskZeros {f : ℂ → ℂ} {A : ℝ} (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) {t₀ : ℝ} {ρ : ℂ} :
    ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ) ↔
      ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ) ∧ f ρ = 0 := by
  rw [dif_pos ((DiskData.finite_diskZeroSet hf) t₀), Set.Finite.mem_toFinset]
  rfl
lemma sum_ord_le_of_diskData {f : ℂ → ℂ} {A : ℝ} (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) (t₀ : ℝ)
    {F : Finset ℂ} (hF : ∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ) ≤ 112 * Real.log (A * (|t₀| + 2)) := by
  have hX2 : (2:ℝ) ≤ A * (|t₀| + 2) := (DiskData.scale_two_le hf) t₀
  have hM : (1:ℝ) ≤ 15 * (A * (|t₀| + 2)) := by linarith
  have hlow : 1/6 ≤ ‖f ((2:ℂ) + t₀ * I)‖ := hf.2.2.1 t₀
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ),
      ‖f z‖ ≤ 15 * (A * (|t₀| + 2)) :=
    fun z hz => hf.2.2.2.1 t₀ z (sphere_subset_closedBall hz)
  have key := sum_analyticOrderNatAt_le (hf.2.1 t₀) hM hlow hbd hF
  have hlog : Real.log (6 * (15 * (A * (|t₀| + 2))))
      ≤ 8 * Real.log (A * (|t₀| + 2)) := by
    have h : (6:ℝ) * (15 * (A * (|t₀| + 2))) = 90 * (A * (|t₀| + 2)) := by ring
    rw [h]
    exact log_ninety_mul_le hX2
  linarith
lemma ord_ne_top_of_diskData {f : ℂ → ℂ} {A : ℝ} (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) (t₀ : ℝ)
    {u : ℂ} (hu : u ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    analyticOrderAt f u ≠ ⊤ := by
  intro htop
  have hev : f =ᶠ[𝓝 u] 0 := by
    filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
  have hEq : Set.EqOn f 0 (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :=
    (hf.2.1 t₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall _ _).isPreconnected hu hev
  exact (DiskData.center_ne_zero hf) t₀ (hEq (mem_closedBall_self (by norm_num)))
lemma one_le_ord_of_mem_diskZeros {f : ℂ → ℂ} {A : ℝ} (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop))
    {t₀ : ℝ} {ρ : ℂ} (hρ : ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)) :
    1 ≤ analyticOrderNatAt f ρ := by
  obtain ⟨hρ13, hρ0⟩ := (mem_diskZeros hf).mp hρ
  have hρU : ρ ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) :=
    closedBall_subset_closedBall (by norm_num) hρ13
  have hne0 : analyticOrderAt f ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hf.2.1 t₀ ρ hρU, hρ0⟩
  have hnetop := ord_ne_top_of_diskData hf t₀ hρU
  rw [Nat.one_le_iff_ne_zero, analyticOrderNatAt]
  intro h0
  rcases ENat.toNat_eq_zero.mp h0 with h | h
  · exact hne0 h
  · exact hnetop h
set_option maxHeartbeats 800000 in
theorem exists_diskData_factorization {f : ℂ → ℂ} {A : ℝ} (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop))
    (t₀ : ℝ) :
    ∃ h : ℂ → ℂ,
      AnalyticOnNhd ℂ h (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) ∧
      (∀ z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ),
        f z = (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (z - ρ) ^ analyticOrderNatAt f ρ) * h z) ∧
      (∀ z ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ), h z ≠ 0) := by
  classical
  set c : ℂ := (2:ℂ) + t₀ * I with hcdef
  set U : Set ℂ := closedBall c (7/4 : ℝ) with hUdef
  set m : ℂ → ℕ := fun ρ => analyticOrderNatAt f ρ with hmdef
  have hA : AnalyticOnNhd ℂ f U := hf.2.1 t₀
  have hMero : MeromorphicOn f U := hA.meromorphicOn
  have hUc : IsCompact U := isCompact_closedBall c (7/4 : ℝ)
  have hordU : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤ := fun u hu =>
    ord_ne_top_of_diskData hf t₀ hu
  have h₂f : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u
    rw [(hA u u.2).meromorphicOrderAt_eq, ne_eq, ENat.map_eq_top_iff]
    exact hordU u u.2
  have h₃f : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport hUc
  obtain ⟨g, hg_an, hg_ne, heq⟩ := hMero.extract_zeros_poles h₂f h₃f
  have hDval : ∀ u ∈ U, MeromorphicOn.divisor f U u = (m u : ℤ) := by
    intro u hu
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA hu, ← Nat.cast_analyticOrderNatAt (hordU u hu)]
    rfl
  set Z : Finset ℂ := h₃f.toFinset with hZdef
  have hZsubU : ∀ u ∈ Z, u ∈ U := fun u hu =>
    (MeromorphicOn.divisor f U).supportWithinDomain (h₃f.mem_toFinset.mp hu)
  have hZzero : ∀ u ∈ Z, f u = 0 := by
    intro u hu
    have hne : MeromorphicOn.divisor f U u ≠ 0 := h₃f.mem_toFinset.mp hu
    by_contra hfu
    have h0 : analyticOrderAt f u = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hfu)
    have h1 : m u = 0 := by rw [hmdef]; simp [analyticOrderNatAt, h0]
    rw [hDval u (hZsubU u hu), h1] at hne
    exact hne (by norm_num)
  have hKsubZ : ∀ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), ρ ∈ Z := by
    intro ρ hρ
    obtain ⟨hρ13, hρ0⟩ := (mem_diskZeros hf).mp hρ
    have hρU : ρ ∈ U := closedBall_subset_closedBall (by norm_num) hρ13
    rw [hZdef, h₃f.mem_toFinset]
    show MeromorphicOn.divisor f U ρ ≠ 0
    rw [hDval ρ hρU]
    have h1 : m ρ ≠ 0 := by
      have h2 : m ρ = analyticOrderNatAt f ρ := rfl
      have h3 := one_le_ord_of_mem_diskZeros hf hρ
      rw [h2]
      omega
    exact_mod_cast h1
  have hZ13 : ∀ u ∈ Z, u ∈ closedBall c (13/8 : ℝ) → u ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ) :=
    fun u hu h13 => (mem_diskZeros hf).mpr ⟨h13, hZzero u hu⟩
  have hPfull : (∏ᶠ u, (· - u) ^ (MeromorphicOn.divisor f U u))
      = fun z => ∏ u ∈ Z, (z - u) ^ (m u) := by
    have hsub : (fun u => (· - u) ^ (MeromorphicOn.divisor f U u)).mulSupport ⊆ ↑Z := by
      rw [Function.FactorizedRational.mulSupport]
      intro u hu
      have : MeromorphicOn.divisor f U u ≠ 0 := hu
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
  have hfac : ∀ z ∈ U, f z = (∏ u ∈ Z, (z - u) ^ (m u)) * g z := by
    have heq' : f =ᶠ[Filter.codiscreteWithin U]
        fun z => (∏ u ∈ Z, (z - u) ^ (m u)) * g z := by
      filter_upwards [heq] with z hz
      calc f z = ((∏ᶠ u, (· - u) ^ (MeromorphicOn.divisor f U u)) • g) z := hz
        _ = (∏ᶠ u, (· - u) ^ (MeromorphicOn.divisor f U u)) z * g z := by
            simp [Pi.smul_apply']
        _ = (∏ u ∈ Z, (z - u) ^ (m u)) * g z := by rw [hPfull]
    have hUacc : ∀ x ∈ U, AccPt x (𝓟 U) := fun x hx =>
      accPt_closedBall (by norm_num) hx
    exact eq_on_of_meromorphic_of_codiscreteWithin hUacc
      (fun x hx => (hA x hx).meromorphicAt)
      (fun x hx => (((hProdDiff Z).analyticAt x).mul (hg_an x hx)).meromorphicAt)
      (fun x hx => (hA x hx).continuousAt)
      (fun x hx => ((hProdDiff Z).continuous.continuousAt.mul
        (hg_an x hx).continuousAt))
      heq'
  have hKZ : (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ) ⊆ Z := fun ρ hρ => hKsubZ ρ hρ
  refine ⟨fun z => (∏ u ∈ Z \ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (z - u) ^ (m u)) * g z, ?_, ?_, ?_⟩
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
lemma logDeriv_split {f : ℂ → ℂ} {A : ℝ} (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) (t₀ : ℝ)
    {h : ℂ → ℂ}
    (hh_an : AnalyticOnNhd ℂ h (closedBall ((2:ℂ) + t₀*I) (7/4:ℝ)))
    (hh_fac : ∀ z ∈ closedBall ((2:ℂ) + t₀*I) (7/4:ℝ),
      f z = (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (z-ρ)^(analyticOrderNatAt f ρ)) * h z)
    {s : ℂ} (hs : s ∈ ball ((2:ℂ) + t₀*I) (13/8:ℝ)) (hfs : f s ≠ 0)
    (hhs : h s ≠ 0) :
    deriv f s / f s
      = (∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (analyticOrderNatAt f ρ : ℂ) / (s - ρ))
        + deriv h s / h s := by
  have hball_sub : ball ((2:ℂ) + t₀*I) (13/8:ℝ)
      ⊆ closedBall ((2:ℂ) + t₀*I) (7/4:ℝ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hsU : s ∈ closedBall ((2:ℂ) + t₀*I) (7/4:ℝ) := hball_sub hs
  have hsρ : ∀ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), s - ρ ≠ 0 := by
    intro ρ hρ
    rw [sub_ne_zero]
    intro hsρ
    exact hfs (hsρ ▸ ((mem_diskZeros hf).mp hρ).2)
  have hPdiff : Differentiable ℂ (fun z => ∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt f ρ) := by
    have hrw : (fun z => ∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (z - ρ) ^ analyticOrderNatAt f ρ)
        = ∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), fun z => (z - ρ) ^ analyticOrderNatAt f ρ := by
      funext z; rw [Finset.prod_apply]
    rw [hrw]
    apply Differentiable.finsetProd
    intro u _
    exact (differentiable_id.sub_const u).pow _
  have hPs_ne : (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (s - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro ρ hρ
    exact pow_ne_zero _ (hsρ ρ hρ)
  have hh_diffAt : DifferentiableAt ℂ h s := (hh_an s hsU).differentiableAt
  have hnb : f =ᶠ[𝓝 s]
      fun z => (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (z - ρ) ^ analyticOrderNatAt f ρ) * h z := by
    filter_upwards [isOpen_ball.mem_nhds hs] with z hz
    exact hh_fac z (hball_sub hz)
  have hd1 : deriv f s
      = deriv (fun z => (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
          (z - ρ) ^ analyticOrderNatAt f ρ) * h z) s := hnb.deriv_eq
  have hval : f s = (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
      (s - ρ) ^ analyticOrderNatAt f ρ) * h s := hh_fac s hsU
  have hld : logDeriv (fun z => (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt f ρ) * h z) s
      = logDeriv (fun z => ∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
          (z - ρ) ^ analyticOrderNatAt f ρ) s + logDeriv h s :=
    logDeriv_mul s hPs_ne hhs (hPdiff s) hh_diffAt
  have hPld : logDeriv (fun z => ∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt f ρ) s
      = ∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (analyticOrderNatAt f ρ : ℂ) / (s - ρ) := by
    have h1 : logDeriv (fun z => ∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt f ρ) s
        = ∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
          logDeriv (fun z => (z - ρ) ^ analyticOrderNatAt f ρ) s :=
      logDeriv_prod
        (f := fun ρ => fun z => (z - ρ) ^ analyticOrderNatAt f ρ)
        (fun ρ hρ => pow_ne_zero _ (hsρ ρ hρ))
        (fun ρ _ => ((differentiable_id.sub_const ρ).pow _).differentiableAt)
    rw [h1]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h2 : logDeriv (fun z => (z - ρ) ^ analyticOrderNatAt f ρ) s
        = (analyticOrderNatAt f ρ : ℂ) * logDeriv (fun z => z - ρ) s :=
      logDeriv_fun_pow ((differentiable_id.sub_const ρ).differentiableAt) _
    have h3 : logDeriv (fun z => z - ρ) s = 1 / (s - ρ) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [h2, h3]
    ring
  have hLD : deriv f s / f s
      = logDeriv (fun z => (∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
          (z - ρ) ^ analyticOrderNatAt f ρ) * h z) s := by
    rw [logDeriv_apply, ← hd1, ← hval]
  rw [hLD, hld, hPld, logDeriv_apply]
set_option maxHeartbeats 1000000 in
theorem norm_logDeriv_sub_sum_diskZeros_le {f : ℂ → ℂ} {A : ℝ}
    (hf : (1 ≤ (A : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ (f : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖(f : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖(f : ℂ → ℂ) z‖ ≤ 15 * ((A : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → (f : ℂ → ℂ) s ≠ 0) : Prop)) (t₀ : ℝ) {s : ℂ}
    (hs : s ∈ closedBall ((2:ℂ) + t₀*I) (3/2:ℝ)) (hfs : f s ≠ 0) :
    ‖deriv f s / f s
      - ∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
      ≤ 520000 * Real.log (A * (|t₀| + 2)) := by
  obtain ⟨h, hh_an, hh_fac, hh_ne⟩ := exists_diskData_factorization hf t₀
  set c : ℂ := (2:ℂ) + t₀ * I with hcdef
  set X : ℝ := A * (|t₀| + 2) with hXdef
  have hX2 : (2:ℝ) ≤ X := (DiskData.scale_two_le hf) t₀
  have hX0 : (0:ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  set n : ℕ := ∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), analyticOrderNatAt f ρ with hndef
  have hn : (n : ℝ) ≤ 112 * Real.log X := by
    have h0 := sum_ord_le_of_diskData hf t₀
      (F := (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)) (fun ρ hρ => ((mem_diskZeros hf).mp hρ).1)
    rw [hndef]
    push_cast
    exact h0
  have hs13 : s ∈ ball c (13/8 : ℝ) := by
    rw [mem_closedBall] at hs
    rw [mem_ball]
    linarith
  have hs13c : s ∈ closedBall c (13/8 : ℝ) := ball_subset_closedBall hs13
  have hball13_sub : ball c (13/8 : ℝ) ⊆ closedBall c (7/4 : ℝ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hsphere : ∀ z ∈ sphere c (7/4 : ℝ), ‖h z‖ ≤ 15 * X * 8^n := by
    intro z hz
    have hzU : z ∈ closedBall c (7/4 : ℝ) := sphere_subset_closedBall hz
    have hLz : ‖f z‖ ≤ 15 * X := hf.2.2.2.1 t₀ z hzU
    have hPz : ((1:ℝ)/8)^n ≤ ‖∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt f ρ‖ := by
      rw [norm_prod, hndef, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun ρ _ => by positivity) (fun ρ hρ => ?_)
      rw [norm_pow]
      refine pow_le_pow_left₀ (by norm_num) ?_ _
      have hρc : dist ρ c ≤ 13/8 :=
        mem_closedBall.mp ((mem_diskZeros hf).mp hρ).1
      have hzc : dist z c = 7/4 := mem_sphere.mp hz
      have htri := dist_triangle z ρ c
      rw [← dist_eq_norm]
      linarith
    have h8n : (0:ℝ) < (1/8:ℝ)^n := by positivity
    have h1 : (1/8:ℝ)^n * ‖h z‖ ≤ 15 * X := by
      calc (1/8:ℝ)^n * ‖h z‖
          ≤ ‖∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (z - ρ) ^ analyticOrderNatAt f ρ‖ * ‖h z‖ :=
            mul_le_mul_of_nonneg_right hPz (norm_nonneg _)
        _ = ‖f z‖ := by rw [hh_fac z hzU, norm_mul]
        _ ≤ 15 * X := hLz
    have h2 : ‖h z‖ ≤ 15 * X / (1/8:ℝ)^n := (le_div_iff₀' h8n).mpr h1
    calc ‖h z‖ ≤ 15 * X / (1/8:ℝ)^n := h2
      _ = 15 * X * 8^n := by
          rw [one_div, inv_pow, div_eq_mul_inv, inv_inv]
  have hball_bound : ∀ z ∈ closedBall c (7/4 : ℝ), ‖h z‖ ≤ 15 * X * 8^n := by
    intro z hz
    have hd : DiffContOnCl ℂ h (ball c (7/4 : ℝ)) := by
      refine ⟨fun w hw => (hh_an w
        (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt, ?_⟩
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
  have hLc : 1/6 ≤ ‖f c‖ := hf.2.2.1 t₀
  have hPc : ‖∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
      (c - ρ) ^ analyticOrderNatAt f ρ‖ ≤ 2^n := by
    rw [norm_prod, hndef, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun ρ _ => by positivity) (fun ρ hρ => ?_)
    rw [norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have hρc : dist ρ c ≤ 13/8 :=
      mem_closedBall.mp ((mem_diskZeros hf).mp hρ).1
    rw [← dist_eq_norm, dist_comm]
    linarith
  have hhc : (1/6:ℝ) * (1/2)^n ≤ ‖h c‖ := by
    have heq : ‖f c‖ = ‖∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
        (c - ρ) ^ analyticOrderNatAt f ρ‖ * ‖h c‖ := by
      rw [hh_fac c hcU, norm_mul]
    have h2n : (0:ℝ) < (2:ℝ)^n := by positivity
    have h1 : 1/6 ≤ 2^n * ‖h c‖ := by
      have h2 : ‖∏ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
          (c - ρ) ^ analyticOrderNatAt f ρ‖ * ‖h c‖ ≤ 2^n * ‖h c‖ :=
        mul_le_mul_of_nonneg_right hPc (norm_nonneg _)
      linarith [heq ▸ hLc]
    have hhalf : ((1/2:ℝ))^n * 2^n = 1 := by
      rw [← mul_pow]; norm_num
    have h3 := mul_le_mul_of_nonneg_left h1
      (le_of_lt (pow_pos (by norm_num : (0:ℝ) < 1/2) n))
    nlinarith [h3, hhalf]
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
    have h2 : Real.log ((1/6:ℝ) * (1/2)^n) ≤ Real.log ‖h c‖ :=
      Real.log_le_log (by positivity) hhc
    have h3 : Real.log (15 * X * 8^n)
        = Real.log 15 + Real.log X + n * Real.log 8 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hX0), Real.log_pow]
    have h4 : Real.log ((1/6:ℝ) * (1/2)^n)
        = -Real.log 6 - n * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv, one_div, Real.log_inv]
      ring
    have h45 : Real.log 15 + Real.log 6 = Real.log 90 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h16 : Real.log 8 + Real.log 2 = Real.log 16 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h6 : Real.log (90 * X) ≤ 8 * Real.log X := log_ninety_mul_le hX2
    have h7 : Real.log (90 * X) = Real.log 90 + Real.log X :=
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
  have hhs : h s ≠ 0 := hh_ne s hs13c
  have hsplit := logDeriv_split hf t₀ hh_an hh_fac hs13 hfs hhs
  rw [hsplit]
  have hfinal : (∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (analyticOrderNatAt f ρ : ℂ) / (s - ρ))
      + deriv h s / h s
      - ∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * I) (13/8 : ℝ) | (f : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (analyticOrderNatAt f ρ : ℂ) / (s - ρ)
      = deriv h s / h s := by ring
  rw [hfinal]
  calc ‖deriv h s / h s‖ ≤ 1600 * (325 * Real.log X) := hbound
    _ = 520000 * Real.log X := by ring
end GenericDisk
section RectResidue
end RectResidue
section Strip
end Strip
section Chain
end Chain
section BoxZeros
end BoxZeros
section WeightLemma
end WeightLemma
section SigmaPigeonhole
end SigmaPigeonhole
section LeftEdge
end LeftEdge
section Conjugation
end Conjugation
section HorizEdge
end HorizEdge
section RightEdge
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end RightEdge
section Instances
variable {N : ℕ} [NeZero N]
lemma norm_etaTerm_le' {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_mod, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  · have h1 : ‖((k % 2 : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num))
    calc ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖
        = ‖((k % 2 : ℕ) : ℂ)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ :=
          norm_mul _ _
      _ ≤ 1 * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul h1 (norm_cpow_sub_cpow_le hs hk) (norm_nonneg _) (by norm_num)
      _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
lemma differentiableOn_etaFun' :
    DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => ((((0 : ℕ) % 2 : ℕ) : ℂ) * (((0 : ℕ) : ℂ) ^ (-(s : ℂ)) - (((0 : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) = fun _ => 0 := by
        funext w
        simp
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) := by
        try beta_reduce
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(w : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(w : ℂ))) : ℂ)‖ ≤ ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_etaTerm_le' hwre k
      _ ≤ (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0), Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            exact mul_le_mul (hnorm w hw) hrw h3 h4
lemma diskData_etaFun : (1 ≤ (1 : ℝ) ∧ (∀ t₀ : ℝ, AnalyticOnNhd ℂ ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) (Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ))) ∧ (∀ t₀ : ℝ, 1/6 ≤ ‖((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) ((2:ℂ) + t₀ * Complex.I)‖) ∧ (∀ t₀ : ℝ, ∀ z ∈ Metric.closedBall ((2:ℂ) + t₀ * Complex.I) (7/4 : ℝ), ‖((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) z‖ ≤ 15 * ((1 : ℝ) * (|t₀| + 2))) ∧ (∀ s : ℂ, 1 < s.re → ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s ≠ 0) : Prop) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_refl 1
  · intro t₀ z hz
    have hre := disk_re_ge hz
    have hopen : IsOpen {s : ℂ | 0 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact (differentiableOn_etaFun'.analyticOnNhd hopen).mono
      (fun w hw => by
        have := disk_re_ge hw
        show (0:ℝ) < w.re
        linarith) z hz
  · intro t₀
    have hmem2 : ((2:ℂ) + t₀ * I) ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
      constructor
      · rw [re_center]
        norm_num
      · intro h1
        have h2 := congrArg Complex.re h1
        rw [re_center] at h2
        simp at h2
    rw [etaFun_eqOn hmem2, norm_mul]
    have hζ : 1/3 ≤ ‖riemannZeta ((2:ℂ) + t₀ * I)‖ := by
      have h13 := one_third_le_norm_LFunction_of_two_le_re (N := 1)
        (1 : DirichletCharacter ℂ 1) (s := (2:ℂ) + t₀ * I) (by rw [re_center])
      rwa [DirichletCharacter.LFunction_modOne_eq] at h13
    have hfac : 1/2 ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by
      have hnorm : ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ = 1/2 := by
        have hb : (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))
            = ((2:ℝ):ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I)) := by norm_num
        have hre : ((1:ℂ) - ((2:ℂ) + t₀ * I)).re = -1 := by
          simp
          norm_num
        rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2), hre, Real.rpow_neg_one]
        norm_num
      calc (1/2 : ℝ) = ‖(1:ℂ)‖ - 1/2 := by simp; norm_num
        _ = ‖(1:ℂ)‖ - ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by rw [hnorm]
        _ ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := norm_sub_norm_le _ _
    nlinarith [norm_nonneg (1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))), norm_nonneg (riemannZeta ((2:ℂ) + t₀ * I))]
  · intro t₀ z hz
    have h1 := norm_etaFun_le_of_one_quarter_le_re (disk_re_ge hz)
    have h2 := disk_norm_le hz
    simp only [one_mul]
    linarith [abs_nonneg t₀]
  · intro s hs
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs
      simp at hs
    have hmem : s ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := ⟨by linarith, hs1⟩
    have hη := etaFun_eqOn hmem
    rw [hη]
    apply mul_ne_zero
    · intro h0
      rw [sub_eq_zero] at h0
      have h1 : ‖(2:ℂ) ^ ((1:ℂ) - s)‖ < 1 := by
        have hb : (2:ℂ) ^ ((1:ℂ) - s) = ((2:ℝ):ℂ) ^ ((1:ℂ) - s) := by norm_num
        rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2)]
        apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        have : ((1:ℂ) - s).re = 1 - s.re := by simp
        rw [this]
        linarith
      rw [← h0] at h1
      simp at h1
    · exact riemannZeta_ne_zero_of_one_le_re hs.le
end Instances
section Toolkit
end Toolkit
section AssemblyNeOne
variable {N : ℕ} [NeZero N]
end AssemblyNeOne
section GFun
lemma differentiable_gFun : Differentiable ℂ (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) :=
  (differentiable_const 1).sub
    (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow
      (Or.inl (by norm_num : (2:ℂ) ≠ 0)))
lemma hasDerivAt_gFun (s : ℂ) :
    HasDerivAt (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) ((Real.log 2 : ℂ) * (2:ℂ) ^ ((1:ℂ) - s)) s := by
  have h1 : HasDerivAt (fun s : ℂ => (1:ℂ) - s) (-1) s := by
    simpa using ((hasDerivAt_id s).const_sub (1:ℂ))
  have h2 := HasDerivAt.const_cpow (c := (2:ℂ)) h1 (Or.inl (by norm_num))
  have h3 := h2.const_sub (1:ℂ)
  have h4 : -((2:ℂ) ^ ((1:ℂ) - s) * Complex.log 2 * (-1))
      = (Real.log 2 : ℂ) * (2:ℂ) ^ ((1:ℂ) - s) := by
    have h5 : Complex.log 2 = (Real.log 2 : ℂ) := by
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
    rw [h5]
    ring
  rw [← h4]
  exact h3
lemma deriv_gFun (s : ℂ) :
    deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s = (Real.log 2 : ℂ) * (2:ℂ) ^ ((1:ℂ) - s) :=
  (hasDerivAt_gFun s).deriv
lemma norm_two_cpow (s : ℂ) : ‖(2:ℂ) ^ ((1:ℂ) - s)‖ = (2:ℝ) ^ (1 - s.re) := by
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
  have h1 : ((1:ℂ) - s).re = 1 - s.re := by simp
  rw [h1]
lemma gFun_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  have h1 : ‖(2:ℂ) ^ ((1:ℂ) - s)‖ < 1 := by
    rw [norm_two_cpow]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith
  rw [← h0] at h1
  simp at h1
end GFun
section EtaZeta
lemma etaFun_eq_mul {s : ℂ} (h1 : 0 < s.re) (h2 : s ≠ 1) :
    (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) = (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s * riemannZeta s :=
  etaFun_eqOn ⟨h1, h2⟩
end EtaZeta
section SinBound
end SinBound
section AssemblyZeta
lemma logDeriv_eta_split {s : ℂ} (hs : 1 < s.re) :
    deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s / (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)
      = deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s / (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s + deriv riemannZeta s / riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    linarith
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hg : (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s ≠ 0 := gFun_ne_zero_of_one_lt_re hs
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z ≠ 1} := by
    have h1 : IsOpen {z : ℂ | 0 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z ≠ 1} := isOpen_compl_singleton
    exact h1.inter h2
  have hev : (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) =ᶠ[𝓝 s] fun z => (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) z * riemannZeta z := by
    filter_upwards [hopen.mem_nhds (⟨hs0, hs1⟩ : s ∈ {z : ℂ | 0 < z.re ∧ z ≠ 1})]
      with z hz'
    exact etaFun_eqOn hz'
  have hzd : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hgd : DifferentiableAt ℂ (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s := differentiable_gFun s
  have hderiv : deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s
      = deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s * riemannZeta s + (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s * deriv riemannZeta s := by
    have h2 := hgd.hasDerivAt.mul hzd.hasDerivAt
    exact (h2.congr_of_eventuallyEq hev).deriv
  have heta : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) = (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s * riemannZeta s := etaFun_eq_mul hs0 hs1
  rw [hderiv, heta]
  rw [div_add_div _ _ hg hz]
end AssemblyZeta
section Combined
open scoped Classical
end Combined
end EF
end Carmichael
end
section
namespace Carmichael
namespace Representatives
open Complex Finset Metric
open scoped Classical
noncomputable section
lemma Cloc_eq : (2600015 : ℝ) = 2600015 := rfl
variable {d : ℕ} [NeZero d]
lemma two_le_scale {t : ℝ} (ht : 0 ≤ t) : (2 : ℝ) ≤ (d : ℝ) * (t + 2) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  nlinarith
lemma log_scale_pos {t : ℝ} (ht : 0 ≤ t) : 0 < Real.log ((d : ℝ) * (t + 2)) :=
  Real.log_pos (by linarith [two_le_scale (d := d) ht])
lemma log_height_le {t γ₀ : ℝ} (hγ₀ : |γ₀| ≤ t) :
    Real.log ((d : ℝ) * (|γ₀| + 2)) ≤ Real.log ((d : ℝ) * (t + 2)) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have h0 : (0 : ℝ) < (d : ℝ) * (|γ₀| + 2) := by
    have := abs_nonneg γ₀
    positivity
  exact Real.log_le_log h0 (by nlinarith [abs_nonneg γ₀])
lemma log_height_le_one {t γ₀ : ℝ} (hγ₀ : |γ₀| ≤ t) :
    Real.log (|γ₀| + 2) ≤ Real.log ((d : ℝ) * (t + 2)) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have h0 : (0 : ℝ) < |γ₀| + 2 := by linarith [abs_nonneg γ₀]
  exact Real.log_le_log h0 (by nlinarith [abs_nonneg γ₀])
lemma dist_le_eta {σ Δ γ₀ : ℝ} (hσ1 : σ ≤ 1) (hΔ : 0 ≤ Δ) {ρ : ℂ}
    (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (him : |ρ.im - γ₀| ≤ Δ) :
    dist ρ (1 + γ₀ * I) ≤ (1 - σ) + Δ := by
  rw [Complex.dist_eq]
  have hre : (ρ - (1 + γ₀ * I)).re = ρ.re - 1 := by simp
  have him' : (ρ - (1 + γ₀ * I)).im = ρ.im - γ₀ := by simp
  refine norm_le_of_sq_le (by linarith) ?_
  rw [hre, him']
  have h1 := abs_le.mp him
  nlinarith [h1.1, h1.2]
lemma mem_closedBall_two_of_dist_le {γ₀ η : ℝ} (hη : η ≤ 5/8) {ρ : ℂ}
    (h : dist ρ (1 + γ₀ * I) ≤ η) :
    ρ ∈ closedBall ((2 : ℂ) + γ₀ * I) (13/8 : ℝ) := by
  rw [mem_closedBall]
  have h1 : dist (1 + γ₀ * I) ((2 : ℂ) + γ₀ * I) = 1 := by
    rw [Complex.dist_eq]
    have : (1 + γ₀ * I) - ((2 : ℂ) + γ₀ * I) = -1 := by ring
    rw [this, norm_neg, norm_one]
  linarith [dist_triangle ρ (1 + γ₀ * I) ((2 : ℂ) + γ₀ * I)]
lemma eta_mul_log {σ 𝓛 : ℝ} (h𝓛 : 0 < 𝓛) :
    ((1 - σ) + 1 / 𝓛) * 𝓛 = 1 + (1 - σ) * 𝓛 := by
  field_simp
  ring
theorem localCount_le_of_ne_one {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1)
    {σ t γ₀ : ℝ} (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t)
    (hL : 25 ≤ Real.log ((d : ℝ) * (t + 2))) (hγ₀ : |γ₀| ≤ t) :
    ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ)
      ≤ 5 + 2400000 * (1 + (1 - σ) * Real.log ((d : ℝ) * (t + 2))) := by
  set 𝓛 := Real.log ((d : ℝ) * (t + 2)) with h𝓛def
  have h𝓛 : 0 < 𝓛 := log_scale_pos (d := d) ht
  set η : ℝ := (1 - σ) + 1 / 𝓛 with hηdef
  have hΔ : 1 / 𝓛 ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hL
  have hΔ0 : 0 < 1 / 𝓛 := by positivity
  have hη0 : 0 < η := by rw [hηdef]; linarith
  have hη : η ≤ 1/20 := by rw [hηdef]; linarith
  have hsub : (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => |ρ.im - γ₀| ≤ 1 / 𝓛)
      ⊆ ((if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (γ₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => dist ρ (1 + γ₀ * I) ≤ η) := by
    intro ρ hρ
    rw [Finset.mem_filter, mem_zeroFinset] at hρ
    obtain ⟨⟨h1, h2, _, _, h5⟩, h6⟩ := hρ
    have hd : dist ρ (1 + γ₀ * I) ≤ η := dist_le_eta hσ1 hΔ0.le h1 h2 h6
    rw [Finset.mem_filter, mem_zeroDiskFinset hχ]
    exact ⟨⟨mem_closedBall_two_of_dist_le (by linarith) hd, h5⟩, hd⟩
  have hmono : ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ)
      ≤ ((∑ ρ ∈ ((if h₉ : (({s₉ ∈ Metric.closedBall ((2:ℂ) + (γ₀ : ℝ) * I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₉ = 0} : Set ℂ)).Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => dist ρ (1 + γ₀ * I) ≤ η),
          analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_le_sum_of_subset hsub
  have hdisk := sum_ord_smallDisk_le hχ γ₀ hη0 hη
  have hlog : Real.log ((d : ℝ) * (|γ₀| + 2)) ≤ 𝓛 := log_height_le hγ₀
  have hprod : η * 𝓛 = 1 + (1 - σ) * 𝓛 := eta_mul_log h𝓛
  have hstep : 2400000 * η * Real.log ((d : ℝ) * (|γ₀| + 2)) ≤ 2400000 * η * 𝓛 := by
    have : 0 ≤ 2400000 * η := by positivity
    exact mul_le_mul_of_nonneg_left hlog this
  calc ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ)
      ≤ 5 + 2400000 * η * Real.log ((d : ℝ) * (|γ₀| + 2)) := le_trans hmono hdisk
    _ ≤ 5 + 2400000 * η * 𝓛 := by linarith
    _ = 5 + 2400000 * (1 + (1 - σ) * 𝓛) := by rw [mul_assoc, hprod]
lemma norm_logDeriv_gFun_le {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1/20) {s : ℂ}
    (hs : s.re = 1 + w) :
    ‖deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s / (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s‖ ≤ 2 / w := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hpow : ‖(2:ℂ) ^ ((1:ℂ) - s)‖ = Real.exp (-(w * Real.log 2)) := by
    rw [EF.norm_two_cpow, hs, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1; ring
  set x := w * Real.log 2 with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by nlinarith
  have hexp : Real.exp (-x) ≤ 1 - x / 2 := by
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-x) := Real.exp_pos _
    have h4 : Real.exp (-x) * (1 + x) ≤ 1 := by nlinarith
    have h5 : 1 ≤ (1 - x / 2) * (1 + x) := by nlinarith
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_right hcon (by linarith : (0:ℝ) < 1 + x)
    linarith
  have hnum : ‖deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s‖ ≤ Real.log 2 := by
    rw [EF.deriv_gFun, norm_mul, hpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog2]
    have : Real.exp (-x) ≤ 1 := by linarith
    nlinarith
  have hden : x / 2 ≤ ‖(fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((2:ℂ) ^ ((1:ℂ) - s))
    rw [norm_one, hpow] at this
    try beta_reduce
    linarith
  have hden0 : 0 < ‖(fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s‖ := by linarith
  rw [norm_div, div_le_div_iff₀ hden0 hw0]
  nlinarith
theorem sum_ord_zeta_smallDisk_le (τ : ℝ) {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1/20)
    {F : Finset ℂ} (hF : ∀ ρ ∈ F, riemannZeta ρ = 0 ∧ dist ρ (1 + τ * I) ≤ w) :
    (∑ ρ ∈ F, analyticOrderNatAt riemannZeta ρ : ℝ)
      ≤ 13 + 2400000 * w * Real.log (|τ| + 2) := by
  have hDD := EF.diskData_etaFun
  set s₀ : ℂ := ((1 + w : ℝ) : ℂ) + τ * I with hs₀def
  have hs₀re : s₀.re = 1 + w := by simp [hs₀def]
  have hlog0 : 0 ≤ Real.log (|τ| + 2) := Real.log_nonneg (by linarith [abs_nonneg τ])
  have hFprop : ∀ ρ ∈ F, 0 < ρ.re ∧ ρ ≠ 1 ∧ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ) := by
    intro ρ hρ
    obtain ⟨hz, hd⟩ := hF ρ hρ
    have hre : |ρ.re - 1| ≤ w := by
      have h := Complex.abs_re_le_norm (ρ - (1 + τ * I))
      rw [Complex.dist_eq] at hd
      have hre' : (ρ - (1 + τ * I)).re = ρ.re - 1 := by simp
      rw [hre'] at h
      linarith
    have hre0 : 0 < ρ.re := by have := abs_le.mp hre; linarith
    have hne1 : ρ ≠ 1 := by
      intro h
      rw [h] at hz
      exact riemannZeta_one_ne_zero hz
    have heta : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(ρ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(ρ : ℂ))) : ℂ) : ℂ) = 0 := by rw [EF.etaFun_eq_mul hre0 hne1, hz, mul_zero]
    refine ⟨hre0, hne1, ?_⟩
    rw [EF.mem_diskZeros hDD]
    exact ⟨mem_closedBall_two_of_dist_le (by linarith) hd, heta⟩
  set G := ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => dist ρ (1 + τ * I) ≤ w) with hGdef
  have hFG : F ⊆ G := by
    intro ρ hρ
    rw [hGdef, Finset.mem_filter]
    exact ⟨(hFprop ρ hρ).2.2, (hF ρ hρ).2⟩
  have h1 : (∑ ρ ∈ F, analyticOrderNatAt riemannZeta ρ : ℝ)
      ≤ ∑ ρ ∈ G, (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) := by
    calc (∑ ρ ∈ F, analyticOrderNatAt riemannZeta ρ : ℝ)
        ≤ ∑ ρ ∈ F, (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          exact_mod_cast analyticOrderNatAt_zeta_le_etaFun (hFprop ρ hρ).1 (hFprop ρ hρ).2.1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hFG (fun _ _ _ => by positivity)
  have hmem : s₀ ∈ closedBall ((2:ℂ) + τ * I) (3/2 : ℝ) := by
    rw [mem_closedBall, Complex.dist_eq]
    have : s₀ - ((2:ℂ) + τ * I) = ((1 + w - 2 : ℝ) : ℂ) := by rw [hs₀def]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hη0 : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ) ≠ 0 := hDD.2.2.2.2 s₀ (by rw [hs₀re]; linarith)
  have hpf := EF.norm_logDeriv_sub_sum_diskZeros_le hDD τ hmem hη0
  rw [one_mul] at hpf
  have hzre : ∀ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), ρ.re ≤ 1 := by
    intro ρ hρ
    by_contra hcon
    push Not at hcon
    exact hDD.2.2.2.2 ρ hcon ((EF.mem_diskZeros hDD).mp hρ).2
  have hnonneg : ∀ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
      0 ≤ ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ)).re := by
    intro ρ hρ
    apply Census.re_natCast_div_nonneg
    rw [Complex.sub_re, hs₀re]
    linarith [hzre ρ hρ]
  have hstrong : ∀ ρ ∈ G, (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) / (4 * w)
      ≤ ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ)).re := by
    intro ρ hρ
    rw [hGdef, Finset.mem_filter] at hρ
    obtain ⟨hρD, hρd⟩ := hρ
    refine re_natCast_div_ge hw0 ?_ ?_
    · rw [Complex.sub_re, hs₀re]
      linarith [hzre ρ hρD]
    · have hdd : s₀ - ρ = ((w : ℝ) : ℂ) + ((1 + (τ : ℂ) * I) - ρ) := by
        rw [hs₀def]; push_cast; ring
      have hin : ‖(1 + (τ : ℂ) * I) - ρ‖ ≤ w := by
        rw [norm_sub_rev, ← Complex.dist_eq]
        exact hρd
      have hnorm : ‖s₀ - ρ‖ ≤ 2 * w := by
        rw [hdd]
        refine le_trans (norm_add_le _ _) ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
        linarith
      have h3 := normSq_le_of_norm_le hnorm
      nlinarith [h3]
  have hchain : (∑ ρ ∈ G, (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ)) / (4 * w)
      ≤ (∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ)).re := by
    rw [Finset.sum_div, Complex.re_sum]
    refine le_trans (Finset.sum_le_sum hstrong) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ρ hρ _ => hnonneg ρ hρ)
  have hLD : ‖deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s₀ / (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ)‖ ≤ 2 / w + (1 / w + 2) := by
    rw [EF.logDeriv_eta_split (by rw [hs₀re]; linarith)]
    refine le_trans (norm_add_le _ _) (add_le_add (norm_logDeriv_gFun_le hw0 hw hs₀re) ?_)
    have h := norm_logDeriv_le_of_re_eq (χ := (1 : DirichletCharacter ℂ 1)) hw0 hw hs₀re
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  have hPFside : (∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
      (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ)).re
      ≤ (2 / w + (1 / w + 2)) + 520000 * Real.log (|τ| + 2) := by
    have habs := Complex.abs_re_le_norm (deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s₀ / (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ)
      - ∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (τ : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ))
    rw [Complex.sub_re] at habs
    have h1 := abs_le.mp (le_trans habs hpf)
    have h2 := abs_le.mp (Complex.abs_re_le_norm (deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s₀ / (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ)))
    linarith [h1.1, h2.2]
  have hmass := le_trans hchain hPFside
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * w)] at hmass
  have hwinv : w * (1 / w) = 1 := by field_simp
  have hwinv2 : w * (2 / w) = 2 := by field_simp
  nlinarith [hmass, hlog0, hw0, hw, hwinv, hwinv2, h1]
theorem localCount_le_of_eq_one {σ t γ₀ : ℝ} (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 0 ≤ t) (hL : 25 ≤ Real.log ((d : ℝ) * (t + 2))) (hγ₀ : |γ₀| ≤ t) :
    ((∑ ρ₉ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ)
      ≤ 13 + 2400000 * (1 + (1 - σ) * Real.log ((d : ℝ) * (t + 2))) := by
  set 𝓛 := Real.log ((d : ℝ) * (t + 2)) with h𝓛def
  have h𝓛 : 0 < 𝓛 := log_scale_pos (d := d) ht
  set η : ℝ := (1 - σ) + 1 / 𝓛 with hηdef
  have hΔ : 1 / 𝓛 ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hL
  have hΔ0 : 0 < 1 / 𝓛 := by positivity
  have hη0 : 0 < η := by rw [hηdef]; linarith
  have hη : η ≤ 1/20 := by rw [hηdef]; linarith
  set F := (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
    (fun ρ : ℂ => |ρ.im - γ₀| ≤ 1 / 𝓛) with hFdef
  have hFprop : ∀ ρ ∈ F, riemannZeta ρ = 0 ∧ dist ρ (1 + γ₀ * I) ≤ η
      ∧ analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ
        = analyticOrderNatAt riemannZeta ρ := by
    intro ρ hρ
    rw [hFdef, Finset.mem_filter, mem_zeroFinset] at hρ
    obtain ⟨⟨h1, h2, _, h4, h5⟩, h6⟩ := hρ
    have hre0 : 0 < ρ.re := by linarith
    have hζ : riemannZeta ρ = 0 := by
      have hL' : DirichletCharacter.LFunctionTrivChar d ρ = 0 := h5
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4] at hL'
      rcases mul_eq_zero.mp hL' with h | h
      · exact absurd h (eulerFactor_ne_zero hre0)
      · exact h
    exact ⟨hζ, dist_le_eta hσ1 hΔ0.le h1 h2 h6, analyticOrderNatAt_trivChar_eq hre0 h4⟩
  have hsum : ((∑ ρ₉ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ)
      = ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl (fun ρ hρ => by rw [(hFprop ρ hρ).2.2])
  rw [hsum]
  have hζ := sum_ord_zeta_smallDisk_le γ₀ hη0 hη (F := F)
    (fun ρ hρ => ⟨(hFprop ρ hρ).1, (hFprop ρ hρ).2.1⟩)
  have hlog : Real.log (|γ₀| + 2) ≤ 𝓛 := log_height_le_one (d := d) hγ₀
  have hprod : η * 𝓛 = 1 + (1 - σ) * 𝓛 := eta_mul_log h𝓛
  have hstep : 2400000 * η * Real.log (|γ₀| + 2) ≤ 2400000 * η * 𝓛 := by
    have : 0 ≤ 2400000 * η := by positivity
    exact mul_le_mul_of_nonneg_left hlog this
  calc (∑ ρ ∈ F, analyticOrderNatAt riemannZeta ρ : ℝ)
      ≤ 13 + 2400000 * η * Real.log (|γ₀| + 2) := hζ
    _ ≤ 13 + 2400000 * η * 𝓛 := by linarith
    _ = 13 + 2400000 * (1 + (1 - σ) * 𝓛) := by rw [mul_assoc, hprod]
theorem localCount_le (χ : DirichletCharacter ℂ d) {σ t γ₀ : ℝ}
    (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t)
    (hL : 25 ≤ Real.log ((d : ℝ) * (t + 2))) (hγ₀ : |γ₀| ≤ t) :
    ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ) ≤ (2600015 : ℝ) * (1 + (1 - σ) * Real.log ((d : ℝ) * (t + 2))) := by
  have hlam : 0 ≤ (1 - σ) * Real.log ((d : ℝ) * (t + 2)) :=
    mul_nonneg (by linarith) (by linarith)
  rw [Cloc_eq]
  by_cases hχ : χ = 1
  · subst hχ
    have h := localCount_le_of_eq_one (d := d) hσ hσ1 ht hL hγ₀
    nlinarith
  · have h := localCount_le_of_ne_one hχ hσ hσ1 ht hL hγ₀
    nlinarith
lemma mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ} {ρ : ℂ} :
    ρ ∈ ((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ) ↔ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ) ∧ good ρ ∧ (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = m := by
  rw [Finset.mem_filter]
lemma rep_mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ}
    (h : (((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ)).Nonempty) : (if h₉ : (((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ) ∈ ((((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (m : ℕ)) : Finset ℂ) := by
  rw [dif_pos h]
  exact h.choose_spec
lemma idx_bounds {t : ℝ} (ht : 0 ≤ t) {ρ : ℂ} (hρ : |ρ.im| ≤ t) :
    ((⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) : ℝ) ≤ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2))
      ∧ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2)) < (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1 := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  have h0 : 0 ≤ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2)) := by
    have := (abs_le.mp hρ).1
    exact mul_nonneg (by linarith) h𝓛.le
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
lemma idx_le_Qpar {t : ℝ} (ht : 0 ≤ t) {ρ : ℂ} (hρ : |ρ.im| ≤ t) :
    (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) ≤ (⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  apply Nat.floor_le_floor
  have := (abs_le.mp hρ).2
  nlinarith
lemma abs_im_sub_lt_of_idx_eq {t : ℝ} (ht : 0 ≤ t) {ρ ρ' : ℂ}
    (hρ : |ρ.im| ≤ t) (hρ' : |ρ'.im| ≤ t) (h : (⌊((ρ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (⌊((ρ' : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ)) :
    |ρ.im - ρ'.im| < 1 / Real.log ((d : ℝ) * (t + 2)) := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  obtain ⟨h1, h2⟩ := idx_bounds (d := d) ht hρ
  obtain ⟨h3, h4⟩ := idx_bounds (d := d) ht hρ'
  rw [h] at h1 h2
  rw [abs_lt]
  constructor
  · rw [neg_lt, lt_div_iff₀ h𝓛]
    linarith
  · rw [lt_div_iff₀ h𝓛]
    linarith
theorem sum_good_le_of_localCount {σ t : ℝ} (ht : 0 ≤ t)
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {B : ℝ}
    (hloc : ∀ χ ∈ 𝒳, ∀ γ₀ : ℝ, |γ₀| ≤ t → ((∑ ρ₉ ∈ (((finite_LZerosBox ((χ : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (γ₀ : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ) ≤ B) :
    ((∑ χ ∈ 𝒳, ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      ≤ B * ((((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card) := by
  set Q := (⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) with hQdef
  set S : DirichletCharacter ℂ d × ℕ → ℝ := fun p =>
    ∑ ρ ∈ ((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction p.1) ρ : ℝ) with hSdef
  have hfib : ∀ χ ∈ 𝒳, (∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
        = ∑ m ∈ Finset.range (Q + 1), S (χ, m) := by
    intro χ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := (fun (ρ : ℂ) => (⌊(ρ.im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ))) (t := Finset.range (Q + 1)) ?_]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [hSdef, Finset.filter_filter]
    · intro ρ hρ
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact idx_le_Qpar (d := d) ht (mem_zeroFinset.mp (Finset.mem_filter.mp hρ).1).2.2.1
  set T := (𝒳 ×ˢ Finset.range (Q + 1)).filter
    (fun p => (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty) with hTdef
  have hS_zero : ∀ p ∈ 𝒳 ×ˢ Finset.range (Q + 1), S p ≠ 0 →
      (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty := by
    intro p _ hS
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    apply hS
    simp only [hSdef, hcon, Finset.sum_empty]
  have hS_le : ∀ p ∈ T, S p ≤ B := by
    intro p hp
    rw [hTdef, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hχ, _⟩, hne⟩ := hp
    have hrep := rep_mem_cell hne
    rw [mem_cell] at hrep
    obtain ⟨hrepZ, _, hrepidx⟩ := hrep
    have hrepim := (mem_zeroFinset.mp hrepZ).2.2.1
    have hsub : ((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ) ⊆ (((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
        (fun ρ : ℂ => |ρ.im - ((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im|
          ≤ 1 / Real.log ((d : ℝ) * (t + 2))) := by
      intro ρ hρ
      rw [mem_cell] at hρ
      obtain ⟨hρZ, _, hρidx⟩ := hρ
      rw [Finset.mem_filter]
      refine ⟨hρZ, le_of_lt ?_⟩
      exact abs_im_sub_lt_of_idx_eq (d := d) ht (mem_zeroFinset.mp hρZ).2.2.1 hrepim
        (by rw [hρidx, hrepidx])
    calc S p ≤ ((∑ ρ₉ ∈ (((finite_LZerosBox ((p.1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => |ρ₉.im - (((if h₉ : (((((finite_LZerosBox (p.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p.2 : ℕ)) : Finset ℂ)).Nonempty then h₉.choose else 0 : ℂ)).im : ℝ)| ≤ 1 / Real.log ((d : ℝ) * ((t : ℝ) + 2))), analyticOrderNatAt (DirichletCharacter.LFunction (p.1 : DirichletCharacter ℂ d)) ρ₉ : ℕ) : ℝ) := by
          simp only [hSdef]
          push_cast
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ B := hloc p.1 hχ _ hrepim
  have hsplit : T.card = ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := T) (p := fun p => p.2 % 2 = 0)]
    congr 1
    · rw [hTdef, Finset.filter_filter]
    · rw [hTdef, Finset.filter_filter]
      congr 1
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by omega⟩
      · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, by omega⟩
  calc ((∑ χ ∈ 𝒳, ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      = ∑ χ ∈ 𝒳, ∑ m ∈ Finset.range (Q + 1), S (χ, m) := by
        push_cast
        exact Finset.sum_congr rfl hfib
    _ = ∑ p ∈ 𝒳 ×ˢ Finset.range (Q + 1), S p := (Finset.sum_product _ _ _).symm
    _ = ∑ p ∈ T, S p := (Finset.sum_filter_of_ne hS_zero).symm
    _ ≤ T.card • B := Finset.sum_le_card_nsmul _ _ _ hS_le
    _ = B * ((((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card) := by
        rw [nsmul_eq_mul, hsplit]
        push_cast
        ring
theorem sum_good_le {σ t : ℝ} (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t)
    (hL : 25 ≤ Real.log ((d : ℝ) * (t + 2)))
    (𝒳 : Finset (DirichletCharacter ℂ d)) (good : ℂ → Prop) :
    ((∑ χ ∈ 𝒳, ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      ≤ (2600015 : ℝ) * (1 + (1 - σ) * Real.log ((d : ℝ) * (t + 2)))
        * ((((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card) :=
  sum_good_le_of_localCount ht (fun χ _ _ hγ₀ => localCount_le χ hσ hσ1 ht hL hγ₀)
end
end Representatives
end Carmichael
end
section
namespace Carmichael
namespace BVL2
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
section Frozen
open Detector
end Frozen
section FrozenStar
open Detector
end FrozenStar
section SigmaExtension
end SigmaExtension
section SigmaMain
end SigmaMain
section Diagonalisation
open Detector
end Diagonalisation
section UncondStar
open Detector
end UncondStar
end BVL2
end Carmichael
end
section
namespace Carmichael
end Carmichael
end
section
namespace Carmichael
open Complex Set
theorem zeta_box_clearance (ν : ℝ) (_hν : 0 < ν) :
    ∃ σ₁ : ℝ, σ₁ < 1 ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 1 → |s.im| ≤ ν →
      riemannZeta s ≠ 0 := by
  have hbox : IsCompact (Icc (1 / 2 : ℝ) 1 ×ℂ Icc (-ν) ν) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hfin : ((Icc (1 / 2 : ℝ) 1 ×ℂ Icc (-ν) ν) ∩ riemannZetaZeros).Finite :=
    hbox.inter_riemannZetaZeros_finite
  set T : Set ℝ :=
    Complex.re '' ((Icc (1 / 2 : ℝ) 1 ×ℂ Icc (-ν) ν) ∩ riemannZetaZeros) with hT
  have hTfin : T.Finite := hfin.image _
  have hTlt : ∀ r ∈ T, r < 1 := by
    rintro r ⟨z, ⟨_, hz⟩, rfl⟩
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) (mem_riemannZetaZeros.mp hz)
  rcases T.eq_empty_or_nonempty with hTe | hTne
  ·
    refine ⟨1 / 2, by norm_num, fun s hs1 hs2 hs3 hzero => ?_⟩
    have hsT : s.re ∈ T :=
      ⟨s, ⟨mem_reProdIm.mpr ⟨⟨hs1, hs2⟩, abs_le.mp hs3⟩,
        mem_riemannZetaZeros.mpr hzero⟩, rfl⟩
    rw [hTe] at hsT
    exact hsT
  ·
    have hmem : sSup T ∈ T := hTne.csSup_mem hTfin
    have hmlt : sSup T < 1 := hTlt _ hmem
    have hmge : 1 / 2 ≤ sSup T := by
      obtain ⟨z, ⟨hzbox, _⟩, hzre⟩ := hmem
      exact hzre ▸ (mem_reProdIm.mp hzbox).1.1
    refine ⟨(sSup T + 1) / 2, by linarith only [hmlt], fun s hs1 hs2 hs3 hzero => ?_⟩
    have hsT : s.re ∈ T :=
      ⟨s, ⟨mem_reProdIm.mpr ⟨⟨by linarith only [hs1, hmge], hs2⟩, abs_le.mp hs3⟩,
        mem_riemannZetaZeros.mpr hzero⟩, rfl⟩
    have hle : s.re ≤ sSup T := le_csSup hTfin.bddAbove hsT
    linarith only [hs1, hle, hmlt]
end Carmichael
end
section
namespace Carmichael
namespace ZetaZeroFree
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical ArithmeticFunction
noncomputable section
lemma re_term_vonMangoldt (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n : ℕ => ((Λ n : ℂ))) ((σ : ℂ) + t * I) n).re
      = vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn.ne']
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log, div_eq_mul_inv, ← Complex.exp_neg]
    have harg : -((Real.log n : ℂ) * ((σ : ℂ) + t * I))
        = ((Real.log n * (-σ) : ℝ) : ℂ) + ((-(t * Real.log n) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.rpow_def_of_pos hnr]
lemma re_LSeries_vonMangoldt (σ t : ℝ) (hσ : 1 < σ) :
    (LSeries (fun n : ℕ => ((Λ n : ℂ))) ((σ : ℂ) + t * I)).re
      = ∑' n : ℕ, vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hs : 1 < ((σ : ℂ) + t * I).re := by simp [hσ]
  rw [LSeries, Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)]
  exact tsum_congr (fun n => re_term_vonMangoldt σ t n)
lemma summable_re_term_vonMangoldt (σ t : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) := by
  have hs : 1 < ((σ : ℂ) + t * I).re := by simp [hσ]
  have h := (Complex.hasSum_re
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum).summable
  refine h.congr (fun n => ?_)
  exact re_term_vonMangoldt σ t n
theorem re_LSeries_vonMangoldt_comb_nonneg (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3 * (LSeries (fun n : ℕ => ((Λ n : ℂ))) ((σ : ℂ) + (0 : ℝ) * I)).re
        + 4 * (LSeries (fun n : ℕ => ((Λ n : ℂ))) ((σ : ℂ) + t * I)).re
        + (LSeries (fun n : ℕ => ((Λ n : ℂ))) ((σ : ℂ) + (2 * t : ℝ) * I)).re := by
  rw [re_LSeries_vonMangoldt σ 0 hσ, re_LSeries_vonMangoldt σ t hσ, re_LSeries_vonMangoldt σ (2 * t) hσ]
  have h0 := (summable_re_term_vonMangoldt σ 0 hσ).mul_left 3
  have h1 := (summable_re_term_vonMangoldt σ t hσ).mul_left 4
  have h2 := summable_re_term_vonMangoldt σ (2 * t) hσ
  rw [← tsum_mul_left, ← tsum_mul_left, ← h0.tsum_add h1, ← (h0.add h1).tsum_add h2]
  refine tsum_nonneg (fun n => ?_)
  have hΛ : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hpow : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hc : Real.cos (2 * t * Real.log n) = 2 * Real.cos (t * Real.log n) ^ 2 - 1 := by
    rw [mul_assoc, Real.cos_two_mul]
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [hc]
  have hsq : 0 ≤ (1 + Real.cos (t * Real.log n)) ^ 2 := sq_nonneg _
  have hprod : 0 ≤ vonMangoldt n * (n : ℝ) ^ (-σ) := mul_nonneg hΛ hpow
  nlinarith [mul_nonneg hprod hsq]
lemma re_LSeries_vonMangoldt_eq {s : ℂ} (hs : 1 < s.re) :
    (LSeries (fun n : ℕ => ((Λ n : ℂ))) s).re = -(deriv riemannZeta s / riemannZeta s).re := by
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div, Complex.neg_re]
lemma re_LSeries_vonMangoldt_line_le {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1/20) :
    (LSeries (fun n : ℕ => ((Λ n : ℂ))) (((1 + w : ℝ) : ℂ) + (0 : ℝ) * I)).re ≤ 1 / w + 2 := by
  have hre : (((1 + w : ℝ) : ℂ) + (0 : ℝ) * I).re = 1 + w := by simp
  have hs : 1 < (((1 + w : ℝ) : ℂ) + (0 : ℝ) * I).re := by rw [hre]; linarith
  rw [re_LSeries_vonMangoldt_eq hs]
  have h := norm_logDeriv_le_of_re_eq (χ := (1 : DirichletCharacter ℂ 1)) hw0 hw hre
  rw [DirichletCharacter.LFunction_modOne_eq] at h
  have habs := Complex.abs_re_le_norm
    (deriv riemannZeta (((1 + w : ℝ) : ℂ) + (0 : ℝ) * I)
      / riemannZeta (((1 + w : ℝ) : ℂ) + (0 : ℝ) * I))
  have := (abs_le.mp (le_trans habs h)).1
  linarith
lemma sK_re (k : ℤ) : ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)).re = 1 := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
  ring
lemma sK_im (k : ℤ) : ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)).im = 2 * Real.pi * k / Real.log 2 := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
  ring
lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log_two_ne_zero' : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast log_two_pos.ne'
lemma two_cpow_eq_exp (s : ℂ) :
    (2:ℂ) ^ ((1:ℂ) - s) = cexp (((1:ℂ) - s) * (Real.log 2 : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2:ℂ) ≠ 0)]
  congr 1
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, ← Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]
  ring
lemma exp_sK_sub_one (k : ℤ) : cexp (((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) - 1) * (Real.log 2 : ℂ)) = 1 := by
  have hl := log_two_ne_zero'
  have h : ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) - 1) * (Real.log 2 : ℂ) = (k : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]
lemma gFun_sK (k : ℤ) : (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) = 0 := by
  try beta_reduce
  rw [two_cpow_eq_exp, sub_eq_zero, show ((1:ℂ) - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) * (Real.log 2 : ℂ) = -(((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) - 1) * (Real.log 2 : ℂ)) by ring, Complex.exp_neg, exp_sK_sub_one, inv_one]
lemma sK_ne_one {k : ℤ} (hk : k ≠ 0) : (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) ≠ 1 := by
  intro h
  have him : ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)).im = 0 := by rw [h]; simp
  rw [sK_im, div_eq_zero_iff] at him
  rcases him with h1 | h1
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have : (2 * Real.pi) * (k : ℝ) = 0 := h1
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith [Real.pi_pos]
    · exact hk' h2
  · exact log_two_pos.ne' h1
lemma etaFun_sK {k : ℤ} (hk : k ≠ 0) : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) : ℂ))) : ℂ) : ℂ) = 0 := by
  rw [EF.etaFun_eq_mul (by rw [sK_re]; norm_num) (sK_ne_one hk), gFun_sK, zero_mul]
lemma riemannZeta_sK_ne_zero (k : ℤ) : riemannZeta ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by rw [sK_re])
lemma logDeriv_gFun_eq (s : ℂ) (k : ℤ) (hg : (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s ≠ 0) :
    deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s / (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s
      = (Real.log 2 : ℂ) / (cexp ((s - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) * (Real.log 2 : ℂ)) - 1) := by
  have hE : cexp ((s - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) * (Real.log 2 : ℂ))
      = (cexp (((1:ℂ) - s) * (Real.log 2 : ℂ)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Complex.exp_add, show (s - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) * (Real.log 2 : ℂ) + ((1:ℂ) - s) * (Real.log 2 : ℂ)
        = -(((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) - 1) * (Real.log 2 : ℂ)) by ring, Complex.exp_neg, exp_sK_sub_one, inv_one]
  have hg' : (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s = 1 - cexp (((1:ℂ) - s) * (Real.log 2 : ℂ)) := by
    try beta_reduce; rw [two_cpow_eq_exp]
  rw [EF.deriv_gFun, two_cpow_eq_exp, hE]
  rw [hg'] at hg ⊢
  set E := cexp (((1:ℂ) - s) * (Real.log 2 : ℂ)) with hEdef
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hE1 : E⁻¹ - 1 ≠ 0 := by
    intro h
    apply hg
    have h1 : E⁻¹ = 1 := by linear_combination h
    rw [inv_eq_one] at h1
    rw [h1, sub_self]
  field_simp
lemma norm_inv_exp_sub_one_sub_inv_le {v : ℂ} (hv0 : v ≠ 0) (hv : ‖v‖ ≤ 9/10) :
    ‖1 / (cexp v - 1) - 1 / v‖ ≤ 10 := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h1 : ‖cexp v - 1 - v‖ ≤ ‖v‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le (by linarith)
  have h2 : ‖v‖ / 10 ≤ ‖cexp v - 1‖ := by
    have h3 := norm_sub_norm_le v (cexp v - 1)
    rw [norm_sub_rev v (cexp v - 1)] at h3
    nlinarith
  have hne : cexp v - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at h2
    linarith
  rw [div_sub_div _ _ hne hv0, one_mul, mul_one, norm_div, norm_mul, norm_sub_rev v (cexp v - 1), div_le_iff₀ (mul_pos (by linarith) hnv)]
  nlinarith
lemma re_inv_exp_sub_one_le {v : ℂ} (hv0 : v ≠ 0) (hv : ‖v‖ ≤ 9/10) :
    (1 / (cexp v - 1)).re ≤ (1 / v).re + 10 := by
  have h := norm_inv_exp_sub_one_sub_inv_le hv0 hv
  have h2 := Complex.abs_re_le_norm (1 / (cexp v - 1) - 1 / v)
  rw [Complex.sub_re] at h2
  linarith [(abs_le.mp (le_trans h2 h)).2]
lemma re_inv_exp_sub_one_nonpos {v : ℂ} (hre0 : 0 ≤ v.re) (hre : v.re ≤ 1/20)
    (him : 887/1000 ≤ |v.im|) (him' : |v.im| ≤ Real.pi) :
    (1 / (cexp v - 1)).re ≤ 0 := by
  rw [one_div, Complex.inv_re]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
  rw [Complex.sub_re, Complex.exp_re, Complex.one_re]
  have hcos : Real.cos v.im ≤ 64/100 := by
    have hmono : Real.cos |v.im| ≤ Real.cos (887/1000) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) him' him
    have hb := Real.cos_bound (x := 887/1000)
      (by rw [abs_of_pos (by norm_num)]; norm_num)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 887/1000)] at hb
    have h1 := (abs_le.mp hb).2
    have h2 : Real.cos (887/1000) ≤ 64/100 := by norm_num at h1; linarith
    rw [Real.cos_abs] at hmono
    linarith
  have hexp : Real.exp v.re ≤ 1 + 1/20 + (1/20)^2 := by
    have hb := Real.abs_exp_sub_one_sub_id_le (x := v.re)
      (by rw [abs_of_nonneg hre0]; linarith)
    have := (abs_le.mp hb).2
    nlinarith
  have hexp0 : 0 < Real.exp v.re := Real.exp_pos _
  nlinarith
lemma one_le_analyticOrderNatAt_etaFun {ρ : ℂ} (hρ : 0 < ρ.re)
    (han : AnalyticAt ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ) (hz : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(ρ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(ρ : ℂ))) : ℂ) : ℂ) = 0) :
    1 ≤ analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ := by
  rw [Nat.one_le_iff_ne_zero]
  intro h
  unfold analyticOrderNatAt at h
  rcases ENat.toNat_eq_zero.mp h with h0 | htop
  · exact (analyticOrderAt_ne_zero.mpr ⟨han, hz⟩) h0
  · exact analyticOrderAt_etaFun_ne_top hρ htop
lemma re_one_div_le_re_natCast_div {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : 0 ≤ z.re) :
    (1 / z).re ≤ ((m : ℂ) / z).re := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  push_cast
  rw [add_div, Complex.add_re]
  linarith [Census.re_natCast_div_nonneg (m := j) hz]
lemma re_le_one_of_mem_diskZeros {t : ℝ} {ρ : ℂ} (hρ : ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)) :
    ρ.re ≤ 1 := by
  by_contra hcon
  push Not at hcon
  exact EF.diskData_etaFun.2.2.2.2 ρ hcon ((EF.mem_diskZeros EF.diskData_etaFun).mp hρ).2
lemma re_term_nonneg {t w : ℝ} (hw0 : 0 < w) {ρ : ℂ} (hρ : ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)) :
    0 ≤ ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / ((((1 + w : ℝ) : ℂ) + t * I) - ρ)).re := by
  apply Census.re_natCast_div_nonneg
  have h1 : ((((1 + w : ℝ) : ℂ) + t * I) - ρ).re = 1 + w - ρ.re := by simp
  rw [h1]
  linarith [re_le_one_of_mem_diskZeros hρ]
set_option maxHeartbeats 1000000 in
lemma re_gFun_logDeriv_le {t w : ℝ} (ht : 2 ≤ |t|) (hw0 : 0 < w) (hw : w ≤ 1/20) :
    ∃ X : ℝ,
      (deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) (((1 + w : ℝ) : ℂ) + t * I)
          / (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) (((1 + w : ℝ) : ℂ) + t * I)).re ≤ 10 + X ∧
      X ≤ ∑ ρ ∈ ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => ¬ riemannZeta ρ = 0),
            ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / ((((1 + w : ℝ) : ℂ) + t * I) - ρ)).re := by
  have hDD := EF.diskData_etaFun
  set s₀ : ℂ := ((1 + w : ℝ) : ℂ) + t * I with hs₀
  have hre : s₀.re = 1 + w := by simp [hs₀]
  have him : s₀.im = t := by simp [hs₀]
  have hs1 : 1 < s₀.re := by rw [hre]; linarith
  have hl2 := log_two_pos
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2'' : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hπ := Real.pi_pos
  have hg : (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s₀ ≠ 0 := by
    intro h
    have hη := hDD.2.2.2.2 s₀ hs1
    apply hη
    try beta_reduce
    rw [EF.etaFun_eq_mul (by linarith) (by intro h1; rw [h1, Complex.one_re] at hs1; linarith),
      h, zero_mul]
  set k : ℤ := round (t * Real.log 2 / (2 * Real.pi)) with hk
  set φ : ℝ := t * Real.log 2 - 2 * Real.pi * k with hφ
  have hφπ : |φ| ≤ Real.pi := by
    have h := abs_sub_round (t * Real.log 2 / (2 * Real.pi))
    have hφ' : φ = 2 * Real.pi * (t * Real.log 2 / (2 * Real.pi) - k) := by
      rw [hφ]; field_simp
    rw [hφ', abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    nlinarith
  set v : ℂ := (s₀ - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) * (Real.log 2 : ℂ) with hv
  have hvre : v.re = w * Real.log 2 := by
    rw [hv, Complex.mul_re, Complex.sub_re, Complex.sub_im, hre, him, sK_re, sK_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hvim : v.im = φ := by
    rw [hv, hφ, Complex.mul_im, Complex.sub_re, Complex.sub_im, hre, him, sK_re, sK_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  have hvre0 : 0 < v.re := by rw [hvre]; positivity
  have hv0 : v ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hvre0; exact lt_irrefl _ hvre0
  have hvre1 : v.re ≤ 1/20 := by rw [hvre]; nlinarith
  have hlog : (deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s₀ / (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s₀).re
      = Real.log 2 * (1 / (cexp v - 1)).re := by
    rw [logDeriv_gFun_eq s₀ k hg, div_eq_mul_one_div, Complex.re_ofReal_mul]
  have hnn : ∀ ρ ∈ ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => ¬ riemannZeta ρ = 0),
      0 ≤ ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ)).re := by
    intro ρ hρ
    exact re_term_nonneg hw0 (Finset.mem_filter.mp hρ).1
  by_cases hA : φ ^ 2 ≤ 105/64 * Real.log 2 ^ 2
  ·
    have hk0 : k ≠ 0 := by
      intro hk0
      have hφt : φ = t * Real.log 2 := by rw [hφ, hk0]; simp
      have ht2 : 4 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      rw [hφt] at hA
      nlinarith [sq_nonneg (Real.log 2)]
    have hφ' : φ = (t - 2 * Real.pi * k / Real.log 2) * Real.log 2 := by
      rw [hφ]; field_simp
    have hdist : (t - 2 * Real.pi * k / Real.log 2) ^ 2 ≤ 105/64 := by
      rw [hφ', mul_pow] at hA
      have hl2sq : 0 < Real.log 2 ^ 2 := by positivity
      nlinarith
    have hball : (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) ∈ closedBall ((2:ℂ) + t * I) (13/8 : ℝ) := by
      rw [mem_closedBall, Complex.dist_eq]
      have hns : Complex.normSq ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) - ((2:ℂ) + t * I)) ≤ (13/8) ^ 2 := by
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, sK_re, sK_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        nlinarith
      rw [Complex.normSq_eq_norm_sq] at hns
      nlinarith [norm_nonneg ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) - ((2:ℂ) + t * I))]
    have hmemDZ : (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ) :=
      (EF.mem_diskZeros hDD).mpr ⟨hball, etaFun_sK hk0⟩
    have hmemF : (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) ∈ ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => ¬ riemannZeta ρ = 0) :=
      Finset.mem_filter.mpr ⟨hmemDZ, riemannZeta_sK_ne_zero k⟩
    have han : AnalyticAt ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) :=
      hDD.2.1 t ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) (closedBall_subset_closedBall (by norm_num) hball)
    have hm : 1 ≤ analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) :=
      one_le_analyticOrderNatAt_etaFun (by rw [sK_re]; norm_num) han (etaFun_sK hk0)
    have hre_sub : (s₀ - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)).re = w := by rw [Complex.sub_re, hre, sK_re]; ring
    refine ⟨(1 / (s₀ - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ))).re, ?_, ?_⟩
    ·
      have hnorm : ‖v‖ ≤ 9/10 := by
        have hns : Complex.normSq v = v.re * v.re + v.im * v.im := Complex.normSq_apply v
        rw [Complex.normSq_eq_norm_sq, hvre, hvim] at hns
        nlinarith [norm_nonneg v, sq_nonneg (Real.log 2)]
      have h1 := re_inv_exp_sub_one_le hv0 hnorm
      have h2 : Real.log 2 * (1 / v).re = (1 / (s₀ - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ))).re := by
        rw [← Complex.re_ofReal_mul, hv]
        congr 1
        have hl := log_two_ne_zero'
        have hs : s₀ - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ) ≠ 0 := by
          intro h; rw [h, Complex.zero_re] at hre_sub; linarith
        field_simp
      rw [hlog]
      nlinarith
    ·
      calc (1 / (s₀ - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ))).re
          ≤ ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ((1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ)) : ℂ) / (s₀ - (1 + ((2 * Real.pi * (k : ℤ) / Real.log 2 : ℝ) : ℂ) * I : ℂ))).re :=
            re_one_div_le_re_natCast_div hm (by rw [hre_sub]; exact hw0.le)
        _ ≤ _ := Finset.single_le_sum hnn hmemF
  ·
    push Not at hA
    have hφabs : 887/1000 ≤ |φ| := by
      by_contra hcon
      push Not at hcon
      have h1 : φ ^ 2 < (887/1000) ^ 2 := by
        rw [← sq_abs φ]
        exact pow_lt_pow_left₀ hcon (abs_nonneg φ) two_ne_zero
      nlinarith
    have h0 := re_inv_exp_sub_one_nonpos hvre0.le hvre1 (by rw [hvim]; exact hφabs)
      (by rw [hvim]; exact hφπ)
    refine ⟨0, ?_, Finset.sum_nonneg hnn⟩
    rw [hlog]
    nlinarith
theorem re_LSeries_vonMangoldt_le_sub_zeros {t w : ℝ} (ht : 2 ≤ |t|) (hw0 : 0 < w)
    (hw : w ≤ 1/20) :
    (LSeries (fun n : ℕ => ((Λ n : ℂ))) (((1 + w : ℝ) : ℂ) + t * I)).re
      ≤ 520000 * Real.log (|t| + 2) + 10
        - ∑ ρ ∈ ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => riemannZeta ρ = 0),
            ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / ((((1 + w : ℝ) : ℂ) + t * I) - ρ)).re := by
  have hDD := EF.diskData_etaFun
  set s₀ : ℂ := ((1 + w : ℝ) : ℂ) + t * I with hs₀
  have hre : s₀.re = 1 + w := by simp [hs₀]
  have hs1 : 1 < s₀.re := by rw [hre]; linarith
  rw [re_LSeries_vonMangoldt_eq hs1]
  have hsplit := EF.logDeriv_eta_split hs1
  have hmem : s₀ ∈ closedBall ((2:ℂ) + t * I) (3/2 : ℝ) := by
    rw [mem_closedBall, Complex.dist_eq]
    have : s₀ - ((2:ℂ) + t * I) = ((1 + w - 2 : ℝ) : ℂ) := by rw [hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hη0 : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ) ≠ 0 := hDD.2.2.2.2 s₀ hs1
  have hpf := EF.norm_logDeriv_sub_sum_diskZeros_le hDD t hmem hη0
  rw [one_mul] at hpf
  obtain ⟨X, hX1, hX2⟩ := re_gFun_logDeriv_le ht hw0 hw
  have hRe : (deriv riemannZeta s₀ / riemannZeta s₀).re
      = (deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s₀ / (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ)).re - (deriv (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s₀ / (fun s₉ => 1 - (2:ℂ) ^ ((1:ℂ) - s₉) : ℂ → ℂ) s₀).re := by
    rw [hsplit, Complex.add_re]; ring
  have hη : (∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ),
        ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ))).re - 520000 * Real.log (|t| + 2)
      ≤ (deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s₀ / (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ)).re := by
    have habs := Complex.abs_re_le_norm (deriv (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) s₀ / (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s₀ : ℂ))) : ℂ) : ℂ)
      - ∑ ρ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ), (analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / (s₀ - ρ))
    rw [Complex.sub_re] at habs
    linarith [(abs_le.mp (le_trans habs hpf)).1]
  rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ))
    (fun ρ => riemannZeta ρ = 0)] at hη
  linarith
theorem re_LSeries_vonMangoldt_le {t w : ℝ} (ht : 2 ≤ |t|) (hw0 : 0 < w) (hw : w ≤ 1/20) :
    (LSeries (fun n : ℕ => ((Λ n : ℂ))) (((1 + w : ℝ) : ℂ) + t * I)).re ≤ 520000 * Real.log (|t| + 2) + 10 := by
  have h := re_LSeries_vonMangoldt_le_sub_zeros ht hw0 hw
  have hnn : 0 ≤ ∑ ρ ∈ ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => riemannZeta ρ = 0),
      ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℂ) / ((((1 + w : ℝ) : ℂ) + t * I) - ρ)).re :=
    Finset.sum_nonneg (fun ρ hρ => re_term_nonneg hw0 (Finset.mem_filter.mp hρ).1)
  linarith
theorem re_LSeries_vonMangoldt_le_of_zero {t w : ℝ} (ht : 2 ≤ |t|) (hw0 : 0 < w)
    (hw : w ≤ 1/20) {β : ℝ} (hβ : 3/8 ≤ β) (hβ1 : β ≤ 1)
    (hz : riemannZeta ((β : ℂ) + t * I) = 0) :
    (LSeries (fun n : ℕ => ((Λ n : ℂ))) (((1 + w : ℝ) : ℂ) + t * I)).re
      ≤ 520000 * Real.log (|t| + 2) + 10 - 1 / (1 + w - β) := by
  have hDD := EF.diskData_etaFun
  have h := re_LSeries_vonMangoldt_le_sub_zeros ht hw0 hw
  set ρ₀ : ℂ := (β : ℂ) + t * I with hρ₀
  have hρre : ρ₀.re = β := by simp [hρ₀]
  have hρ1 : ρ₀ ≠ 1 := by
    intro h1; rw [h1] at hz; exact riemannZeta_one_ne_zero hz
  have hη : (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(ρ₀ : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(ρ₀ : ℂ))) : ℂ) : ℂ) = 0 := by
    rw [EF.etaFun_eq_mul (by rw [hρre]; linarith) hρ1, hz, mul_zero]
  have hball : ρ₀ ∈ closedBall ((2:ℂ) + t * I) (13/8 : ℝ) := by
    rw [mem_closedBall, Complex.dist_eq]
    have : ρ₀ - ((2:ℂ) + t * I) = ((β - 2 : ℝ) : ℂ) := by rw [hρ₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hmemDZ : ρ₀ ∈ (if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ) := (EF.mem_diskZeros hDD).mpr ⟨hball, hη⟩
  have hmemF : ρ₀ ∈ ((if h₉ : {s₉ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * I) (13/8 : ℝ) | ((fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) : ℂ → ℂ) s₉ = 0}.Finite then h₉.toFinset else ∅ : Finset ℂ)).filter (fun ρ => riemannZeta ρ = 0) :=
    Finset.mem_filter.mpr ⟨hmemDZ, hz⟩
  have han : AnalyticAt ℂ (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ₀ :=
    hDD.2.1 t ρ₀ (closedBall_subset_closedBall (by norm_num) hball)
  have hm : 1 ≤ analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ₀ :=
    one_le_analyticOrderNatAt_etaFun (by rw [hρre]; linarith) han hη
  have hsub : (((1 + w : ℝ) : ℂ) + t * I) - ρ₀ = ((1 + w - β : ℝ) : ℂ) := by
    rw [hρ₀]; push_cast; ring
  have hr : 0 < 1 + w - β := by linarith
  have hterm : 1 / (1 + w - β)
      ≤ ((analyticOrderNatAt (fun (s : ℂ) => (∑' k₉, ((((k₉ : ℕ) % 2 : ℕ) : ℂ) * (((k₉ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₉ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ₀ : ℂ) / ((((1 + w : ℝ) : ℂ) + t * I) - ρ₀)).re := by
    rw [hsub, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
    apply div_le_div_of_nonneg_right _ hr.le
    exact_mod_cast hm
  have hsum := Finset.single_le_sum
    (fun ρ hρ => re_term_nonneg hw0 (t := t) (w := w) (Finset.mem_filter.mp hρ).1) hmemF
  linarith
lemma zfK_eq : (6240112 : ℝ) = 6240112 := rfl
lemma zfK_pos : 0 < (6240112 : ℝ) := by rw [zfK_eq]; norm_num
lemma zfE_pos : 0 < (1 / (7 * (6240112 : ℝ)) : ℝ) := by try beta_reduce; have := zfK_pos; positivity
lemma one_le_log_abs_add_two {t : ℝ} (ht : 2 ≤ |t|) : 1 ≤ Real.log (|t| + 2) := by
  have h4 : Real.log 4 ≤ Real.log (|t| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have := Real.log_two_gt_d9
  linarith
lemma log_two_mul_le {t : ℝ} : Real.log (|2 * t| + 2) ≤ 2 * Real.log (|t| + 2) := by
  have h0 : 0 ≤ |t| := abs_nonneg t
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 : Real.log (2 * |t| + 2) ≤ Real.log ((|t| + 2) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith
theorem zeta_zero_re_le_of_two_le_abs_im (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (ht : 2 ≤ |ρ.im|) (hβ : 3/8 ≤ ρ.re) :
    ρ.re ≤ 1 - (1 / (7 * (6240112 : ℝ)) : ℝ) / Real.log (|ρ.im| + 2) := by
  have hz : riemannZeta ((ρ.re : ℂ) + ρ.im * I) = 0 := by rw [Complex.re_add_im]; exact hρ
  have hβ1 : ρ.re < 1 := by
    by_contra h
    push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hρ
  set t := ρ.im with htdef
  set β := ρ.re with hβdef
  set Lg := Real.log (|t| + 2) with hL
  have hL1 : 1 ≤ Lg := one_le_log_abs_add_two ht
  have hK := zfK_pos
  have hKL : 0 < (6240112 : ℝ) * Lg := by positivity
  set w := 1 / ((6240112 : ℝ) * Lg) with hw
  have hw0 : 0 < w := by positivity
  have hwK : w * ((6240112 : ℝ) * Lg) = 1 := by rw [hw]; field_simp
  have hw20 : w ≤ 1/20 := by
    rw [hw, div_le_div_iff₀ hKL (by norm_num : (0:ℝ) < 20)]
    rw [zfK_eq] at hKL ⊢
    nlinarith
  have h341 := re_LSeries_vonMangoldt_comb_nonneg (1 + w) t (by linarith)
  have hS0 := re_LSeries_vonMangoldt_line_le hw0 hw20
  have hS1 := re_LSeries_vonMangoldt_le_of_zero ht hw0 hw20 hβ hβ1.le hz
  have ht2 : 2 ≤ |2 * t| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  have hS2 := re_LSeries_vonMangoldt_le ht2 hw0 hw20
  have hL2 : Real.log (|2 * t| + 2) ≤ 2 * Lg := log_two_mul_le
  have hr : 0 < 1 + w - β := by linarith
  have hinvw : 1 / w = (6240112 : ℝ) * Lg := by rw [hw]; field_simp
  rw [← hL] at hS1
  have key : 4 * (1 / (1 + w - β)) ≤ 3 * (1 / w) + 3120000 * Lg + 56 := by linarith
  rw [hinvw] at key
  have key2 : 4 * (1 / (1 + w - β)) ≤ 7/2 * (6240112 : ℝ) * Lg := by
    rw [zfK_eq] at key ⊢; linarith
  have h4 : 4 ≤ (1 + w - β) * (7/2 * (6240112 : ℝ) * Lg) := by
    rw [mul_one_div, div_le_iff₀ hr] at key2
    calc (4:ℝ) ≤ 7/2 * (6240112 : ℝ) * Lg * (1 + w - β) := key2
      _ = (1 + w - β) * (7/2 * (6240112 : ℝ) * Lg) := by ring
  have h5 : 4 * w ≤ 7/2 * (1 + w - β) := by
    have := mul_le_mul_of_nonneg_right h4 hw0.le
    have h6 : (1 + w - β) * (7/2 * (6240112 : ℝ) * Lg) * w = 7/2 * (1 + w - β) * (w * ((6240112 : ℝ) * Lg)) := by
      ring
    rw [h6, hwK, mul_one] at this
    linarith
  have hK' : (6240112 : ℝ) ≠ 0 := hK.ne'
  have hLg' : Lg ≠ 0 := (by linarith : (0:ℝ) < Lg).ne'
  have hE : (1 / (7 * (6240112 : ℝ)) : ℝ) / Lg = w / 7 := by
    rw [hw]
    field_simp
  rw [hE]
  linarith
end
end ZetaZeroFree
open ZetaZeroFree
theorem zeta_zero_free_region_and_zero_re_lt :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧
      (∀ s : ℂ, 1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0) ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re < 1 - c / Real.log (|ρ.im| + 3)) := by
  obtain ⟨σ₁, hσ₁, hbox⟩ := zeta_box_clearance 2 (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set c := min (min (1 / (7 * (6240112 : ℝ)) : ℝ) ((1 - σ₁) * Real.log 3)) (1/2) with hc
  have hc0 : 0 < c := lt_min (lt_min zfE_pos (mul_pos (by linarith) hlog3)) (by norm_num)
  have hcE : c ≤ (1 / (7 * (6240112 : ℝ)) : ℝ) := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcσ : c ≤ (1 - σ₁) * Real.log 3 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc2 : c ≤ 1/2 := min_le_right _ _
  have main : ∀ s : ℂ, 1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0 := by
    intro s hs hz
    have h0 : 0 ≤ |s.im| := abs_nonneg s.im
    have hlog : Real.log 3 ≤ Real.log (|s.im| + 3) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlogpos : 0 < Real.log (|s.im| + 3) := lt_of_lt_of_le hlog3 hlog
    have hsre1 : s.re < 1 := by
      by_contra h
      push Not at h
      exact riemannZeta_ne_zero_of_one_le_re h hz
    rcases le_or_gt |s.im| 2 with h2 | h2
    ·
      have hcl : c / Real.log (|s.im| + 3) ≤ 1 - σ₁ := by
        rw [div_le_iff₀ hlogpos]
        calc c ≤ (1 - σ₁) * Real.log 3 := hcσ
          _ ≤ (1 - σ₁) * Real.log (|s.im| + 3) :=
            mul_le_mul_of_nonneg_left hlog (by linarith)
      exact hbox s (by linarith) hsre1.le h2 hz
    ·
      have hlog1 : 1 ≤ Real.log (|s.im| + 3) := by
        have := one_le_log_abs_add_two h2.le
        have h' : Real.log (|s.im| + 2) ≤ Real.log (|s.im| + 3) :=
          Real.log_le_log (by linarith) (by linarith)
        linarith
      have hβ : 3/8 ≤ s.re := by
        have hcl : c / Real.log (|s.im| + 3) ≤ 1/2 := by
          rw [div_le_iff₀ hlogpos]; nlinarith
        linarith
      have hE := zeta_zero_re_le_of_two_le_abs_im s hz h2.le hβ
      have hlt : c / Real.log (|s.im| + 3) < (1 / (7 * (6240112 : ℝ)) : ℝ) / Real.log (|s.im| + 2) := by
        have hlog2pos : 0 < Real.log (|s.im| + 2) := by
          linarith [one_le_log_abs_add_two h2.le]
        have hll : Real.log (|s.im| + 2) < Real.log (|s.im| + 3) :=
          Real.log_lt_log (by linarith) (by linarith)
        rw [div_lt_div_iff₀ hlogpos hlog2pos]
        nlinarith [zfE_pos]
      linarith
  refine ⟨c, hc0, hc2, main, fun ρ hρ => ?_⟩
  by_contra h
  push Not at h
  exact main ρ h hρ
theorem zeta_zero_re_lt :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re < 1 - c / Real.log (|ρ.im| + 3) := by
  obtain ⟨c, h0, h2, _, h⟩ := zeta_zero_free_region_and_zero_re_lt
  exact ⟨c, h0, h2, h⟩
end Carmichael
end
section
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
end
end
section
namespace Mertens
open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    (∑ d₉ ∈ Finset.Ioc 0 ⌊ (x : ℝ) ⌋₊, (ArithmeticFunction.vonMangoldt d₉) / d₉ - log (x : ℝ) : ℝ)  ≥ -2 := by
  try beta_reduce
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    (∑ d₉ ∈ Finset.Ioc 0 ⌊ (x : ℝ) ⌋₊, (ArithmeticFunction.vonMangoldt d₉) / d₉ - log (x : ℝ) : ℝ) ≤ log 4 + 4 := by
  try beta_reduce
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
end Mertens
end
section
namespace Carmichael
namespace ZeroDensity
open Complex Finset Detector DetectionShift GramFunction Representatives
open scoped Classical Real ComplexConjugate
noncomputable section
lemma C12_pos : 0 < (1000000000 : ℝ) := by norm_num
section ParitySystem
variable {d : ℕ} [NeZero d]
end ParitySystem
lemma C9_nonneg {CM : ℝ} (hCM : 0 ≤ CM) : 0 ≤ ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) := by
  have h1 := C7_pos
  have h2 : 0 ≤ Real.log 400 := Real.log_nonneg (by norm_num)
  positivity
lemma CJ_nonneg {CM : ℝ} (hCM : 0 ≤ CM) : 0 ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) := by
  have := C9_nonneg hCM; have := C12_pos; positivity
lemma Cloc_pos : 0 < (2600015 : ℝ) := by rw [Cloc_eq]; norm_num
lemma gamM_nonneg {CM : ℝ} (hCM : 0 ≤ CM) : 0 ≤ (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) := by
  have := CJ_nonneg hCM; have := Cloc_pos; positivity
lemma one_add_le_ten_exp {x : ℝ} (_hx : 0 ≤ x) : 1 + x ≤ 10 * Real.exp (x / 10) := by
  have := Real.add_one_le_exp (x / 10)
  linarith
lemma Xpar_rpow_mul_exp {D σ : ℝ} (hD : 0 < D) :
    (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ) * Real.exp ((1 - σ) * Real.log D / 10)
      = D ^ ((5 / 2 : ℝ) * (1 - σ)) := by
  rw [← Real.rpow_mul hD.le, Real.rpow_def_of_pos hD, Real.rpow_def_of_pos hD, ← Real.exp_add]
  congr 1; ring
theorem sum_good_le_density (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2)))
    (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ))
    (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ))
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ →
      (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|)
    {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ)
      ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) :
    ((∑ χ ∈ 𝒳, ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      ≤ (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) * ((d : ℝ) * (t + 2)) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
  set D : ℝ := (d : ℝ) * (t + 2) with hDdef
  have hD1 : 1 < D := by have := two_le_scale (d := d) ht; linarith
  have hD0 : 0 < D := by linarith
  have h0 := hCP hσ hσ1 ht hLD hT1 hT2 hgood hCM hMertens 0
  have h1 := hCP hσ hσ1 ht hLD hT1 hT2 hgood hCM hMertens 1
  have hcov := sum_good_le hσ hσ1 ht (by linarith) 𝒳 good
  set lam : ℝ := (1 - σ) * Real.log D with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg (by linarith) (by linarith)
  have habs := one_add_le_ten_exp hlam0
  set Xβ := (((D : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ) with hXβ
  have hXβ0 : 0 ≤ Xβ := Real.rpow_nonneg (Real.rpow_pos_of_pos hD0 _).le _
  have hCJ := CJ_nonneg hCM
  have hCloc := Cloc_pos
  have hE0 : 0 < Real.exp (lam / 10) := Real.exp_pos _
  calc ((∑ χ ∈ 𝒳, ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
      ≤ (2600015 : ℝ) * (1 + lam) * ((((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (0 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ)
          + ((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (1 : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card) := hcov
    _ ≤ (2600015 : ℝ) * (10 * Real.exp (lam / 10)) * ((3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * Xβ + (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * Xβ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left habs hCloc.le) (add_le_add h0 h1)
          (by positivity) (by positivity)
    _ = (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) * (Xβ * Real.exp ((1 - σ) * Real.log D / 10)) := by
        rw [hlam]; ring
    _ = (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) * D ^ ((5 / 2 : ℝ) * (1 - σ)) := by rw [hXβ, Xpar_rpow_mul_exp hD0]
theorem sum_zeroCountBox_nonprincipal_le_of_thresholds (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) {d : ℕ} [NeZero d] {σ t : ℝ}
    (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t)
    (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2)))
    (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ))
    (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ))
    {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ)
      ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) * ((d : ℝ) * (t + 2)) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
  have hgood : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, χ = 1 →
      ∀ ρ : ℂ, (fun _ : ℂ => True) ρ →
        (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im| := by
    intro χ hχ h1
    exact absurd h1 (Finset.ne_of_mem_erase hχ)
  have h := sum_good_le_density Ct hCt hCP hσ hσ1 ht hLD hT1 hT2 hgood hCM hMertens
  simp only [Finset.filter_true] at h
  rw [Nat.cast_sum] at h
  exact h
lemma log_le_rpow_eventually {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → A * Real.log D ≤ D ^ a := by
  set K : ℝ := 2 * A / a + 1 with hK
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * A / a := by positivity
    linarith
  refine ⟨K ^ (2 / a), Real.one_le_rpow hK1 (by positivity), fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans (Real.one_le_rpow hK1 (by positivity)) hD
  have hD0 : 0 < D := by linarith
  have hlog : Real.log D ≤ D ^ (a / 2) / (a / 2) :=
    Real.log_le_rpow_div hD0.le (by positivity)
  have hKD : K ≤ D ^ (a / 2) := by
    calc K = (K ^ (2 / a)) ^ (a / 2) := by
          rw [← Real.rpow_mul (by linarith)]
          rw [show 2 / a * (a / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ D ^ (a / 2) := Real.rpow_le_rpow (by positivity) hD (by positivity)
  have hsplit : D ^ a = D ^ (a / 2) * D ^ (a / 2) := by
    rw [← Real.rpow_add hD0]; congr 1; ring
  have hpos : 0 < D ^ (a / 2) := Real.rpow_pos_of_pos hD0 _
  calc A * Real.log D ≤ A * (D ^ (a / 2) / (a / 2)) := mul_le_mul_of_nonneg_left hlog hA
    _ = (2 * A / a) * D ^ (a / 2) := by field_simp
    _ ≤ K * D ^ (a / 2) := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        rw [hK]; linarith
    _ ≤ D ^ (a / 2) * D ^ (a / 2) := mul_le_mul_of_nonneg_right hKD hpos.le
    _ = D ^ a := hsplit.symm
theorem thresholds_eventually (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) : ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    200 ≤ Real.log D
    ∧ 2 * 10 ^ 14 * Ct * Real.log D ≤ D ^ (79 / 4000 : ℝ)
    ∧ 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log D ≤ D ^ (13 / 500 : ℝ) := by
  have hC11 : 0 < (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) := by
    have := GammaStrip.CGamma_pos; have := (lt_of_lt_of_le one_pos hCt); positivity
  have hCt := (lt_of_lt_of_le one_pos hCt)
  obtain ⟨D₁, hD₁1, hD₁⟩ := log_le_rpow_eventually
    (A := 2 * 10 ^ 14 * Ct) (a := 79 / 4000) (by positivity) (by norm_num)
  obtain ⟨D₂, hD₂1, hD₂⟩ := log_le_rpow_eventually
    (A := 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3)) (a := 13 / 500) (by have := C12_pos; positivity) (by norm_num)
  refine ⟨max (Real.exp 200) (max D₁ D₂), ?_, fun D hD => ⟨?_, ?_, ?_⟩⟩
  · exact le_trans hD₁1 (le_trans (le_max_left _ _) (le_max_right _ _))
  · have h : Real.exp 200 ≤ D := le_trans (le_max_left _ _) hD
    have hD0 : 0 < D := lt_of_lt_of_le (Real.exp_pos _) h
    have := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp] at this
  · exact hD₁ D (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD)
  · exact hD₂ D (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD)
lemma two_le_Rpar {D : ℝ} (hD : 0 < D) (hLD : 200 ≤ Real.log D) : 2 ≤ ((D : ℝ) ^ (1/100 : ℝ) : ℝ) := by
  rw [Real.rpow_def_of_pos hD]
  have := Real.add_one_le_exp (Real.log D * (1 / 100))
  linarith
theorem sum_zeroCountBox_nonprincipal_le_of_mertens (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) (hM : (∃ CM₉ : ℝ, 0 ≤ CM₉ ∧ ∀ R₉ : ℝ, 2 ≤ R₉ → (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM₉ * Real.log R₉ : Prop)) :
    ∃ γm D₀ : ℝ, 0 ≤ γm ∧ 1 ≤ D₀ ∧
      ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 99 / 100 ≤ σ → σ ≤ 1 →
        D₀ ≤ (d : ℝ) * (t + 2) →
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
          ≤ γm * ((d : ℝ) * (t + 2)) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
  obtain ⟨CM, hCM, hMer⟩ := hM
  obtain ⟨D₀, hD₀1, hD₀⟩ := thresholds_eventually Ct hCt hCP
  refine ⟨(20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ), D₀, gamM_nonneg hCM, hD₀1, ?_⟩
  intro d _ t σ ht hσ hσ1 hD
  obtain ⟨hL, hT1, hT2⟩ := hD₀ _ hD
  have hD0 : 0 < (d : ℝ) * (t + 2) := by linarith
  exact sum_zeroCountBox_nonprincipal_le_of_thresholds Ct hCt hCP hσ hσ1 (by linarith) hL hT1 hT2 hCM
    (hMer _ (two_le_Rpar hD0 hL))
lemma C6_nonneg : 0 ≤ (Real.log (3200 * Real.exp 1 * 60) : ℝ) := by
  have := Real.add_one_le_exp (1 : ℝ)
  exact Real.log_nonneg (by nlinarith)
lemma band_thresholds {c C : ℝ} (hc : 0 < c) : ∃ L₀ : ℝ, 200 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    Real.log L ≤ L / 4 ∧ (Real.log L) ^ 2 ≤ c ^ 2 * L ∧ C + 3 ≤ L / 2 := by
  refine ⟨max 200 (max ((16 / c ^ 2) ^ 2) (2 * (C + 3))), le_max_left _ _, fun L hL => ?_⟩
  have h200 : 200 ≤ L := le_trans (le_max_left _ _) hL
  have h16 : (16 / c ^ 2) ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hC : 2 * (C + 3) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set s : ℝ := L ^ (1 / 2 : ℝ) with hs
  set q : ℝ := L ^ (1 / 4 : ℝ) with hq
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0.le _
  have hq0 : 0 ≤ q := Real.rpow_nonneg hL0.le _
  have hs2 : s ^ 2 = L := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hq2 : q ^ 2 = s := by
    rw [hq, hs, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hlog2 : Real.log L ≤ 2 * s := by
    have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← hs] at this; linarith
  have hlog4 : Real.log L ≤ 4 * q := by
    have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← hq] at this; linarith
  have hs8 : 8 ≤ s := le_of_sq_le_sq (by rw [hs2]; linarith) hs0
  have hs16 : 16 / c ^ 2 ≤ s := le_of_sq_le_sq (by rw [hs2]; exact h16) hs0
  refine ⟨?_, ?_, by linarith⟩
  · nlinarith
  · have h1 : (Real.log L) ^ 2 ≤ (4 * q) ^ 2 := pow_le_pow_left₀ hlog0 hlog4 2
    have h2 : (4 * q) ^ 2 = 16 * s := by rw [mul_pow, hq2]; norm_num
    have hc2 : 0 < c ^ 2 := by positivity
    have h3 : 16 ≤ c ^ 2 * s := by
      rw [div_le_iff₀ hc2] at hs16; linarith
    calc (Real.log L) ^ 2 ≤ 16 * s := h1.trans_eq h2
      _ ≤ (c ^ 2 * s) * s := mul_le_mul_of_nonneg_right h3 hs0
      _ = c ^ 2 * L := by rw [← hs2]; ring
lemma pow_four_le_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 4 ≤ Real.exp ((5 / 2) * u) := by
  have h := Real.pow_div_factorial_le_exp ((5 / 2) * u) (by positivity) 4
  have h4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h4] at h
  have : u ^ 4 ≤ ((5 / 2) * u) ^ 4 / 24 := by
    have hu4 : 0 ≤ u ^ 4 := by positivity
    nlinarith
  linarith
set_option maxHeartbeats 1000000 in
theorem zeroCountBox_one_le_density_of_mertens (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) (hM : (∃ CM₉ : ℝ, 0 ≤ CM₉ ∧ ∀ R₉ : ℝ, 2 ≤ R₉ → (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM₉ * Real.log R₉ : Prop)) :
    ∃ γζ : ℝ, 1 ≤ γζ ∧ ∀ t σ : ℝ, 2 ≤ t → 99 / 100 ≤ σ → σ ≤ 1 →
      ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        ≤ γζ * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
  obtain ⟨CM, hCM, hMer⟩ := hM
  obtain ⟨D₀, hD₀1, hD₀⟩ := thresholds_eventually Ct hCt hCP
  obtain ⟨c, hc0, _, hzf⟩ := zeta_zero_re_lt
  obtain ⟨L₀, hL₀200, hL₀⟩ := band_thresholds (c := c) (C := (Real.log (3200 * Real.exp 1 * 60) : ℝ)) hc0
  set ν₀ : ℝ := max D₀ (Real.exp L₀) with hν₀
  have hν₀1 : 1 ≤ ν₀ := le_trans hD₀1 (le_max_left _ _)
  have hlogν : 0 ≤ Real.log (ν₀ + 2) := Real.log_nonneg (by linarith)
  have hgm := gamM_nonneg hCM
  have hνlog : 0 ≤ 1120 * ν₀ * Real.log (ν₀ + 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hlogν
  refine ⟨1 + 1120 * ν₀ * Real.log (ν₀ + 2) + (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) + 1120, by linarith, ?_⟩
  intro t σ ht hσ hσ1
  have ht2 : 0 < t + 2 := by linarith
  have hbase : 1 ≤ (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) :=
    Real.one_le_rpow (by linarith) (by nlinarith)
  have hγ0 : 0 ≤ 1 + 1120 * ν₀ * Real.log (ν₀ + 2) + (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) + 1120 := by linarith
  by_cases hsmall : t + 2 ≤ ν₀
  ·
    have h1 : ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        ≤ ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1 / 2) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) := by
      exact_mod_cast zeroCountBox_mono (by linarith : (1 / 2 : ℝ) ≤ σ)
    have h2 := zeroCountBox_one_le (by linarith : (1 : ℝ) ≤ t)
    have h3 : 1120 * t * Real.log (t + 2) ≤ 1120 * ν₀ * Real.log (ν₀ + 2) := by
      have hl : Real.log (t + 2) ≤ Real.log (ν₀ + 2) := Real.log_le_log ht2 (by linarith)
      have hl0 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
      have : t ≤ ν₀ := by linarith
      nlinarith
    calc ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        ≤ 1120 * ν₀ * Real.log (ν₀ + 2) := by linarith
      _ ≤ (1 + 1120 * ν₀ * Real.log (ν₀ + 2) + (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) + 1120) * 1 := by linarith
      _ ≤ (1 + 1120 * ν₀ * Real.log (ν₀ + 2) + (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) + 1120)
            * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := mul_le_mul_of_nonneg_left hbase hγ0
  · have hsmall' : ν₀ < t + 2 := not_le.mp hsmall
    have hDeq : ((1 : ℕ) : ℝ) * (t + 2) = t + 2 := by simp
    have hDD₀ : D₀ ≤ t + 2 := le_trans (le_max_left _ _) hsmall'.le
    obtain ⟨hL, hT1, hT2⟩ := hD₀ (t + 2) hDD₀
    have hL0 : 0 < Real.log (t + 2) := by linarith
    have hLL₀ : L₀ ≤ Real.log (t + 2) := by
      have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hsmall'.le)
      rwa [Real.log_exp] at this
    obtain ⟨hlogL, hlogsq, hC6⟩ := hL₀ _ hLL₀
    set 𝓛 : ℝ := Real.log (t + 2) with h𝓛
    set lam : ℝ := (1 - σ) * 𝓛 with hlam
    have hlam0 : 0 ≤ lam := mul_nonneg (by linarith) hL0.le
    have hlam100 : lam ≤ 𝓛 / 100 := by rw [hlam]; nlinarith
    set Λ : ℝ := (Real.log (Real.log ((t + 2) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log ((t + 2) : ℝ)) + (Real.log (3200 * Real.exp 1 * 60) : ℝ) : ℝ) with hΛ
    have hΛeq : Λ = Real.log 𝓛 + (6 / 5) * lam + (Real.log (3200 * Real.exp 1 * 60) : ℝ) := by rw [hΛ]
    have hlog𝓛1 : 1 ≤ Real.log 𝓛 := by
      have h3 : Real.exp 1 ≤ 𝓛 := by
        have := Real.exp_one_lt_d9; linarith
      have := Real.log_le_log (Real.exp_pos _) h3
      rwa [Real.log_exp] at this
    have hΛ1 : 1 ≤ Λ := by rw [hΛeq]; linarith [C6_nonneg]
    have hexp : Real.exp ((5 / 2) * lam) = (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
      rw [Real.rpow_def_of_pos ht2, hlam]; congr 1; ring
    have hpow0 : 0 ≤ (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := Real.rpow_nonneg ht2.le _
    set good : ℂ → Prop := fun ρ => Λ ≤ |ρ.im| with hgood
    have hsplit : ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        = ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
              analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
              : ℕ) : ℝ)
          + ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ => ¬ good ρ),
              analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
              : ℕ) : ℝ) := by
      rw [← Nat.cast_add, Finset.sum_filter_add_sum_filter_not]
    have hgoodc : ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter good,
          analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
          : ℕ) : ℝ) ≤ (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
      have hg : ∀ χ ∈ ({1} : Finset (DirichletCharacter ℂ 1)), χ = 1 → ∀ ρ : ℂ, good ρ →
          (Real.log (Real.log ((((1 : ℕ) : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log ((((1 : ℕ) : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im| := by
        intro χ _ _ ρ hρ
        rw [hDeq]; exact hρ
      have h := sum_good_le_density Ct hCt hCP (d := 1) hσ hσ1 (by linarith) (by rw [hDeq]; exact hL)
        (by rw [hDeq]; exact hT1) (by rw [hDeq]; exact hT2) hg hCM
        (by rw [hDeq]; exact hMer _ (two_le_Rpar ht2 hL))
      rw [hDeq, Finset.sum_singleton] at h
      exact h
    have hbad : ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ => ¬ good ρ),
          analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
          : ℕ) : ℝ) ≤ 1120 * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
      by_cases hcase : lam ^ 2 ≤ 𝓛
      ·
        have hlam24 : lam ≤ 5 * 𝓛 / 24 :=
          le_of_sq_le_sq (by nlinarith) (by positivity)
        have hΛ3 : Λ + 3 ≤ 𝓛 := by rw [hΛeq]; linarith
        have hempty : ∀ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
            (fun ρ => ¬ good ρ), False := by
          intro ρ hρ
          rw [Finset.mem_filter, mem_zeroFinset] at hρ
          obtain ⟨⟨hβ, _, _, _, hLρ⟩, hng⟩ := hρ
          have hγ : |ρ.im| < Λ := not_le.mp hng
          rw [DirichletCharacter.LFunction_modOne_eq] at hLρ
          have hzero := hzf ρ hLρ
          have hpos3 : 0 < Real.log (|ρ.im| + 3) :=
            Real.log_pos (by linarith [abs_nonneg ρ.im])
          have hle3 : Real.log (|ρ.im| + 3) ≤ Real.log 𝓛 :=
            Real.log_le_log (by linarith [abs_nonneg ρ.im]) (by linarith)
          have hdiv : c / Real.log 𝓛 ≤ c / Real.log (|ρ.im| + 3) :=
            div_le_div_of_nonneg_left hc0.le hpos3 hle3
          have hlogL0 : 0 < Real.log 𝓛 := by linarith
          have hsq : (lam * Real.log 𝓛) ^ 2 ≤ (c * 𝓛) ^ 2 := by
            calc (lam * Real.log 𝓛) ^ 2 = lam ^ 2 * (Real.log 𝓛) ^ 2 := by ring
              _ ≤ 𝓛 * (c ^ 2 * 𝓛) := mul_le_mul hcase hlogsq (by positivity) hL0.le
              _ = (c * 𝓛) ^ 2 := by ring
          have hll : lam * Real.log 𝓛 ≤ c * 𝓛 := le_of_sq_le_sq hsq (by positivity)
          have h1σ : (1 - σ) * Real.log 𝓛 ≤ c := by
            have : ((1 - σ) * Real.log 𝓛) * 𝓛 ≤ c * 𝓛 := by
              rw [hlam] at hll; linarith [hll]
            exact le_of_mul_le_mul_right this hL0
          have h1σ' : 1 - σ ≤ c / Real.log 𝓛 := by
            rw [le_div_iff₀ hlogL0]; exact h1σ
          linarith
        have : ∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ => ¬ good ρ),
            analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
            = 0 := Finset.sum_eq_zero fun ρ hρ => (hempty ρ hρ).elim
        rw [this, Nat.cast_zero]
        positivity
      ·
        have hcase' : 𝓛 < lam ^ 2 := not_le.mp hcase
        have hsub : (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ => ¬ good ρ)
            ⊆ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1 / 2) : ℝ) (Λ : ℝ)).toFinset : Finset ℂ) := by
          intro ρ hρ
          rw [Finset.mem_filter, mem_zeroFinset] at hρ
          obtain ⟨⟨hβ, hβ1, _, hne, hLρ⟩, hng⟩ := hρ
          have hγ : |ρ.im| < Λ := not_le.mp hng
          rw [mem_zeroFinset]
          exact ⟨by linarith, hβ1, hγ.le, hne, hLρ⟩
        have h1 : ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter
              (fun ρ => ¬ good ρ),
              analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
              : ℕ) : ℝ)
            ≤ ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1 / 2) : ℝ) (Λ : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) := by
          exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        have h2 := zeroCountBox_one_le hΛ1
        have hΛ2 : Λ + 2 ≤ 𝓛 := by rw [hΛeq]; linarith
        have h3 : Real.log (Λ + 2) ≤ 𝓛 := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < Λ + 2); linarith
        have h4 : 1120 * Λ * Real.log (Λ + 2) ≤ 1120 * 𝓛 * 𝓛 := by
          have hl0 : 0 ≤ Real.log (Λ + 2) := Real.log_nonneg (by linarith)
          have hΛ𝓛 : Λ ≤ 𝓛 := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hΛ𝓛 (by norm_num)) h3 hl0 (by positivity)
        have h5 : 𝓛 ^ 2 ≤ Real.exp ((5 / 2) * lam) := by
          have h6 : 𝓛 ^ 2 ≤ lam ^ 4 := by
            have := pow_le_pow_left₀ hL0.le hcase'.le 2
            calc 𝓛 ^ 2 ≤ (lam ^ 2) ^ 2 := this
              _ = lam ^ 4 := by ring
          exact h6.trans (pow_four_le_exp hlam0)
        rw [hexp] at h5
        calc ((∑ ρ ∈ (((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ => ¬ good ρ),
              analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
              : ℕ) : ℝ)
            ≤ 1120 * 𝓛 * 𝓛 := le_trans h1 (le_trans h2 h4)
          _ = 1120 * 𝓛 ^ 2 := by ring
          _ ≤ 1120 * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
              apply mul_le_mul_of_nonneg_left h5 (by norm_num)
    rw [hsplit]
    calc _ ≤ (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ))
          + 1120 * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := add_le_add hgoodc hbad
      _ = ((20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) + 1120) * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := by ring
      _ ≤ (1 + 1120 * ν₀ * Real.log (ν₀ + 2) + (20 * (2600015 : ℝ) * (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) : ℝ) + 1120)
            * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hpow0
theorem zeroCountBox_trivChar_le_density_of_mertens (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) (hM : (∃ CM₉ : ℝ, 0 ≤ CM₉ ∧ ∀ R₉ : ℝ, 2 ≤ R₉ → (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM₉ * Real.log R₉ : Prop)) :
    ∃ γζ : ℝ, 1 ≤ γζ ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 99 / 100 ≤ σ → σ ≤ 1 →
      ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        ≤ γζ * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) := by
  obtain ⟨γζ, hγ1, h⟩ := zeroCountBox_one_le_density_of_mertens Ct hCt hCP hM
  refine ⟨γζ, hγ1, fun d _ t σ ht hσ hσ1 => ?_⟩
  rw [zeroCountBox_trivChar_eq d (by linarith : (0 : ℝ) < σ)]
  exact h t σ ht hσ hσ1
lemma sum_zeroCountBox_le_sq {d : ℕ} [NeZero d] {t σ : ℝ} (ht : 1 ≤ t) (hσ : 1 / 2 ≤ σ) :
    ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ 1120 * ((d : ℝ) * (t + 2)) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hD1 : 1 ≤ (d : ℝ) * (t + 2) := by nlinarith
  have h1 : ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1 / 2) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) :=
    Finset.sum_le_sum fun χ _ => by exact_mod_cast zeroCountBox_mono hσ
  have h2 := Carmichael.sum_zeroCountBox_le d ht
  have hlog : Real.log ((d : ℝ) * (t + 2)) ≤ (d : ℝ) * (t + 2) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < (d : ℝ) * (t + 2)); linarith
  have hlog0 : 0 ≤ Real.log ((d : ℝ) * (t + 2)) := Real.log_nonneg hD1
  have htd : t * (d : ℝ) ≤ (d : ℝ) * (t + 2) := by nlinarith
  calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ 1120 * t * d * Real.log ((d : ℝ) * (t + 2)) := h1.trans h2
    _ = 1120 * ((t * d) * Real.log ((d : ℝ) * (t + 2))) := by ring
    _ ≤ 1120 * (((d : ℝ) * (t + 2)) * ((d : ℝ) * (t + 2))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul htd hlog hlog0 (by linarith)
    _ = 1120 * ((d : ℝ) * (t + 2)) ^ 2 := by ring
lemma scale_le_two_mul {d : ℕ} [NeZero d] {t c₀ : ℝ} (ht : 2 ≤ t) (hc₀ : 1 ≤ c₀) :
    (d : ℝ) * (t + 2) ≤ 2 * ((d : ℝ) * t ^ c₀) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have htc : t ≤ t ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t) hc₀
    rwa [Real.rpow_one] at this
  nlinarith
lemma two_le_scale' {d : ℕ} [NeZero d] {t c₀ : ℝ} (ht : 2 ≤ t) (hc₀ : 1 ≤ c₀) :
    2 ≤ (d : ℝ) * t ^ c₀ := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have htc : t ≤ t ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t) hc₀
    rwa [Real.rpow_one] at this
  nlinarith
theorem theoremH {CH P c₀ : ℝ} {K : ℕ} (_hP0 : 0 ≤ P) (hP : P ≤ 7 / 2) (hc₀ : 1 ≤ c₀)
    (hlog : ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39 / 50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K)
    (d : ℕ) [NeZero d] (t σ : ℝ) (ht : 2 ≤ t) (hσ : 9 / 10 ≤ σ) (hσ1 : σ ≤ 99 / 100) :
    ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ CH * (400 * ((K : ℝ) + 1)) ^ K * ((d : ℝ) * t ^ c₀) ^ ((9 / 2 : ℝ) * (1 - σ)) := by
  set E : ℝ := (d : ℝ) * t ^ c₀ with hE
  have hE2 : 2 ≤ E := two_le_scale' ht hc₀
  have hE0 : 0 < E := by linarith
  have hE1 : 1 ≤ E := by linarith
  have hlogE0 : 0 ≤ Real.log E := Real.log_nonneg hE1
  have hCH0 : 0 ≤ CH := by
    have h := hlog d t σ ht (by linarith) (by linarith)
    have hL : 0 ≤ ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    by_contra hneg
    push Not at hneg
    have hEp : 0 < E ^ (P * (1 - σ)) := Real.rpow_pos_of_pos hE0 _
    have hlogD : 0 < Real.log ((d : ℝ) * (t + 2)) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
      exact Real.log_pos (by nlinarith)
    have hlogK : 0 < Real.log ((d : ℝ) * (t + 2)) ^ K := pow_pos hlogD K
    have : CH * E ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K < 0 := by
      have := mul_pos hEp hlogK
      nlinarith
    linarith
  have hlogD : Real.log ((d : ℝ) * (t + 2)) ≤ 2 * Real.log E := by
    have h1 : Real.log ((d : ℝ) * (t + 2)) ≤ Real.log (2 * E) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
      exact Real.log_le_log (by nlinarith) (scale_le_two_mul ht hc₀)
    have h2 : Real.log (2 * E) = Real.log 2 + Real.log E := Real.log_mul (by norm_num) hE0.ne'
    have h3 : Real.log 2 ≤ Real.log E := Real.log_le_log (by norm_num) hE2
    linarith
  have hlogD0 : 0 ≤ Real.log ((d : ℝ) * (t + 2)) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    exact Real.log_nonneg (by nlinarith)
  set ε : ℝ := 1 / (200 * ((K : ℝ) + 1)) with hε
  have hK0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have hlogE : 2 * Real.log E ≤ 400 * ((K : ℝ) + 1) * E ^ ε := by
    have := Real.log_le_rpow_div hE0.le hε0
    have h2 : E ^ ε / ε = 200 * ((K : ℝ) + 1) * E ^ ε := by rw [hε]; field_simp
    linarith
  have hEε0 : 0 ≤ E ^ ε := Real.rpow_nonneg hE0.le _
  have hpowK : Real.log ((d : ℝ) * (t + 2)) ^ K
      ≤ (400 * ((K : ℝ) + 1)) ^ K * E ^ (1 / 200 : ℝ) := by
    calc Real.log ((d : ℝ) * (t + 2)) ^ K
        ≤ (400 * ((K : ℝ) + 1) * E ^ ε) ^ K :=
          pow_le_pow_left₀ hlogD0 (hlogD.trans hlogE) K
      _ = (400 * ((K : ℝ) + 1)) ^ K * (E ^ ε) ^ K := mul_pow _ _ _
      _ = (400 * ((K : ℝ) + 1)) ^ K * E ^ (ε * K) := by
          rw [Real.rpow_mul_natCast hE0.le]
      _ ≤ (400 * ((K : ℝ) + 1)) ^ K * E ^ (1 / 200 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hE1
          rw [hε, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hexp : E ^ (P * (1 - σ)) * E ^ (1 / 200 : ℝ) ≤ E ^ ((9 / 2 : ℝ) * (1 - σ)) := by
    rw [← Real.rpow_add hE0]
    apply Real.rpow_le_rpow_of_exponent_le hE1
    nlinarith
  have hEP0 : 0 ≤ E ^ (P * (1 - σ)) := Real.rpow_nonneg hE0.le _
  calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
      ≤ CH * E ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K :=
        hlog d t σ ht (by linarith) (by linarith)
    _ ≤ CH * E ^ (P * (1 - σ)) * ((400 * ((K : ℝ) + 1)) ^ K * E ^ (1 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpowK (by positivity)
    _ = CH * (400 * ((K : ℝ) + 1)) ^ K * (E ^ (P * (1 - σ)) * E ^ (1 / 200 : ℝ)) := by ring
    _ ≤ CH * (400 * ((K : ℝ) + 1)) ^ K * E ^ ((9 / 2 : ℝ) * (1 - σ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
theorem logfree_of_logged_of_mertens (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) (hM : (∃ CM₉ : ℝ, 0 ≤ CM₉ ∧ ∀ R₉ : ℝ, 2 ≤ R₉ → (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM₉ * Real.log R₉ : Prop)) (h : (∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 → ∑ χ₉ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ₉ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ₉ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K : Prop)) : (∃ γ₂₉ c₀' : ℝ, 1 ≤ γ₂₉ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 → ∑ χ₉ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ₉ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ₉ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ γ₂₉ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ)) : Prop) := by
  obtain ⟨CH, P, c₀, K, hCH, hP0, hP, hc₀, hc₀', hlog⟩ := h
  obtain ⟨γm, D₀, hγm, hD₀, hMthm⟩ := sum_zeroCountBox_nonprincipal_le_of_mertens Ct hCt hCP hM
  obtain ⟨γζ, hγζ, hZ⟩ := zeroCountBox_trivChar_le_density_of_mertens Ct hCt hCP hM
  set γH : ℝ := CH * (400 * ((K : ℝ) + 1)) ^ K with hγH
  have hγH0 : 0 ≤ γH := by rw [hγH]; positivity
  set γ₂ : ℝ := 2 * (γm + γζ) + 1120 * D₀ ^ 2 + γH + 1 with hγ₂
  refine ⟨γ₂, c₀, by rw [hγ₂]; nlinarith, hc₀, by linarith, ?_⟩
  intro d _ t σ ht hσ hσ1
  set E : ℝ := (d : ℝ) * t ^ c₀ with hE
  have hE2 : 2 ≤ E := two_le_scale' ht hc₀
  have hE0 : 0 < E := by linarith
  have hE1 : 1 ≤ E := by linarith
  have hbase : 1 ≤ E ^ ((9 / 2 : ℝ) * (1 - σ)) := Real.one_le_rpow hE1 (by nlinarith)
  have hbase0 : 0 ≤ E ^ ((9 / 2 : ℝ) * (1 - σ)) := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  set D : ℝ := (d : ℝ) * (t + 2) with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  have hγ₂0 : 0 ≤ γ₂ := by rw [hγ₂]; nlinarith
  by_cases hσ99 : 99 / 100 ≤ σ
  · by_cases hDD₀ : D₀ ≤ D
    ·
      have hsplit : ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
          = ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
            + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      have hMz := hMthm d t σ ht hσ99 hσ1 hDD₀
      have hZz := hZ d t σ ht hσ99 hσ1
      have hexp0 : 0 ≤ (5 / 2 : ℝ) * (1 - σ) := by nlinarith
      have ht2D : (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) ≤ D ^ ((5 / 2 : ℝ) * (1 - σ)) :=
        Real.rpow_le_rpow (by linarith) (by rw [hD]; nlinarith) hexp0
      have hD2E : D ^ ((5 / 2 : ℝ) * (1 - σ)) ≤ 2 * E ^ ((9 / 2 : ℝ) * (1 - σ)) := by
        calc D ^ ((5 / 2 : ℝ) * (1 - σ)) ≤ (2 * E) ^ ((5 / 2 : ℝ) * (1 - σ)) :=
              Real.rpow_le_rpow hD0.le (scale_le_two_mul ht hc₀) hexp0
          _ = 2 ^ ((5 / 2 : ℝ) * (1 - σ)) * E ^ ((5 / 2 : ℝ) * (1 - σ)) :=
              Real.mul_rpow (by norm_num) hE0.le
          _ ≤ 2 * E ^ ((9 / 2 : ℝ) * (1 - σ)) := by
              apply mul_le_mul
              · have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                  (by nlinarith : (5 / 2 : ℝ) * (1 - σ) ≤ 1)
                rwa [Real.rpow_one] at this
              · exact Real.rpow_le_rpow_of_exponent_le hE1 (by nlinarith)
              · exact Real.rpow_nonneg hE0.le _
              · norm_num
      have hDpow0 : 0 ≤ D ^ ((5 / 2 : ℝ) * (1 - σ)) := Real.rpow_nonneg hD0.le _
      calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
          = ((∑ ρ₉ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
            + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) := hsplit
        _ ≤ γζ * (t + 2) ^ ((5 / 2 : ℝ) * (1 - σ)) + γm * D ^ ((5 / 2 : ℝ) * (1 - σ)) :=
            add_le_add hZz hMz
        _ ≤ γζ * D ^ ((5 / 2 : ℝ) * (1 - σ)) + γm * D ^ ((5 / 2 : ℝ) * (1 - σ)) := by
            have := mul_le_mul_of_nonneg_left ht2D (by linarith : (0 : ℝ) ≤ γζ)
            linarith
        _ = (γm + γζ) * D ^ ((5 / 2 : ℝ) * (1 - σ)) := by ring
        _ ≤ (γm + γζ) * (2 * E ^ ((9 / 2 : ℝ) * (1 - σ))) :=
            mul_le_mul_of_nonneg_left hD2E (by linarith)
        _ = (2 * (γm + γζ)) * E ^ ((9 / 2 : ℝ) * (1 - σ)) := by ring
        _ ≤ γ₂ * E ^ ((9 / 2 : ℝ) * (1 - σ)) := by
            apply mul_le_mul_of_nonneg_right _ hbase0
            rw [hγ₂]; nlinarith
    ·
      have hlt : D < D₀ := not_le.mp hDD₀
      have h1 := sum_zeroCountBox_le_sq (d := d) (σ := σ) (by linarith : (1 : ℝ) ≤ t)
        (by linarith)
      have h2 : D ^ 2 ≤ D₀ ^ 2 := pow_le_pow_left₀ hD0.le hlt.le 2
      calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
          ≤ 1120 * D ^ 2 := h1
        _ ≤ 1120 * D₀ ^ 2 := by linarith
        _ ≤ γ₂ * 1 := by rw [hγ₂]; nlinarith
        _ ≤ γ₂ * E ^ ((9 / 2 : ℝ) * (1 - σ)) := mul_le_mul_of_nonneg_left hbase hγ₂0
  ·
    have hσ99' : σ ≤ 99 / 100 := (not_le.mp hσ99).le
    have hH := theoremH hP0 hP hc₀ hlog d t σ ht hσ hσ99'
    calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ)
        ≤ γH * E ^ ((9 / 2 : ℝ) * (1 - σ)) := hH
      _ ≤ γ₂ * E ^ ((9 / 2 : ℝ) * (1 - σ)) := by
          apply mul_le_mul_of_nonneg_right _ hbase0
          rw [hγ₂]; nlinarith
section Mertens
open ArithmeticFunction
lemma Tsum_succ (m : ℕ) : (∑ j₉ ∈ Finset.Ioc 0 ((m + 1) : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) = (∑ j₉ ∈ Finset.Ioc 0 (m : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) + (Λ (m + 1) : ℝ) / (m + 1 : ℕ) := by
  rw [sum_Ioc_succ_top (Nat.zero_le m)]
lemma Tsum_one : (∑ j₉ ∈ Finset.Ioc 0 (1 : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) = 0 := by
  simp [vonMangoldt_apply_one]
lemma Tsum_le {m : ℕ} (hm : 1 ≤ m) : (∑ j₉ ∈ Finset.Ioc 0 (m : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) ≤ Real.log m + (Real.log 4 + 4) := by
  have h := Mertens.sum_mangoldt_div_eq_log (x := (m : ℝ)) (by exact_mod_cast hm)
  rw [Nat.floor_natCast] at h
  have := (abs_le.mp h).2
  linarith
lemma abel_identity (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Ioc 0 N, ((Real.log (i : ℕ))⁻¹ : ℝ) * ((Λ i : ℝ) / i)
      = ((Real.log (N : ℕ))⁻¹ : ℝ) * (∑ j₉ ∈ Finset.Ioc 0 (N : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) + ∑ i ∈ Ico 1 N, (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * (∑ j₉ ∈ Finset.Ioc 0 (i : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp
    · rw [sum_Ioc_succ_top (Nat.zero_le N), ih hN0, sum_Ico_succ_top hN0, Tsum_succ]
      push_cast
      ring
lemma one_sub_div_log_le {i : ℕ} (hi : 2 ≤ i) :
    1 - Real.log i / Real.log ((i : ℕ) + 1 : ℕ)
      ≤ Real.log (Real.log ((i : ℕ) + 1 : ℕ)) - Real.log (Real.log i) := by
  have hi1 : (1 : ℝ) < i := by exact_mod_cast hi
  have hl0 : 0 < Real.log i := Real.log_pos hi1
  have hl1 : 0 < Real.log ((i : ℕ) + 1 : ℕ) := Real.log_pos (by push_cast; linarith)
  have hy : 0 < Real.log ((i : ℕ) + 1 : ℕ) / Real.log i := div_pos hl1 hl0
  have h := Real.one_sub_inv_le_log_of_pos hy
  rw [Real.log_div hl1.ne' hl0.ne', inv_div] at h
  exact h
lemma wlog_antitone {i : ℕ} (hi : 2 ≤ i) : ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ) ≤ ((Real.log (i : ℕ))⁻¹ : ℝ) := by
  have hi1 : (1 : ℝ) < i := by exact_mod_cast hi
  have hl0 : 0 < Real.log i := Real.log_pos hi1
  have hle : Real.log i ≤ Real.log ((i : ℕ) + 1 : ℕ) :=
    Real.log_le_log (by linarith) (by push_cast; linarith)
  exact inv_anti₀ hl0 hle
lemma wlog_nonneg {i : ℕ} (hi : 1 ≤ i) : 0 ≤ ((Real.log (i : ℕ))⁻¹ : ℝ) := by
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact inv_nonneg.mpr (Real.log_nonneg this)
lemma sum_Ico_two_telescope (u : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ i ∈ Ico 2 N, (u (i + 1) - u i) = u N - u 2 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_or_ge N 2 with h | h
    · have : N = 1 := by omega
      subst this; simp
    · rw [sum_Ico_succ_top h, ih h]; ring
theorem sum_prime_inv_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ (Ioc 0 N).filter Nat.Prime, (p : ℝ)⁻¹
      ≤ Real.log (Real.log N) + (1 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) := by
  set c : ℝ := Real.log 4 + 4 with hc
  have hc0 : 0 ≤ c := by rw [hc]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hlog2N : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h1 : ∑ p ∈ (Ioc 0 N).filter Nat.Prime, (p : ℝ)⁻¹
      ≤ ∑ i ∈ Ioc 0 N, ((Real.log (i : ℕ))⁻¹ : ℝ) * ((Λ i : ℝ) / i) := by
    have heq : ∀ p ∈ (Ioc 0 N).filter Nat.Prime, (p : ℝ)⁻¹ = ((Real.log (p : ℕ))⁻¹ : ℝ) * ((Λ p : ℝ) / p) := by
      intro p hp
      have hpp : p.Prime := (mem_filter.mp hp).2
      rw [vonMangoldt_apply_prime hpp]
      have hl : Real.log p ≠ 0 := by
        have : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
        exact (Real.log_pos this).ne'
      field_simp
    rw [sum_congr rfl heq]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro i hi _
    rw [mem_Ioc] at hi
    exact mul_nonneg (wlog_nonneg hi.1) (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
  rw [abel_identity N (by omega)] at h1
  have h2 : ((Real.log (N : ℕ))⁻¹ : ℝ) * (∑ j₉ ∈ Finset.Ioc 0 (N : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) ≤ 1 + c / Real.log 2 := by
    have hT := Tsum_le (m := N) (by omega)
    have hw : ((Real.log (N : ℕ))⁻¹ : ℝ) = (Real.log N)⁻¹ := rfl
    have hw0 : 0 ≤ ((Real.log (N : ℕ))⁻¹ : ℝ) := wlog_nonneg (by omega)
    calc ((Real.log (N : ℕ))⁻¹ : ℝ) * (∑ j₉ ∈ Finset.Ioc 0 (N : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) ≤ ((Real.log (N : ℕ))⁻¹ : ℝ) * (Real.log N + c) := mul_le_mul_of_nonneg_left hT hw0
      _ = 1 + c * (Real.log N)⁻¹ := by rw [hw]; field_simp
      _ ≤ 1 + c / Real.log 2 := by
          have : (Real.log N)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2 hlog2N
          have := mul_le_mul_of_nonneg_left this hc0
          rw [div_eq_mul_inv]; linarith
  have h3 : ∑ i ∈ Ico 1 N, (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * (∑ j₉ ∈ Finset.Ioc 0 (i : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ)
      = ∑ i ∈ Ico 2 N, (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * (∑ j₉ ∈ Finset.Ioc 0 (i : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ) := by
    have hsplit : Ico 1 N = insert 1 (Ico 2 N) := by
      ext i; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), Tsum_one, mul_zero, zero_add]
  have h4 : ∑ i ∈ Ico 2 N, (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * (∑ j₉ ∈ Finset.Ioc 0 (i : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ)
      ≤ ∑ i ∈ Ico 2 N, ((Real.log (Real.log ((i : ℕ) + 1 : ℕ)) - Real.log (Real.log i))
          + c * (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ))) := by
    apply sum_le_sum
    intro i hi
    rw [mem_Ico] at hi
    have hi2 : 2 ≤ i := hi.1
    have hi1 : (1 : ℝ) < i := by exact_mod_cast hi2
    have hl0 : 0 < Real.log i := Real.log_pos hi1
    have hl1 : 0 < Real.log ((i : ℕ) + 1 : ℕ) := Real.log_pos (by push_cast; linarith)
    have hanti : 0 ≤ ((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ) := by linarith [wlog_antitone hi2]
    have hT := Tsum_le (m := i) (by omega)
    have hkey : (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * Real.log i
        = 1 - Real.log i / Real.log ((i : ℕ) + 1 : ℕ) := by
      field_simp
    calc (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * (∑ j₉ ∈ Finset.Ioc 0 (i : ℕ), (ArithmeticFunction.vonMangoldt j₉ : ℝ) / j₉ : ℝ)
        ≤ (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * (Real.log i + c) := mul_le_mul_of_nonneg_left hT hanti
      _ = (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) * Real.log i + c * (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) := by ring
      _ = (1 - Real.log i / Real.log ((i : ℕ) + 1 : ℕ)) + c * (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) := by
          rw [hkey]
      _ ≤ (Real.log (Real.log ((i : ℕ) + 1 : ℕ)) - Real.log (Real.log i))
            + c * (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) := by
          linarith [one_sub_div_log_le hi2]
  have h5 : ∑ i ∈ Ico 2 N, ((Real.log (Real.log ((i : ℕ) + 1 : ℕ)) - Real.log (Real.log i))
          + c * (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)))
      = (Real.log (Real.log N) - Real.log (Real.log 2)) + c * (((Real.log (2 : ℕ))⁻¹ : ℝ) - ((Real.log (N : ℕ))⁻¹ : ℝ)) := by
    rw [sum_add_distrib, ← mul_sum]
    have hA := sum_Ico_two_telescope (fun i => Real.log (Real.log i)) hN
    have hB := sum_Ico_two_telescope (fun i => -((Real.log (i : ℕ))⁻¹ : ℝ)) hN
    have hB' : ∑ i ∈ Ico 2 N, (((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ)) = ((Real.log (2 : ℕ))⁻¹ : ℝ) - ((Real.log (N : ℕ))⁻¹ : ℝ) := by
      have : ∀ i, ((Real.log (i : ℕ))⁻¹ : ℝ) - ((Real.log ((i + 1) : ℕ))⁻¹ : ℝ) = -((Real.log ((i + 1) : ℕ))⁻¹ : ℝ) - -((Real.log (i : ℕ))⁻¹ : ℝ) := fun i => by ring
      simp only [this]; rw [hB]; ring
    rw [hB']
    congr 1
  have h6 : c * (((Real.log (2 : ℕ))⁻¹ : ℝ) - ((Real.log (N : ℕ))⁻¹ : ℝ)) ≤ c / Real.log 2 := by
    have hw2 : ((Real.log (2 : ℕ))⁻¹ : ℝ) = (Real.log 2)⁻¹ := by simp
    have hwN : 0 ≤ ((Real.log (N : ℕ))⁻¹ : ℝ) := wlog_nonneg (by omega)
    rw [hw2, div_eq_mul_inv]
    nlinarith
  have h7 : 2 * c / Real.log 2 = c / Real.log 2 + c / Real.log 2 := by ring
  rw [h3] at h1
  linarith
lemma inv_one_sub_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
  have h1x : 0 < 1 - x := by linarith
  have h1 : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp; ring
  have h2 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ h1x]; nlinarith
  have h3 := Real.add_one_le_exp (x / (1 - x))
  have h4 : Real.exp (x / (1 - x)) ≤ Real.exp (x + 2 * x ^ 2) := Real.exp_le_exp.mpr h2
  linarith
lemma sum_Ioc_inv_sq_le_one (M : ℕ) : ∑ n ∈ Ioc 1 M, ((n : ℝ)⁻¹) ^ 2 ≤ 1 := by
  suffices h : ∀ M : ℕ, 1 ≤ M → ∑ n ∈ Ioc 1 M, ((n : ℝ)⁻¹) ^ 2 ≤ 1 - (M : ℝ)⁻¹ by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have := h M hM
      have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
      linarith
  intro M hM
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM0
    · simp
    · rw [sum_Ioc_succ_top hM0]
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM0
      have h1 : (((M + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ (M : ℝ)⁻¹ - ((M + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        have hM0' : (0 : ℝ) < M := by linarith
        have hM1' : (0 : ℝ) < (M : ℝ) + 1 := by linarith
        rw [inv_pow]
        simp only [inv_eq_one_div]
        rw [div_sub_div _ _ hM0'.ne' hM1'.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [ih hM0]
theorem mertensProd_le_log {R : ℝ} (hR : 2 ≤ R) :
    (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ Real.exp (3 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2))
      * Real.log R := by
  set N := ⌊R⌋₊ with hNdef
  have hN2 : 2 ≤ N := Nat.le_floor (by simpa using hR)
  have hR0 : 0 < R := by linarith
  have hNR : (N : ℝ) ≤ R := Nat.floor_le hR0.le
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hlogR : Real.log N ≤ Real.log R := Real.log_le_log (by linarith) hNR
  have hlogR0 : 0 < Real.log R := lt_of_lt_of_le hlogN hlogR
  have hprimes : ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ) = (Ioc 0 N).filter Nat.Prime := by
    ext p; rw [mem_primesLe, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hp, hpN⟩; exact ⟨⟨hp.pos, hpN⟩, hp⟩
    · rintro ⟨⟨_, hpN⟩, hp⟩; exact ⟨hp, hpN⟩
  have hA : (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ Real.exp (∑ p ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2)) := by
    rw [Real.exp_sum]
    apply prod_le_prod
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLe.mp hp).1.two_le
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
      have : 0 < 1 - (p : ℝ)⁻¹ := by linarith
      positivity
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLe.mp hp).1.two_le
      have h1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
      exact inv_one_sub_le_exp (by positivity) h1
  have hsq : ∑ p ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), 2 * ((p : ℝ)⁻¹) ^ 2 ≤ 2 := by
    rw [← mul_sum]
    have hsub : ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ) ⊆ Ioc 1 N := by
      intro p hp
      rw [mem_primesLe] at hp
      rw [mem_Ioc]; exact ⟨hp.1.one_lt, hp.2⟩
    have := sum_le_sum_of_subset_of_nonneg hsub (f := fun p : ℕ => ((p : ℝ)⁻¹) ^ 2)
      (fun _ _ _ => by positivity)
    linarith [sum_Ioc_inv_sq_le_one N]
  have hB := sum_prime_inv_le hN2
  rw [← hprimes] at hB
  have hsum : ∑ p ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2)
      ≤ Real.log (Real.log R) + (3 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) := by
    rw [sum_add_distrib]
    have hll : Real.log (Real.log N) ≤ Real.log (Real.log R) := Real.log_le_log hlogN hlogR
    linarith
  calc (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ)
      ≤ Real.exp (∑ p ∈ ((Finset.Icc 1 ⌊(R : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2)) := hA
    _ ≤ Real.exp (Real.log (Real.log R)
          + (3 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2))) :=
        Real.exp_le_exp.mpr hsum
    _ = Real.exp (3 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)) * Real.log R := by
        rw [Real.exp_add, Real.exp_log hlogR0]; ring
theorem mertensHyp : (∃ CM₉ : ℝ, 0 ≤ CM₉ ∧ ∀ R₉ : ℝ, 2 ≤ R₉ → (∏ p₉ ∈ ((Finset.Icc 1 ⌊(R₉ : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM₉ * Real.log R₉ : Prop) :=
  ⟨Real.exp (3 + 2 * (Real.log 4 + 4) / Real.log 2 - Real.log (Real.log 2)),
    (Real.exp_pos _).le, fun _ hR => mertensProd_le_log hR⟩
end Mertens
theorem logfree_of_logged (Ct : ℝ) (hCt : 1 ≤ Ct) (hCP : ∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ)) (h : (∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 → ∑ χ₉ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ₉ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ₉ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K : Prop)) : (∃ γ₂₉ c₀' : ℝ, 1 ≤ γ₂₉ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 → ∑ χ₉ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ₉ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ₉ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ γ₂₉ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ)) : Prop) :=
  logfree_of_logged_of_mertens Ct hCt hCP mertensHyp h
end
end ZeroDensity
end Carmichael
end
namespace Carmichael
namespace ZeroDensity
open Complex Finset Detector DetectionShift GramFunction Representatives
open scoped Classical Real ComplexConjugate
lemma zcb_eq_finsumF {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (∑ ρ₉ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₉ : ℕ) = ∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0}, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  have hfin : Set.Finite {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0} := finite_LZerosBox χ σ T
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  all_goals rfl
theorem logfree_of (hLD : ∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K) (hCPx : ∃ Ct : ℝ, 1 ≤ Ct ∧ (∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - (σ : ℝ)) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * (t : ℝ) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => (good : ℂ → Prop) ρ₉ ∧ (⌊((ρ₉ : ℂ).im + (t : ℝ)) * Real.log (((d : ℕ) : ℝ) * ((t : ℝ) + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = (par : ℕ)) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * ((CM : ℝ) * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ))) : ∃ γ₂ c₀' : ℝ, 1 ≤ γ₂ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ)) := by
  obtain ⟨Ct, hCt, hCP⟩ := hCPx
  have hlog : (∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 → ∑ χ₉ : DirichletCharacter ℂ d, ((∑ ρ₉ ∈ ((finite_LZerosBox (χ₉ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ₉ : DirichletCharacter ℂ _)) ρ₉ : ℕ) : ℝ) ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K : Prop) := by
    obtain ⟨CH, P, c₀, K, h1, h2, h3, h4, h5, h⟩ := hLD
    exact ⟨CH, P, c₀, K, h1, h2, h3, h4, h5, fun d _ t σ ht hσ hσ1 => by
      simpa only [zcb_eq_finsumF] using h d t σ ht hσ hσ1⟩
  obtain ⟨γ₂, c₀', h1, h2, h3, h⟩ := logfree_of_logged Ct hCt hCP hlog
  exact ⟨γ₂, c₀', h1, h2, h3, fun d _ t σ ht hσ hσ1 => by
    simpa only [zcb_eq_finsumF] using h d t σ ht hσ hσ1⟩
end ZeroDensity
end Carmichael

def H1 : Prop :=
  ∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K

def H2 : Prop :=
  ∃ Ct : ℝ, 1 ≤ Ct ∧ (∀ {d : ℕ} [NeZero d] {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t) (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2))) (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (79 / 4000 : ℝ)) (hT2 : 320000 * (1000000000 : ℝ) * (6432 * 2 * 1200000 * (5184 : ℝ) * Ct ^ 3) * Real.log ((d : ℝ) * (t + 2)) ≤ ((d : ℝ) * (t + 2)) ^ (13 / 500 : ℝ)) {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ → (Real.log (Real.log (((d : ℝ) * (t + 2)) : ℝ)) + (6/5) * ((1 - σ) * Real.log (((d : ℝ) * (t + 2)) : ℝ)) + ((Real.log (3200 * Real.exp 1 * 60)) : ℝ) : ℝ) ≤ |ρ.im|) {CM : ℝ} (hCM : 0 ≤ CM) (hMertens : (∏ p₉ ∈ ((Finset.Icc 1 ⌊((((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ)) : ℝ)⌋₊).filter Nat.Prime : Finset ℕ), (1 - (p₉ : ℝ)⁻¹)⁻¹ : ℝ) ≤ CM * Real.log (((((d : ℝ) * (t + 2)) : ℝ) ^ (1/100 : ℝ) : ℝ))) (par : ℕ), (((((𝒳 : Finset (DirichletCharacter ℂ _)) ×ˢ Finset.range ((⌊2 * t * Real.log ((d : ℝ) * (t + 2))⌋₊ : ℕ) + 1)).filter (fun p₉ => (((((Carmichael.finite_LZerosBox (p₉.1 : DirichletCharacter ℂ _) σ t).toFinset : Finset ℂ)).filter (fun ρ₉ : ℂ => good ρ₉ ∧ (⌊((ρ₉ : ℂ).im + t) * Real.log ((d : ℝ) * (t + 2))⌋₊ : ℕ) = (p₉.2 : ℕ)) : Finset ℂ)).Nonempty ∧ p₉.2 % 2 = par) : Finset (DirichletCharacter ℂ _ × ℕ))).card : ℝ) ≤ (3200 * (1000000000 : ℝ) * (CM * (1608 * (1 + (5184 : ℝ)) : ℝ) * (5 + 2 * Real.log 400) : ℝ) : ℝ) * (((((d : ℝ) * (t + 2)) : ℝ) ^ (6/5 : ℝ) : ℝ)) ^ (2 - 2 * σ))

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1.H1 :=
  fun h1 h2 => Carmichael.ZeroDensity.logfree_of h1 h2

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1
