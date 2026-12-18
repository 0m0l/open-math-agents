import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1

/-!
# Reduction of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1` (θ in progressions)

`H1` and `H2` are zero-density estimates for Dirichlet `L`-functions (a log-free one on
`σ ∈ [9/10, 1]` and a logged one on `σ ∈ [39/50, 1]`), counting zeros with multiplicity in the box
`[σ, 1] × [-t, t]`; `H3` is the truncated explicit formula for `ψ(y, χ)`; `H4` bounds the number of
primitive characters of conductor at most `Z` with a zero in `[σ, 1] × [-ν, ν]`. `main` derives the
prime number theorem for `θ(y; d, a)` with a bounded exceptional set of moduli: zero sums split into
zones by the density estimates, characters with zeros near `1` collected into the exceptional set by
the census, and the `ζ` box clearance.

Attribution: the mathematics and nearly all of the Lean code below are the work of the GitHub
user jdb19937, repository https://github.com/jdb19937/carmichael (commit 90765b6f, module T21 and
its dependencies), used with the author permission. For this file its definitions are expanded
inline and its record `DensityInputs` is replaced by its two fields (reductions declare only the
hypotheses); the explicit formula and the census enter as hypotheses, and the conversions
`zcb_eq_finsum`, `ef_of_H`, `censusCount_eq` and the step `theta_of` were added by the submitter.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∃ γ₂ c₀' : ℝ, 1 ≤ γ₂ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ))

def H2 : Prop :=
  ∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K

open Classical in
def H3 : Prop :=
  ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
    ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n ∈ Finset.range (⌊y⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N))
          - (if χ = 1 then (y : ℂ) else 0)
          + ∑ᶠ ρ ∈ {s : ℂ | 1/2 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)‖
        ≤ 10 ^ 12 * (y * Real.log ((N : ℝ) * T * y) ^ 2 / T
            + y ^ ((5 : ℝ) / 8) * Real.log ((N : ℝ) * (T + 2)) ^ 2
            + Real.log ((N : ℝ) * T * y) ^ 2)

open Classical in
def H4 : Prop :=
  ∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z →
    1 - σ < 2 / (10 : ℝ) ^ 12 →
    1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) →
    ((∑ d ∈ Finset.Icc 1 ⌊Z⌋₊,
        (if h : d = 0 then 0 else
          haveI : NeZero d := ⟨h⟩
          ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧
            {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ ν ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0}.Nonempty)).card) : ℕ) : ℝ)
      ≤ (10 : ℝ) ^ (1000000000 : ℕ) * (ν + 2) * Z ^ ((10 : ℝ) ^ 12 * (1 - σ))

open Classical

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
private lemma sum_range_zmod (φ : ZMod N → ℂ) :
    ∑ j ∈ range N, φ ((j : ℕ) : ZMod N) = ∑ x : ZMod N, φ x := by
  refine Finset.sum_nbij' (i := fun j => ((j : ℕ) : ZMod N)) (j := fun x => x.val)
    (fun a _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => rfl)
  have := Finset.mem_range.mp ha
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt this]
private lemma charSum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    (∑ k₄ ∈ Finset.range ((n + N) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) = (∑ k₄ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) := by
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
    (∑ k₄ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) = (∑ k₄ ∈ Finset.range ((n % N) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      rw [charSum_add_period χ hχ, ih m (by omega), Nat.add_mod_right]
lemma norm_charSum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ‖(∑ k₄ ∈ Finset.range (n : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ)‖ ≤ N := by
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
private lemma abel_identity (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, ((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) + (∑ k₄ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := (fun (k : ℕ) => ((∑ k₄ ∈ Finset.range ((k + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - ((k + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)))]
      have hcs : (∑ k₄ ∈ Finset.range ((M + 2) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) = (∑ k₄ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) + χ ((M + 1 : ℕ) : ZMod N) := by
        try beta_reduce; rw [Finset.sum_range_succ]
      rw [hcs]
      ring
private lemma norm_Aterm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (k : ℕ) :
    ‖((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ ≤ (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : (∑ k₄ ∈ Finset.range (1 : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) = 0 := by
      try beta_reduce; rw [Finset.sum_range_one, char_zero_val χ hχ]
    rw [h0, zero_mul, norm_zero, Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re - 1 ≠ 0), mul_zero]
  · rw [norm_mul]
    have h1 := norm_charSum_le χ hχ (k + 1)
    have h2 := norm_cpow_sub_cpow_le hs hk
    calc ‖(∑ k₄ ∈ Finset.range ((k + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg N)
      _ = (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_majorant {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    Summable fun k : ℕ => c * (k : ℝ) ^ (-s.re - 1) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left c
private lemma summable_norm_Aterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : Summable fun k => ‖((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Aterm_le χ hχ hs)
    (summable_majorant hs _)
private lemma norm_Afun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖(∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_Aterm χ hχ hs
  calc ‖(∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ∑' k, ‖((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_Aterm_le χ hχ hs) (summable_majorant hs _)
    _ = (N : ℝ) * ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (N:ℝ) * ‖s‖)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
private lemma LSeries_eq_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeries (χ ·) s = (∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) := by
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
  have h3 : Tendsto (fun M => (∑ k ∈ range M, ((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) +
      (∑ k₄ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (χ ·) s)) := by
    refine h2.congr fun M => ?_
    exact abel_identity χ s M
  have h4 : Tendsto (fun M => ∑ k ∈ range M, ((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) atTop (𝓝 ((∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) :=
    ((summable_norm_Aterm χ hχ hs0).of_norm).hasSum.tendsto_sum_nat
  have h5 : Tendsto (fun M => (∑ k₄ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖(∑ k₄ ∈ Finset.range ((M + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)‖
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
    DifferentiableOn ℂ ((fun (s : ℂ) => (∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ ((fun (s : ℂ) => (∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) (Metric.ball s₀ r) by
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
    · have h0 : (fun s : ℂ => ((∑ k₄ ∈ Finset.range (((0 : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((0 : ℕ) : ℂ) ^ (-(s : ℂ)) - (((0 : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) = fun _ => 0 := by
        funext w
        have : (∑ k₄ ∈ Finset.range (1 : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) = 0 := by
          try beta_reduce; rw [Finset.sum_range_one, char_zero_val χ hχ]
        rw [this, zero_mul]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => ((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) := by
        try beta_reduce
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖((∑ k₄ ∈ Finset.range (((k : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k : ℕ) : ℂ) ^ (-(w : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(w : ℂ))) : ℂ)‖ ≤ (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_Aterm_le χ hχ hwre k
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
    Set.EqOn (DirichletCharacter.LFunction χ) ((fun (s : ℂ) => (∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := by
    have : {s : ℂ | 0 < s.re} = Complex.re ⁻¹' (Set.Ioi 0) := rfl
    rw [this]
    exact isOpen_Ioi.preimage Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := DirichletCharacter.LFunction χ) (g := (fun (s : ℂ) => (∑' k₄, ((∑ k₄ ∈ Finset.range (((k₄ : ℕ) + 1) : ℕ), (χ : DirichletCharacter ℂ _) (k₄ : ZMod _) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) (z₀ := (2 : ℂ)) ?_ ?_ ?_ ?_ ?_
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
lemma differentiable_eulerFactor (N : ℕ) : Differentiable ℂ ((fun (s : ℂ) => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-s)) : ℂ))) := by
  have heq : (fun (s : ℂ) => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-s)) : ℂ)) = ∏ p ∈ N.primeFactors, fun s : ℂ => (1 - (p : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply]
  rw [heq]
  apply Differentiable.finsetProd
  intro p _
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).ne_zero
  exact (differentiable_const 1).sub ((differentiable_id.neg).const_cpow (Or.inl hp0))
lemma eulerFactor_ne_zero {N : ℕ} {s : ℂ} (hs : 0 < s.re) : (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-(s : ℂ))) : ℂ) ≠ 0 := by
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
    (({s₄ : ℂ | (σ : ℝ) ≤ s₄.re ∧ s₄.re ≤ 1 ∧ |s₄.im| ≤ (T : ℝ) ∧ s₄ ≠ 1 ∧ DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite := by
  have hbox := isCompact_box σ T
  by_cases hχ : χ = 1
  ·
    subst hχ
    have hE : {s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} | (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-(s : ℂ))) : ℂ) = 0}.Finite :=
      finite_zeros_inter_compact (differentiable_eulerFactor N)
        (w := 2) (eulerFactor_ne_zero (by norm_num)) hbox
    have hZ : ({s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite :=
      hbox.inter_riemannZetaZeros_finite
    apply (hE.union hZ).subset
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hLs : (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s = 0 := by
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
lemma norm_etaFun_le {s : ℂ} (hs : 0 < s.re) : ‖(∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_etaTerm hs
  calc ‖(∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ ∑' k, ‖((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_etaTerm_le hs)
          ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
    _ = ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
lemma norm_etaFun_le_of_one_quarter_le_re {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖(∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)‖ ≤ 5 * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  have h2 := norm_etaFun_le hs0
  nlinarith [norm_nonneg s, norm_nonneg ((∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))]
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
    (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ) = (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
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
  have h3 : Tendsto (fun M : ℕ => ∑ k ∈ range M, ((((k : ℕ) % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ)) atTop (𝓝 ((∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ))) :=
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
    DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (Metric.ball s₀ r) by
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
    Set.EqOn (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s)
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
lemma etaFun_two_ne_zero : (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(2 : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(2 : ℂ))) : ℂ) : ℂ) ≠ 0 := by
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
    analyticOrderAt (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ ≠ ⊤ := by
  intro htop
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) {s : ℂ | 0 < s.re} :=
    differentiableOn_etaFun.analyticOnNhd hopen0
  have hev : (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) =ᶠ[𝓝 ρ] 0 := by
    filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
  have hEq : Set.EqOn (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) 0 {s : ℂ | 0 < s.re} :=
    hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt 0).isPreconnected hρ hev
  have h2mem : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  exact etaFun_two_ne_zero (hEq h2mem)
private lemma analyticOrderAt_etaFun_decomp {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderAt (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ
      = analyticOrderAt (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) ρ
        + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    exact h1.inter h2
  have hmem : ρ ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := ⟨hρ, hρ1⟩
  have hev : (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) =ᶠ[𝓝 ρ] fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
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
    analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ := by
  have hle : analyticOrderAt riemannZeta ρ ≤ analyticOrderAt (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ := by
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
    (∑ ρ ∈ F, analyticOrderNatAt (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) ≤ 112 * Real.log (|t₀| + 2) := by
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ |t₀| + 2 := by linarith
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) := by
    apply (differentiableOn_etaFun.analyticOnNhd hopen0).mono
    intro z hz
    have := disk_re_ge hz
    show (0:ℝ) < z.re
    linarith
  have hM : (1:ℝ) ≤ 15 * (|t₀| + 2) := by nlinarith
  have hlow : 1/6 ≤ ‖(∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-((((2:ℂ) + t₀ * I) : ℂ) : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-((((2:ℂ) + t₀ * I) : ℂ) : ℂ))) : ℂ) : ℂ)‖ := by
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
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ), ‖(∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(z : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(z : ℂ))) : ℂ) : ℂ)‖ ≤ 15 * (|t₀| + 2) := by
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
    ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ 1120 * T * Real.log (N * (T + 2)) := by
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hcast : ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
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
      = analyticOrderAt ((fun (s : ℂ) => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-s)) : ℂ))) ρ + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
  have hev : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
      =ᶠ[𝓝 ρ] fun s => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s := by
    filter_upwards [hopen.mem_nhds hρ1] with z hz
    have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hz
    simpa [DirichletCharacter.LFunctionTrivChar] using h
  have hE : AnalyticAt ℂ ((fun (s : ℂ) => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-s)) : ℂ))) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hρ1)
  rw [analyticOrderAt_congr hev]
  have hprod : (fun s : ℂ => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-(s : ℂ))) : ℂ) * riemannZeta s)
      = (fun (s : ℂ) => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-s)) : ℂ)) * riemannZeta := rfl
  rw [hprod]
  exact analyticOrderAt_mul hE hζ
lemma analyticOrderNatAt_trivChar_eq {N : ℕ} [NeZero N] {ρ : ℂ}
    (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ρ
      = analyticOrderNatAt riemannZeta ρ := by
  have hE : AnalyticAt ℂ ((fun (s : ℂ) => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-s)) : ℂ))) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hE0 : analyticOrderAt ((fun (s : ℂ) => (∏ p₄ ∈ (N : ℕ).primeFactors, (1 - (p₄ : ℂ) ^ (-s)) : ℂ))) ρ = 0 :=
    hE.analyticOrderAt_eq_zero.mpr (eulerFactor_ne_zero hρ)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_trivChar_decomp hρ1, hE0, zero_add]
theorem zeroCountBox_one_le {T : ℝ} (hT : 1 ≤ T) :
    ((∑ ρ₄ ∈ ((finite_LZerosBox (((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  have hcast : ((∑ ρ₄ ∈ ((finite_LZerosBox (((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
      = ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hstep : ∀ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ)
        ≤ (analyticOrderNatAt (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ) := by
    intro ρ hρ
    rw [mem_zeroFinset] at hρ
    have hρre : 0 < ρ.re := by linarith [hρ.1]
    have hord : analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
        = analyticOrderNatAt riemannZeta ρ := by
      rw [DirichletCharacter.LFunction_modOne_eq]
    rw [hord]
    exact_mod_cast analyticOrderNatAt_zeta_le_etaFun hρre hρ.2.2.2.1
  have hbound : (∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
      (analyticOrderNatAt (fun (s : ℂ) => (∑' k₄, ((((k₄ : ℕ) % 2 : ℕ) : ℂ) * (((k₄ : ℕ) : ℂ) ^ (-(s : ℂ)) - (((k₄ : ℕ) + 1 : ℕ) : ℂ) ^ (-(s : ℂ))) : ℂ) : ℂ)) ρ : ℝ)) ≤ 1120 * T * Real.log (1 * (T + 2)) := by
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
    (∑ ρ₄ ∈ ((finite_LZerosBox (((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _)) ρ₄ : ℕ)
      = (∑ ρ₄ ∈ ((finite_LZerosBox (((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _)) ρ₄ : ℕ) := by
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
    ((∑ ρ₄ ∈ ((finite_LZerosBox (((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _) : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ N) : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  rw [zeroCountBox_trivChar_eq N (by norm_num : (0:ℝ) < 1/2)]
  exact zeroCountBox_one_le hT
end BoxCount
section Interface
theorem sum_zeroCountBox_le (d : ℕ) [NeZero d] {t : ℝ} (ht : 1 ≤ t) :
    ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
      ≤ 1120 * t * d * Real.log (d * (t + 2)) := by
  have hd1 : (1:ℝ) ≤ d := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have ht2 : (0:ℝ) < t + 2 := by linarith
  have hlogpos : (0:ℝ) ≤ Real.log (d * (t + 2)) := Real.log_nonneg (by nlinarith)
  have hper : ∀ χ : DirichletCharacter ℂ d,
      ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ 1120 * t * Real.log (d * (t + 2)) := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      calc ((∑ ρ₄ ∈ ((finite_LZerosBox (((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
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
  calc ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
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
    (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite :=
  finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
    (LFunction_two_ne_zero χ) (isCompact_closedBall _ _)
open scoped Classical in
lemma mem_zeroDiskFinset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {t₀ : ℝ} {ρ : ℂ} :
    ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ) ↔
      ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)
        ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [dif_pos (finite_LZerosDisk χ hχ t₀), Set.Finite.mem_toFinset]
  rfl
lemma sum_ord_zeroDiskFinset_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t₀ : ℝ) :
    (∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
          = (∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
  have hKsubZ : ∀ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ), ρ ∈ Z := by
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
  have hZ13 : ∀ u ∈ Z, u ∈ closedBall c (13/8 : ℝ) → u ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ) :=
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
  have hKZ : (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ) ⊆ Z := fun ρ hρ => hKsubZ ρ hρ
  refine ⟨fun z => (∏ u ∈ Z \ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ), (z - u) ^ (m u)) * g z, ?_, ?_, ?_⟩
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
      - ∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
  set n : ℕ := ∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
    have hPz : ((1:ℝ)/8)^n ≤ ‖∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
          ≤ ‖∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
  have hPc : ‖∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
        = ‖∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
            (c - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ‖ * ‖h c‖ := by
      rw [hh_fac c hcU, norm_mul]
    have hhalf : ((1/2:ℝ))^n * 2^n = 1 := by
      rw [← mul_pow]
      norm_num
    have h2n : (0:ℝ) < (2:ℝ)^n := by positivity
    have h1 : 1/3 ≤ 2^n * ‖h c‖ := by
      have h2 : ‖∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
  have hPdiff : Differentiable ℂ (fun z => ∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) := by
    have hrw : (fun z => ∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
        = ∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          fun z => (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
      funext z
      rw [Finset.prod_apply]
    rw [hrw]
    apply Differentiable.finsetProd
    intro u _
    exact (differentiable_id.sub_const u).pow _
  have hPs_ne : (∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
      fun z => (∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z := by
    filter_upwards [isOpen_ball.mem_nhds hs13] with z hz
    exact hh_fac z (hball13_sub hz)
  have hd1 : deriv (DirichletCharacter.LFunction χ) s
      = deriv (fun z => (∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) s :=
    hnb.deriv_eq
  have hval : DirichletCharacter.LFunction χ s
      = (∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          (s - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h s :=
    hh_fac s hsU
  have hld : logDeriv (fun z => (∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) * h z) s
      = logDeriv (fun z => ∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
        + logDeriv h s :=
    logDeriv_mul s hPs_ne hhs_ne (hPdiff s) hh_diffAt
  have hPld : logDeriv (fun z => ∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
      (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
      = ∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ) := by
    have h1 : logDeriv (fun z => ∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
        (z - ρ) ^ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ) s
        = ∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
      - ∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)
      = deriv h s / h s := by
    have hLD : deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s
        = logDeriv (fun z => (∏ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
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
    {t₀ : ℝ} {ρ : ℂ} (hρ : ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t₀ : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ)) :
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
namespace DiskData
variable {f : ℂ → ℂ} {A : ℝ}
end DiskData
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
end Instances
section Toolkit
end Toolkit
section AssemblyNeOne
variable {N : ℕ} [NeZero N]
end AssemblyNeOne
section GFun
end GFun
section EtaZeta
end EtaZeta
section SinBound
end SinBound
section AssemblyZeta
end AssemblyZeta
section Combined
open scoped Classical
end Combined
end EF
end Carmichael
end
section
namespace Carmichael
section Scales
variable (C₁ : ℝ) (n : ℕ)
end Scales
section Modulus
variable (Q : Finset ℕ)
end Modulus
end Carmichael
end
section
namespace Carmichael
open Filter
end Carmichael
end
section
namespace Carmichael
open Finset Filter
open scoped ArithmeticFunction
section Defs
variable {q : ℕ}
lemma psiAP_def (a : ZMod q) (y : ℝ) :
    (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      ArithmeticFunction.vonMangoldt.residueClass a n := rfl
lemma thetaAP_def (a : ZMod q) (y : ℝ) :
    (∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ)
      = ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
          Real.log p := rfl
lemma psiChar_def (χ : DirichletCharacter ℂ q) (y : ℝ) :
    (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, (χ : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ)
      = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := rfl
end Defs
section Basic
variable {q : ℕ}
lemma thetaAP_eq_sum_residueClass (a : ZMod q) (y : ℝ) :
    (∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ)
      = ∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p : ℕ => p.Prime),
          ArithmeticFunction.vonMangoldt.residueClass a p := by
  rw [thetaAP_def, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · by_cases hc : (n : ZMod q) = a
    · simp [hp, hc, ArithmeticFunction.vonMangoldt.residueClass, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp, hc, ArithmeticFunction.vonMangoldt.residueClass]
  · simp [hp]
lemma thetaAP_le_psiAP (a : ZMod q) (y : ℝ) : (∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ) ≤ (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) := by
  rw [thetaAP_eq_sum_residueClass, psiAP_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun n _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
end Basic
section Gap
variable {q : ℕ}
lemma psiAP_sub_thetaAP_nonneg (a : ZMod q) (y : ℝ) :
    0 ≤ (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) - (∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ) :=
  sub_nonneg.mpr (thetaAP_le_psiAP a y)
lemma psiAP_sub_thetaAP_le_psi_sub_theta (a : ZMod q) (y : ℝ) :
    (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) - (∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ) ≤ Chebyshev.psi y - Chebyshev.theta y := by
  have hsplit :
      (∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => n.Prime),
          ArithmeticFunction.vonMangoldt.residueClass a n)
        + ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => ¬n.Prime),
            ArithmeticFunction.vonMangoldt.residueClass a n
      = (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) := by
    rw [psiAP_def]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hle :
      ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => ¬n.Prime),
          ArithmeticFunction.vonMangoldt.residueClass a n
        ≤ ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => ¬n.Prime), Λ n :=
    Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le a n
  have hpsith := Chebyshev.psi_sub_theta_eq_sum_not_prime y
  rw [thetaAP_eq_sum_residueClass]
  linarith only [hsplit, hle, hpsith]
lemma psiAP_sub_thetaAP_le_sqrt_mul_log (a : ZMod q) {y : ℝ} (hy : 1 ≤ y) :
    (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) - (∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ) ≤ 2 * Real.sqrt y * Real.log y :=
  (psiAP_sub_thetaAP_le_psi_sub_theta a y).trans (Chebyshev.psi_sub_theta_le hy)
end Gap
section PiLower
variable {q : ℕ}
end PiLower
section Orthogonality
variable {q : ℕ}
theorem psiAP_eq_inv_totient_mul_sum_psiChar [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (y : ℝ) :
    ((∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) : ℂ)
      = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, (χ : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) := by
  have hstep : ((∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) : ℂ)
      = ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊,
          ((ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ) := by
    rw [psiAP_def]
    exact Complex.ofReal_sum _ _
  have hpt : ∀ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      ((ArithmeticFunction.vonMangoldt.residueClass a n : ℝ) : ℂ)
        = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ a⁻¹ * χ n * (ArithmeticFunction.vonMangoldt n : ℂ) :=
    fun n _ => ArithmeticFunction.vonMangoldt.residueClass_apply ha n
  rw [hstep, Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [psiChar_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => mul_assoc _ _ _
end Orthogonality
section Primitive
variable {q : ℕ}
lemma sum_vonMangoldt_not_coprime_le {d : ℕ} (hd : d ≠ 0) {y : ℝ} (hy : 1 ≤ y) :
    ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => ¬n.Coprime d), Λ n
      ≤ (d.primeFactors.card : ℝ) * Real.log y := by
  have hy0 : (0 : ℝ) ≤ y := le_trans zero_le_one hy
  have hM : ⌊y⌋₊ ≠ 0 := by
    have h1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).mpr hy
    omega
  have hlogM : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hM) (Nat.floor_le hy0)
  have h1 : ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => ¬n.Coprime d), Λ n
      = ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter
          (fun n : ℕ => ¬n.Coprime d ∧ IsPrimePow n), Λ n := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : n.Coprime d
    · simp [hc]
    · by_cases hpp : IsPrimePow n
      · simp [hc, hpp]
      · simp [hc, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  set X : Finset ℕ := d.primeFactors.biUnion
      (fun p : ℕ => (Finset.Icc 1 (Nat.log p ⌊y⌋₊)).image (fun k : ℕ => p ^ k))
    with hX
  have hsub : (Finset.Ioc 0 ⌊y⌋₊).filter
      (fun n : ℕ => ¬n.Coprime d ∧ IsPrimePow n) ⊆ X := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨hn0, hnM⟩, hnc, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hpd : p ∣ d := by
      by_contra hnd
      exact hnc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd))
    have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩
    have hklog : k ≤ Nat.log p ⌊y⌋₊ := Nat.le_log_of_pow_le hp.one_lt hnM
    simp only [hX, Finset.mem_biUnion]
    exact ⟨p, hpmem, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hklog⟩, rfl⟩⟩
  have h2 : ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter
        (fun n : ℕ => ¬n.Coprime d ∧ IsPrimePow n), Λ n
      ≤ ∑ n ∈ X, Λ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hdisj : (d.primeFactors : Set ℕ).PairwiseDisjoint
      (fun p : ℕ => (Finset.Icc 1 (Nat.log p ⌊y⌋₊)).image (fun k : ℕ => p ^ k)) := by
    intro p hp p' hp' hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_Icc]
    rintro x ⟨k, ⟨hk1, _⟩, rfl⟩ ⟨k', ⟨hk1', _⟩, hx⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp)
    have hpp' : p'.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp')
    exact hne (Nat.Prime.pow_inj' hpp' hpp (by omega) (by omega) hx).1.symm
  have h3 : ∑ n ∈ X, Λ n
      = ∑ p ∈ d.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊y⌋₊), Λ (p ^ k) := by
    rw [hX, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact Finset.sum_image fun k _ k' _ h =>
      Nat.pow_right_injective (Nat.prime_of_mem_primeFactors hp).two_le h
  have h4 : ∀ p ∈ d.primeFactors,
      ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊y⌋₊), Λ (p ^ k) ≤ Real.log y := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hval : ∀ k ∈ Finset.Icc 1 (Nat.log p ⌊y⌋₊), Λ (p ^ k) = Real.log p := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega), ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    have hpow : ((p ^ Nat.log p ⌊y⌋₊ : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self p hM)
    have hp0 : (0 : ℝ) < ((p ^ Nat.log p ⌊y⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast pow_pos hpp.pos _
    have hlog := Real.log_le_log hp0 hpow
    rw [Nat.cast_pow, Real.log_pow] at hlog
    exact le_trans hlog hlogM
  calc ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => ¬n.Coprime d), Λ n
      = ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter
          (fun n : ℕ => ¬n.Coprime d ∧ IsPrimePow n), Λ n := h1
    _ ≤ ∑ n ∈ X, Λ n := h2
    _ = ∑ p ∈ d.primeFactors, ∑ k ∈ Finset.Icc 1 (Nat.log p ⌊y⌋₊), Λ (p ^ k) := h3
    _ ≤ ∑ p ∈ d.primeFactors, Real.log y := Finset.sum_le_sum h4
    _ = (d.primeFactors.card : ℝ) * Real.log y := by
        rw [Finset.sum_const, nsmul_eq_mul]
end Primitive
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
lemma conjChar_apply {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ZMod N) :
    ((χ : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _) x = (starRingEnd ℂ) (χ x) :=
  MulChar.ringHomComp_apply χ _ x
lemma conjChar_eq_inv {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ((χ : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _) = χ⁻¹ := by
  apply MulChar.ext
  intro x
  rw [conjChar_apply, MulChar.inv_apply_eq_inv']
  exact (Complex.inv_eq_conj (DirichletCharacter.unit_norm_eq_one χ x)).symm
lemma prodChar_apply {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (χ₁ : DirichletCharacter ℂ M₁) (χ₂ : DirichletCharacter ℂ M₂) (n : ℕ) :
    (DirichletCharacter.changeLevel (dvd_mul_right M₁ M₂) χ₁
      * DirichletCharacter.changeLevel (dvd_mul_left M₂ M₁) (((χ₂ : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _)))
      ((n : ZMod (M₁ * M₂)))
    = χ₁ ((n : ZMod M₁)) * (starRingEnd ℂ) (χ₂ ((n : ZMod M₂))) := by
  have : NeZero (M₁ * M₂) := ⟨Nat.mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
  rw [MulChar.mul_apply]
  by_cases hn : IsUnit ((n : ZMod (M₁ * M₂)))
  · have hu : ((hn.unit : (ZMod (M₁ * M₂))ˣ) : ZMod (M₁ * M₂)) = (n : ZMod (M₁ * M₂)) :=
      hn.unit_spec
    rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ _ hn.unit, DirichletCharacter.changeLevel_eq_cast_of_dvd (((χ₂ : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _)) _ hn.unit, conjChar_apply]
    rw [hu]
    rw [ZMod.cast_natCast (dvd_mul_right M₁ M₂), ZMod.cast_natCast (dvd_mul_left M₂ M₁)]
  ·
    have hcop : ¬ (Nat.Coprime n (M₁ * M₂)) := by
      intro hc
      exact hn ((ZMod.isUnit_iff_coprime n (M₁ * M₂)).mpr hc)
    rw [Nat.coprime_mul_iff_right] at hcop
    have h0 : χ₁ ((n : ZMod M₁)) = 0 ∨ χ₂ ((n : ZMod M₂)) = 0 := by
      by_cases h1 : Nat.Coprime n M₁
      · by_cases h2 : Nat.Coprime n M₂
        · exact absurd ⟨h1, h2⟩ hcop
        · exact Or.inr (MulChar.map_nonunit χ₂
            (fun hu => h2 ((ZMod.isUnit_iff_coprime n M₂).mp hu)))
      · exact Or.inl (MulChar.map_nonunit χ₁
          (fun hu => h1 ((ZMod.isUnit_iff_coprime n M₁).mp hu)))
    have hL1 : (DirichletCharacter.changeLevel (dvd_mul_right M₁ M₂) χ₁)
        ((n : ZMod (M₁ * M₂))) = 0 := MulChar.map_nonunit _ hn
    rw [hL1, zero_mul]
    rcases h0 with h | h
    · rw [h, zero_mul]
    · rw [h, map_zero, mul_zero]
lemma prodChar_ne_one {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {χ₁ : DirichletCharacter ℂ M₁} {χ₂ : DirichletCharacter ℂ M₂}
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive)
    (hne : (⟨M₁, χ₁⟩ : Σ d : ℕ, DirichletCharacter ℂ d) ≠ ⟨M₂, χ₂⟩) :
    DirichletCharacter.changeLevel (dvd_mul_right M₁ M₂) χ₁
      * DirichletCharacter.changeLevel (dvd_mul_left M₂ M₁) (((χ₂ : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _)) ≠ 1 := by
  intro heq
  have : NeZero (M₁ * M₂) := ⟨Nat.mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
  have h3 : DirichletCharacter.changeLevel (dvd_mul_right M₁ M₂) χ₁
      = (DirichletCharacter.changeLevel (dvd_mul_left M₂ M₁) (((χ₂ : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _)))⁻¹ :=
    eq_inv_of_mul_eq_one_left heq
  have h4 : (DirichletCharacter.changeLevel (dvd_mul_left M₂ M₁) (((χ₂ : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _)))⁻¹
      = DirichletCharacter.changeLevel (dvd_mul_left M₂ M₁) χ₂ := by
    rw [conjChar_eq_inv, map_inv, inv_inv]
  have h5 : DirichletCharacter.changeLevel (dvd_mul_right M₁ M₂) χ₁
      = DirichletCharacter.changeLevel (dvd_mul_left M₂ M₁) χ₂ := h3.trans h4
  have hM : M₁ = M₂ := by
    have hc1 : (DirichletCharacter.changeLevel (dvd_mul_right M₁ M₂) χ₁).conductor
        = M₁ := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact h₁
    have hc2 : (DirichletCharacter.changeLevel (dvd_mul_left M₂ M₁) χ₂).conductor
        = M₂ := by
      rw [DirichletCharacter.conductor_changeLevel]
      exact h₂
    rw [h5] at hc1
    rw [hc1] at hc2
    exact hc2
  subst hM
  have hχ : χ₁ = χ₂ := DirichletCharacter.changeLevel_injective (dvd_mul_right M₁ M₁) h5
  subst hχ
  exact hne rfl
lemma prim_ne_one {M : ℕ} [NeZero M] (hM : 2 ≤ M) {χ : DirichletCharacter ℂ M}
    (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  subst h
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
  omega
lemma re_natCast_div_nonneg {m : ℕ} {w : ℂ} (hw : 0 ≤ w.re) :
    0 ≤ ((m:ℂ) / w).re := by
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, zero_mul, zero_div, add_zero]
  have h1 : (0:ℝ) ≤ Complex.normSq w := Complex.normSq_nonneg w
  positivity
lemma re_natCast_div_real (m : ℕ) (x : ℝ) :
    (((m:ℂ)) / ((x:ℝ):ℂ)).re = (m:ℝ) / x := by
  rw [show ((m:ℂ)) = (((m:ℝ)):ℂ) from by push_cast; rfl, ← Complex.ofReal_div, Complex.ofReal_re]
lemma re_neg_logDeriv_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (t : ℝ) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1/2) :
    (-(deriv (DirichletCharacter.LFunction χ) (((1+a : ℝ):ℂ) + t * I)
        / DirichletCharacter.LFunction χ (((1+a : ℝ):ℂ) + t * I))).re
      ≤ 520000 * Real.log (N * (|t| + 2)) := by
  set s : ℂ := ((1+a : ℝ):ℂ) + t * I with hs
  have hsre : s.re = 1 + a := by
    simp [hs]
  have hmem : s ∈ closedBall ((2:ℂ) + t * I) (3/2 : ℝ) := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : s - ((2:ℂ) + t * I) = ((1 + a - 2 : ℝ) : ℂ) := by
      rw [hs]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hL0 : DirichletCharacter.LFunction χ s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by rw [hsre]; linarith)
  have hpf := norm_logDeriv_sub_sum_zeroDiskFinset_le hχ t hmem hL0
  have hsum_nonneg : 0 ≤ (∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro ρ hρ
    have hρz := (mem_zeroDiskFinset hχ).mp hρ
    have hρre : ρ.re < 1 := by
      by_contra hcon
      push Not at hcon
      exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon)
        hρz.2
    apply re_natCast_div_nonneg
    rw [Complex.sub_re, hsre]
    linarith
  have habs := Complex.abs_re_le_norm
    (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      - ∑ ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ))
  rw [Complex.sub_re] at habs
  have h1 := abs_le.mp (le_trans habs hpf)
  rw [Complex.neg_re]
  linarith [hsum_nonneg, h1.1]
lemma re_neg_logDeriv_le_of_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1/40) {ρ : ℂ}
    (hzero : DirichletCharacter.LFunction χ ρ = 0)
    (hre1 : 1 - δ ≤ ρ.re) (hre2 : ρ.re ≤ 1) :
    (-(deriv (DirichletCharacter.LFunction χ) (((1+2*δ : ℝ):ℂ) + ρ.im * I)
        / DirichletCharacter.LFunction χ (((1+2*δ : ℝ):ℂ) + ρ.im * I))).re
      ≤ 520000 * Real.log (N * (|ρ.im| + 2)) - 1/(3*δ) := by
  set t : ℝ := ρ.im with ht
  set s : ℂ := ((1+2*δ : ℝ):ℂ) + t * I with hs
  have hsre : s.re = 1 + 2*δ := by
    simp [hs]
  have hsim : s.im = t := by
    simp [hs]
  have hmem : s ∈ closedBall ((2:ℂ) + t * I) (3/2 : ℝ) := by
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : s - ((2:ℂ) + t * I) = ((1 + 2*δ - 2 : ℝ) : ℂ) := by
      rw [hs]; push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hL0 : DirichletCharacter.LFunction χ s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by rw [hsre]; linarith)
  have hpf := norm_logDeriv_sub_sum_zeroDiskFinset_le hχ t hmem hL0
  have hρmem : ρ ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ) := by
    rw [mem_zeroDiskFinset hχ]
    refine ⟨?_, hzero⟩
    rw [mem_closedBall, Complex.dist_eq]
    have hdiff : ρ - ((2:ℂ) + t * I) = ((ρ.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simp [ht]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hsum_ge : 1/(3*δ) ≤ (∑ ρ' ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ' : ℂ) / (s - ρ')).re := by
    rw [Complex.re_sum]
    have hterm : 1/(3*δ) ≤
        ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)).re := by
      have hdiff : s - ρ = ((1 + 2*δ - ρ.re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [hsre]
        · simp [hsim, ht]
      rw [hdiff, re_natCast_div_real]
      have hm1 : 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ :=
        one_le_ord_of_mem_zeroDiskFinset hχ hρmem
      have hm1' : (1:ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
        exact_mod_cast hm1
      have hx0 : 0 < 1 + 2*δ - ρ.re := by linarith
      have hx3 : 1 + 2*δ - ρ.re ≤ 3*δ := by linarith
      calc 1/(3*δ) ≤ 1/(1 + 2*δ - ρ.re) := by
            apply one_div_le_one_div_of_le hx0 hx3
        _ ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
              / (1 + 2*δ - ρ.re) := by
            gcongr
    have hrest : ∀ ρ' ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
        0 ≤ ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ' : ℂ)
          / (s - ρ')).re := by
      intro ρ' hρ'
      have hρz := (mem_zeroDiskFinset hχ).mp hρ'
      have hρre : ρ'.re < 1 := by
        by_contra hcon
        push Not at hcon
        exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon)
          hρz.2
      apply re_natCast_div_nonneg
      rw [Complex.sub_re, hsre]
      linarith
    calc 1/(3*δ)
        ≤ ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)).re :=
          hterm
      _ ≤ ∑ ρ' ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
            ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ' : ℂ)
              / (s - ρ')).re :=
          Finset.single_le_sum hrest hρmem
  have habs := Complex.abs_re_le_norm
    (deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      - ∑ ρ' ∈ (if h₄ : (({s₄ ∈ Metric.closedBall ((2:ℂ) + (t : ℝ) * Complex.I) (13/8 : ℝ) | DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _) s₄ = 0} : Set ℂ)).Finite then h₄.toFinset else ∅ : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ' : ℂ) / (s - ρ'))
  rw [Complex.sub_re] at habs
  have h1 := abs_le.mp (le_trans habs hpf)
  rw [Complex.neg_re]
  linarith [hsum_ge, h1.1]
lemma natCast_cpow_ne_zero {n : ℕ} (hn : n ≠ 0) (w : ℂ) : ((n:ℂ)) ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  exact Complex.exp_ne_zero _
lemma conj_natCast_cpow_mul_I (n : ℕ) (θ : ℝ) :
    (starRingEnd ℂ) ((n:ℂ) ^ ((θ:ℂ) * I)) = (n:ℂ) ^ (-(θ:ℂ) * I) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne θ 0 with rfl | hθ
    · norm_num
    · have h1 : ((θ:ℂ)) * I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ) Complex.I_ne_zero
      have h2 : (-(θ:ℂ)) * I ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hθ)) Complex.I_ne_zero
      rw [show ((0:ℕ):ℂ) = 0 from by norm_num, Complex.zero_cpow h1, Complex.zero_cpow h2, map_zero]
  · have harg : ((n:ℂ)).arg ≠ Real.pi := by
      rw [show ((n:ℂ)) = (((n:ℝ)):ℂ) from by push_cast; rfl, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact fun h => Real.pi_ne_zero h.symm
    have hcx : (starRingEnd ℂ) ((n:ℂ)) = (n:ℂ) := by
      exact map_natCast _ n
    have h := Complex.conj_cpow ((n:ℂ)) (-(θ:ℂ) * I) harg
    rw [hcx] at h
    have hconjexp : (starRingEnd ℂ) (-(θ:ℂ) * I) = (θ:ℂ) * I := by
      rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconjexp] at h
    exact h.symm
lemma conj_natCast_cpow_ofReal (n : ℕ) (x : ℝ) :
    (starRingEnd ℂ) ((n:ℂ) ^ ((x:ℝ):ℂ)) = (n:ℂ) ^ ((x:ℝ):ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne x 0 with rfl | hx
    · norm_num
    · have h1 : ((x:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      rw [show ((0:ℕ):ℂ) = 0 from by norm_num, Complex.zero_cpow h1, map_zero]
  · have h1 : (n:ℂ) ^ ((x:ℝ):ℂ) = (((n:ℝ) ^ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n) x]
      norm_num
    rw [h1, Complex.conj_ofReal]
lemma mul_conj_expand {R : ℕ} (v : Fin R → ℂ) (a D : ℂ) :
    a * ((1 + ∑ j, v j) * (starRingEnd ℂ) (1 + ∑ j, v j)) / D
      = a / D + (∑ j, a * v j / D) + (∑ j, a * (starRingEnd ℂ) (v j) / D)
        + (∑ j, a * (v j * (starRingEnd ℂ) (v j)) / D)
        + ∑ p ∈ (univ : Finset (Fin R)).offDiag,
            a * (v p.1 * (starRingEnd ℂ) (v p.2)) / D := by
  have hconj : (starRingEnd ℂ) (1 + ∑ j, v j)
      = 1 + ∑ j, (starRingEnd ℂ) (v j) := by
    rw [map_add, map_one, map_sum]
  rw [hconj]
  have hsplit : (∑ j, v j) * (∑ j, (starRingEnd ℂ) (v j))
      = (∑ j, v j * (starRingEnd ℂ) (v j))
        + ∑ p ∈ (univ : Finset (Fin R)).offDiag,
            v p.1 * (starRingEnd ℂ) (v p.2) := by
    rw [Finset.sum_mul_sum]
    rw [← Finset.sum_product' (s := (univ : Finset (Fin R)))
      (t := (univ : Finset (Fin R)))
      (f := fun i j => v i * (starRingEnd ℂ) (v j))]
    rw [← Finset.diag_union_offDiag (univ : Finset (Fin R)), Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
  have hnum : a * ((1 + ∑ j, v j) * (1 + ∑ j, (starRingEnd ℂ) (v j)))
      = a + (∑ j, a * v j) + (∑ j, a * (starRingEnd ℂ) (v j))
        + ((∑ j, a * (v j * (starRingEnd ℂ) (v j)))
          + ∑ p ∈ (univ : Finset (Fin R)).offDiag,
              a * (v p.1 * (starRingEnd ℂ) (v p.2))) := by
    have h1 : a * ((1 + ∑ j, v j) * (1 + ∑ j, (starRingEnd ℂ) (v j)))
        = a + a * (∑ j, v j) + a * (∑ j, (starRingEnd ℂ) (v j))
          + a * ((∑ j, v j) * (∑ j, (starRingEnd ℂ) (v j))) := by ring
    rw [h1, hsplit, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  calc a * ((1 + ∑ j, v j) * (1 + ∑ j, (starRingEnd ℂ) (v j))) / D
      = (a + (∑ j, a * v j) + (∑ j, a * (starRingEnd ℂ) (v j))
          + ((∑ j, a * (v j * (starRingEnd ℂ) (v j)))
            + ∑ p ∈ (univ : Finset (Fin R)).offDiag,
                a * (v p.1 * (starRingEnd ℂ) (v p.2)))) / D := by rw [hnum]
    _ = _ := by
        simp only [add_div, Finset.sum_div]
        ring
lemma summable_term_of_le {f : ℕ → ℂ} {s : ℂ} {s₀ C : ℝ} (hre : s.re = s₀)
    (h : ∀ n : ℕ, n ≠ 0 → ‖f n‖ ≤ C * vonMangoldt n)
    (hbase : Summable (fun n : ℕ => vonMangoldt n * (n:ℝ) ^ (-s₀))) :
    Summable (fun n => LSeries.term f s n) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ (hbase.mul_left C)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, norm_zero]
    have h0 : vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
    rw [h0]
    norm_num
  · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    calc ‖f n‖ * (n:ℝ) ^ (-s₀)
        ≤ (C * vonMangoldt n) * (n:ℝ) ^ (-s₀) :=
          mul_le_mul_of_nonneg_right (h n hn)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ = C * (vonMangoldt n * (n:ℝ) ^ (-s₀)) := by ring
lemma summable_re {f : ℕ → ℂ} (hf : Summable f) :
    Summable (fun n => (f n).re) := by
  have := hf.map Complex.reCLM Complex.reCLM.continuous
  exact this.congr (fun n => rfl)
lemma conj_natCast_cpow_neg_mul_I (n : ℕ) (θ : ℝ) :
    (starRingEnd ℂ) ((n:ℂ) ^ (-(θ:ℂ) * I)) = (n:ℂ) ^ ((θ:ℂ) * I) := by
  have h := conj_natCast_cpow_mul_I n (-θ)
  rw [show (((-θ : ℝ)):ℂ) = -(θ:ℂ) from by push_cast; ring] at h
  rw [show (-(-(θ:ℂ))) = (θ:ℂ) from by ring] at h
  exact h
set_option maxHeartbeats 2000000 in
theorem no_thirteen_bad {Z' ν δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1/40) (hν : 1 ≤ ν)
    (hZ : 2 ≤ Z') (hsmall : δ * Real.log (Z' * (ν + 2)) ≤ 1/1000000000)
    (M : Fin 13 → ℕ) [inst : ∀ j, NeZero (M j)]
    (χ : ∀ j, DirichletCharacter ℂ (M j))
    (hM2 : ∀ j, 2 ≤ M j) (hMZ : ∀ j, (M j : ℝ) ≤ Z')
    (hne1 : ∀ j, χ j ≠ 1)
    (hprod : ∀ j k : Fin 13, j ≠ k →
      DirichletCharacter.changeLevel (dvd_mul_right (M j) (M k)) (χ j)
        * DirichletCharacter.changeLevel (dvd_mul_left (M k) (M j))
            ((((χ k) : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _)) ≠ 1)
    (ρ : Fin 13 → ℂ)
    (hzero : ∀ j, DirichletCharacter.LFunction (χ j) (ρ j) = 0)
    (hre1 : ∀ j, 1 - δ ≤ (ρ j).re) (hre2 : ∀ j, (ρ j).re ≤ 1)
    (him : ∀ j, |(ρ j).im| ≤ ν) : False := by
  have hδ20 : (0:ℝ) < 2*δ := by linarith
  have hν0 : (0:ℝ) < ν + 2 := by linarith
  set 𝓛 : ℝ := Real.log (Z' * (ν + 2)) with h𝓛
  have h𝓛1 : 1 ≤ 𝓛 := by
    rw [h𝓛, Real.le_log_iff_exp_le (by nlinarith)]
    have h := Real.exp_one_lt_d9
    nlinarith
  set sC : ℂ := ((1 + 2*δ : ℝ) : ℂ) with hsC
  have hsCre : sC.re = 1 + 2*δ := by rw [hsC, Complex.ofReal_re]
  have hsCre1 : 1 < sC.re := by rw [hsCre]; linarith
  set ph : Fin 13 → ℕ → ℂ := fun j n => (n : ℂ) ^ (-((ρ j).im:ℂ) * I) with hph
  set uf : Fin 13 → ℕ → ℂ :=
    fun j n => (χ j) ((n : ZMod (M j))) * ph j n with huf
  set tw : Fin 13 → ℕ → ℂ := fun j =>
    (fun n : ℕ => (χ j) ((n : ZMod (M j)))) * (fun n : ℕ => (vonMangoldt n : ℂ))
    with htw
  set Ψ : (j : Fin 13) → (k : Fin 13) → DirichletCharacter ℂ (M j * M k) :=
    fun j k => DirichletCharacter.changeLevel (dvd_mul_right (M j) (M k)) (χ j)
      * DirichletCharacter.changeLevel (dvd_mul_left (M k) (M j)) ((((χ k) : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _))
    with hΨ
  set tw2 : Fin 13 → Fin 13 → ℕ → ℂ := fun j k =>
    (fun n : ℕ => (Ψ j k) ((n : ZMod (M j * M k))))
      * (fun n : ℕ => (vonMangoldt n : ℂ)) with htw2
  set spt : Fin 13 → ℂ := fun j => sC + ((ρ j).im : ℂ) * I with hspt
  set spt2 : Fin 13 → Fin 13 → ℂ :=
    fun j k => sC + (((ρ j).im - (ρ k).im : ℝ) : ℂ) * I with hspt2
  set F : ℕ → ℂ := fun n => 1 + ∑ j, uf j n with hF
  set Gc : ℕ → ℂ :=
    fun n => (vonMangoldt n : ℂ) * (F n * (starRingEnd ℂ) (F n)) with hGc
  have hΛnorm : ∀ n : ℕ, ‖((vonMangoldt n : ℝ) : ℂ)‖ = vonMangoldt n := by
    intro n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hph_le : ∀ j n, ‖ph j n‖ ≤ 1 := by
    intro j n
    simp only [hph]
    rcases eq_or_ne n 0 with rfl | hn
    · rcases eq_or_ne (-((ρ j).im : ℂ) * I) 0 with h | h
      · rw [h, Complex.cpow_zero, norm_one]
      · rw [show ((0:ℕ):ℂ) = 0 from by norm_num, Complex.zero_cpow h, norm_zero]
        norm_num
    · rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre0 : (-((ρ j).im : ℂ) * I).re = 0 := by simp
      rw [hre0, Real.rpow_zero]
  have huf_le : ∀ j n, ‖uf j n‖ ≤ 1 := by
    intro j n
    simp only [huf]
    rw [norm_mul]
    have h1 := DirichletCharacter.norm_le_one (χ j) ((n : ZMod (M j)))
    have h2 := hph_le j n
    nlinarith [norm_nonneg (ph j n), norm_nonneg ((χ j) ((n : ZMod (M j))))]
  have hF_le : ∀ n, ‖F n‖ ≤ 14 := by
    intro n
    simp only [hF]
    calc ‖1 + ∑ j, uf j n‖ ≤ ‖(1:ℂ)‖ + ‖∑ j, uf j n‖ := norm_add_le _ _
      _ ≤ 1 + ∑ j, ‖uf j n‖ := by
          rw [norm_one]
          have := norm_sum_le (univ : Finset (Fin 13)) (fun j => uf j n)
          linarith
      _ ≤ 1 + ∑ _j : Fin 13, (1:ℝ) := by
          have := Finset.sum_le_sum
            (fun j (_ : j ∈ (univ : Finset (Fin 13))) => huf_le j n)
          linarith
      _ = 14 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
  have hbase : Summable (fun n : ℕ => vonMangoldt n * (n:ℝ) ^ (-(1 + 2*δ))) :=
    summable_vonMangoldt_rpow hδ20
  have hsum0 : Summable
      (fun n => LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) sC n) := by
    refine summable_term_of_le (C := 1) hsCre (fun n _ => ?_) hbase
    rw [hΛnorm, one_mul]
  have hsptre : ∀ j, (spt j).re = 1 + 2*δ := by
    intro j
    simp only [hspt]
    rw [Complex.add_re, hsCre]
    simp
  have hspt2re : ∀ j k, (spt2 j k).re = 1 + 2*δ := by
    intro j k
    simp only [hspt2]
    rw [Complex.add_re, hsCre]
    simp
  have hsum1 : ∀ j, Summable (fun n => LSeries.term (tw j) (spt j) n) := by
    intro j
    refine summable_term_of_le (C := 1) (hsptre j) (fun n _ => ?_) hbase
    simp only [htw, Pi.mul_apply]
    rw [norm_mul, hΛnorm, one_mul]
    have h1 := DirichletCharacter.norm_le_one (χ j) ((n : ZMod (M j)))
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n), norm_nonneg ((χ j) ((n : ZMod (M j))))]
  have hsum2 : ∀ j, Summable
      (fun n => (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n)) := by
    intro j
    exact ((hsum1 j).map (starRingEnd ℂ) Complex.continuous_conj).congr
      (fun n => rfl)
  have hsum3 : ∀ j, Summable (fun n => LSeries.term
      (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n) := by
    intro j
    refine summable_term_of_le (C := 1) hsCre (fun n _ => ?_) hbase
    rw [norm_mul, hΛnorm, norm_mul, RCLike.norm_conj, one_mul]
    have hsq : ‖uf j n‖ * ‖uf j n‖ ≤ 1 := by
      nlinarith [huf_le j n, norm_nonneg (uf j n)]
    calc vonMangoldt n * (‖uf j n‖ * ‖uf j n‖) ≤ vonMangoldt n * 1 :=
        mul_le_mul_of_nonneg_left hsq ArithmeticFunction.vonMangoldt_nonneg
      _ = vonMangoldt n := mul_one _
  have hsum4 : ∀ j k, Summable
      (fun n => LSeries.term (tw2 j k) (spt2 j k) n) := by
    intro j k
    refine summable_term_of_le (C := 1) (hspt2re j k) (fun n _ => ?_) hbase
    simp only [htw2, Pi.mul_apply]
    rw [norm_mul, hΛnorm, one_mul]
    have h1 := DirichletCharacter.norm_le_one (Ψ j k) ((n : ZMod (M j * M k)))
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n), norm_nonneg ((Ψ j k) ((n : ZMod (M j * M k))))]
  have hsumG : Summable (fun n => LSeries.term Gc sC n) := by
    refine summable_term_of_le (C := 196) hsCre (fun n _ => ?_) hbase
    simp only [hGc]
    rw [norm_mul, hΛnorm, norm_mul, RCLike.norm_conj]
    have hsq : ‖F n‖ * ‖F n‖ ≤ 196 := by
      nlinarith [hF_le n, norm_nonneg (F n)]
    calc vonMangoldt n * (‖F n‖ * ‖F n‖) ≤ vonMangoldt n * 196 :=
        mul_le_mul_of_nonneg_left hsq ArithmeticFunction.vonMangoldt_nonneg
      _ = 196 * vonMangoldt n := by ring
  have hmaster : ∀ n : ℕ, LSeries.term Gc sC n
      = LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) sC n
        + (∑ j, LSeries.term (tw j) (spt j) n)
        + (∑ j, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n))
        + (∑ j, LSeries.term
            (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n)
        + ∑ p ∈ (univ : Finset (Fin 13)).offDiag,
            LSeries.term (tw2 p.1 p.2) (spt2 p.1 p.2) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · have hn0 : ((n:ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hg1 : ∀ j, LSeries.term (tw j) (spt j) n
          = (vonMangoldt n : ℂ) * uf j n / (n:ℂ) ^ sC := by
        intro j
        rw [LSeries.term_of_ne_zero hn]
        simp only [htw, hspt, huf, hph, Pi.mul_apply]
        rw [Complex.cpow_add _ _ hn0]
        rw [show (-((ρ j).im:ℂ) * I) = -(((ρ j).im:ℂ) * I) from by ring, Complex.cpow_neg]
        have hz := natCast_cpow_ne_zero hn (((ρ j).im:ℂ) * I)
        have hz2 := natCast_cpow_ne_zero hn sC
        field_simp
      have hg2 : ∀ j, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n)
          = (vonMangoldt n : ℂ) * (starRingEnd ℂ) (uf j n) / (n:ℂ) ^ sC := by
        intro j
        rw [hg1 j, map_div₀, map_mul]
        rw [show ((vonMangoldt n : ℂ)) = (((vonMangoldt n : ℝ)):ℂ) from rfl, Complex.conj_ofReal, hsC, conj_natCast_cpow_ofReal]
      have hg3 : ∀ j, LSeries.term
          (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n
          = (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n)) / (n:ℂ) ^ sC := by
        intro j
        rw [LSeries.term_of_ne_zero hn]
      have hg4 : ∀ p : Fin 13 × Fin 13,
          LSeries.term (tw2 p.1 p.2) (spt2 p.1 p.2) n
          = (vonMangoldt n : ℂ) * (uf p.1 n * (starRingEnd ℂ) (uf p.2 n))
              / (n:ℂ) ^ sC := by
        intro p
        rw [LSeries.term_of_ne_zero hn]
        simp only [htw2, hspt2, Pi.mul_apply]
        have : NeZero (M p.1 * M p.2) :=
          ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
        simp only [hΨ]
        rw [prodChar_apply (χ p.1) (χ p.2) n]
        rw [show ((((ρ p.1).im - (ρ p.2).im : ℝ)):ℂ) * I
            = ((ρ p.1).im:ℂ) * I + -(((ρ p.2).im:ℂ) * I) from by push_cast; ring]
        rw [Complex.cpow_add _ _ hn0, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
        simp only [huf, hph]
        rw [map_mul]
        rw [conj_natCast_cpow_neg_mul_I]
        rw [show (-((ρ p.1).im:ℂ) * I) = -(((ρ p.1).im:ℂ) * I) from by ring, Complex.cpow_neg]
        have hz1 := natCast_cpow_ne_zero hn (((ρ p.1).im:ℂ) * I)
        have hz2 := natCast_cpow_ne_zero hn (((ρ p.2).im:ℂ) * I)
        have hz3 := natCast_cpow_ne_zero hn sC
        field_simp
      calc LSeries.term Gc sC n
          = (vonMangoldt n : ℂ)
              * ((1 + ∑ j, uf j n) * (starRingEnd ℂ) (1 + ∑ j, uf j n))
              / (n:ℂ) ^ sC := by
            rw [LSeries.term_of_ne_zero hn]
        _ = (vonMangoldt n : ℂ) / (n:ℂ) ^ sC
            + (∑ j, (vonMangoldt n : ℂ) * uf j n / (n:ℂ) ^ sC)
            + (∑ j, (vonMangoldt n : ℂ) * (starRingEnd ℂ) (uf j n) / (n:ℂ) ^ sC)
            + (∑ j, (vonMangoldt n : ℂ)
                * (uf j n * (starRingEnd ℂ) (uf j n)) / (n:ℂ) ^ sC)
            + ∑ p ∈ (univ : Finset (Fin 13)).offDiag,
                (vonMangoldt n : ℂ)
                  * (uf p.1 n * (starRingEnd ℂ) (uf p.2 n)) / (n:ℂ) ^ sC :=
          mul_conj_expand (fun j => uf j n) _ _
        _ = _ := by
            rw [LSeries.term_of_ne_zero hn (fun n : ℕ => (vonMangoldt n : ℂ)) sC, Finset.sum_congr rfl (fun j (_ : j ∈ (univ : Finset (Fin 13))) => hg1 j), Finset.sum_congr rfl (fun j (_ : j ∈ (univ : Finset (Fin 13))) => hg2 j), Finset.sum_congr rfl (fun j (_ : j ∈ (univ : Finset (Fin 13))) => hg3 j), Finset.sum_congr rfl
                (fun p (_ : p ∈ (univ : Finset (Fin 13)).offDiag) => hg4 p)]
  have hsumE1 : Summable (fun n => ∑ j, LSeries.term (tw j) (spt j) n) :=
    summable_sum (fun j _ => hsum1 j)
  have hsumE2 : Summable
      (fun n => ∑ j, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n)) :=
    summable_sum (fun j _ => hsum2 j)
  have hsumE3 : Summable (fun n => ∑ j, LSeries.term
      (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n) :=
    summable_sum (fun j _ => hsum3 j)
  have hsumE4 : Summable (fun n => ∑ p ∈ (univ : Finset (Fin 13)).offDiag,
      LSeries.term (tw2 p.1 p.2) (spt2 p.1 p.2) n) :=
    summable_sum (fun p _ => hsum4 p.1 p.2)
  have htsum : LSeries Gc sC
      = LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) sC
        + (∑ j, LSeries (tw j) (spt j))
        + (∑ j, ∑' n, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n))
        + (∑ j, ∑' n, LSeries.term
            (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n)
        + ∑ p ∈ (univ : Finset (Fin 13)).offDiag,
            LSeries (tw2 p.1 p.2) (spt2 p.1 p.2) := by
    have h0 : LSeries Gc sC = ∑' n, (LSeries.term (fun n : ℕ => (vonMangoldt n : ℂ)) sC n
        + (∑ j, LSeries.term (tw j) (spt j) n)
        + (∑ j, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n))
        + (∑ j, LSeries.term
            (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n)
        + ∑ p ∈ (univ : Finset (Fin 13)).offDiag,
            LSeries.term (tw2 p.1 p.2) (spt2 p.1 p.2) n) := tsum_congr hmaster
    rw [h0]
    rw [Summable.tsum_add ((((hsum0.add hsumE1).add hsumE2).add hsumE3)) hsumE4]
    rw [Summable.tsum_add (((hsum0.add hsumE1).add hsumE2)) hsumE3]
    rw [Summable.tsum_add ((hsum0.add hsumE1)) hsumE2]
    rw [Summable.tsum_add hsum0 hsumE1]
    rw [Summable.tsum_finsetSum
        (f := fun (j : Fin 13) (n : ℕ) => LSeries.term (tw j) (spt j) n)
        (fun j _ => hsum1 j), Summable.tsum_finsetSum
        (f := fun (j : Fin 13) (n : ℕ) =>
          (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n))
        (fun j _ => hsum2 j), Summable.tsum_finsetSum
        (f := fun (j : Fin 13) (n : ℕ) => LSeries.term
          (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n)
        (fun j _ => hsum3 j), Summable.tsum_finsetSum
        (f := fun (p : Fin 13 × Fin 13) (n : ℕ) =>
          LSeries.term (tw2 p.1 p.2) (spt2 p.1 p.2) n)
        (fun p _ => hsum4 p.1 p.2)]
    rfl
  have hpos : 0 ≤ (LSeries Gc sC).re := by
    have h1 : (LSeries Gc sC).re = ∑' n, (LSeries.term Gc sC n).re :=
      Complex.re_tsum hsumG
    rw [h1]
    apply tsum_nonneg
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero]
      norm_num
    · rw [LSeries.term_of_ne_zero hn]
      simp only [hGc]
      rw [Complex.mul_conj]
      have hD : (n:ℂ) ^ sC = (((n:ℝ) ^ (1+2*δ) : ℝ) : ℂ) := by
        rw [hsC, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        norm_num
      rw [hD]
      rw [show ((vonMangoldt n : ℂ)) * ((Complex.normSq (F n) : ℝ):ℂ)
          / (((n:ℝ) ^ (1+2*δ) : ℝ) : ℂ)
          = (((vonMangoldt n * Complex.normSq (F n) / (n:ℝ) ^ (1+2*δ) : ℝ)) : ℂ)
          from by push_cast; ring]
      rw [Complex.ofReal_re]
      have h2 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have h3 := Complex.normSq_nonneg (F n)
      have h4 : (0:ℝ) ≤ (n:ℝ) ^ (1+2*δ) :=
        Real.rpow_nonneg (Nat.cast_nonneg n) _
      positivity
  have hbound0 : (LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) sC).re
      ≤ 1/(2*δ) + 2 := by
    rw [hsC, LSeries_ofReal_eq (by linarith : (0:ℝ) < 1 + 2*δ), Complex.ofReal_re]
    exact tsum_vonMangoldt_rpow_le hδ20 (by linarith)
  have hbound1 : ∀ j, (LSeries (tw j) (spt j)).re ≤ 520000 * 𝓛 - 1/(3*δ) := by
    intro j
    have := inst j
    have hsre : 1 < (spt j).re := by rw [hsptre j]; linarith
    have h1 : LSeries (tw j) (spt j)
        = -deriv (LSeries (fun n : ℕ => (χ j) ((n : ZMod (M j))))) (spt j)
          / LSeries (fun n : ℕ => (χ j) ((n : ZMod (M j)))) (spt j) := by
      simp only [htw]
      exact DirichletCharacter.LSeries_twist_vonMangoldt_eq (χ j) hsre
    have h2 : deriv (LSeries (fun n : ℕ => (χ j) ((n : ZMod (M j))))) (spt j)
        = deriv (DirichletCharacter.LFunction (χ j)) (spt j) :=
      (DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (χ j) hsre).symm
    have h3 : LSeries (fun n : ℕ => (χ j) ((n : ZMod (M j)))) (spt j)
        = DirichletCharacter.LFunction (χ j) (spt j) :=
      (DirichletCharacter.LFunction_eq_LSeries (χ j) hsre).symm
    have h5 : spt j = ((1+2*δ:ℝ):ℂ) + ((ρ j).im : ℂ) * I := by
      simp only [hspt, hsC]
    rw [h1, h2, h3, neg_div, h5]
    have h4 := re_neg_logDeriv_le_of_zero (hne1 j) hδ0 hδ (hzero j)
      (hre1 j) (hre2 j)
    refine le_trans h4 ?_
    have h9 : (2:ℝ) ≤ (M j : ℝ) := by exact_mod_cast hM2 j
    have h6 : (M j : ℝ) * (|(ρ j).im| + 2) ≤ Z' * (ν + 2) := by
      have h7 := hMZ j
      have h8 := him j
      nlinarith [abs_nonneg (ρ j).im]
    have h10 : (0:ℝ) < (M j : ℝ) * (|(ρ j).im| + 2) := by
      nlinarith [abs_nonneg (ρ j).im]
    have h11 : Real.log ((M j : ℝ) * (|(ρ j).im| + 2)) ≤ 𝓛 := by
      rw [h𝓛]
      exact Real.log_le_log h10 h6
    linarith
  have hbound2 : ∀ j, (∑' n, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n)).re
      = (LSeries (tw j) (spt j)).re := by
    intro j
    have h1 : LSeries (tw j) (spt j) = ∑' n, LSeries.term (tw j) (spt j) n := rfl
    rw [h1, Complex.re_tsum (hsum2 j), Complex.re_tsum (hsum1 j)]
    apply tsum_congr
    intro n
    exact Complex.conj_re _
  have hbound3 : ∀ j, (∑' n, LSeries.term
      (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n).re
      ≤ 1/(2*δ) + 2 := by
    intro j
    rw [Complex.re_tsum (hsum3 j)]
    have hle : ∀ n : ℕ, (LSeries.term
        (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n).re
        ≤ vonMangoldt n * (n:ℝ) ^ (-(1+2*δ)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · rw [LSeries.term_zero]
        have h0 : vonMangoldt 0 = 0 := ArithmeticFunction.map_zero
        rw [h0]
        norm_num
      · rw [LSeries.term_of_ne_zero hn, Complex.mul_conj]
        have hD : (n:ℂ) ^ sC = (((n:ℝ) ^ (1+2*δ) : ℝ) : ℂ) := by
          rw [hsC, Complex.ofReal_cpow (Nat.cast_nonneg n)]
          norm_num
        rw [hD]
        rw [show ((vonMangoldt n : ℂ)) * ((Complex.normSq (uf j n) : ℝ):ℂ)
            / (((n:ℝ) ^ (1+2*δ) : ℝ) : ℂ)
            = (((vonMangoldt n * Complex.normSq (uf j n) / (n:ℝ) ^ (1+2*δ) : ℝ)) : ℂ)
            from by push_cast; ring]
        rw [Complex.ofReal_re]
        have h1 : Complex.normSq (uf j n) ≤ 1 := by
          rw [Complex.normSq_eq_norm_sq]
          have := huf_le j n
          nlinarith [norm_nonneg (uf j n)]
        have h2 : (0:ℝ) ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        have h3 : (0:ℝ) < (n:ℝ) ^ (1+2*δ) :=
          Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
        have h4 : vonMangoldt n * Complex.normSq (uf j n) / (n:ℝ) ^ (1+2*δ)
            ≤ vonMangoldt n / (n:ℝ) ^ (1+2*δ) := by
          have hnum : vonMangoldt n * Complex.normSq (uf j n) ≤ vonMangoldt n := by
            nlinarith [Complex.normSq_nonneg (uf j n)]
          exact div_le_div_of_nonneg_right hnum h3.le
        have h5 : vonMangoldt n / (n:ℝ) ^ (1+2*δ)
            = vonMangoldt n * (n:ℝ) ^ (-(1+2*δ)) := by
          rw [Real.rpow_neg (Nat.cast_nonneg n)]
          ring
        linarith [h4, h5.le, h5.ge]
    calc ∑' n, (LSeries.term
        (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n).re
        ≤ ∑' n, vonMangoldt n * (n:ℝ) ^ (-(1+2*δ)) :=
          (summable_re (hsum3 j)).tsum_le_tsum hle hbase
      _ ≤ 1/(2*δ) + 2 := tsum_vonMangoldt_rpow_le hδ20 (by linarith)
  have hbound4 : ∀ p ∈ (univ : Finset (Fin 13)).offDiag,
      (LSeries (tw2 p.1 p.2) (spt2 p.1 p.2)).re ≤ 2 * (520000 * 𝓛) := by
    intro p hp
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have : NeZero (M p.1 * M p.2) :=
      ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
    have hΨne1 : Ψ p.1 p.2 ≠ 1 := by
      simp only [hΨ]
      exact hprod p.1 p.2 hpne
    have hsre : 1 < (spt2 p.1 p.2).re := by rw [hspt2re p.1 p.2]; linarith
    have h1 : LSeries (tw2 p.1 p.2) (spt2 p.1 p.2)
        = -deriv (LSeries (fun n : ℕ => (Ψ p.1 p.2) ((n : ZMod (M p.1 * M p.2)))))
              (spt2 p.1 p.2)
          / LSeries (fun n : ℕ => (Ψ p.1 p.2) ((n : ZMod (M p.1 * M p.2))))
              (spt2 p.1 p.2) := by
      simp only [htw2]
      exact DirichletCharacter.LSeries_twist_vonMangoldt_eq (Ψ p.1 p.2) hsre
    have h2 : deriv (LSeries (fun n : ℕ => (Ψ p.1 p.2) ((n : ZMod (M p.1 * M p.2)))))
          (spt2 p.1 p.2)
        = deriv (DirichletCharacter.LFunction (Ψ p.1 p.2)) (spt2 p.1 p.2) :=
      (DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (Ψ p.1 p.2) hsre).symm
    have h3 : LSeries (fun n : ℕ => (Ψ p.1 p.2) ((n : ZMod (M p.1 * M p.2))))
          (spt2 p.1 p.2)
        = DirichletCharacter.LFunction (Ψ p.1 p.2) (spt2 p.1 p.2) :=
      (DirichletCharacter.LFunction_eq_LSeries (Ψ p.1 p.2) hsre).symm
    have h5 : spt2 p.1 p.2
        = ((1+2*δ:ℝ):ℂ) + (((ρ p.1).im - (ρ p.2).im : ℝ) : ℂ) * I := by
      simp only [hspt2, hsC]
    rw [h1, h2, h3, neg_div, h5]
    have h4 := re_neg_logDeriv_le hΨne1 ((ρ p.1).im - (ρ p.2).im)
      (a := 2*δ) hδ20 (by linarith)
    refine le_trans h4 ?_
    have h9a : (2:ℝ) ≤ (M p.1 : ℝ) := by exact_mod_cast hM2 p.1
    have h9b : (2:ℝ) ≤ (M p.2 : ℝ) := by exact_mod_cast hM2 p.2
    have habs : |(ρ p.1).im - (ρ p.2).im| ≤ 2*ν := by
      have := abs_sub ((ρ p.1).im) ((ρ p.2).im)
      have := him p.1
      have := him p.2
      linarith [abs_sub ((ρ p.1).im) ((ρ p.2).im)]
    have hcast : ((M p.1 * M p.2 : ℕ) : ℝ) = (M p.1 : ℝ) * (M p.2 : ℝ) := by
      push_cast
      ring
    have h6 : ((M p.1 * M p.2 : ℕ) : ℝ) * (|(ρ p.1).im - (ρ p.2).im| + 2)
        ≤ (Z' * (ν + 2))^2 := by
      rw [hcast]
      have h7a := hMZ p.1
      have h7b := hMZ p.2
      have habs0 : (0:ℝ) ≤ |(ρ p.1).im - (ρ p.2).im| := abs_nonneg _
      have s1 : (M p.1 : ℝ) * (M p.2 : ℝ) ≤ Z' * Z' := by nlinarith
      have s2 : |(ρ p.1).im - (ρ p.2).im| + 2 ≤ 2*ν + 2 := by linarith
      have s3 : (M p.1 : ℝ) * (M p.2 : ℝ) * (|(ρ p.1).im - (ρ p.2).im| + 2)
          ≤ (Z' * Z') * (2*ν + 2) :=
        mul_le_mul s1 s2 (by linarith) (by nlinarith)
      have s5 : (0:ℝ) ≤ Z' * Z' * (ν*ν + 2*ν + 2) := by positivity
      nlinarith [s3, s5]
    have h10 : (0:ℝ) < ((M p.1 * M p.2 : ℕ) : ℝ) * (|(ρ p.1).im - (ρ p.2).im| + 2) := by
      rw [hcast]
      nlinarith [abs_nonneg ((ρ p.1).im - (ρ p.2).im)]
    have h11 : Real.log (((M p.1 * M p.2 : ℕ) : ℝ)
        * (|(ρ p.1).im - (ρ p.2).im| + 2)) ≤ 2 * 𝓛 := by
      calc Real.log (((M p.1 * M p.2 : ℕ) : ℝ) * (|(ρ p.1).im - (ρ p.2).im| + 2))
          ≤ Real.log ((Z' * (ν + 2))^2) := Real.log_le_log h10 h6
        _ = 2 * 𝓛 := by
            rw [Real.log_pow, h𝓛]
            push_cast
            ring
    linarith
  have hre_eq : (LSeries Gc sC).re
      = (LSeries (fun n : ℕ => (vonMangoldt n : ℂ)) sC).re
        + (∑ j, (LSeries (tw j) (spt j)).re)
        + (∑ j, (∑' n, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n)).re)
        + (∑ j, (∑' n, LSeries.term
            (fun n => (vonMangoldt n : ℂ)
              * (uf j n * (starRingEnd ℂ) (uf j n))) sC n).re)
        + ∑ p ∈ (univ : Finset (Fin 13)).offDiag,
            (LSeries (tw2 p.1 p.2) (spt2 p.1 p.2)).re := by
    rw [htsum]
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.re_sum, Complex.re_sum]
  have hcard : ((univ : Finset (Fin 13)).offDiag).card = 156 := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have hsum_b1 : (∑ j, (LSeries (tw j) (spt j)).re)
      ≤ 13 * (520000 * 𝓛 - 1/(3*δ)) := by
    calc (∑ j, (LSeries (tw j) (spt j)).re)
        ≤ ∑ _j : Fin 13, (520000 * 𝓛 - 1/(3*δ)) :=
          Finset.sum_le_sum (fun j _ => hbound1 j)
      _ = 13 * (520000 * 𝓛 - 1/(3*δ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  have hsum_b2 : (∑ j, (∑' n, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n)).re)
      ≤ 13 * (520000 * 𝓛 - 1/(3*δ)) := by
    calc (∑ j, (∑' n, (starRingEnd ℂ) (LSeries.term (tw j) (spt j) n)).re)
        = ∑ j, (LSeries (tw j) (spt j)).re :=
          Finset.sum_congr rfl (fun j _ => hbound2 j)
      _ ≤ 13 * (520000 * 𝓛 - 1/(3*δ)) := hsum_b1
  have hsum_b3 : (∑ j, (∑' n, LSeries.term
      (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n).re)
      ≤ 13 * (1/(2*δ) + 2) := by
    calc (∑ j, (∑' n, LSeries.term
        (fun n => (vonMangoldt n : ℂ) * (uf j n * (starRingEnd ℂ) (uf j n))) sC n).re)
        ≤ ∑ _j : Fin 13, (1/(2*δ) + 2) :=
          Finset.sum_le_sum (fun j _ => hbound3 j)
      _ = 13 * (1/(2*δ) + 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
  have hsum_b4 : (∑ p ∈ (univ : Finset (Fin 13)).offDiag,
      (LSeries (tw2 p.1 p.2) (spt2 p.1 p.2)).re) ≤ 156 * (2 * (520000 * 𝓛)) := by
    calc (∑ p ∈ (univ : Finset (Fin 13)).offDiag,
        (LSeries (tw2 p.1 p.2) (spt2 p.1 p.2)).re)
        ≤ ∑ _p ∈ (univ : Finset (Fin 13)).offDiag, (2 * (520000 * 𝓛)) :=
          Finset.sum_le_sum hbound4
      _ = 156 * (2 * (520000 * 𝓛)) := by
          rw [Finset.sum_const, hcard]
          ring
  have hfinal : (0:ℝ) ≤ (1/(2*δ) + 2) + 13 * (520000 * 𝓛 - 1/(3*δ))
      + 13 * (520000 * 𝓛 - 1/(3*δ)) + 13 * (1/(2*δ) + 2)
      + 156 * (2 * (520000 * 𝓛)) := by
    rw [hre_eq] at hpos
    linarith [hbound0, hsum_b1, hsum_b2, hsum_b3, hsum_b4]
  have hmul : (0:ℝ) ≤ δ * ((1/(2*δ) + 2) + 13 * (520000 * 𝓛 - 1/(3*δ))
      + 13 * (520000 * 𝓛 - 1/(3*δ)) + 13 * (1/(2*δ) + 2)
      + 156 * (2 * (520000 * 𝓛))) := mul_nonneg hδ0.le hfinal
  have hexp : δ * ((1/(2*δ) + 2) + 13 * (520000 * 𝓛 - 1/(3*δ))
      + 13 * (520000 * 𝓛 - 1/(3*δ)) + 13 * (1/(2*δ) + 2)
      + 156 * (2 * (520000 * 𝓛)))
      = 7 + 28 * δ + 175760000 * (δ * 𝓛) - 26/3 := by
    field_simp
    ring
  rw [hexp] at hmul
  linarith [hsmall, hδ]
lemma mem_badChars {σ ν : ℝ} {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} :
    χ ∈ (if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ))) ↔ χ.IsPrimitive ∧ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty := by
  rw [dif_neg (NeZero.ne d)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
theorem censusCount_le_of_small {σ ν Z : ℝ} (hσ : 39/40 ≤ σ) (_hσ1 : σ ≤ 1)
    (hν : 1 ≤ ν) (hZ : 2 ≤ Z)
    (hsmall : (1 - σ) * Real.log (Z * (ν + 2)) ≤ 1/1000000000) :
    (∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) ≤ 13 := by
  set K : ℕ := ⌊Z⌋₊ with hK
  have hK2 : 2 ≤ K := by
    rw [hK]
    exact_mod_cast Nat.le_floor (by exact_mod_cast hZ : ((2:ℕ):ℝ) ≤ Z)
  set 𝓛 : ℝ := Real.log (Z * (ν + 2)) with h𝓛
  have hν0 : (0:ℝ) < ν + 2 := by linarith
  have h𝓛1 : 1 ≤ 𝓛 := by
    rw [h𝓛, Real.le_log_iff_exp_le (by nlinarith)]
    have h := Real.exp_one_lt_d9
    nlinarith
  have h𝓛0 : 0 < 𝓛 := by linarith
  set δc : ℝ := min (1/40) ((1/1000000000)/𝓛) with hδc
  have hδc0 : 0 < δc := by
    rw [hδc]
    apply lt_min (by norm_num)
    positivity
  have hδc40 : δc ≤ 1/40 := min_le_left _ _
  have hδcL : δc * 𝓛 ≤ 1/1000000000 := by
    have h1 : δc ≤ (1/1000000000)/𝓛 := min_le_right _ _
    calc δc * 𝓛 ≤ ((1/1000000000)/𝓛) * 𝓛 := by
          exact mul_le_mul_of_nonneg_right h1 h𝓛0.le
      _ = 1/1000000000 := by field_simp
  have hσδ : 1 - σ ≤ δc := by
    rw [hδc]
    apply le_min (by linarith)
    rw [le_div_iff₀ h𝓛0]
    linarith [hsmall]
  have hIcc : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1notin : (1:ℕ) ∉ Finset.Icc 2 K := by
    simp only [Finset.mem_Icc]
    omega
  have hdecomp : (∑ d₄ ∈ Finset.Icc 1 (K : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ)
      = ((if h₄ : (1 : ℕ) = 0 then ∅ else haveI : NeZero (1 : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (1 : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (1 : ℕ)))).card + ∑ d ∈ Finset.Icc 2 K, ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card := by
    rw [hIcc, Finset.sum_insert h1notin]
  have hone : ((if h₄ : (1 : ℕ) = 0 then ∅ else haveI : NeZero (1 : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (1 : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (1 : ℕ)))).card ≤ 1 := by
    have h1 : ((if h₄ : (1 : ℕ) = 0 then ∅ else haveI : NeZero (1 : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (1 : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (1 : ℕ)))).card ≤ (univ : Finset (DirichletCharacter ℂ 1)).card := by
      rw [dif_neg (by norm_num : (1:ℕ) ≠ 0)]
      exact Finset.card_filter_le _ _
    have h2 : (univ : Finset (DirichletCharacter ℂ 1)).card = 1 := by
      have h3 := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 1
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h3, Nat.totient_one]
    omega
  have htail : ∑ d ∈ Finset.Icc 2 K, ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card ≤ 12 := by
    by_contra hcon
    push Not at hcon
    have h13 : 13 ≤ ∑ d ∈ Finset.Icc 2 K, ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card := hcon
    set S : Finset ((d : ℕ) × DirichletCharacter ℂ d) :=
      (Finset.Icc 2 K).sigma (fun d => (if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))) with hS
    have hScard : 13 ≤ S.card := by
      rw [hS, Finset.card_sigma]
      exact h13
    obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hScard
    let e : Fin 13 ≃ ↥S' := (finCongr hS'card.symm).trans S'.equivFin.symm
    set idx : Fin 13 → ((d : ℕ) × DirichletCharacter ℂ d) :=
      fun i => ((e i) : ((d : ℕ) × DirichletCharacter ℂ d)) with hidx
    have hidx_inj : Function.Injective idx := by
      intro i j hij
      exact e.injective (Subtype.ext hij)
    have hidx_mem : ∀ i, idx i ∈ S := fun i => hS'sub (e i).2
    set Mf : Fin 13 → ℕ := fun i => (idx i).1 with hMf
    set χf : (i : Fin 13) → DirichletCharacter ℂ (Mf i) := fun i => (idx i).2 with hχf
    have hMf2 : ∀ i, 2 ≤ Mf i := by
      intro i
      have := (Finset.mem_sigma.mp (hidx_mem i)).1
      exact (Finset.mem_Icc.mp this).1
    have hMfne : ∀ i, NeZero (Mf i) := fun i => ⟨by have := hMf2 i; omega⟩
    have hMfK : ∀ i, Mf i ≤ K := by
      intro i
      have := (Finset.mem_sigma.mp (hidx_mem i)).1
      exact (Finset.mem_Icc.mp this).2
    have hMfZ : ∀ i, (Mf i : ℝ) ≤ Z := by
      intro i
      calc (Mf i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hMfK i
        _ ≤ Z := by rw [hK]; exact Nat.floor_le (by linarith)
    have hbad : ∀ i, (χf i).IsPrimitive ∧ (((finite_LZerosBox ((χf i) : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty := by
      intro i
      have := (Finset.mem_sigma.mp (hidx_mem i)).2
      exact mem_badChars.mp this
    have hzf : ∀ i, ∃ z : ℂ, z ∈ ((finite_LZerosBox ((χf i) : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ) := by
      intro i
      obtain ⟨z, hz⟩ := (hbad i).2
      exact ⟨z, hz⟩
    set ρf : Fin 13 → ℂ := fun i => (hzf i).choose with hρf
    have hρf_mem : ∀ i, ρf i ∈ ((finite_LZerosBox ((χf i) : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ) := fun i => (hzf i).choose_spec
    have hρf_prop : ∀ i, σ ≤ (ρf i).re ∧ (ρf i).re ≤ 1 ∧ |(ρf i).im| ≤ ν
        ∧ ρf i ≠ 1 ∧ DirichletCharacter.LFunction (χf i) (ρf i) = 0 := by
      intro i
      exact mem_zeroFinset.mp (hρf_mem i)
    have hprod : ∀ i j : Fin 13, i ≠ j →
        DirichletCharacter.changeLevel (dvd_mul_right (Mf i) (Mf j)) (χf i)
          * DirichletCharacter.changeLevel (dvd_mul_left (Mf j) (Mf i))
              ((((χf j) : DirichletCharacter ℂ _).ringHomComp (starRingEnd ℂ) : DirichletCharacter ℂ _)) ≠ 1 := by
      intro i j hij
      apply prodChar_ne_one (hbad i).1 (hbad j).1
      intro hEq
      apply hij
      apply hidx_inj
      calc idx i = ⟨Mf i, χf i⟩ := rfl
        _ = ⟨Mf j, χf j⟩ := hEq
        _ = idx j := rfl
    have hne1 : ∀ i, χf i ≠ 1 := fun i => prim_ne_one (hMf2 i) (hbad i).1
    exact no_thirteen_bad hδc0 hδc40 hν hZ hδcL Mf χf hMf2 hMfZ hne1 hprod ρf
      (fun i => (hρf_prop i).2.2.2.2)
      (fun i => by linarith [(hρf_prop i).1, hσδ])
      (fun i => (hρf_prop i).2.1)
      (fun i => (hρf_prop i).2.2.1)
  omega
theorem censusCount_le_sq (σ ν : ℝ) (K : ℕ) : (∑ d₄ ∈ Finset.Icc 1 (K : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) ≤ K * K := by
  have hstep : ∀ d ∈ Finset.Icc 1 K, ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card ≤ K := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdK : d ≤ K := (Finset.mem_Icc.mp hd).2
    have : NeZero d := ⟨by omega⟩
    have h1 : ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card ≤ (univ : Finset (DirichletCharacter ℂ d)).card := by
      rw [dif_neg (NeZero.ne d)]
      exact Finset.card_filter_le _ _
    have h2 : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      have h3 := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h3]
    have h4 := Nat.totient_le d
    omega
  calc (∑ d₄ ∈ Finset.Icc 1 (K : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) = ∑ d ∈ Finset.Icc 1 K, ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card := rfl
    _ ≤ ∑ _d ∈ Finset.Icc 1 K, K := Finset.sum_le_sum hstep
    _ = (Finset.Icc 1 K).card * K := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ K * K := by
        have h5 : (Finset.Icc 1 K).card ≤ K := by
          rw [Nat.card_Icc]
          omega
        exact Nat.mul_le_mul_right K h5
theorem census_contract (c₂ : ℝ → ℝ) (hc₂ : ∀ ν : ℝ, 1 ≤ ν → (13 : ℝ) ≤ c₂ ν) (hmid : (∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z → 1 - σ < 2/(10 ^ 12 : ℝ) → 1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) → ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ (c₂ : ℝ → ℝ) ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) : Prop)) {σ ν Z : ℝ}
    (hσ : 39/40 ≤ σ) (hσ1 : σ ≤ 1) (hν : 1 ≤ ν) (hZ : 2 ≤ Z) :
    ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ c₂ ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := by
  have hZ1 : (1:ℝ) ≤ Z := by linarith
  have hexp0 : 0 ≤ (10 ^ 12 : ℝ) * (1 - σ) := by
    nlinarith
  have hrpow1 : (1:ℝ) ≤ Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := by
    have h1 : Z ^ (0:ℝ) ≤ Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) :=
      Real.rpow_le_rpow_of_exponent_le hZ1 hexp0
    rwa [Real.rpow_zero] at h1
  have hc2_13 : (13:ℝ) ≤ c₂ ν := hc₂ ν hν
  by_cases hsm : (1 - σ) * Real.log (Z * (ν + 2)) ≤ 1/1000000000
  ·
    have h13 := censusCount_le_of_small hσ hσ1 hν hZ hsm
    have h13' : ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ 13 := by exact_mod_cast h13
    calc ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ 13 := h13'
      _ = 13 * 1 := by ring
      _ ≤ c₂ ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := by
          apply mul_le_mul hc2_13 hrpow1 (by norm_num) (by linarith)
  · push Not at hsm
    by_cases htriv : 2/(10 ^ 12 : ℝ) ≤ 1 - σ
    ·
      have h1 : (∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) ≤ ⌊Z⌋₊ * ⌊Z⌋₊ := censusCount_le_sq σ ν ⌊Z⌋₊
      have hfl : (⌊Z⌋₊:ℝ) ≤ Z := Nat.floor_le (by linarith)
      have hfl0 : (0:ℝ) ≤ (⌊Z⌋₊:ℝ) := Nat.cast_nonneg _
      have h2 : ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ Z * Z := by
        have h3 : ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ (⌊Z⌋₊:ℝ) * (⌊Z⌋₊:ℝ) := by
          exact_mod_cast h1
        nlinarith
      have h4 : Z * Z = Z ^ ((2:ℕ):ℝ) := by
        rw [Real.rpow_natCast]
        ring
      have h5 : Z ^ ((2:ℕ):ℝ) ≤ Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hZ1
        rw [show (((2:ℕ):ℝ)) = 2 from by norm_num]
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10 ^ 12)] at htriv
        linarith
      have h6 : (1:ℝ) ≤ c₂ ν := by linarith
      calc ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ Z * Z := h2
        _ = Z ^ ((2:ℕ):ℝ) := h4
        _ ≤ Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := h5
        _ = 1 * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := by ring
        _ ≤ c₂ ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := by
            apply mul_le_mul_of_nonneg_right h6 (by linarith)
    · push Not at htriv
      exact hmid σ ν Z hσ hσ1 hν hZ htriv hsm
theorem card_badConductors_le (c₂ : ℝ → ℝ) (hc₂ : ∀ ν : ℝ, 1 ≤ ν → (13 : ℝ) ≤ c₂ ν) (hmid : (∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z → 1 - σ < 2/(10 ^ 12 : ℝ) → 1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) → ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ (c₂ : ℝ → ℝ) ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) : Prop)) {σ ν Z : ℝ}
    (hσ : 39/40 ≤ σ) (hσ1 : σ ≤ 1) (hν : 1 ≤ ν) (hZ : 2 ≤ Z)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, 2 ≤ d ∧ (d:ℝ) ≤ Z ∧ ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).Nonempty) :
    (D.card : ℝ) ≤ c₂ ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) := by
  have hsub : D ⊆ Finset.Icc 1 ⌊Z⌋₊ := by
    intro d hd
    obtain ⟨h2, hZd, _⟩ := hD d hd
    rw [Finset.mem_Icc]
    exact ⟨by omega, Nat.le_floor hZd⟩
  have h1 : D.card ≤ (∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) := by
    calc D.card = ∑ _d ∈ D, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ d ∈ D, ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card :=
          Finset.sum_le_sum (fun d hd => Finset.card_pos.mpr (hD d hd).2.2)
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Z⌋₊, ((if h₄ : (d : ℕ) = 0 then ∅ else haveI : NeZero (d : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d : ℕ)))).card :=
          Finset.sum_le_sum_of_subset hsub
      _ = (∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) := rfl
  calc (D.card : ℝ) ≤ ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ c₂ ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) :=
      census_contract c₂ hc₂ hmid hσ hσ1 hν hZ
end
end Census
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
section Series
variable {N : ℕ} [NeZero N]
end Series
end
end Carmichael
end
section
open Finset Polynomial
namespace Carmichael
namespace Turan
noncomputable section
section Construction
variable {N : ℕ}
end Construction
end
end Turan
end Carmichael
namespace Carmichael
namespace Turan
noncomputable section
section Contour
open Metric
end Contour
section Endgame
end Endgame
section Core
open Metric
end Core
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
section Remainder
variable {N : ℕ} [NeZero N]
end Remainder
section Cauchy
end Cauchy
section PoleDeriv
end PoleDeriv
section Representation
variable {N : ℕ} [NeZero N]
end Representation
section FarZeros
variable {N : ℕ} [NeZero N]
end FarZeros
section Diagonal
end Diagonal
section Bridge
variable {N : ℕ} [NeZero N]
end Bridge
section TuranApply
end TuranApply
section Step2
variable {N : ℕ} [NeZero N]
end Step2
section Budgets
end Budgets
section Step3
variable {N : ℕ} [NeZero N]
end Step3
section Tails
end Tails
section Window
variable {q : ℕ}
end Window
section Kernel
end Kernel
section Endgame
end Endgame
section Abel
variable {q : ℕ}
end Abel
section Tail
variable {N : ℕ}
end Tail
section Main
variable {q : ℕ} [NeZero q]
end Main
end
end Carmichael
end
section
namespace Carmichael
namespace MeanValue
open Complex MeasureTheory Finset intervalIntegral Filter
open scoped Real ComplexConjugate FourierTransform Classical
end MeanValue
end Carmichael
end
section
namespace Carmichael
open Finset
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
variable {m z t : ℕ}
end
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega
variable {m z y : ℕ}
end
end Carmichael
end
section
namespace Carmichael
namespace LargeSieve
open Complex MeasureTheory Finset intervalIntegral DirichletCharacter
open scoped Real ComplexConjugate Classical
section CRT
variable {u v : ℕ}
end CRT
end LargeSieve
end Carmichael
end
section
open Complex Finset MeasureTheory Set
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael.CensusMid
section Window
variable {q : ℕ}
end Window
end Carmichael.CensusMid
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
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
end EulerFactors
section DivisorBound
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma LFunction_eq_primitive_mul_prod {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ s
      = DirichletCharacter.LFunction χ.primitiveCharacter s *
          ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inl hχ') (s := s)
  rwa [χ.changeLevel_primitiveCharacter] at h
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
end Carmichael
end
section
namespace Carmichael
open Finset
section PerDivisor
variable {B : ℝ}
end PerDivisor
end Carmichael
end
section
namespace Carmichael.T21
open Complex Finset
section ZeroSets
variable {N : ℕ} [NeZero N]
lemma zeroFinset_eq_filter (χ : DirichletCharacter ℂ N) {σ₀ σ T : ℝ} (h : σ₀ ≤ σ) :
    ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) = (((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ₀ : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => σ ≤ ρ.re) := by
  ext ρ
  simp only [mem_zeroFinset, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨le_trans h h1, h2, h3, h4, h5⟩, h1⟩
  · rintro ⟨⟨_, h2, h3, h4, h5⟩, h1⟩
    exact ⟨h1, h2, h3, h4, h5⟩
lemma zeroFinset_subset_of_le (χ : DirichletCharacter ℂ N) {σ t t' : ℝ} (h : t ≤ t') :
    ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ) ⊆ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t' : ℝ)).toFinset : Finset ℂ) := by
  intro ρ hρ
  rw [mem_zeroFinset] at hρ ⊢
  exact ⟨hρ.1, hρ.2.1, le_trans hρ.2.2.1 h, hρ.2.2.2⟩
lemma zeroCountBox_real (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
      = ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
  push_cast; rfl
lemma zeroCountBox_mono_T (χ : DirichletCharacter ℂ N) {σ t t' : ℝ} (h : t ≤ t') :
    (∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) ≤ (∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t' : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) :=
  Finset.sum_le_sum_of_subset (zeroFinset_subset_of_le χ h)
lemma re_lt_one_of_mem_zeroFinset {χ : DirichletCharacter ℂ N} {σ T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ)) : ρ.re < 1 := by
  rw [mem_zeroFinset] at hρ
  obtain ⟨_, h2, _, h4, h5⟩ := hρ
  rcases lt_or_eq_of_le h2 with h | h
  · exact h
  · exact absurd h5 (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr h4) h.ge)
end ZeroSets
section Lgamma
lemma one_div_telescope {a M : ℕ} (ha : 1 ≤ a) (haM : a ≤ M) :
    (1:ℝ) / a = 1 / M + ∑ n ∈ Finset.Ico a M, 1 / ((n:ℝ) * (n + 1)) := by
  induction M, haM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top hM, ih]
    have hM0 : (0:ℝ) < M := by exact_mod_cast (lt_of_lt_of_le ha hM)
    push_cast
    field_simp
    ring
variable {N : ℕ} [NeZero N]
lemma Lgamma_char (χ : DirichletCharacter ℂ N) {σ T : ℝ} (hT : 1 ≤ T) :
    ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / (1 + |ρ.im|)
      ≤ ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) / T
        + ∑ n ∈ Finset.Ico 1 (⌊T⌋₊ + 1), ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (n : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) / ((n:ℝ) * (n + 1)) := by
  set M : ℕ := ⌊T⌋₊ + 1 with hM
  set F := ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) with hF
  set w : ℂ → ℝ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
    with hw
  have hw0 : ∀ ρ, 0 ≤ w ρ := fun ρ => Nat.cast_nonneg _
  have hT0 : (0:ℝ) < T := by linarith
  have hMT : T ≤ (M:ℝ) := by
    rw [hM]; push_cast
    exact (Nat.lt_floor_add_one T).le
  set a : ℂ → ℕ := fun ρ => ⌊|ρ.im|⌋₊ + 1 with ha
  have ha1 : ∀ ρ, 1 ≤ a ρ := fun ρ => by simp [ha]
  have haM : ∀ ρ ∈ F, a ρ ≤ M := by
    intro ρ hρ
    rw [hF, mem_zeroFinset] at hρ
    simp only [ha, hM]
    have := Nat.floor_le_floor hρ.2.2.1
    omega
  have hpt : ∀ ρ ∈ F, w ρ / (1 + |ρ.im|)
      ≤ w ρ * (1 / M + ∑ n ∈ Finset.Ico (a ρ) M, 1 / ((n:ℝ) * (n + 1))) := by
    intro ρ hρ
    rw [← one_div_telescope (ha1 ρ) (haM ρ hρ)]
    have h1 : (0:ℝ) < 1 + |ρ.im| := by positivity
    have h2 : (a ρ : ℝ) ≤ 1 + |ρ.im| := by
      simp only [ha]; push_cast
      linarith [Nat.floor_le (abs_nonneg ρ.im)]
    have h3 : (0:ℝ) < a ρ := by exact_mod_cast ha1 ρ
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (hw0 ρ)
    exact one_div_le_one_div_of_le h3 h2
  refine le_trans (Finset.sum_le_sum hpt) ?_
  have hsplit : ∑ ρ ∈ F, w ρ * (1 / M + ∑ n ∈ Finset.Ico (a ρ) M, 1 / ((n:ℝ) * (n + 1)))
      = (∑ ρ ∈ F, w ρ) / M
        + ∑ n ∈ Finset.Ico 1 M, (∑ ρ ∈ F.filter (fun ρ => a ρ ≤ n), w ρ) / ((n:ℝ) * (n + 1)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      ring
    · have hIco : ∀ ρ ∈ F, Finset.Ico (a ρ) M = (Finset.Ico 1 M).filter (fun n => a ρ ≤ n) := by
        intro ρ hρ
        ext n
        simp only [Finset.mem_Ico, Finset.mem_filter]
        have := ha1 ρ
        omega
      rw [Finset.sum_congr rfl (fun ρ hρ => by rw [hIco ρ hρ, Finset.sum_filter])]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs <;> ring
  rw [hsplit]
  have hcount : (∑ ρ ∈ F, w ρ) / M ≤ ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) / T := by
    rw [zeroCountBox_real]
    have h0 : 0 ≤ ∑ ρ ∈ F, w ρ := Finset.sum_nonneg fun ρ _ => hw0 ρ
    exact div_le_div_of_nonneg_left h0 hT0 hMT
  refine add_le_add hcount (Finset.sum_le_sum fun n hn => ?_)
  rw [Finset.mem_Ico] at hn
  have hn0 : (0:ℝ) < (n:ℝ) * (n + 1) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn.1
    positivity
  apply div_le_div_of_nonneg_right _ hn0.le
  rw [zeroCountBox_real]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ρ _ _ => hw0 ρ)
  intro ρ hρ
  rw [Finset.mem_filter, hF, mem_zeroFinset] at hρ
  obtain ⟨⟨h1, h2, _, h4, h5⟩, h6⟩ := hρ
  rw [mem_zeroFinset]
  refine ⟨h1, h2, ?_, h4, h5⟩
  have : ⌊|ρ.im|⌋₊ < n := by simp only [ha] at h6; omega
  exact ((Nat.floor_lt (abs_nonneg _)).mp this).le
lemma Lgamma_sum (N : ℕ) [NeZero N] {σ T : ℝ} (hT : 1 ≤ T) :
    ∑ χ : DirichletCharacter ℂ N, ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / (1 + |ρ.im|)
      ≤ (∑ χ : DirichletCharacter ℂ N, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / T
        + ∑ n ∈ Finset.Ico 1 (⌊T⌋₊ + 1),
            (∑ χ : DirichletCharacter ℂ N, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (n : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / ((n:ℝ) * (n + 1)) := by
  refine le_trans (Finset.sum_le_sum fun χ _ => Lgamma_char χ hT) ?_
  rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_comm]
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_div]
end Lgamma
section Fold
lemma rpow_telescope_step {n s : ℝ} (hn : 2 ≤ n) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    s * n ^ (-1 - s) + n ^ (-s) ≤ (n - 1) ^ (-s) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hu : 0 < 1 - 1 / n := by
    rw [sub_pos, div_lt_one hn0]; linarith
  have hfac : n - 1 = n * (1 - 1 / n) := by field_simp
  have hbern : (1 - 1 / n) ^ s ≤ 1 - s * (1 / n) := by
    have := rpow_one_add_le_one_add_mul_self (s := -(1 / n)) (by
      have : 1 / n ≤ 1 := by rw [div_le_one hn0]; linarith
      linarith) hs0.le hs1
    simpa [sub_eq_add_neg, mul_neg] using this
  have hpos : 0 < 1 - s * (1 / n) := by
    have : s * (1 / n) ≤ 1 / 2 := by
      have : 1 / n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
      nlinarith
    linarith
  have hinv : 1 + s / n ≤ (1 - 1 / n) ^ (-s) := by
    rw [Real.rpow_neg hu.le]
    rw [le_inv_comm₀ (by positivity) (Real.rpow_pos_of_pos hu s)]
    refine le_trans hbern ?_
    have hsn : 0 ≤ s / n := by positivity
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    have : s * (1 / n) = s / n := by ring
    rw [this]
    nlinarith
  have hsplit : (n - 1) ^ (-s) = n ^ (-s) * (1 - 1 / n) ^ (-s) := by
    rw [hfac, Real.mul_rpow hn0.le hu.le]
  have hns : n ^ (-1 - s) = n ^ (-s) / n := by
    rw [show -1 - s = -s + (-1 : ℝ) by ring, Real.rpow_add hn0, Real.rpow_neg_one]
    ring
  rw [hsplit, hns]
  have hnsp : 0 < n ^ (-s) := Real.rpow_pos_of_pos hn0 _
  calc s * (n ^ (-s) / n) + n ^ (-s) = n ^ (-s) * (1 + s / n) := by ring
    _ ≤ n ^ (-s) * (1 - 1 / n) ^ (-s) := mul_le_mul_of_nonneg_left hinv hnsp.le
lemma sum_rpow_neg_one_sub_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (M : ℕ) :
    ∑ n ∈ Finset.Ico 2 M, ((n:ℝ)) ^ (-1 - s) ≤ 1 / s := by
  rcases lt_or_ge M 2 with hM | hM
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  have key : ∀ M : ℕ, 2 ≤ M → ∑ n ∈ Finset.Ico 2 M, ((n:ℝ)) ^ (-1 - s)
      ≤ (1 / s) * (1 - ((M:ℝ) - 1) ^ (-s)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num [Real.one_rpow]
    | succ M hM ih =>
      rw [Finset.sum_Ico_succ_top hM]
      have hstep := rpow_telescope_step (n := (M:ℝ)) (by exact_mod_cast hM) hs0 hs1
      push_cast
      have : (M:ℝ) ^ (-1 - s) ≤ (1 / s) * (((M:ℝ) - 1) ^ (-s) - (M:ℝ) ^ (-s)) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs0]
        linarith
      rw [add_sub_cancel_right]
      linarith
  refine le_trans (key M hM) ?_
  have : 0 ≤ ((M:ℝ) - 1) ^ (-s) := Real.rpow_nonneg (by
    have : (2:ℝ) ≤ M := by exact_mod_cast hM
    linarith) _
  have hs' : 0 ≤ 1 / s := by positivity
  nlinarith
theorem fold (d : ℕ) [NeZero d] {σ T C c e L s : ℝ} (hT : 2 ≤ T) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (_hc : 0 ≤ c) (_he : 0 ≤ e) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ha : c * e ≤ 1 - s)
    (hden : ∀ t : ℝ, 2 ≤ t → t ≤ T →
      ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ C * ((d:ℝ) * t ^ c) ^ e * L) :
    ∑ χ : DirichletCharacter ℂ d, ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / (1 + |ρ.im|)
      ≤ C * (d:ℝ) ^ e * L * (2 + 1 / s) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 : (0:ℝ) ≤ d := by linarith
  have hT0 : 0 < T := by linarith
  set B := C * (d:ℝ) ^ e * L with hB
  have hB0 : 0 ≤ B := by positivity
  have hgen : ∀ t : ℝ, 2 ≤ t → t ≤ T →
      ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ B * t ^ (c * e) := by
    intro t ht htT
    refine le_trans (hden t ht htT) (le_of_eq ?_)
    have ht0 : 0 ≤ t := by linarith
    rw [hB, Real.mul_rpow hd0 (Real.rpow_nonneg ht0 _), ← Real.rpow_mul ht0]
    ring
  refine le_trans (Lgamma_sum d (by linarith)) ?_
  have h1 : (∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / T ≤ B := by
    rw [div_le_iff₀ hT0]
    refine le_trans (hgen T hT le_rfl) ?_
    have : T ^ (c * e) ≤ T ^ (1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_left this hB0
  have hM : 1 < ⌊T⌋₊ + 1 := by
    have : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
    omega
  have hsum : ∑ n ∈ Finset.Ico 1 (⌊T⌋₊ + 1),
      (∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (n : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / ((n:ℝ) * (n + 1))
      ≤ B + B * (1 / s) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hM]
    refine add_le_add ?_ ?_
    ·
      have hmono : ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (((1:ℕ) : ℝ) : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
          ≤ ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (2 : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun χ _ => ?_
        exact_mod_cast zeroCountBox_mono_T χ (by norm_num : ((1:ℕ):ℝ) ≤ 2)
      refine le_trans (div_le_div_of_nonneg_right hmono (by positivity)) ?_
      refine le_trans (div_le_div_of_nonneg_right (hgen 2 le_rfl hT) (by positivity)) ?_
      push_cast
      have h2 : (2:ℝ) ^ (c * e) ≤ 2 ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_one] at h2
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    ·
      have hpt : ∀ n ∈ Finset.Ico 2 (⌊T⌋₊ + 1),
          (∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (n : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / ((n:ℝ) * (n + 1))
            ≤ B * ((n:ℝ)) ^ (-1 - s) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn.1
        have hnT : (n:ℝ) ≤ T := by
          have : n ≤ ⌊T⌋₊ := by omega
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hT0.le)
        have hn0 : (0:ℝ) < n := by linarith
        refine le_trans (div_le_div_of_nonneg_right (hgen n hn2 hnT) (by positivity)) ?_
        rw [div_le_iff₀ (by positivity)]
        have hpow : (n:ℝ) ^ (c * e) ≤ (n:ℝ) ^ (-1 - s) * ((n:ℝ) * (n + 1)) := by
          have hnn : (n:ℝ) * (n + 1) ≤ n ^ (2:ℝ) * 2 := by
            rw [Real.rpow_two]; nlinarith
          calc (n:ℝ) ^ (c * e) ≤ (n:ℝ) ^ (1 - s) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) ha
            _ = (n:ℝ) ^ (-1 - s) * (n:ℝ) ^ (2:ℝ) := by
                rw [← Real.rpow_add hn0]; ring_nf
            _ ≤ (n:ℝ) ^ (-1 - s) * ((n:ℝ) * (n + 1)) := by
                apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn0.le _)
                rw [Real.rpow_two]; nlinarith
        calc B * (n:ℝ) ^ (c * e) ≤ B * ((n:ℝ) ^ (-1 - s) * ((n:ℝ) * (n + 1))) :=
              mul_le_mul_of_nonneg_left hpow hB0
          _ = B * (n:ℝ) ^ (-1 - s) * ((n:ℝ) * (n + 1)) := by ring
      refine le_trans (Finset.sum_le_sum hpt) ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_neg_one_sub_le hs0 hs1 _) hB0
  calc _ ≤ B + (B + B * (1 / s)) := add_le_add h1 hsum
    _ = B * (2 + 1 / s) := by ring
end Fold
lemma dpow_le {x d y u v α β : ℝ} (hx : 1 ≤ x) (hd1 : 1 ≤ d) (hdx : d ≤ x ^ u)
    (hy : d * x ^ v ≤ y) (hβ : 0 ≤ β) (hαβ : β ≤ α) :
    d ^ α ≤ x ^ (u * (α - β) - v * β) * y ^ β := by
  have hx0 : 0 < x := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hxv : 0 < x ^ v := Real.rpow_pos_of_pos hx0 v
  have hdy : d ≤ y * x ^ (-v) := by
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ hxv]
    exact hy
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  have h1 : d ^ (α - β) ≤ x ^ (u * (α - β)) := by
    rw [Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow hd0 hdx (by linarith)
  have h2 : d ^ β ≤ y ^ β * x ^ (-v * β) := by
    rw [show -v * β = (-v) * β by ring, Real.rpow_mul hx0.le, ← Real.mul_rpow hy0 (Real.rpow_nonneg hx0.le _)]
    exact Real.rpow_le_rpow hd0 hdy hβ
  calc d ^ α = d ^ (α - β) * d ^ β := by
        rw [← Real.rpow_add (by linarith : 0 < d)]; ring_nf
    _ ≤ x ^ (u * (α - β)) * (y ^ β * x ^ (-v * β)) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hd0 _) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (u * (α - β) - v * β) * y ^ β := by
        rw [show u * (α - β) - v * β = u * (α - β) + (-v * β) by ring, Real.rpow_add hx0]
        ring
lemma grid_bound {ι : Type*} (s : Finset ι) (F : ι → Finset ℂ) (v : ι → ℂ → ℝ)
    (hv : ∀ i ρ, 0 ≤ v i ρ) {y σ₁ σ₂ h : ℝ} (hy : 1 ≤ y) (hh : 0 < h) (M : ℕ)
    (hM : σ₂ ≤ σ₁ + M * h) (B : ℕ → ℝ)
    (hB : ∀ k, k < M →
      ∑ i ∈ s, ∑ ρ ∈ (F i).filter (fun ρ : ℂ => σ₁ + k * h ≤ ρ.re), v i ρ ≤ B k) :
    ∑ i ∈ s, ∑ ρ ∈ (F i).filter (fun ρ : ℂ => σ₁ ≤ ρ.re ∧ ρ.re < σ₂), v i ρ * y ^ ρ.re
      ≤ ∑ k ∈ Finset.range M, y ^ (σ₁ + (k + 1) * h) * B k := by
  classical
  set g : ℂ → ℕ := fun ρ => ⌊(ρ.re - σ₁) / h⌋₊ with hg
  have hmaps : ∀ i, ∀ ρ ∈ (F i).filter (fun ρ : ℂ => σ₁ ≤ ρ.re ∧ ρ.re < σ₂),
      g ρ ∈ Finset.range M := by
    intro i ρ hρ
    rw [Finset.mem_filter] at hρ
    rw [Finset.mem_range, hg]
    apply Nat.floor_lt (by
      apply div_nonneg _ hh.le
      linarith [hρ.2.1]) |>.mpr
    rw [div_lt_iff₀ hh]
    linarith [hρ.2.2]
  have hfib : ∀ i, ∑ ρ ∈ (F i).filter (fun ρ : ℂ => σ₁ ≤ ρ.re ∧ ρ.re < σ₂), v i ρ * y ^ ρ.re
      = ∑ k ∈ Finset.range M,
          ∑ ρ ∈ ((F i).filter (fun ρ : ℂ => σ₁ ≤ ρ.re ∧ ρ.re < σ₂)).filter (fun ρ => g ρ = k),
            v i ρ * y ^ ρ.re := by
    intro i
    rw [Finset.sum_fiberwise_of_maps_to (hmaps i)]
  simp_rw [hfib]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hy0 : 0 < y := by linarith
  have hpt : ∀ i, ∀ ρ ∈ ((F i).filter (fun ρ : ℂ => σ₁ ≤ ρ.re ∧ ρ.re < σ₂)).filter
        (fun ρ => g ρ = k),
      v i ρ * y ^ ρ.re ≤ v i ρ * y ^ (σ₁ + (k + 1) * h) := by
    intro i ρ hρ
    rw [Finset.mem_filter, Finset.mem_filter] at hρ
    apply mul_le_mul_of_nonneg_left _ (hv i ρ)
    apply Real.rpow_le_rpow_of_exponent_le hy
    have h1 : (ρ.re - σ₁) / h < k + 1 := by
      have := Nat.lt_floor_add_one ((ρ.re - σ₁) / h)
      rw [← hρ.2]
      exact this
    rw [div_lt_iff₀ hh] at h1
    linarith
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (hpt i)) ?_
  have hconst : ∑ i ∈ s, ∑ ρ ∈ ((F i).filter (fun ρ : ℂ => σ₁ ≤ ρ.re ∧ ρ.re < σ₂)).filter
        (fun ρ => g ρ = k), v i ρ * y ^ (σ₁ + (k + 1) * h)
      = y ^ (σ₁ + (k + 1) * h) * ∑ i ∈ s, ∑ ρ ∈ ((F i).filter
          (fun ρ : ℂ => σ₁ ≤ ρ.re ∧ ρ.re < σ₂)).filter (fun ρ => g ρ = k), v i ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  rw [hconst]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy0.le _)
  refine le_trans ?_ (hB k hk)
  refine Finset.sum_le_sum fun i _ => ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ρ _ _ => hv i ρ)
  intro ρ hρ
  rw [Finset.mem_filter, Finset.mem_filter] at hρ
  rw [Finset.mem_filter]
  refine ⟨hρ.1.1, ?_⟩
  have h1 : (k:ℝ) ≤ (ρ.re - σ₁) / h := by
    rw [← hρ.2]
    exact Nat.floor_le (by
      apply div_nonneg _ hh.le
      linarith [hρ.1.2.1])
  rw [le_div_iff₀ hh] at h1
  linarith
lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ j ∈ Finset.range M, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [geom_sum_eq hr1.ne, le_div_iff₀ h1r]
  have : 0 ≤ r ^ M := pow_nonneg hr0 M
  have hne : r - 1 ≠ 0 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff_of_neg (by linarith)]
  nlinarith
lemma one_div_one_sub_exp_le : 1 / (1 - Real.exp (-(9 / 200 : ℝ))) ≤ 209 / 9 := by
  have h1 : (9 / 200 : ℝ) + 1 ≤ Real.exp (9 / 200) := Real.add_one_le_exp _
  have h2 : Real.exp (-(9 / 200 : ℝ)) ≤ 1 / (1 + 9 / 200) := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have h3 : 0 < 1 - Real.exp (-(9 / 200 : ℝ)) := by
    have : Real.exp (-(9 / 200 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  rw [div_le_iff₀ h3]
  norm_num at h2 ⊢
  linarith
lemma grid_geom {x y d σ₁ σ₂ : ℝ} (hx : Real.exp 1 ≤ x) (hy1 : 1 ≤ y) (hyx : y ≤ x)
    (hd1 : 1 ≤ d) (hdy : d ^ (9 / 2 : ℝ) ≤ x ^ (-(9 / 200) : ℝ) * y)
    (hσ : σ₁ ≤ σ₂) (hσ2 : σ₂ ≤ 1) :
    ∑ k ∈ Finset.range ⌈(σ₂ - σ₁) * Real.log x⌉₊,
        y ^ (σ₁ + (k + 1) * (1 / Real.log x))
          * d ^ ((9 / 2 : ℝ) * (1 - (σ₁ + k * (1 / Real.log x))))
      ≤ 64 * y * x ^ (-(9 / 200 : ℝ) * (1 - σ₂)) := by
  have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hx1 : 1 ≤ x := le_trans he hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_exp] at this
  have hL0 : 0 < Real.log x := by linarith
  have hy0 : 0 < y := by linarith
  have hd0 : 0 < d := by linarith
  set L := Real.log x with hLdef
  set M := ⌈(σ₂ - σ₁) * L⌉₊ with hMdef
  set r := Real.exp (-(9 / 200 : ℝ)) with hrdef
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set E := x ^ (-(9 / 200 : ℝ) * (1 - σ₂)) with hEdef
  have hE0 : 0 < E := Real.rpow_pos_of_pos hx0 _
  have hyh : y ^ (1 / L) ≤ Real.exp 1 := by
    calc y ^ (1 / L) ≤ x ^ (1 / L) := Real.rpow_le_rpow hy0.le hyx (by positivity)
      _ = Real.exp 1 := by
          rw [Real.rpow_def_of_pos hx0, ← hLdef]
          congr 1
          field_simp
  have hMlt : (M:ℝ) < (σ₂ - σ₁) * L + 1 := Nat.ceil_lt_add_one (by nlinarith)
  have hterm : ∀ k ∈ Finset.range M,
      y ^ (σ₁ + (k + 1) * (1 / L)) * d ^ ((9 / 2 : ℝ) * (1 - (σ₁ + k * (1 / L))))
        ≤ Real.exp 1 * y * E * r ^ (M - 1 - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    set σk := σ₁ + k * (1 / L) with hσk
    have hkM : (k:ℝ) + 1 ≤ M := by exact_mod_cast hk
    have hσkσ₂ : σk < σ₂ := by
      rw [hσk]
      have : (k:ℝ) * (1 / L) < σ₂ - σ₁ := by
        rw [mul_one_div, div_lt_iff₀ hL0]
        linarith
      linarith
    have hσk1 : 0 ≤ 1 - σk := by linarith
    have hsplit : y ^ (σ₁ + (k + 1) * (1 / L)) = y ^ σk * y ^ (1 / L) := by
      rw [← Real.rpow_add hy0, hσk]; ring_nf
    have hdk : d ^ ((9 / 2 : ℝ) * (1 - σk))
        ≤ x ^ (-(9 / 200 : ℝ) * (1 - σk)) * y ^ (1 - σk) := by
      rw [Real.rpow_mul hd0.le, Real.rpow_mul hx0.le, ← Real.mul_rpow (Real.rpow_nonneg hx0.le _) hy0.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hd0.le _) hdy hσk1
    have hxk : x ^ (-(9 / 200 : ℝ) * (1 - σk)) ≤ E * r ^ (M - 1 - k) := by
      have hsplit2 : x ^ (-(9 / 200 : ℝ) * (1 - σk))
          = E * x ^ (-(9 / 200 : ℝ) * (σ₂ - σk)) := by
        rw [hEdef, ← Real.rpow_add hx0]; ring_nf
      rw [hsplit2]
      apply mul_le_mul_of_nonneg_left _ hE0.le
      rw [Real.rpow_def_of_pos hx0, ← hLdef, hrdef, ← Real.exp_nat_mul, Real.exp_le_exp]
      have hcast : ((M - 1 - k : ℕ) : ℝ) = (M:ℝ) - 1 - k := by
        have : k + 1 ≤ M := hk
        push_cast [Nat.cast_sub (by omega : k ≤ M - 1), Nat.cast_sub (by omega : 1 ≤ M)]
        ring
      rw [hcast]
      have : (σ₂ - σk) * L ≥ (M:ℝ) - 1 - k := by
        rw [hσk]
        have : (k:ℝ) * (1 / L) * L = k := by field_simp
        nlinarith
      nlinarith
    calc y ^ (σ₁ + (k + 1) * (1 / L)) * d ^ ((9 / 2 : ℝ) * (1 - σk))
        = y ^ σk * y ^ (1 / L) * d ^ ((9 / 2 : ℝ) * (1 - σk)) := by rw [hsplit]
      _ ≤ y ^ σk * Real.exp 1 * (x ^ (-(9 / 200 : ℝ) * (1 - σk)) * y ^ (1 - σk)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hyh (Real.rpow_nonneg hy0.le _)) hdk
            (Real.rpow_nonneg hd0.le _) (by positivity)
      _ = Real.exp 1 * y * x ^ (-(9 / 200 : ℝ) * (1 - σk)) := by
          have : y ^ σk * y ^ (1 - σk) = y := by
            rw [← Real.rpow_add hy0]; simp
          calc y ^ σk * Real.exp 1 * (x ^ (-(9 / 200 : ℝ) * (1 - σk)) * y ^ (1 - σk))
              = Real.exp 1 * (y ^ σk * y ^ (1 - σk)) * x ^ (-(9 / 200 : ℝ) * (1 - σk)) := by
                ring
            _ = _ := by rw [this]
      _ ≤ Real.exp 1 * y * (E * r ^ (M - 1 - k)) := by
          apply mul_le_mul_of_nonneg_left hxk (by positivity)
      _ = Real.exp 1 * y * E * r ^ (M - 1 - k) := by ring
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum, Finset.sum_range_reflect (fun j => r ^ j) M]
  have hgeom := sum_geom_le hr0 hr1 M
  have hexp : Real.exp 1 ≤ 2.72 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have h209 := one_div_one_sub_exp_le
  rw [← hrdef] at h209
  have hyE : 0 ≤ y * E := by positivity
  calc Real.exp 1 * y * E * ∑ j ∈ Finset.range M, r ^ j
      ≤ Real.exp 1 * y * E * (1 / (1 - r)) := by
        apply mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 2.72 * y * E * (209 / 9) := by
        have h1 : Real.exp 1 * y * E * (1 / (1 - r)) = (Real.exp 1 * (1 / (1 - r))) * (y * E) := by
          ring
        have h2 : 2.72 * y * E * (209 / 9) = (2.72 * (209 / 9)) * (y * E) := by ring
        rw [h1, h2]
        apply mul_le_mul_of_nonneg_right _ hyE
        have h0 : 0 ≤ 1 / (1 - r) := by
          apply div_nonneg zero_le_one; linarith
        calc Real.exp 1 * (1 / (1 - r)) ≤ 2.72 * (1 / (1 - r)) :=
              mul_le_mul_of_nonneg_right hexp h0
          _ ≤ 2.72 * (209 / 9) := mul_le_mul_of_nonneg_left h209 (by norm_num)
    _ ≤ 64 * y * E := by nlinarith
lemma sum_inv_succ_le_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ico 1 M, 1 / ((n:ℝ) + 1) ≤ Real.log M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top hM]
    have hM0 : (0:ℝ) < M := by exact_mod_cast hM
    have hstep : 1 / ((M:ℝ) + 1) ≤ Real.log ((M:ℝ) + 1) - Real.log M := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < M / (M + 1) by positivity)
      rw [Real.log_div hM0.ne' (by positivity)] at h
      have : (M:ℝ) / (M + 1) - 1 = -(1 / ((M:ℝ) + 1)) := by field_simp; ring
      linarith
    push_cast
    linarith
section Zones
lemma wt_nonneg {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (ρ : ℂ) : 0 ≤ ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) := by
  try beta_reduce; positivity
lemma zeroSumTotal_split (d : ℕ) [NeZero d] (T y : ℝ) {σa σb σc : ℝ}
    (_h1 : 1/2 ≤ σa) (h2 : σa ≤ σb) (h3 : σb ≤ σc) (_h4 : σc ≤ 1) :
    (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ)
      = (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((1/2) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (σa : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) + (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (σa : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (σb : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) + (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (σb : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (σc : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ)
        + (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (σc : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (1 : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) := by
  try beta_reduce
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  set F := ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ) with hF
  set f : ℂ → ℝ := fun ρ => ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) * y ^ ρ.re with hf
  have key : ∀ ρ ∈ F, f ρ
      = (if 1/2 ≤ ρ.re ∧ ρ.re < σa then f ρ else 0)
        + (if σa ≤ ρ.re ∧ ρ.re < σb then f ρ else 0)
        + (if σb ≤ ρ.re ∧ ρ.re < σc then f ρ else 0)
        + (if σc ≤ ρ.re ∧ ρ.re < 1 then f ρ else 0) := by
    intro ρ hρ
    have hlo : 1/2 ≤ ρ.re := (mem_zeroFinset.mp hρ).1
    have hhi : ρ.re < 1 := re_lt_one_of_mem_zeroFinset hρ
    by_cases ha : ρ.re < σa
    · rw [if_pos ⟨hlo, ha⟩, if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]
      ring
    · by_cases hb : ρ.re < σb
      · rw [if_neg (fun h => ha h.2), if_pos ⟨not_lt.mp ha, hb⟩,
          if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1])]
        ring
      · by_cases hc : ρ.re < σc
        · rw [if_neg (fun h => ha h.2), if_neg (fun h => hb h.2),
            if_pos ⟨not_lt.mp hb, hc⟩, if_neg (fun h => by linarith [h.1])]
          ring
        · rw [if_neg (fun h => ha h.2), if_neg (fun h => hb h.2), if_neg (fun h => hc h.2), if_pos ⟨not_lt.mp hc, hhi⟩]
          ring
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key
lemma log_d_T_le {x d : ℝ} (hx : 2 ≤ x) (hd1 : 1 ≤ d) (hd : d ≤ x ^ (191/900 : ℝ)) :
    Real.log (d * (x ^ 3 + 2)) ≤ 5 * Real.log x := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hdx : d ≤ x := le_trans hd (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hT : x ^ 3 + 2 ≤ x ^ 4 := by
    have h8 : (8:ℝ) ≤ x ^ 3 := by
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have h2x : 2 * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hx (by positivity)
    nlinarith
  calc Real.log (d * (x ^ 3 + 2)) ≤ Real.log (x * x ^ 4) := by
        apply Real.log_le_log (by positivity)
        apply mul_le_mul hdx hT (by positivity) hx0.le
    _ = 5 * Real.log x := by
        rw [Real.log_mul hx0.ne' (by positivity), Real.log_pow]; push_cast; ring
lemma one_le_log_of_exp_le {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  have := Real.log_le_log (Real.exp_pos 1) hx
  rwa [Real.log_exp] at this
lemma d_ninehalf_le {x d y : ℝ} (hx : 1 ≤ x) (hd1 : 1 ≤ d) (hd : d ≤ x ^ (191/900 : ℝ))
    (hy : d * x ^ (709/900 : ℝ) ≤ y) :
    d ^ (9/2 : ℝ) ≤ x ^ (-(9/200) : ℝ) * y := by
  have := dpow_le hx hd1 hd hy (β := 1) (α := 9/2) zero_le_one (by norm_num)
  rw [Real.rpow_one] at this
  convert this using 3
  norm_num
theorem zoneI_le (d : ℕ) [NeZero d] {x y ε : ℝ} (hx : Real.exp 1 ≤ x) (hx2 : 2 ≤ x)
    (hd : (d:ℝ) ≤ x ^ (191/900 : ℝ)) (hy : (d:ℝ) * x ^ (709/900 : ℝ) ≤ y)
    (hxI : 756000 * Real.log x ^ 2 ≤ ε * x ^ (7/900 : ℝ)) :
    (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((x ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((1/2) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < ((39/50) : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ ε * y / 27 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_exp_le hx
  have hL0 : 0 < Real.log x := by linarith
  have hxp : (1:ℝ) ≤ x ^ (709/900 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0:ℝ) ≤ 709/900)
    rwa [Real.rpow_zero] at this
  have hy1 : 1 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hT2 : (2:ℝ) ≤ x ^ 3 := by nlinarith [pow_pos hx0 2]
  have hT0 : (0:ℝ) < x ^ 3 := by positivity
  set L := Real.log x with hLdef
  set T := x ^ 3 with hTdef
  set Λ := Real.log ((d:ℝ) * (T + 2)) with hΛ
  have hΛ5 : Λ ≤ 5 * L := log_d_T_le hx2 hd1 hd
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by nlinarith)
  have h1 : (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((1/2) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < ((39/50) : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ)
      ≤ y ^ (39/50 : ℝ) * ∑ χ : DirichletCharacter ℂ d, ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) := by
    try beta_reduce
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [Finset.mul_sum]
    calc ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => 1/2 ≤ ρ.re ∧ ρ.re < 39/50),
          ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) * y ^ ρ.re
        ≤ ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => 1/2 ≤ ρ.re ∧ ρ.re < 39/50),
          y ^ (39/50 : ℝ) * ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [Finset.mem_filter] at hρ
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_right _ (wt_nonneg χ ρ)
          exact Real.rpow_le_rpow_of_exponent_le hy1 hρ.2.2.le
      _ ≤ ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), y ^ (39/50 : ℝ) * ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ρ _ _ => mul_nonneg (Real.rpow_nonneg hy0.le _) (wt_nonneg χ ρ))
  have hcrude : ∀ t : ℝ, 1 ≤ t → t ≤ T →
      ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ 1120 * t * d * Λ := by
    intro t ht htT
    refine le_trans (sum_zeroCountBox_le d ht) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : ∑ χ : DirichletCharacter ℂ d, ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ)
      ≤ 1120 * d * Λ * (1 + Real.log (⌊T⌋₊ + 1 : ℕ)) := by
    refine le_trans (Lgamma_sum d (by linarith)) ?_
    have hA : (∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / T
        ≤ 1120 * d * Λ := by
      rw [div_le_iff₀ hT0]
      refine le_trans (hcrude T (by linarith) le_rfl) (le_of_eq (by ring))
    have hB : ∑ n ∈ Finset.Ico 1 (⌊T⌋₊ + 1),
        (∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (n : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / ((n:ℝ) * (n + 1))
        ≤ 1120 * d * Λ * Real.log (⌊T⌋₊ + 1 : ℕ) := by
      have hpt : ∀ n ∈ Finset.Ico 1 (⌊T⌋₊ + 1),
          (∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (((1/2) : ℝ) : ℝ) (n : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)) / ((n:ℝ) * (n + 1))
            ≤ 1120 * d * Λ * (1 / ((n:ℝ) + 1)) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn.1
        have hnT : (n:ℝ) ≤ T := by
          have : n ≤ ⌊T⌋₊ := by omega
          exact le_trans (by exact_mod_cast this) (Nat.floor_le hT0.le)
        rw [div_le_iff₀ (by positivity)]
        refine le_trans (hcrude n hn1 hnT) (le_of_eq ?_)
        field_simp
      refine le_trans (Finset.sum_le_sum hpt) ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left (sum_inv_succ_le_log _ (by omega)) (by positivity)
    linarith
  have hlogT : Real.log (⌊T⌋₊ + 1 : ℕ) ≤ 4 * L := by
    have h1' : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ x ^ 4 := by
      push_cast
      have := Nat.floor_le hT0.le
      nlinarith [pow_pos hx0 3]
    calc Real.log (⌊T⌋₊ + 1 : ℕ) ≤ Real.log (x ^ 4) :=
          Real.log_le_log (by positivity) h1'
      _ = 4 * L := by rw [Real.log_pow]; push_cast; ring
  have h3 : ∑ χ : DirichletCharacter ℂ d, ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ)
      ≤ 28000 * d * L ^ 2 := by
    refine le_trans h2 ?_
    have hbr : 1 + Real.log (⌊T⌋₊ + 1 : ℕ) ≤ 5 * L := by linarith
    calc 1120 * d * Λ * (1 + Real.log (⌊T⌋₊ + 1 : ℕ))
        ≤ 1120 * d * (5 * L) * (5 * L) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hΛ5 (by positivity)) hbr
            (by positivity) (by positivity)
      _ = 28000 * d * L ^ 2 := by ring
  have hlev : (d:ℝ) ≤ x ^ (-(7/900) : ℝ) * y ^ (11/50 : ℝ) := by
    have := dpow_le hx1 hd1 hd hy (β := 11/50) (α := 1) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at this
    convert this using 3
    norm_num
  have hkey : 756000 * d * L ^ 2 ≤ ε * y ^ (11/50 : ℝ) := by
    have hxneg : x ^ (-(7/900) : ℝ) = 1 / x ^ (7/900 : ℝ) := by
      rw [Real.rpow_neg hx0.le, one_div]
    have hx7 : 0 < x ^ (7/900 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hy11 : 0 ≤ y ^ (11/50 : ℝ) := Real.rpow_nonneg hy0.le _
    calc 756000 * d * L ^ 2 = 756000 * L ^ 2 * d := by ring
      _ ≤ 756000 * L ^ 2 * (x ^ (-(7/900) : ℝ) * y ^ (11/50 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlev (by positivity)
      _ = (756000 * L ^ 2 / x ^ (7/900 : ℝ)) * y ^ (11/50 : ℝ) := by
          rw [hxneg]; ring
      _ ≤ ε * y ^ (11/50 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hy11
          rw [div_le_iff₀ hx7]
          exact hxI
  have hysplit : y = y ^ (39/50 : ℝ) * y ^ (11/50 : ℝ) := by
    rw [← Real.rpow_add hy0]; norm_num
  calc (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((1/2) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < ((39/50) : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ)
      ≤ y ^ (39/50 : ℝ) * (28000 * d * L ^ 2) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hy0.le _))
    _ ≤ y ^ (39/50 : ℝ) * (ε * y ^ (11/50 : ℝ) / 27) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy0.le _)
        linarith
    _ = ε * y / 27 := by
        conv_rhs => rw [hysplit]
        ring
lemma sigmaStar_le_one {K : ℕ} {x : ℝ} (hx : Real.exp 1 ≤ x) : (1 - 50 * (((K : ℕ):ℝ) + 2) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) : ℝ) ≤ 1 := by
  try beta_reduce
  have hL := one_le_log_of_exp_le hx
  have : 0 ≤ 50 * ((K:ℝ) + 2) * Real.log (Real.log x) / Real.log x := by
    have := Real.log_nonneg hL
    positivity
  linarith
theorem zoneII_le (d : ℕ) [NeZero d] {x y ε CH P c₀ : ℝ} {K : ℕ}
    (hCH : 1 ≤ CH) (hP0 : 0 ≤ P) (hP : P ≤ 7/2) (hc₀ : 1 ≤ c₀) (hc₀' : c₀ ≤ 5/4)
    (hlog : ∀ (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K)
    (hx : Real.exp 1 ≤ x) (hx2 : 2 ≤ x) (hd : (d:ℝ) ≤ x ^ (191/900 : ℝ))
    (hy : (d:ℝ) * x ^ (709/900 : ℝ) ≤ y) (hyx : y ≤ x)
    (hσ : 39/50 ≤ (1 - 50 * (((K : ℕ):ℝ) + 2) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) : ℝ))
    (hxII : 50112 * 5 ^ K * CH ≤ ε * Real.log x ^ (9/2 : ℝ)) :
    (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((x ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((39/50) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (((1 - 50 * (((K : ℕ):ℝ) + 2) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) : ℝ)) : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ ε * y / 27 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 : (0:ℝ) < d := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_exp_le hx
  have hL0 : 0 < Real.log x := by linarith
  have hlogL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  have hxp : (1:ℝ) ≤ x ^ (709/900 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0:ℝ) ≤ 709/900)
    rwa [Real.rpow_zero] at this
  have hy1 : 1 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hT2 : (2:ℝ) ≤ x ^ 3 := by nlinarith [pow_pos hx0 2]
  have hT0 : (0:ℝ) < x ^ 3 := by positivity
  have hσs1 : (1 - 50 * (((K : ℕ):ℝ) + 2) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) : ℝ) ≤ 1 := sigmaStar_le_one hx
  set L := Real.log x with hLdef
  set T := x ^ 3 with hTdef
  set σs := (1 - 50 * (((K : ℕ):ℝ) + 2) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) : ℝ) with hσs
  set h : ℝ := 1 / L with hh
  have hh0 : 0 < h := by positivity
  set M : ℕ := ⌈(σs - 39/50) * L⌉₊ with hM
  set Lg : ℝ := (5 * L) ^ K with hLg
  have hLg0 : 0 ≤ Lg := by positivity
  have hΛ : ∀ t : ℝ, 2 ≤ t → t ≤ T → Real.log ((d:ℝ) * (t + 2)) ^ K ≤ Lg := by
    intro t ht htT
    apply pow_le_pow_left₀ (Real.log_nonneg (by nlinarith))
    calc Real.log ((d:ℝ) * (t + 2)) ≤ Real.log ((d:ℝ) * (T + 2)) := by
          apply Real.log_le_log (by positivity)
          apply mul_le_mul_of_nonneg_left (by linarith) hd0.le
      _ ≤ 5 * L := log_d_T_le hx2 hd1 hd
  have hB : ∀ k : ℕ, k < M →
      ∑ χ : DirichletCharacter ℂ d,
        ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => 39/50 + k * h ≤ ρ.re), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ)
      ≤ 29 * CH * Lg * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h))) := by
    intro k hk
    have hkM : (k:ℝ) + 1 ≤ M := by exact_mod_cast hk
    have hMlt : (M:ℝ) < (σs - 39/50) * L + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have hσk1 : 39/50 + k * h < σs := by
      have : (k:ℝ) * h < σs - 39/50 := by
        rw [hh, mul_one_div, div_lt_iff₀ hL0]; linarith
      linarith
    have hσk0 : 39/50 ≤ 39/50 + k * h := by
      have : 0 ≤ (k:ℝ) * h := by positivity
      linarith
    have hσk2 : 39/50 + k * h ≤ 1 := by linarith
    have h11 : 1 - (39/50 + k * h) ≤ 11/50 := by linarith
    have h1σ : 0 ≤ 1 - (39/50 + k * h) := by linarith
    have hrw : ∀ χ : DirichletCharacter ℂ d,
        (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => 39/50 + k * h ≤ ρ.re)
          = ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((39/50 + k * h) : ℝ) (T : ℝ)).toFinset : Finset ℂ) :=
      fun χ => (zeroFinset_eq_filter χ (by linarith)).symm
    simp_rw [hrw]
    have he1 : P * (1 - (39/50 + k * h)) ≤ 77/100 := by
      calc P * (1 - (39/50 + k * h)) ≤ (7/2) * (11/50) :=
            mul_le_mul hP h11 h1σ (by norm_num)
        _ = 77/100 := by norm_num
    have ha : c₀ * (P * (1 - (39/50 + k * h))) ≤ 1 - 3/80 := by
      calc c₀ * (P * (1 - (39/50 + k * h))) ≤ (5/4) * (77/100) :=
            mul_le_mul hc₀' he1 (by positivity) (by norm_num)
        _ = 1 - 3/80 := by norm_num
    have hfold := fold d (σ := 39/50 + k * h) (T := T) (C := CH) (c := c₀)
      (e := P * (1 - (39/50 + k * h))) (L := Lg) (s := 3/80) hT2 (by linarith) hLg0
      (by linarith) (by positivity) (by norm_num) (by norm_num) ha
      (fun t ht htT => le_trans (hlog t _ ht hσk0 hσk2)
        (mul_le_mul_of_nonneg_left (hΛ t ht htT) (by positivity)))
    refine le_trans hfold ?_
    have hdpow : (d:ℝ) ^ (P * (1 - (39/50 + k * h)))
        ≤ (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h))) := by
      apply Real.rpow_le_rpow_of_exponent_le hd1
      apply mul_le_mul_of_nonneg_right _ h1σ
      linarith
    have hdp0 : 0 ≤ (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h))) := Real.rpow_nonneg hd0.le _
    calc CH * (d:ℝ) ^ (P * (1 - (39/50 + k * h))) * Lg * (2 + 1 / (3/80))
        ≤ CH * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h))) * Lg * 29 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdpow (by linarith)) hLg0) (by norm_num)
            (by norm_num) (by positivity)
      _ = 29 * CH * Lg * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h))) := by ring
  have hMh : σs ≤ 39/50 + M * h := by
    have : (σs - 39/50) * L ≤ M := Nat.le_ceil _
    have : σs - 39/50 ≤ M * h := by
      rw [hh, mul_one_div, le_div_iff₀ hL0]; linarith
    linarith
  have hgrid := grid_bound (Finset.univ : Finset (DirichletCharacter ℂ d))
    (fun χ => ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)) (fun χ ρ => ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ)) (fun χ ρ => wt_nonneg χ ρ)
    hy1 hh0 M hMh
    (fun k => 29 * CH * Lg * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h)))) hB
  have hgeom := grid_geom (d := (d:ℝ)) hx hy1 hyx hd1 (d_ninehalf_le hx1 hd1 hd hy) hσ hσs1
  have hzone : (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((39/50) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (σs : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ)
      ≤ 29 * CH * Lg * (64 * y * x ^ (-(9/200 : ℝ) * (1 - σs))) := by
    refine le_trans hgrid ?_
    rw [← hM] at hgeom
    have : ∑ k ∈ Finset.range M, y ^ (39/50 + (k + 1) * h)
        * (29 * CH * Lg * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h))))
        = 29 * CH * Lg * ∑ k ∈ Finset.range M, y ^ (39/50 + (k + 1) * h)
            * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (39/50 + k * h))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hxσ : x ^ (-(9/200 : ℝ) * (1 - σs)) = L ^ (-(9/4 : ℝ) * ((K:ℝ) + 2)) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hL0, ← hLdef]
    congr 1
    rw [hσs, ← hLdef]
    field_simp
    ring
  have hLgL : Lg * L ^ (-(9/4 : ℝ) * ((K:ℝ) + 2)) ≤ 5 ^ K * L ^ (-(9/2 : ℝ)) := by
    rw [hLg, mul_pow, ← Real.rpow_natCast L K, mul_assoc, ← Real.rpow_add hL0]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hL
    have : (0:ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have hLneg : L ^ (-(9/2 : ℝ)) = 1 / L ^ (9/2 : ℝ) := by
    rw [Real.rpow_neg hL0.le, one_div]
  have hL92 : 0 < L ^ (9/2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  calc (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((39/50) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (σs : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ)
      ≤ 29 * CH * Lg * (64 * y * x ^ (-(9/200 : ℝ) * (1 - σs))) := hzone
    _ = 1856 * CH * y * (Lg * L ^ (-(9/4 : ℝ) * ((K:ℝ) + 2))) := by rw [hxσ]; ring
    _ ≤ 1856 * CH * y * (5 ^ K * L ^ (-(9/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hLgL (by positivity)
    _ = (1856 * 5 ^ K * CH / L ^ (9/2 : ℝ)) * y := by rw [hLneg]; ring
    _ ≤ (ε / 27) * y := by
        apply mul_le_mul_of_nonneg_right _ hy0.le
        rw [div_le_iff₀ hL92]
        linarith
    _ = ε * y / 27 := by ring
theorem zoneIII_le (d : ℕ) [NeZero d] {x y γ₂ c₀' ρ σ₁ : ℝ}
    (hγ : 1 ≤ γ₂) (hc : 1 ≤ c₀')
    (hlf : ∀ (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
        ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ)))
    (hx : Real.exp 1 ≤ x) (hd : (d:ℝ) ≤ x ^ (191/900 : ℝ))
    (hy : (d:ℝ) * x ^ (709/900 : ℝ) ≤ y) (hyx : y ≤ x)
    (hρ : 0 < ρ) (hσ1 : 9/10 ≤ σ₁) (hστ : σ₁ ≤ 1 - ρ / Real.log x)
    (hfold : c₀' * ((9/2 : ℝ) * (1 - σ₁)) ≤ 1/2) :
    (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((x ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (σ₁ : ℝ) ≤ ρ₅.re ∧ ρ₅.re < ((1 - ρ / Real.log x) : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ 256 * γ₂ * y * Real.exp (-(9/200) * ρ) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 : (0:ℝ) < d := by linarith
  have hx2 : 2 ≤ x := by have := Real.exp_one_gt_d9; linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_exp_le hx
  have hL0 : 0 < Real.log x := by linarith
  have hxp : (1:ℝ) ≤ x ^ (709/900 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0:ℝ) ≤ 709/900)
    rwa [Real.rpow_zero] at this
  have hy1 : 1 ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hT2 : (2:ℝ) ≤ x ^ 3 := by nlinarith [pow_pos hx0 2]
  set L := Real.log x with hLdef
  set T := x ^ 3 with hTdef
  set τ := 1 - ρ / L with hτ
  have hτ1 : τ ≤ 1 := by
    have : 0 ≤ ρ / L := by positivity
    linarith
  set h : ℝ := 1 / L with hh
  have hh0 : 0 < h := by positivity
  set M : ℕ := ⌈(τ - σ₁) * L⌉₊ with hM
  have hB : ∀ k : ℕ, k < M →
      ∑ χ : DirichletCharacter ℂ d,
        ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => σ₁ + k * h ≤ ρ.re), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ)
      ≤ 4 * γ₂ * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (σ₁ + k * h))) := by
    intro k hk
    have hkM : (k:ℝ) + 1 ≤ M := by exact_mod_cast hk
    have hMlt : (M:ℝ) < (τ - σ₁) * L + 1 := Nat.ceil_lt_add_one (by nlinarith)
    have hσk1 : σ₁ + k * h < τ := by
      have : (k:ℝ) * h < τ - σ₁ := by
        rw [hh, mul_one_div, div_lt_iff₀ hL0]; linarith
      linarith
    have hσk0 : σ₁ ≤ σ₁ + k * h := by
      have : 0 ≤ (k:ℝ) * h := by positivity
      linarith
    have hσk2 : σ₁ + k * h ≤ 1 := by linarith
    have h1σ : 0 ≤ 1 - (σ₁ + k * h) := by linarith
    have hrw : ∀ χ : DirichletCharacter ℂ d,
        (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => σ₁ + k * h ≤ ρ.re)
          = ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((σ₁ + k * h) : ℝ) (T : ℝ)).toFinset : Finset ℂ) :=
      fun χ => (zeroFinset_eq_filter χ (by linarith)).symm
    simp_rw [hrw]
    have ha : c₀' * ((9/2 : ℝ) * (1 - (σ₁ + k * h))) ≤ 1 - 1/2 := by
      refine le_trans ?_ (hfold.trans (by norm_num))
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith
    have hfold' := fold d (σ := σ₁ + k * h) (T := T) (C := γ₂) (c := c₀')
      (e := (9/2 : ℝ) * (1 - (σ₁ + k * h))) (L := 1) (s := 1/2) hT2 (by linarith) zero_le_one
      (by linarith) (by positivity) (by norm_num) (by norm_num) ha
      (fun t ht htT => by
        rw [mul_one]
        exact hlf t _ ht (by linarith) hσk2)
    refine le_trans hfold' (le_of_eq ?_)
    norm_num
    ring
  have hMh : τ ≤ σ₁ + M * h := by
    have : (τ - σ₁) * L ≤ M := Nat.le_ceil _
    have : τ - σ₁ ≤ M * h := by
      rw [hh, mul_one_div, le_div_iff₀ hL0]; linarith
    linarith
  have hgrid := grid_bound (Finset.univ : Finset (DirichletCharacter ℂ d))
    (fun χ => ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)) (fun χ ρ => ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ)) (fun χ ρ => wt_nonneg χ ρ)
    hy1 hh0 M hMh
    (fun k => 4 * γ₂ * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (σ₁ + k * h)))) hB
  have hgeom := grid_geom (d := (d:ℝ)) hx hy1 hyx hd1 (d_ninehalf_le hx1 hd1 hd hy) hστ hτ1
  rw [← hM] at hgeom
  have hzone : (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (σ₁ : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (τ : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ 4 * γ₂ * (64 * y * x ^ (-(9/200 : ℝ) * (1 - τ))) := by
    refine le_trans hgrid ?_
    have : ∑ k ∈ Finset.range M, y ^ (σ₁ + (k + 1) * h)
        * (4 * γ₂ * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (σ₁ + k * h))))
        = 4 * γ₂ * ∑ k ∈ Finset.range M, y ^ (σ₁ + (k + 1) * h)
            * (d:ℝ) ^ ((9/2 : ℝ) * (1 - (σ₁ + k * h))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hxτ : x ^ (-(9/200 : ℝ) * (1 - τ)) = Real.exp (-(9/200) * ρ) := by
    rw [Real.rpow_def_of_pos hx0, ← hLdef]
    congr 1
    rw [hτ]
    field_simp
    ring
  rw [hxτ] at hzone
  linarith
theorem zoneIV_le (d : ℕ) [NeZero d] {x y γ₂ c₀' ρ ν : ℝ}
    (hγ : 1 ≤ γ₂) (_hc : 1 ≤ c₀') (hc2 : c₀' ≤ 2)
    (hlf : ∀ (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ)
        ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ)))
    (hx : Real.exp 1 ≤ x) (hd : (d:ℝ) ≤ x ^ (191/900 : ℝ)) (hy1 : 1 ≤ y)
    (hρ : 0 < ρ) (hν : 0 < ν) (hxρ : 10 * ρ ≤ Real.log x)
    (hempty : ∀ χ : DirichletCharacter ℂ d, ∀ ζ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) ((x ^ 3) : ℝ)).toFinset : Finset ℂ),
      1 - ρ / Real.log x ≤ ζ.re → |ζ.im| ≤ ν → False) :
    (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((x ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => ((1 - ρ / Real.log x) : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (1 : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ γ₂ * Real.exp (28 * ρ) * y / ν := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 : (0:ℝ) < d := by linarith
  have hx2 : 2 ≤ x := by have := Real.exp_one_gt_d9; linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_exp_le hx
  have hL0 : 0 < Real.log x := by linarith
  have hy0 : 0 < y := by linarith
  have hT2 : (2:ℝ) ≤ x ^ 3 := by nlinarith [pow_pos hx0 2]
  set L := Real.log x with hLdef
  set T := x ^ 3 with hTdef
  set τ := 1 - ρ / L with hτ
  have hτ9 : 9/10 ≤ τ := by
    rw [hτ]
    have : ρ / L ≤ 1/10 := by
      rw [div_le_iff₀ hL0]; linarith
    linarith
  have hτ1 : τ ≤ 1 := by
    have : 0 ≤ ρ / L := by positivity
    linarith
  have hpt : ∀ χ : DirichletCharacter ℂ d,
      ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => τ ≤ ρ.re ∧ ρ.re < 1), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) * y ^ ρ.re
        ≤ (y / ν) * ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (τ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) := by
    intro χ
    rw [zeroCountBox_real, Finset.mul_sum]
    calc ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => τ ≤ ρ.re ∧ ρ.re < 1),
          ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) * y ^ ρ.re
        ≤ ∑ ρ ∈ (((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ : ℂ => τ ≤ ρ.re ∧ ρ.re < 1),
          (y / ν) * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          refine Finset.sum_le_sum fun ζ hζ => ?_
          rw [Finset.mem_filter] at hζ
          have hbig : ν < |ζ.im| := by
            by_contra hcon
            exact hempty χ ζ hζ.1 hζ.2.1 (not_lt.mp hcon)
          have hw : ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ζ : ℂ) : ℝ) / (1 + |(ζ : ℂ).im|) : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ζ : ℝ) / ν := by
            try beta_reduce
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hν
            linarith
          have hyr : y ^ ζ.re ≤ y := by
            have := Real.rpow_le_rpow_of_exponent_le hy1 hζ.2.2.le
            rwa [Real.rpow_one] at this
          calc ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ζ : ℂ) : ℝ) / (1 + |(ζ : ℂ).im|) : ℝ) * y ^ ζ.re
              ≤ ((analyticOrderNatAt (DirichletCharacter.LFunction χ) ζ : ℝ) / ν) * y :=
                mul_le_mul hw hyr (Real.rpow_nonneg hy0.le _) (by positivity)
            _ = (y / ν) * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ζ : ℝ) := by ring
      _ ≤ ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (τ : ℝ) (T : ℝ)).toFinset : Finset ℂ),
          (y / ν) * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ζ hζ
            rw [Finset.mem_filter, mem_zeroFinset] at hζ
            rw [mem_zeroFinset]
            exact ⟨hζ.2.1, hζ.1.2.1, hζ.1.2.2.1, hζ.1.2.2.2⟩
          · intro ζ _ _
            positivity
  have h1 : (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (τ : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (1 : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ (y / ν) * ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (τ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) := by
    try beta_reduce
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun χ _ => hpt χ
  have h2 : ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (τ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ γ₂ * Real.exp (28 * ρ) := by
    refine le_trans (hlf T τ hT2 hτ9 hτ1) ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have hTc : T ^ c₀' ≤ x ^ (6:ℝ) := by
      rw [hTdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      push_cast; linarith
    have hdT : (d:ℝ) * T ^ c₀' ≤ x ^ (191/900 + 6 : ℝ) := by
      rw [Real.rpow_add hx0]
      exact mul_le_mul hd hTc (by positivity) (by positivity)
    have he0 : 0 ≤ (9/2 : ℝ) * (1 - τ) := by linarith
    calc ((d:ℝ) * T ^ c₀') ^ ((9/2 : ℝ) * (1 - τ))
        ≤ (x ^ (191/900 + 6 : ℝ)) ^ ((9/2 : ℝ) * (1 - τ)) :=
          Real.rpow_le_rpow (by positivity) hdT he0
      _ = Real.exp (L * ((191/900 + 6) * ((9/2 : ℝ) * (1 - τ)))) := by
          rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
      _ ≤ Real.exp (28 * ρ) := by
          rw [Real.exp_le_exp, hτ]
          have : L * ((191/900 + 6) * ((9/2 : ℝ) * (1 - (1 - ρ / L)))) = (5591/200) * ρ := by
            field_simp
            ring
          rw [this]
          linarith
  calc (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (τ : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (1 : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ (y / ν) * (γ₂ * Real.exp (28 * ρ)) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = γ₂ * Real.exp (28 * ρ) * y / ν := by ring
end Zones
section BadSet
lemma badSet_ge_two (ρ ν x₀ : ℝ) (x : ℕ) : ∀ m ∈ (if (x₀ : ℝ) ≤ ((x : ℕ):ℝ) then (Finset.Icc 2 ⌊((x : ℕ):ℝ) ^ (191/900 : ℝ)⌋₊).filter (fun m₄ => ((if h₄ : (m₄ : ℕ) = 0 then ∅ else haveI : NeZero (m₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (m₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (((1 - (ρ : ℝ) / Real.log (x : ℕ)) : ℝ) : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (m₄ : ℕ)))).Nonempty) else ∅ : Finset ℕ), 2 ≤ m := by
  intro m hm
  try beta_reduce at hm
  split_ifs at hm with h
  · rw [Finset.mem_filter, Finset.mem_Icc] at hm
    exact hm.1.1
  · simp at hm
lemma badSet_card_le (c₂ : ℝ → ℝ) (hc₂ : ∀ ν : ℝ, 1 ≤ ν → (13 : ℝ) ≤ c₂ ν) (hMCx : (∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z → 1 - σ < 2/(10 ^ 12 : ℝ) → 1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) → ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ (c₂ : ℝ → ℝ) ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) : Prop)) {ρ ν x₀ : ℝ} (hν : 1 ≤ ν) (hρ : 0 < ρ)
    (hx₀ : ∀ x : ℕ, x₀ ≤ x → (2:ℝ) ≤ (x:ℝ) ^ (191/900 : ℝ) ∧ 1 < (x:ℝ)
      ∧ 39/40 ≤ 1 - ρ / Real.log x) (x : ℕ) :
    (((if (x₀ : ℝ) ≤ ((x : ℕ):ℝ) then (Finset.Icc 2 ⌊((x : ℕ):ℝ) ^ (191/900 : ℝ)⌋₊).filter (fun m₄ => ((if h₄ : (m₄ : ℕ) = 0 then ∅ else haveI : NeZero (m₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (m₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (((1 - (ρ : ℝ) / Real.log (x : ℕ)) : ℝ) : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (m₄ : ℕ)))).Nonempty) else ∅ : Finset ℕ)).card : ℝ)
      ≤ c₂ ν * Real.exp ((191/900) * (10 ^ 12 : ℝ) * ρ) := by
  have hc2 : 0 ≤ c₂ ν := le_trans (by norm_num) (hc₂ ν hν)
  try beta_reduce
  split_ifs with h
  · obtain ⟨hZ, hx1, hτ⟩ := hx₀ x h
    have hx0 : (0:ℝ) < x := by linarith
    have hL0 : 0 < Real.log x := Real.log_pos hx1
    have hτ1 : 1 - ρ / Real.log x ≤ 1 := by
      have : 0 ≤ ρ / Real.log x := by positivity
      linarith
    refine le_trans (Census.card_badConductors_le c₂ hc₂ hMCx hτ hτ1 hν hZ
      _ ?_) (le_of_eq ?_)
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨hm.1.1, ?_, hm.2⟩
      exact le_trans (by exact_mod_cast hm.1.2) (Nat.floor_le (by positivity))
    · congr 1
      rw [← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0]
      congr 1
      field_simp
      ring
  · rw [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg hc2 (Real.exp_pos _).le
lemma euler_factor_prim_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) :
    ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0:ℝ) < p := by positivity
  have hnorm : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    have h1 : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one _ _
    have h2 : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [show ((p:ℕ):ℂ) = ((p:ℝ):ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      apply Real.rpow_lt_one_of_one_lt_of_neg
      · exact_mod_cast hp2.trans_lt' one_lt_two
      · simpa using hs
    have h0 : 0 ≤ ‖(p : ℂ) ^ (-s)‖ := norm_nonneg _
    calc ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ * ‖(p : ℂ) ^ (-s)‖
        ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right h1 h0
      _ < 1 := by linarith
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hnorm
  simp at hnorm
theorem no_zero_in_box (d : ℕ) [NeZero d] {x τ ν T : ℝ} (hτ : 0 < τ)
    (hζ : ∀ s : ℂ, τ ≤ s.re → s.re ≤ 1 → |s.im| ≤ ν → riemannZeta s ≠ 0)
    (hd : (d:ℝ) ≤ x ^ (191/900 : ℝ))
    (hbad : ∀ m ∈ (Finset.Icc 2 ⌊x ^ (191/900 : ℝ)⌋₊).filter
      (fun m => ((if h₄ : (m : ℕ) = 0 then ∅ else haveI : NeZero (m : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (m : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (τ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (m : ℕ)))).Nonempty), ¬ m ∣ d) :
    ∀ χ : DirichletCharacter ℂ d, ∀ ζ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), τ ≤ ζ.re → |ζ.im| ≤ ν → False := by
  intro χ ζ hζmem hre him
  rw [mem_zeroFinset] at hζmem
  obtain ⟨hhalf, hre1, _, hne1, hL0⟩ := hζmem
  have hrepos : 0 < ζ.re := by linarith
  have key1 : ∀ (n : ℕ) [NeZero n] (ψ : DirichletCharacter ℂ n), n = 1 →
      DirichletCharacter.LFunction ψ ζ = 0 → False := by
    intro n _ ψ hn hψ
    subst hn
    rw [DirichletCharacter.LFunction_modOne_eq] at hψ
    exact hζ ζ hre hre1 him hψ
  by_cases hχ : χ = 1
  · subst hχ
    have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) ζ
        = (∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-ζ))) * riemannZeta ζ :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hne1
    rw [hfact] at hL0
    rcases mul_eq_zero.mp hL0 with h | h
    · exact absurd h (by simpa using eulerFactor_ne_zero (N := d) hrepos)
    · exact hζ ζ hre hre1 him h
  · rw [LFunction_eq_primitive_mul_prod hχ ζ] at hL0
    rcases mul_eq_zero.mp hL0 with h | h
    ·
      set c := χ.conductor with hc
      have hcd : c ∣ d := χ.conductor_dvd_level
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0] at hcd
        exact NeZero.ne d (Nat.eq_zero_of_zero_dvd hcd)
      have : NeZero c := ⟨hc0⟩
      rcases Nat.lt_or_ge c 2 with hc1 | hc2
      · have : c = 1 := by omega
        exact key1 c χ.primitiveCharacter this h
      · have hmem : c ∈ (Finset.Icc 2 ⌊x ^ (191/900 : ℝ)⌋₊).filter
            (fun m => ((if h₄ : (m : ℕ) = 0 then ∅ else haveI : NeZero (m : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (m : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (τ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (m : ℕ)))).Nonempty) := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hc2, ?_⟩, ?_⟩
          · apply Nat.le_floor
            have : (c:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hcd
            linarith
          · refine ⟨χ.primitiveCharacter, ?_⟩
            rw [Census.mem_badChars]
            refine ⟨χ.primitiveCharacter_isPrimitive, ⟨ζ, ?_⟩⟩
            rw [mem_zeroFinset]
            exact ⟨hre, hre1, him, hne1, h⟩
        exact hbad c hmem hcd
    · exact euler_factor_prim_ne_zero χ hrepos h
end BadSet
section ExplicitFormula
variable {d : ℕ} [NeZero d]
omit [NeZero d] in
lemma psiChi_eq_psiChar (χ : DirichletCharacter ℂ d) (y : ℝ) :
    (∑ n₄ ∈ Finset.range (⌊(y : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n₄ : ℂ) * (χ : DirichletCharacter ℂ _) (n₄ : ZMod _) : ℂ) = (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, (χ : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) := by
  rw [psiChar_def]
  have hcomm : ∀ n : ℕ, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)
      = (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) := fun n => mul_comm _ _
  simp only [hcomm]
  symm
  apply Finset.sum_subset
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_range]; omega
  · intro n hn hn'
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Ioc] at hn'
    have : n = 0 := by omega
    subst this
    simp
lemma zeroFinset_trivChar_eq {σ T : ℝ} (hσ : 0 < σ) :
    ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ)
      = ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ) := by
  ext ρ
  rw [mem_zeroFinset, mem_zeroFinset]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [DirichletCharacter.LFunction_modOne_eq]
    have hρre : 0 < ρ.re := lt_of_lt_of_le hσ h1
    have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) ρ
        = (∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4
    rw [hfact] at h5
    rcases mul_eq_zero.mp h5 with h | h
    · exact absurd h (by simpa using eulerFactor_ne_zero (N := d) hρre)
    · exact h
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [DirichletCharacter.LFunction_modOne_eq] at h5
    have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d) ρ
        = (∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4
    rw [hfact, h5, mul_zero]
lemma zeroSum_trivChar_eq {T : ℝ} (y : ℝ) :
    ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
        (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ : ℂ)
          * ((y:ℂ) ^ ρ / ρ)
      = ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
        (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℂ)
          * ((y:ℂ) ^ ρ / ρ) := by
  rw [zeroFinset_trivChar_eq (by norm_num)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [mem_zeroFinset] at hρ
  have hρre : 0 < ρ.re := by linarith [hρ.1]
  rw [analyticOrderNatAt_trivChar_eq hρre hρ.2.2.2.1, DirichletCharacter.LFunction_modOne_eq]
lemma psiChar_one_sub_le {y : ℝ} (hy : 1 ≤ y) :
    ‖(∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) - (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ)‖
      ≤ (d.primeFactors.card : ℝ) * Real.log y := by
  rw [psiChar_def, psiChar_def, ← Finset.sum_sub_distrib]
  have hpt : ∀ n ∈ Finset.Ioc 0 ⌊y⌋₊,
      ‖(1 : DirichletCharacter ℂ d) n * (ArithmeticFunction.vonMangoldt n : ℂ)
          - (1 : DirichletCharacter ℂ 1) n * (ArithmeticFunction.vonMangoldt n : ℂ)‖
        ≤ (if n.Coprime d then 0 else ArithmeticFunction.vonMangoldt n) := by
    intro n _
    have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [h1, one_mul]
    by_cases hn : n.Coprime d
    · rw [if_pos hn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hn), one_mul, sub_self, norm_zero]
    · rw [if_neg hn]
      have hunit : ¬IsUnit ((n : ZMod d)) := fun h =>
        hn ((ZMod.isUnit_iff_coprime n d).mp h)
      rw [MulChar.map_nonunit _ hunit, zero_mul, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum hpt) ?_)
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, (if n.Coprime d then 0 else ArithmeticFunction.vonMangoldt n)
      = ∑ n ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun n : ℕ => ¬n.Coprime d),
          ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n.Coprime d <;> simp [hn]
  rw [hsum]
  exact sum_vonMangoldt_not_coprime_le (NeZero.ne d) hy
theorem explicit_formula_all (hExF : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
      ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n₄ ∈ Finset.range (⌊(y : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n₄ : ℂ) * (χ : DirichletCharacter ℂ _) (n₄ : ZMod _) : ℂ) - (if χ = 1 then (y : ℂ) else 0)
        + ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ)^ρ/ρ)‖
      ≤ 10 ^ 12 * (y * Real.log ((N:ℝ)*T*y)^2 / T
          + y^((5:ℝ)/8) * Real.log ((N:ℝ)*(T+2))^2 + Real.log ((N:ℝ)*T*y)^2)) (χ : DirichletCharacter ℂ d) {y T : ℝ} (hy : 100 ≤ y)
    (hT : 2 ≤ T) (hyd : (d:ℝ) ≤ y) :
    ‖(∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, (χ : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) - (if χ = 1 then (y:ℂ) else 0)
        + ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ) ^ ρ / ρ)‖
      ≤ (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) + (d.primeFactors.card : ℝ) * Real.log y := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hω : 0 ≤ (d.primeFactors.card : ℝ) * Real.log y :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  by_cases hχ : χ = 1
  · subst hχ
    rw [if_pos rfl]
    have hEF := hExF (1 : DirichletCharacter ℂ 1) (Or.inr rfl) hy hT
      (by rw [Nat.cast_one]; linarith)
    rw [if_pos rfl, psiChi_eq_psiChar, Nat.cast_one, one_mul, one_mul] at hEF
    have hsplit : (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) - (y:ℂ)
        + ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) ρ : ℂ)
              * ((y:ℂ) ^ ρ / ρ)
        = ((∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ((1 : DirichletCharacter ℂ d) : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) - (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ))
          + ((∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) - (y:ℂ)
            + ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
              (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℂ)
                * ((y:ℂ) ^ ρ / ρ)) := by
      rw [zeroSum_trivChar_eq]; ring
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    have h1 := psiChar_one_sub_le (d := d) (y := y) (by linarith)
    have hlog1 : Real.log (T * y) ≤ Real.log ((d:ℝ) * T * y) := by
      apply Real.log_le_log (by positivity)
      nlinarith [mul_pos hT0 hy0]
    have hlog2 : Real.log (T + 2) ≤ Real.log ((d:ℝ) * (T + 2)) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have hl1 : 0 ≤ Real.log (T * y) := Real.log_nonneg (by nlinarith)
    have hl2 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
    have hsq1 : Real.log (T * y) ^ 2 ≤ Real.log ((d:ℝ) * T * y) ^ 2 := by nlinarith
    have hsq2 : Real.log (T + 2) ^ 2 ≤ Real.log ((d:ℝ) * (T + 2)) ^ 2 := by nlinarith
    have hEF' : ‖(∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) - (y:ℂ)
        + ∑ ρ ∈ ((finite_LZerosBox ((1 : DirichletCharacter ℂ 1) : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℂ)
              * ((y:ℂ) ^ ρ / ρ)‖ ≤ (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) := by
      refine le_trans hEF ?_
      try beta_reduce
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hy58 : 0 ≤ y ^ ((5:ℝ)/8) := Real.rpow_nonneg hy0.le _
      have ha : y * Real.log (T * y) ^ 2 / T ≤ y * Real.log ((d:ℝ) * T * y) ^ 2 / T := by
        apply div_le_div_of_nonneg_right _ hT0.le
        exact mul_le_mul_of_nonneg_left hsq1 hy0.le
      have hb : y ^ ((5:ℝ)/8) * Real.log (T + 2) ^ 2
          ≤ y ^ ((5:ℝ)/8) * Real.log ((d:ℝ) * (T + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 hy58
      linarith
    linarith
  · rw [if_neg hχ, sub_zero]
    have hEF := hExF χ (Or.inl hχ) hy hT hyd
    rw [if_neg hχ, sub_zero, psiChi_eq_psiChar] at hEF
    try beta_reduce
    linarith
end ExplicitFormula
section Orthogonality
variable {d : ℕ} [NeZero d]
lemma card_dirichletCharacter_eq :
    ((Finset.univ : Finset (DirichletCharacter ℂ d)).card : ℝ) = d.totient := by
  have h1 : Nat.card (DirichletCharacter ℂ d) = d.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h1]
lemma norm_zeroSum_le (χ : DirichletCharacter ℂ d) {y T : ℝ} (hy : 0 < y) :
    ‖∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ) ^ ρ / ρ)‖
      ≤ 3 * ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) * y ^ ρ.re := by
  refine le_trans (norm_sum_le _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ρ hρ => ?_
  rw [mem_zeroFinset] at hρ
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h] at hρ; norm_num at hρ
  have hnρ : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ0
  have hre : 1/2 ≤ |ρ.re| := le_trans hρ.1 (le_abs_self _)
  have h3 : 1 + |ρ.im| ≤ 3 * ‖ρ‖ := by
    have := Complex.abs_re_le_norm ρ
    have := Complex.abs_im_le_norm ρ
    linarith
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  try beta_reduce
  have hord : (0:ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
    Nat.cast_nonneg _
  have hyr : 0 ≤ y ^ ρ.re := Real.rpow_nonneg hy.le _
  have key : y ^ ρ.re / ‖ρ‖ ≤ y ^ ρ.re * (3 / (1 + |ρ.im|)) := by
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hyr
    rw [div_le_div_iff₀ hnρ (by positivity)]
    linarith
  calc (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) * (y ^ ρ.re / ‖ρ‖)
      ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
          * (y ^ ρ.re * (3 / (1 + |ρ.im|))) := mul_le_mul_of_nonneg_left key hord
    _ = _ := by ring
lemma inv_mul_add_aux {φ X S : ℝ} (hφ : φ ≠ 0) :
    φ⁻¹ * (φ * X + 3 * S) = X + 3 / φ * S := by
  field_simp
set_option maxRecDepth 20000 in
theorem psiAP_sub_le (hExF : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
      ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n₄ ∈ Finset.range (⌊(y : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n₄ : ℂ) * (χ : DirichletCharacter ℂ _) (n₄ : ZMod _) : ℂ) - (if χ = 1 then (y : ℂ) else 0)
        + ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ)^ρ/ρ)‖
      ≤ 10 ^ 12 * (y * Real.log ((N:ℝ)*T*y)^2 / T
          + y^((5:ℝ)/8) * Real.log ((N:ℝ)*(T+2))^2 + Real.log ((N:ℝ)*T*y)^2)) {a : ZMod d} (ha : IsUnit a) {y T : ℝ} (hy : 100 ≤ y) (hT : 2 ≤ T)
    (hyd : (d:ℝ) ≤ y) :
    |(∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) - y / d.totient|
      ≤ (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) + (d.primeFactors.card : ℝ) * Real.log y
        + 3 / d.totient * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) := by
  have hy0 : 0 < y := by linarith
  have hφ : (0:ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hainv : IsUnit (a⁻¹) := by
    rw [← ha.unit_spec, ZMod.inv_coe_unit]; exact Units.isUnit _
  set Z : DirichletCharacter ℂ d → ℂ := fun χ => ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
    (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ) ^ ρ / ρ) with hZ
  set E : DirichletCharacter ℂ d → ℂ := fun χ =>
    (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, (χ : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) - (if χ = 1 then (y:ℂ) else 0) + Z χ with hE
  have hpsi : ∀ χ, (∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, (χ : DirichletCharacter ℂ _) n₄ * (ArithmeticFunction.vonMangoldt n₄ : ℂ) : ℂ) = (if χ = 1 then (y:ℂ) else 0) - Z χ + E χ := by
    intro χ; simp only [hE]; ring
  have horth := psiAP_eq_inv_totient_mul_sum_psiChar ha y
  simp_rw [hpsi, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at horth
  have hmain : ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * (if χ = 1 then (y:ℂ) else 0) = y := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
    · rw [if_pos rfl, MulChar.one_apply hainv, one_mul]
    · intro χ _ hχ; rw [if_neg hχ, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmain] at horth
  have hdev : (((∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) - y / d.totient : ℝ) : ℂ)
      = (d.totient : ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * E χ
          - ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * Z χ) := by
    push_cast [-Complex.ofReal_sum]
    rw [horth]
    have hφc : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    field_simp
    ring
  have hnorm : |(∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) - y / d.totient|
      = ‖(((∑ n₄ ∈ Finset.Ioc 0 ⌊(y : ℝ)⌋₊, ArithmeticFunction.vonMangoldt.residueClass (a : ZMod _) n₄ : ℝ) - y / d.totient : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hdev, norm_mul, norm_inv, Complex.norm_natCast]
  have hEχ : ∀ χ : DirichletCharacter ℂ d, ‖χ a⁻¹ * E χ‖
      ≤ (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) + (d.primeFactors.card : ℝ) * Real.log y := by
    intro χ
    rw [norm_mul]
    calc ‖χ a⁻¹‖ * ‖E χ‖ ≤ 1 * ‖E χ‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      _ = ‖E χ‖ := one_mul _
      _ ≤ _ := explicit_formula_all hExF χ hy hT hyd
  have hZχ : ∀ χ : DirichletCharacter ℂ d, ‖χ a⁻¹ * Z χ‖
      ≤ 3 * ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) (ρ : ℂ) : ℝ) / (1 + |(ρ : ℂ).im|) : ℝ) * y ^ ρ.re := by
    intro χ
    rw [norm_mul]
    calc ‖χ a⁻¹‖ * ‖Z χ‖ ≤ 1 * ‖Z χ‖ :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
      _ = ‖Z χ‖ := one_mul _
      _ ≤ _ := norm_zeroSum_le χ hy0
  have hsumE : ‖∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * E χ‖
      ≤ (d.totient : ℝ) * ((10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) + (d.primeFactors.card : ℝ) * Real.log y) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun χ _ => hEχ χ) ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_dirichletCharacter_eq]
  have hsumZ : ‖∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * Z χ‖ ≤ 3 * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum fun χ _ => hZχ χ) ?_
    try beta_reduce
    rw [Finset.mul_sum]
  calc (d.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * E χ
        - ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * Z χ‖
      ≤ (d.totient : ℝ)⁻¹ * (‖∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * E χ‖
          + ‖∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * Z χ‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (d.totient : ℝ)⁻¹ * ((d.totient : ℝ) * ((10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ)
          + (d.primeFactors.card : ℝ) * Real.log y) + 3 * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsumE hsumZ) (by positivity)
    _ = (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) + (d.primeFactors.card : ℝ) * Real.log y
        + 3 / d.totient * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) := by
        exact inv_mul_add_aux hφ.ne'
theorem thetaAP_sub_le (hExF : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
      ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n₄ ∈ Finset.range (⌊(y : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n₄ : ℂ) * (χ : DirichletCharacter ℂ _) (n₄ : ZMod _) : ℂ) - (if χ = 1 then (y : ℂ) else 0)
        + ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ)^ρ/ρ)‖
      ≤ 10 ^ 12 * (y * Real.log ((N:ℝ)*T*y)^2 / T
          + y^((5:ℝ)/8) * Real.log ((N:ℝ)*(T+2))^2 + Real.log ((N:ℝ)*T*y)^2)) {a : ZMod d} (ha : IsUnit a) {y T : ℝ} (hy : 100 ≤ y) (hT : 2 ≤ T)
    (hyd : (d:ℝ) ≤ y) :
    |(∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ) - y / d.totient|
      ≤ (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) + (d.primeFactors.card : ℝ) * Real.log y
        + 3 / d.totient * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) + 2 * Real.sqrt y * Real.log y := by
  have h1 := psiAP_sub_le hExF ha hy hT hyd
  have h2 := psiAP_sub_thetaAP_le_sqrt_mul_log a (by linarith : 1 ≤ y)
  have h3 := psiAP_sub_thetaAP_nonneg a y
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]
end Orthogonality
section Truncation
lemma omega_le_self (d : ℕ) : (d.primeFactors.card : ℝ) ≤ d := by
  have h1 : d.primeFactors ⊆ d.divisors := fun p hp => by
    rw [Nat.mem_primeFactors] at hp
    exact Nat.mem_divisors.mpr ⟨hp.2.1, hp.2.2⟩
  exact_mod_cast (Finset.card_le_card h1).trans (Nat.card_divisors_le_self d)
lemma one_le_rpow_of_one_le {x r : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) : 1 ≤ x ^ r := by
  have := Real.rpow_le_rpow_of_exponent_le hx hr
  rwa [Real.rpow_zero] at this
theorem efErr_le (d : ℕ) [NeZero d] {x y ε : ℝ} (hx : Real.exp 1 ≤ x) (hx2 : 2 ≤ x)
    (hd : (d:ℝ) ≤ x ^ (191/900 : ℝ)) (hy : (d:ℝ) * x ^ (709/900 : ℝ) ≤ y) (hyx : y ≤ x)
    (hxa : 675 * 10 ^ 12 * Real.log x ^ 2 ≤ ε * x ^ (293/1800 : ℝ)) :
    (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * ((x ^ 3) : ℝ) * (y : ℝ)) ^ 2 / ((x ^ 3) : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * (((x ^ 3) : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * ((x ^ 3) : ℝ) * (y : ℝ)) ^ 2) : ℝ) ≤ ε / 9 * y / d := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 : (0:ℝ) < d := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_exp_le hx
  have hy1 : 1 ≤ y := by nlinarith [one_le_rpow_of_one_le hx1 (by norm_num : (0:ℝ) ≤ 709/900)]
  have hy0 : 0 < y := by linarith
  have hdx : (d:ℝ) ≤ x := le_trans hd (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  have hT0 : (0:ℝ) < x ^ 3 := by positivity
  set L := Real.log x with hLdef
  set T := x ^ 3 with hTdef
  have hlog1 : Real.log ((d:ℝ) * T * y) ≤ 5 * L := by
    calc Real.log ((d:ℝ) * T * y) ≤ Real.log (x * x ^ 3 * x) := by
          apply Real.log_le_log (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_right hdx hT0.le) hyx hy0.le (by positivity)
      _ = 5 * L := by
          rw [show x * x ^ 3 * x = x ^ 5 by ring, Real.log_pow]; push_cast; ring
  have hlog10 : 0 ≤ Real.log ((d:ℝ) * T * y) := Real.log_nonneg (by
    have : (1:ℝ) ≤ T := by nlinarith [pow_pos hx0 2]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 this) hy1)
  have hlog2 : Real.log ((d:ℝ) * (T + 2)) ≤ 5 * L := log_d_T_le hx2 hd1 hd
  have hlog20 : 0 ≤ Real.log ((d:ℝ) * (T + 2)) := Real.log_nonneg (by nlinarith)
  have hsq1 : Real.log ((d:ℝ) * T * y) ^ 2 ≤ 25 * L ^ 2 := by nlinarith
  have hsq2 : Real.log ((d:ℝ) * (T + 2)) ^ 2 ≤ 25 * L ^ 2 := by nlinarith
  have h58 : 1 ≤ y ^ ((5:ℝ)/8) := one_le_rpow_of_one_le hy1 (by norm_num)
  have hyT : y / T ≤ 1 := by
    rw [div_le_one hT0]
    calc y ≤ x := hyx
      _ ≤ x ^ 3 := by nlinarith [pow_pos hx0 2]
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg _
  have hbound : (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) ≤ 75 * 10 ^ 12 * L ^ 2 * y ^ ((5:ℝ)/8) := by
    try beta_reduce
    have ht1 : y * Real.log ((d:ℝ) * T * y) ^ 2 / T ≤ 25 * L ^ 2 * y ^ ((5:ℝ)/8) := by
      calc y * Real.log ((d:ℝ) * T * y) ^ 2 / T = (y / T) * Real.log ((d:ℝ) * T * y) ^ 2 := by
            ring
        _ ≤ 1 * (25 * L ^ 2) :=
            mul_le_mul hyT hsq1 (sq_nonneg _) zero_le_one
        _ ≤ 25 * L ^ 2 * y ^ ((5:ℝ)/8) := by nlinarith
    have ht2 : y ^ ((5:ℝ)/8) * Real.log ((d:ℝ) * (T + 2)) ^ 2 ≤ 25 * L ^ 2 * y ^ ((5:ℝ)/8) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hsq2 (by positivity)
    have ht3 : Real.log ((d:ℝ) * T * y) ^ 2 ≤ 25 * L ^ 2 * y ^ ((5:ℝ)/8) := by nlinarith
    linarith
  have hlev : (d:ℝ) ≤ x ^ (-(293/1800) : ℝ) * y ^ (3/8 : ℝ) := by
    have := dpow_le hx1 hd1 hd hy (β := 3/8) (α := 1) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at this
    convert this using 3
    norm_num
  have hkey : 675 * 10 ^ 12 * L ^ 2 * d ≤ ε * y ^ (3/8 : ℝ) := by
    have hxneg : x ^ (-(293/1800) : ℝ) = 1 / x ^ (293/1800 : ℝ) := by
      rw [Real.rpow_neg hx0.le, one_div]
    have hxr : 0 < x ^ (293/1800 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hy38 : 0 ≤ y ^ (3/8 : ℝ) := Real.rpow_nonneg hy0.le _
    calc 675 * 10 ^ 12 * L ^ 2 * d
        ≤ 675 * 10 ^ 12 * L ^ 2 * (x ^ (-(293/1800) : ℝ) * y ^ (3/8 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlev (by positivity)
      _ = (675 * 10 ^ 12 * L ^ 2 / x ^ (293/1800 : ℝ)) * y ^ (3/8 : ℝ) := by
          rw [hxneg]; ring
      _ ≤ ε * y ^ (3/8 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hy38
          rw [div_le_iff₀ hxr]
          exact hxa
  have hysplit : y = y ^ ((5:ℝ)/8) * y ^ (3/8 : ℝ) := by
    rw [← Real.rpow_add hy0]; norm_num
  calc (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2 / (T : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * ((T : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * (T : ℝ) * (y : ℝ)) ^ 2) : ℝ) ≤ 75 * 10 ^ 12 * L ^ 2 * y ^ ((5:ℝ)/8) := hbound
    _ = (675 * 10 ^ 12 * L ^ 2 * d) * y ^ ((5:ℝ)/8) / (9 * d) := by
        field_simp
        ring
    _ ≤ (ε * y ^ (3/8 : ℝ)) * y ^ ((5:ℝ)/8) / (9 * d) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = ε / 9 * y / d := by
        conv_rhs => rw [hysplit]
        field_simp
theorem small_terms_le (d : ℕ) [NeZero d] {x y ε : ℝ} (hx : Real.exp 1 ≤ x)
    (hd : (d:ℝ) ≤ x ^ (191/900 : ℝ)) (hy : (d:ℝ) * x ^ (709/900 : ℝ) ≤ y) (hyx : y ≤ x)
    (hxb : 81 * Real.log x ≤ ε * x ^ (259/900 : ℝ)) :
    (d.primeFactors.card : ℝ) * Real.log y + 2 * Real.sqrt y * Real.log y
      ≤ 2 * ε / 27 * y / d := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 : (0:ℝ) < d := by linarith
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := one_le_log_of_exp_le hx
  have hL0 : 0 < Real.log x := by linarith
  have hy1 : 1 ≤ y := by nlinarith [one_le_rpow_of_one_le hx1 (by norm_num : (0:ℝ) ≤ 709/900)]
  have hy0 : 0 < y := by linarith
  set L := Real.log x with hLdef
  have hlogy : Real.log y ≤ L := Real.log_le_log hy0 hyx
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hω := omega_le_self d
  have hxr : 0 < x ^ (259/900 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hε0 : 0 ≤ ε := by
    by_contra h
    push Not at h
    have : ε * x ^ (259/900 : ℝ) < 0 := mul_neg_of_neg_of_pos h hxr
    linarith
  have hA : (d.primeFactors.card : ℝ) * Real.log y ≤ ε / 27 * y / d := by
    have hlev : (d:ℝ) ^ (2:ℝ) ≤ x ^ (-(518/900) : ℝ) * y := by
      have := dpow_le hx1 hd1 hd hy (β := 1) (α := 2) zero_le_one (by norm_num)
      rw [Real.rpow_one] at this
      convert this using 3
      norm_num
    rw [Real.rpow_two] at hlev
    have hx518 : x ^ (259/900 : ℝ) ≤ x ^ (518/900 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hxneg : x ^ (-(518/900) : ℝ) = 1 / x ^ (518/900 : ℝ) := by
      rw [Real.rpow_neg hx0.le, one_div]
    have hx518' : 0 < x ^ (518/900 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have h27 : 27 * L ≤ ε * x ^ (518/900 : ℝ) := by nlinarith
    calc (d.primeFactors.card : ℝ) * Real.log y ≤ d * L :=
          mul_le_mul hω hlogy hlogy0 hd0.le
      _ = (d ^ 2 * L) / d := by field_simp
      _ ≤ (x ^ (-(518/900) : ℝ) * y * L) / d := by
          apply div_le_div_of_nonneg_right _ hd0.le
          exact mul_le_mul_of_nonneg_right hlev (by linarith)
      _ = (L / x ^ (518/900 : ℝ)) * y / d := by rw [hxneg]; ring
      _ ≤ (ε / 27) * y / d := by
          apply div_le_div_of_nonneg_right _ hd0.le
          apply mul_le_mul_of_nonneg_right _ hy0.le
          rw [div_le_div_iff₀ hx518' (by norm_num)]
          linarith
  have hB : 2 * Real.sqrt y * Real.log y ≤ ε / 27 * y / d := by
    have hlev : (d:ℝ) ≤ x ^ (-(259/900) : ℝ) * y ^ (1/2 : ℝ) := by
      have := dpow_le hx1 hd1 hd hy (β := 1/2) (α := 1) (by norm_num) (by norm_num)
      rw [Real.rpow_one] at this
      convert this using 3
      norm_num
    rw [← Real.sqrt_eq_rpow] at hlev
    have hs0 : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
    have hss : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
    have hxneg : x ^ (-(259/900) : ℝ) = 1 / x ^ (259/900 : ℝ) := by
      rw [Real.rpow_neg hx0.le, one_div]
    have h54 : 54 * L ≤ ε * x ^ (259/900 : ℝ) := by linarith
    have hkey : 54 * d * L ≤ ε * Real.sqrt y := by
      calc 54 * d * L ≤ 54 * (x ^ (-(259/900) : ℝ) * Real.sqrt y) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev (by norm_num))
              (by linarith)
        _ = (54 * L / x ^ (259/900 : ℝ)) * Real.sqrt y := by rw [hxneg]; ring
        _ ≤ ε * Real.sqrt y := by
            apply mul_le_mul_of_nonneg_right _ hs0.le
            rw [div_le_iff₀ hxr]
            exact h54
    calc 2 * Real.sqrt y * Real.log y ≤ 2 * Real.sqrt y * L :=
          mul_le_mul_of_nonneg_left hlogy (by positivity)
      _ = (54 * d * L) * Real.sqrt y / (27 * d) := by field_simp; ring
      _ ≤ (ε * Real.sqrt y) * Real.sqrt y / (27 * d) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hkey hs0.le
      _ = ε / 27 * y / d := by
          rw [mul_assoc, hss]; ring
  have : 2 * ε / 27 * y / d = ε / 27 * y / d + ε / 27 * y / d := by ring
  linarith
end Truncation
section Thresholds
open Filter Asymptotics
lemma eventually_log_pow_le {r C : ℝ} (hr : 0 < r) (hC : 0 < C) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ n ≤ C * x ^ r := by
  have h := (isLittleO_log_rpow_rpow_atTop (n:ℝ) hr).def hC
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _), abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
  exact hx
lemma eventually_loglog_le {C : ℝ} (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, C * Real.log (Real.log x) ≤ Real.log x := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).def
    (inv_pos.mpr hC)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hx1
  simp only [Function.comp_apply, id, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg (by linarith)] at hx
  have := mul_le_mul_of_nonneg_left hx hC.le
  rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at this
  exact this
lemma eventually_le_loglog (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, A ≤ Real.log (Real.log x) := by
  have := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop A
  filter_upwards [this] with x hx
  simpa using hx
lemma eventually_le_log_rpow {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, A ≤ Real.log x ^ r := by
  have := ((tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop).eventually_ge_atTop A
  filter_upwards [this] with x hx
  simpa using hx
end Thresholds
set_option maxHeartbeats 2000000 in
theorem theta_AP_T21 (hExF : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
      ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n₄ ∈ Finset.range (⌊(y : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n₄ : ℂ) * (χ : DirichletCharacter ℂ _) (n₄ : ZMod _) : ℂ) - (if χ = 1 then (y : ℂ) else 0)
        + ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ)^ρ/ρ)‖
      ≤ 10 ^ 12 * (y * Real.log ((N:ℝ)*T*y)^2 / T
          + y^((5:ℝ)/8) * Real.log ((N:ℝ)*(T+2))^2 + Real.log ((N:ℝ)*T*y)^2))
    (c₂ : ℝ → ℝ) (hc₂ : ∀ ν : ℝ, 1 ≤ ν → (13 : ℝ) ≤ c₂ ν) (hMCx : (∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z → 1 - σ < 2/(10 ^ 12 : ℝ) → 1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) → ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ (c₂ : ℝ → ℝ) ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) : Prop)) (hden_logfree : (∃ γ₂ c₀' : ℝ, 1 ≤ γ₂ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 → ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ)) : Prop)) (hden_logged : (∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 → ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K : Prop)) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1/3) :
    ∃ D : ℕ, ∃ x₂ : ℝ, ∃ bad : ℕ → Finset ℕ,
      (∀ x, (bad x).card ≤ D) ∧ (∀ x, ∀ m ∈ bad x, 2 ≤ m) ∧
      ∀ (x : ℕ) (d : ℕ) [NeZero d] (a : ZMod d) (y : ℝ), x₂ ≤ x → IsUnit a →
        (d : ℝ) ≤ (x : ℝ) ^ (191/900 : ℝ) → (d : ℝ) * (x : ℝ) ^ (709/900 : ℝ) ≤ y → y ≤ x →
        (∀ m ∈ bad x, ¬ m ∣ d) →
        |(∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ) - y / d.totient| ≤ ε * y / d.totient := by
  obtain ⟨γ₂, c₀', hγ, hc, hc2, hlf⟩ := hden_logfree
  obtain ⟨CH, P, c₀, K, hCH, hP0, hP, hc₀, hc₀', hlog⟩ := hden_logged
  set ρ : ℝ := (200 / 9) * Real.log (6912 * γ₂ / ε) with hρdef
  have h6912 : 1 < 6912 * γ₂ / ε := by
    rw [lt_div_iff₀ hε0]; nlinarith
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact mul_pos (by norm_num) (Real.log_pos h6912)
  have hexpρ : Real.exp (-(9/200) * ρ) = ε / (6912 * γ₂) := by
    rw [hρdef, show -(9/200 : ℝ) * ((200 / 9) * Real.log (6912 * γ₂ / ε))
        = -Real.log (6912 * γ₂ / ε) by ring, Real.exp_neg, Real.exp_log (by positivity)]
    rw [inv_div]
  set ν : ℝ := 27 * γ₂ * Real.exp (28 * ρ) / ε with hνdef
  have hν0 : 0 < ν := by positivity
  have hν1 : 1 ≤ ν := by
    rw [hνdef, le_div_iff₀ hε0]
    have := Real.add_one_le_exp (28 * ρ)
    nlinarith
  obtain ⟨σζ, hσζ1, hζ⟩ := zeta_box_clearance ν hν0
  set Cs : ℝ := 50 * ((K:ℝ) + 2) with hCs
  have hCs0 : 0 < Cs := by positivity
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp 10 ≤ x
      ∧ Real.log x ^ 2 ≤ ε / (675 * 10 ^ 12) * x ^ (293/1800 : ℝ)
      ∧ Real.log x ≤ ε / 81 * x ^ (259/900 : ℝ)
      ∧ Real.log x ^ 2 ≤ ε / 756000 * x ^ (7/900 : ℝ)
      ∧ 50112 * 5 ^ K * CH / ε ≤ Real.log x ^ (9/2 : ℝ)
      ∧ 18 * Cs * Real.log (Real.log x) ≤ Real.log x
      ∧ ρ / Cs ≤ Real.log (Real.log x)
      ∧ max (ρ / (1 - σζ)) (40 * ρ) ≤ Real.log x := by
    refine (Filter.eventually_ge_atTop _).and (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ ?_))))))
    · exact eventually_log_pow_le (r := 293/1800) (C := ε / (675 * 10 ^ 12)) (by norm_num)
        (by positivity) 2
    · exact (eventually_log_pow_le (r := 259/900) (C := ε / 81) (by norm_num)
        (by positivity) 1).mono (fun x hx => by simpa using hx)
    · exact eventually_log_pow_le (r := 7/900) (C := ε / 756000) (by norm_num)
        (by positivity) 2
    · exact eventually_le_log_rpow (by norm_num) _
    · exact eventually_loglog_le (by positivity)
    · exact eventually_le_loglog _
    · exact Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp hev
  set D : ℕ := ⌈c₂ ν * Real.exp ((191/900) * (10 ^ 12 : ℝ) * ρ)⌉₊ with hD
  have hbase : ∀ x : ℕ, x₂ ≤ x → (2:ℝ) ≤ (x:ℝ) ^ (191/900 : ℝ) ∧ 1 < (x:ℝ)
      ∧ 39/40 ≤ 1 - ρ / Real.log x := by
    intro x hx
    obtain ⟨h0, -, -, -, -, -, -, h8⟩ := hx₂ x hx
    have he10 : (1:ℝ) < Real.exp 10 := by
      have := Real.add_one_le_exp (10:ℝ); linarith
    have hx1 : 1 < (x:ℝ) := lt_of_lt_of_le he10 h0
    have hL0 : 0 < Real.log x := Real.log_pos hx1
    refine ⟨?_, hx1, ?_⟩
    · calc (2:ℝ) ≤ Real.exp (10 * (191/900)) := by
            have := Real.add_one_le_exp (10 * (191/900 : ℝ)); norm_num at this ⊢; linarith
        _ = (Real.exp 10) ^ (191/900 : ℝ) := by rw [← Real.exp_mul]
        _ ≤ (x:ℝ) ^ (191/900 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le h0 (by norm_num)
    · have h40 : 40 * ρ ≤ Real.log x := le_trans (le_max_right _ _) h8
      have : ρ / Real.log x ≤ 1/40 := by
        rw [div_le_iff₀ hL0]; linarith
      linarith
  refine ⟨D, x₂, (fun (x : ℕ) => (if (x₂ : ℝ) ≤ (x:ℝ) then (Finset.Icc 2 ⌊(x:ℝ) ^ (191/900 : ℝ)⌋₊).filter (fun m₄ => ((if h₄ : (m₄ : ℕ) = 0 then ∅ else haveI : NeZero (m₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (m₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (((1 - (ρ : ℝ) / Real.log x) : ℝ) : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (m₄ : ℕ)))).Nonempty) else ∅ : Finset ℕ)), ?_, badSet_ge_two ρ ν x₂, ?_⟩
  · intro x
    have h := badSet_card_le c₂ hc₂ hMCx hν1 hρ hbase x
    have h2 : c₂ ν * Real.exp ((191/900) * (10 ^ 12 : ℝ) * ρ) ≤ (D:ℝ) :=
      Nat.le_ceil _
    exact_mod_cast h.trans h2
  intro x d _ a y hxx ha hd hy hyx hbad
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8⟩ := hx₂ x hxx
  set X : ℝ := (x:ℝ) with hX
  have he1 : Real.exp 1 ≤ X := le_trans (Real.exp_le_exp.mpr (by norm_num)) h0
  have he : (1:ℝ) < Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hX2 : 2 ≤ X := by
    have := Real.exp_one_gt_d9; linarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 1 ≤ Real.log X := one_le_log_of_exp_le he1
  have hL0 : 0 < Real.log X := by linarith
  have hlogL : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd0 : (0:ℝ) < d := by linarith
  have hφ : (0:ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hφd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hXp : (1:ℝ) ≤ X ^ (709/900 : ℝ) := one_le_rpow_of_one_le hX1 (by norm_num)
  have hXp0 : 0 ≤ X ^ (709/900 : ℝ) := by linarith
  have hdXp : X ^ (709/900 : ℝ) ≤ (d:ℝ) * X ^ (709/900 : ℝ) := le_mul_of_one_le_left hXp0 hd1
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hyd : (d:ℝ) ≤ y := by
    have : (d:ℝ) * 1 ≤ (d:ℝ) * X ^ (709/900 : ℝ) := mul_le_mul_of_nonneg_left hXp hd0.le
    linarith
  have hy100 : 100 ≤ y := by
    have hexp5 : (100:ℝ) ≤ Real.exp 5 := by
      have h := Real.exp_one_gt_d9
      have h5 : (2.7182818283:ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) h.le 5
      rw [Real.exp_one_pow] at h5
      push_cast at h5
      norm_num at h5 ⊢; linarith
    have h5 : Real.exp 5 ≤ X ^ (709/900 : ℝ) := by
      calc Real.exp 5 ≤ Real.exp (10 * (709/900)) := Real.exp_le_exp.mpr (by norm_num)
        _ = (Real.exp 10) ^ (709/900 : ℝ) := by rw [← Real.exp_mul]
        _ ≤ X ^ (709/900 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le h0 (by norm_num)
    linarith
  have hT2 : (2:ℝ) ≤ X ^ 3 := by nlinarith [pow_pos hX0 2]
  have hxa : 675 * 10 ^ 12 * Real.log X ^ 2 ≤ ε * X ^ (293/1800 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 675 * 10 ^ 12)
    calc 675 * 10 ^ 12 * Real.log X ^ 2 ≤ 675 * 10 ^ 12 * (ε / (675 * 10 ^ 12) * X ^ (293/1800 : ℝ))
          := this
      _ = ε * X ^ (293/1800 : ℝ) := by field_simp
  have hxb : 81 * Real.log X ≤ ε * X ^ (259/900 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 81)
    calc 81 * Real.log X ≤ 81 * (ε / 81 * X ^ (259/900 : ℝ)) := this
      _ = ε * X ^ (259/900 : ℝ) := by field_simp
  have hxI : 756000 * Real.log X ^ 2 ≤ ε * X ^ (7/900 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 756000)
    calc 756000 * Real.log X ^ 2 ≤ 756000 * (ε / 756000 * X ^ (7/900 : ℝ)) := this
      _ = ε * X ^ (7/900 : ℝ) := by field_simp
  have hxII : 50112 * 5 ^ K * CH ≤ ε * Real.log X ^ (9/2 : ℝ) := by
    rw [div_le_iff₀ hε0] at h4; linarith
  set σs := (1 - 50 * (((K : ℕ):ℝ) + 2) * Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ) : ℝ) with hσs
  set τ : ℝ := 1 - ρ / Real.log X with hτ
  have hCsL : Cs * Real.log (Real.log X) / Real.log X ≤ 1/18 := by
    rw [div_le_iff₀ hL0]; linarith
  have hCsL0 : 0 ≤ Cs * Real.log (Real.log X) / Real.log X := by positivity
  have hσs_eq : σs = 1 - Cs * Real.log (Real.log X) / Real.log X := by
    rw [hσs, hCs]
  have hσs39 : 39/50 ≤ σs := by rw [hσs_eq]; linarith
  have hσs9 : 9/10 ≤ σs := by rw [hσs_eq]; linarith
  have hσsτ : σs ≤ τ := by
    rw [hσs_eq, hτ]
    have : ρ / Real.log X ≤ Cs * Real.log (Real.log X) / Real.log X := by
      apply div_le_div_of_nonneg_right _ hL0.le
      rw [div_le_iff₀ hCs0] at h6; linarith
    linarith
  have hτ1 : τ ≤ 1 := by
    rw [hτ]; have : 0 ≤ ρ / Real.log X := by positivity
    linarith
  have hτ0 : 0 < τ := by
    rw [hτ]
    have h40 : 40 * ρ ≤ Real.log X := le_trans (le_max_right _ _) h8
    have : ρ / Real.log X ≤ 1/40 := by rw [div_le_iff₀ hL0]; linarith
    linarith
  have hτζ : σζ ≤ τ := by
    rw [hτ]
    have h7 : ρ / (1 - σζ) ≤ Real.log X := le_trans (le_max_left _ _) h8
    have h1σ : 0 < 1 - σζ := by linarith
    rw [div_le_iff₀ h1σ] at h7
    have : ρ / Real.log X ≤ 1 - σζ := by rw [div_le_iff₀ hL0]; linarith
    linarith
  have hfoldIII : c₀' * ((9/2 : ℝ) * (1 - σs)) ≤ 1/2 := by
    rw [hσs_eq]
    have : (9/2 : ℝ) * (1 - (1 - Cs * Real.log (Real.log X) / Real.log X)) ≤ 1/4 := by
      linarith
    calc c₀' * ((9/2 : ℝ) * (1 - (1 - Cs * Real.log (Real.log X) / Real.log X)))
        ≤ 2 * (1/4) := mul_le_mul hc2 this (by linarith) (by norm_num)
      _ = 1/2 := by norm_num
  have h10ρ : 10 * ρ ≤ Real.log X := by
    have h40 : 40 * ρ ≤ Real.log X := le_trans (le_max_right _ _) h8
    linarith
  have hempty : ∀ χ : DirichletCharacter ℂ d, ∀ ζ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) ((X ^ 3) : ℝ)).toFinset : Finset ℂ),
      τ ≤ ζ.re → |ζ.im| ≤ ν → False := by
    have hbad' : ∀ m ∈ (Finset.Icc 2 ⌊X ^ (191/900 : ℝ)⌋₊).filter
        (fun m => ((if h₄ : (m : ℕ) = 0 then ∅ else haveI : NeZero (m : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (m : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (τ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (m : ℕ)))).Nonempty), ¬ m ∣ d := by
      intro m hm
      apply hbad m
      try beta_reduce
      rw [if_pos hxx]
      exact hm
    exact no_zero_in_box d hτ0 (fun s hs1 hs2 hs3 => hζ s (le_trans hτζ hs1) hs2 hs3) hd hbad'
  have hI := zoneI_le d he1 hX2 hd hy hxI
  have hII := zoneII_le d hCH hP0 hP hc₀ hc₀' (fun t σ ht hσ1 hσ2 => hlog d t σ ht hσ1 hσ2)
    he1 hX2 hd hy hyx hσs39 hxII
  have hIII := zoneIII_le d hγ hc (fun t σ ht hσ1 hσ2 => hlf d t σ ht hσ1 hσ2) he1 hd hy hyx
    hρ hσs9 hσsτ hfoldIII
  have hIV := zoneIV_le d hγ hc hc2 (fun t σ ht hσ1 hσ2 => hlf d t σ ht hσ1 hσ2) he1 hd hy1
    hρ hν0 h10ρ hempty
  rw [hexpρ] at hIII
  have hIII' : (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((X ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (σs : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (τ : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ ε * y / 27 := by
    refine le_trans hIII (le_of_eq ?_)
    field_simp
    ring
  have hIV' : (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((X ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ)).filter (fun ρ₅ : ℂ => (τ : ℝ) ≤ ρ₅.re ∧ ρ₅.re < (1 : ℝ)), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ ε * y / 27 := by
    refine le_trans hIV (le_of_eq ?_)
    rw [hνdef]
    field_simp
  have hsplit := zeroSumTotal_split d (X ^ 3) y (σa := 39/50) (σb := σs) (σc := τ)
    (by norm_num) hσs39 hσsτ hτ1
  have hZ : (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((X ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ 4 * ε * y / 27 := by
    rw [hsplit]; linarith
  have hEF := efErr_le d he1 hX2 hd hy hyx hxa
  have hsmall := small_terms_le d he1 hd hy hyx hxb
  have hmain := thetaAP_sub_le hExF ha hy100 hT2 hyd
  have hyφ : y / d ≤ y / d.totient := div_le_div_of_nonneg_left hy0.le hφ hφd
  have hZφ : 3 / d.totient * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((X ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ 4 / 9 * (ε * y / d.totient) := by
    calc 3 / d.totient * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((X ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) ≤ 3 / d.totient * (4 * ε * y / 27) :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = 4 / 9 * (ε * y / d.totient) := by field_simp; ring
  have hEFφ : (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * ((X ^ 3) : ℝ) * (y : ℝ)) ^ 2 / ((X ^ 3) : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * (((X ^ 3) : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * ((X ^ 3) : ℝ) * (y : ℝ)) ^ 2) : ℝ) ≤ 1 / 9 * (ε * y / d.totient) := by
    calc (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * ((X ^ 3) : ℝ) * (y : ℝ)) ^ 2 / ((X ^ 3) : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * (((X ^ 3) : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * ((X ^ 3) : ℝ) * (y : ℝ)) ^ 2) : ℝ) ≤ ε / 9 * y / d := hEF
      _ = ε / 9 * (y / d) := by ring
      _ ≤ ε / 9 * (y / d.totient) := mul_le_mul_of_nonneg_left hyφ (by positivity)
      _ = 1 / 9 * (ε * y / d.totient) := by ring
  have hsmallφ : (d.primeFactors.card : ℝ) * Real.log y + 2 * Real.sqrt y * Real.log y
      ≤ 2 / 27 * (ε * y / d.totient) := by
    calc _ ≤ 2 * ε / 27 * y / d := hsmall
      _ = 2 * ε / 27 * (y / d) := by ring
      _ ≤ 2 * ε / 27 * (y / d.totient) := mul_le_mul_of_nonneg_left hyφ (by positivity)
      _ = 2 / 27 * (ε * y / d.totient) := by ring
  have hpos : 0 ≤ ε * y / d.totient := by positivity
  calc |(∑ p₄ ∈ (Finset.Ioc 0 ⌊(y : ℝ)⌋₊).filter (fun p₄ : ℕ => p₄.Prime ∧ (p₄ : ZMod _) = (a : ZMod _)), Real.log p₄ : ℝ) - y / d.totient|
      ≤ (10 ^ 12 * ((y : ℝ) * Real.log (((d : ℕ):ℝ) * ((X ^ 3) : ℝ) * (y : ℝ)) ^ 2 / ((X ^ 3) : ℝ) + (y : ℝ) ^ ((5:ℝ)/8) * Real.log (((d : ℕ):ℝ) * (((X ^ 3) : ℝ) + 2)) ^ 2 + Real.log (((d : ℕ):ℝ) * ((X ^ 3) : ℝ) * (y : ℝ)) ^ 2) : ℝ) + (d.primeFactors.card : ℝ) * Real.log y
        + 3 / d.totient * (∑ χ₄ : DirichletCharacter ℂ (d : ℕ), ∑ ρ₄ ∈ ((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) ((1/2) : ℝ) (((X ^ 3) : ℝ) : ℝ)).toFinset : Finset ℂ), ((analyticOrderNatAt (DirichletCharacter.LFunction (χ₄ : DirichletCharacter ℂ _)) (ρ₄ : ℂ) : ℝ) / (1 + |(ρ₄ : ℂ).im|) : ℝ) * (y : ℝ) ^ ρ₄.re : ℝ) + 2 * Real.sqrt y * Real.log y := hmain
    _ ≤ 1 / 9 * (ε * y / d.totient) + 4 / 9 * (ε * y / d.totient)
        + 2 / 27 * (ε * y / d.totient) := by linarith
    _ = 17 / 27 * (ε * y / d.totient) := by ring
    _ ≤ ε * y / d.totient := by linarith
end Carmichael.T21
end
namespace Carmichael
open Classical in
lemma zcb_eq_finsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (T : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) = ∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0}, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  have hfin : Set.Finite {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0} := finite_LZerosBox χ σ T
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  all_goals rfl
lemma logFree_of_H (h : ∃ γ₂ c₀' : ℝ, 1 ≤ γ₂ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ))) : (∃ γ₂ c₀' : ℝ, 1 ≤ γ₂ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 → ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ)) : Prop) := by
  obtain ⟨γ₂, c₀', h1, h2, h3, h⟩ := h
  refine ⟨γ₂, c₀', h1, h2, h3, fun d _ t σ ht hσ hσ1 => ?_⟩
  simpa only [zcb_eq_finsum] using h d t σ ht hσ hσ1
lemma logged_of_H (h : ∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K) : (∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧ ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 → ∑ χ : DirichletCharacter ℂ d, ((∑ ρ₄ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) (σ : ℝ) (t : ℝ)).toFinset : Finset ℂ), analyticOrderNatAt (DirichletCharacter.LFunction (χ : DirichletCharacter ℂ _)) ρ₄ : ℕ) : ℝ) ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K : Prop) := by
  obtain ⟨CH, P, c₀, K, h1, h2, h3, h4, h5, h⟩ := h
  refine ⟨CH, P, c₀, K, h1, h2, h3, h4, h5, fun d _ t σ ht hσ hσ1 => ?_⟩
  simpa only [zcb_eq_finsum] using h d t σ ht hσ hσ1
open Classical in
lemma ef_of_H (h : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
    ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n ∈ Finset.range (⌊y⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N))
          - (if χ = 1 then (y : ℂ) else 0)
          + ∑ᶠ ρ ∈ {s : ℂ | 1/2 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)‖
        ≤ 10 ^ 12 * (y * Real.log ((N : ℝ) * T * y) ^ 2 / T
            + y ^ ((5 : ℝ) / 8) * Real.log ((N : ℝ) * (T + 2)) ^ 2
            + Real.log ((N : ℝ) * T * y) ^ 2)) :
    ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
      ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n₄ ∈ Finset.range (⌊(y : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n₄ : ℂ) * (χ : DirichletCharacter ℂ _) (n₄ : ZMod _) : ℂ) - (if χ = 1 then (y : ℂ) else 0)
        + ∑ ρ ∈ ((finite_LZerosBox (χ : DirichletCharacter ℂ _) ((1/2) : ℝ) (T : ℝ)).toFinset : Finset ℂ),
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y:ℂ)^ρ/ρ)‖
      ≤ 10 ^ 12 * (y * Real.log ((N:ℝ)*T*y)^2 / T
          + y^((5:ℝ)/8) * Real.log ((N:ℝ)*(T+2))^2 + Real.log ((N:ℝ)*T*y)^2) := by
  intro N _ χ hχ y T hy hT hyN
  have h' := h χ hχ hy hT hyN
  have hfin : Set.Finite {s : ℂ | 1/2 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0} := finite_LZerosBox χ (1/2) T
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h'
  convert h' using 4 <;> rfl
open Classical in
lemma censusCount_eq (σ ν : ℝ) (K : ℕ) :
    (∑ d₄ ∈ Finset.Icc 1 (K : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) = ∑ d ∈ Finset.Icc 1 K,
        (if h : d = 0 then 0 else
          haveI : NeZero d := ⟨h⟩
          ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧
            {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ ν ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0}.Nonempty)).card) := by
  try beta_reduce
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h : d = 0
  · subst h
    simp
  · haveI : NeZero d := ⟨h⟩
    rw [dif_neg h, dif_neg h]
    congr 1
    apply Finset.filter_congr
    intro χ _
    rw [Set.Finite.toFinset_nonempty]
    all_goals rfl
open Classical in
lemma mc_of_H (h : ∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z →
    1 - σ < 2 / (10 : ℝ) ^ 12 →
    1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) →
    ((∑ d ∈ Finset.Icc 1 ⌊Z⌋₊,
        (if h : d = 0 then 0 else
          haveI : NeZero d := ⟨h⟩
          ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧
            {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ ν ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0}.Nonempty)).card) : ℕ) : ℝ)
      ≤ (10 : ℝ) ^ (1000000000 : ℕ) * (ν + 2) * Z ^ ((10 : ℝ) ^ 12 * (1 - σ))) : (∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z → 1 - σ < 2/(10 ^ 12 : ℝ) → 1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) → ((∑ d₄ ∈ Finset.Icc 1 (⌊Z⌋₊ : ℕ), ((if h₄ : (d₄ : ℕ) = 0 then ∅ else haveI : NeZero (d₄ : ℕ) := ⟨h₄⟩; ((Finset.univ : Finset (DirichletCharacter ℂ (d₄ : ℕ))).filter (fun χ₄ => χ₄.IsPrimitive ∧ (((finite_LZerosBox (χ₄ : DirichletCharacter ℂ _) (σ : ℝ) (ν : ℝ)).toFinset : Finset ℂ)).Nonempty)) : Finset (DirichletCharacter ℂ (d₄ : ℕ)))).card : ℕ) : ℝ) ≤ ((fun ν => (10 : ℝ) ^ (1000000000 : ℕ) * (ν + 2)) : ℝ → ℝ) ν * Z ^ ((10 ^ 12 : ℝ) * (1 - σ)) : Prop) := by
  intro σ ν Z hσ hσ1 hν hZ hw hf
  have h' := h σ ν Z hσ hσ1 hν hZ hw hf
  rw [← censusCount_eq] at h'
  exact h'
lemma c2_ge (ν : ℝ) (hν : 1 ≤ ν) : (13 : ℝ) ≤ (10 : ℝ) ^ (1000000000 : ℕ) * (ν + 2) := by
  have hν2 : (1 : ℝ) ≤ ν + 2 := by linarith
  have h10 : (13 : ℝ) ≤ (10 : ℝ) ^ (1000000000 : ℕ) :=
    le_trans (by norm_num : (13 : ℝ) ≤ (10 : ℝ) ^ (2 : ℕ)) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  calc (13 : ℝ) ≤ (10 : ℝ) ^ (1000000000 : ℕ) * 1 := by rw [mul_one]; exact h10
    _ ≤ (10 : ℝ) ^ (1000000000 : ℕ) * (ν + 2) :=
        mul_le_mul_of_nonneg_left hν2 (pow_nonneg (by norm_num) _)
open Classical in
theorem theta_of (h1 : ∃ γ₂ c₀' : ℝ, 1 ≤ γ₂ ∧ 1 ≤ c₀' ∧ c₀' ≤ 2 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 9/10 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ γ₂ * ((d : ℝ) * t ^ c₀') ^ ((9/2 : ℝ) * (1 - σ))) (h2 : ∃ (CH P c₀ : ℝ) (K : ℕ), 1 ≤ CH ∧ 0 ≤ P ∧ P ≤ 7/2 ∧ 1 ≤ c₀ ∧ c₀ ≤ 5/4 ∧
    ∀ (d : ℕ) [NeZero d] (t σ : ℝ), 2 ≤ t → 39/50 ≤ σ → σ ≤ 1 →
      ∑ χ : DirichletCharacter ℂ d,
          ((∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ t ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℕ) : ℝ)
        ≤ CH * ((d : ℝ) * t ^ c₀) ^ (P * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ K) (h3 : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), (χ ≠ 1 ∨ N = 1) →
    ∀ {y T : ℝ}, 100 ≤ y → 2 ≤ T → (N : ℝ) ≤ y →
      ‖(∑ n ∈ Finset.range (⌊y⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod N))
          - (if χ = 1 then (y : ℂ) else 0)
          + ∑ᶠ ρ ∈ {s : ℂ | 1/2 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0},
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) * ((y : ℂ) ^ ρ / ρ)‖
        ≤ 10 ^ 12 * (y * Real.log ((N : ℝ) * T * y) ^ 2 / T
            + y ^ ((5 : ℝ) / 8) * Real.log ((N : ℝ) * (T + 2)) ^ 2
            + Real.log ((N : ℝ) * T * y) ^ 2)) (h4 : ∀ σ ν Z : ℝ, 39/40 ≤ σ → σ ≤ 1 → 1 ≤ ν → 2 ≤ Z →
    1 - σ < 2 / (10 : ℝ) ^ 12 →
    1/1000000000 < (1 - σ) * Real.log (Z * (ν + 2)) →
    ((∑ d ∈ Finset.Icc 1 ⌊Z⌋₊,
        (if h : d = 0 then 0 else
          haveI : NeZero d := ⟨h⟩
          ((Finset.univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.IsPrimitive ∧
            {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ ν ∧ s ≠ 1 ∧
              DirichletCharacter.LFunction χ s = 0}.Nonempty)).card) : ℕ) : ℝ)
      ≤ (10 : ℝ) ^ (1000000000 : ℕ) * (ν + 2) * Z ^ ((10 : ℝ) ^ 12 * (1 - σ))) : ∀ ε : ℝ, 0 < ε → ε < 1 / 3 → ∃ D : ℕ, ∃ x₂ : ℝ, ∃ bad : ℕ → Finset ℕ,
      (∀ x, (bad x).card ≤ D) ∧ (∀ x, ∀ m ∈ bad x, 2 ≤ m) ∧
      ∀ (x : ℕ) (d : ℕ) [NeZero d] (a : ZMod d) (y : ℝ), x₂ ≤ x → IsUnit a →
        (d : ℝ) ≤ (x : ℝ) ^ (191/900 : ℝ) → (d : ℝ) * (x : ℝ) ^ (709/900 : ℝ) ≤ y → y ≤ x →
        (∀ m ∈ bad x, ¬ m ∣ d) →
        |(∑ p ∈ (Finset.Ioc 0 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod d) = a), Real.log p)
          - y / d.totient| ≤ ε * y / d.totient := by
  intro ε hε0 hε
  exact T21.theta_AP_T21 (ef_of_H h3) (fun ν => (10 : ℝ) ^ (1000000000 : ℕ) * (ν + 2)) c2_ge (mc_of_H h4) (logFree_of_H h1) (logged_of_H h2) hε0 hε
end Carmichael

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1.H1 :=
  fun h1 h2 h3 h4 => Carmichael.theta_of h1 h2 h3 h4

end OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1
