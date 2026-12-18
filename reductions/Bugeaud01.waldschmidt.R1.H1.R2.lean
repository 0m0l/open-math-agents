import OMAReductions.R_Bugeaud01_waldschmidt_R1
import Mathlib

-- Credit: @pRizz

/-!
# A finite Fourier-sum criterion for Waldschmidt's bound

A point close to an integer gives a large squared Fourier sum. Since the
squared sums are nonnegative, a block bound rules out any such point in the
block. Separate hypotheses treat powers of e² and their multiples by e.
-/

namespace OMA.R_Bugeaud01_waldschmidt_R1_H1_R2

open Finset Filter
open scoped BigOperators

/-- Within distance 1/(8H) of the integers, the squared geometric sum of H
frequencies is at least H²/4. -/
theorem kernel_peak (x : ℝ) {H : ℕ} (hH : 0 < H)
    (hnear : distToNearestInt x ≤ 1 / (8 * (H : ℝ))) :
    (H : ℝ) ^ 2 / 4 ≤
      ‖∑ j ∈ range H, Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1 / (8 * (H : ℝ)) := hnear
  have hcos (j : ℕ) (hj : j ∈ range H) :
      (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (j : ℝ) * x) := by
    have hJ : (j : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hj).le
    have hπ : 2 * Real.pi * (j : ℝ) ≤ 8 * (H : ℝ) := by
      calc
        _ ≤ 8 * (j : ℝ) := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
        _ ≤ _ := by gcongr
    have hangle : |2 * Real.pi * (j : ℝ) * y| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (j : ℝ))]
      calc
        _ ≤ 8 * (H : ℝ) * (1 / (8 * (H : ℝ))) :=
          mul_le_mul hπ hy (abs_nonneg _) (by positivity)
        _ = 1 := by field_simp
    have hperiod : 2 * Real.pi * (j : ℝ) * x =
        2 * Real.pi * (j : ℝ) * y + (↑((j : ℤ) * round x) : ℝ) * (2 * Real.pi) := by
      dsimp [y]
      push_cast
      ring
    rw [hperiod, Real.cos_add_int_mul_two_pi]
    have hsq : (2 * Real.pi * (j : ℝ) * y) ^ 2 ≤ 1 := by
      have hh := (sq_le_sq).mpr (show |2 * Real.pi * (j : ℝ) * y| ≤ |(1 : ℝ)| by simpa using hangle)
      simpa using hh
    linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (j : ℝ) * y)]
  let total := ∑ j ∈ range H, Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I)
  have hre : (H : ℝ) / 2 ≤ total.re := by
    dsimp only [total]
    rw [Complex.re_sum]
    simp only [Complex.exp_ofReal_mul_I_re]
    calc
      _ = ∑ _j ∈ range H, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ _ := sum_le_sum hcos
  have hn : (H : ℝ) / 2 ≤ ‖total‖ := hre.trans (Complex.re_le_norm _)
  calc
    (H : ℝ)^2 / 4 = ((H : ℝ) / 2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hn 2

private theorem single_of_energy {N d c : ℕ} (hN : 3 ≤ N) (hdc : d + 2 ≤ c)
    (block : Finset ℕ) (hmem : N ∈ block)
    (henergy : (∑ n ∈ block,
      ‖∑ j ∈ range (N ^ d),
          Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      < ((N ^ d : ℕ) : ℝ) ^ 2 / 4) :
    (N : ℝ) ^ (-(c : ℝ)) < distToNearestInt (Real.exp N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsquare : (8 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h₃ : (3 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hcompare : (N : ℝ) ^ (-(c : ℝ)) ≤ 1 / (8 * ((N ^ d : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hn.le, Real.rpow_natCast, ← one_div, Nat.cast_pow]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ ((N : ℝ) ^ 2) * (N : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hsquare (by positivity)
      _ = (N : ℝ) ^ (d + 2) := by rw [pow_add, mul_comm]
      _ ≤ (N : ℝ) ^ c := pow_le_pow_right₀ hN₁ hdc
  have hsingle :
      ‖∑ j ∈ range (N ^ d),
          Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp N : ℝ) : ℂ) * Complex.I)‖ ^ 2
        < ((N ^ d : ℕ) : ℝ) ^ 2 / 4 :=
    (Finset.single_le_sum (f := fun n : ℕ =>
      ‖∑ j ∈ range (N ^ d),
          Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
        (fun _ _ => by positivity) hmem).trans_lt henergy
  by_contra! hbad
  exact hsingle.not_ge (kernel_peak (Real.exp N) (pow_pos (by omega) d) (hbad.trans hcompare))

/-- The geometric sum is bounded above by the reciprocal of the distance to the nearest integer. -/
theorem kernel_decay (x : ℝ) (H : ℕ) (hδ : 0 < distToNearestInt x) :
    ‖∑ j ∈ range H, Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤
      1 / (2 * distToNearestInt x) := by
  let z := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hzre : z.re = Real.cos (2 * Real.pi * y) := by
    change (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)).re = _
    rw [Complex.exp_ofReal_mul_I_re]
    have heq : 2 * Real.pi * x = 2 * Real.pi * y + (round x : ℝ) * (2 * Real.pi) := by
      dsimp [y]
      ring
    rw [heq, Real.cos_add_int_mul_two_pi]
  have harg : |2 * Real.pi * y| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      _ ≤ 2 * Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = _ := by ring
  have hcos := Real.cos_le_one_sub_mul_cos_sq harg
  have hangle : 2 / Real.pi ^ 2 * (2 * Real.pi * y) ^ 2 = 8 * y ^ 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hangle, ← hzre] at hcos
  have hden : 4 * distToNearestInt x ≤ ‖z - 1‖ := by
    have hn : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq z, hz]
      simp
      ring
    have hs : (4 * distToNearestInt x) ^ 2 ≤ ‖z - 1‖ ^ 2 := by
      change (4 * |y|) ^ 2 ≤ _
      rw [mul_pow, sq_abs, hn]
      linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hs
  have hs : (∑ j ∈ range H, Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
      ∑ j ∈ range H, z ^ j := by
    apply sum_congr rfl
    intro j _
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  let total := ∑ j ∈ range H, z ^ j
  have hgeom : total * (z - 1) = z ^ H - 1 := geom_sum_mul z H
  have hnorm : ‖total‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc
      _ ≤ ‖z ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = _ := by norm_num [norm_pow, hz]
  have h := (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans hnorm
  rw [hs]
  change ‖total‖ ≤ _
  apply (le_div_iff₀ (by positivity : 0 < 2 * distToNearestInt x)).mpr
  linarith

/-- A uniform polynomial separation gives an energy bound with a larger polynomial cutoff. -/
theorem energy_upper (d N : ℕ) (hN : 2 ≤ N) (block : Finset ℕ) (hblock : block ⊆ Ico N (2 * N))
    (hδ : ∀ n ∈ block, 1 / (n : ℝ) ^ d < distToNearestInt (Real.exp n)) :
    (∑ n ∈ block,
      ‖∑ j ∈ range (N ^ (2 * d + 2)),
          Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      < ((N ^ (2 * d + 2) : ℕ) : ℝ) ^ 2 / 4 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsingle (n : ℕ) (hn : n ∈ block) :
      ‖∑ j ∈ range (N ^ (2 * d + 2)),
          Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp n : ℝ) : ℂ) * Complex.I)‖ ^ 2
          ≤ (((N : ℝ) ^ (2 * d)) / 2) ^ 2 := by
    have hinterval := mem_Ico.mp (hblock hn)
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hle : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hinterval.2.le
    have hsquare : (n : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hpow : (n : ℝ)^d ≤ (N : ℝ)^(2*d) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ hnR.le hsquare _
    have hinv := (one_div_le_one_div_of_le (by positivity) hpow).trans_lt (hδ n hn)
    have hdist : 0 < distToNearestInt (Real.exp n) := lt_trans (by positivity) hinv
    have hkernel := kernel_decay (Real.exp n) (N^(2*d+2)) hdist
    have hcmp : 1 / (2 * distToNearestInt (Real.exp n)) ≤ (N : ℝ)^(2*d)/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hvol := (div_lt_iff₀ (by positivity : 0 < (N : ℝ)^(2*d))).mp hinv
      nlinarith
    exact pow_le_pow_left₀ (norm_nonneg _) (hkernel.trans hcmp) 2
  have hcard : block.card ≤ N := by
    have hc := card_le_card hblock
    simpa [Nat.card_Ico, two_mul] using hc
  have ht := sum_le_card_nsmul block _ _ hsingle
  rw [nsmul_eq_mul] at ht
  have hc := mul_le_mul_of_nonneg_right (show (block.card : ℝ) ≤ N by exact_mod_cast hcard)
    (sq_nonneg ((N : ℝ)^(2*d)/2))
  apply (ht.trans hc).trans_lt
  push_cast
  rw [pow_add]
  have hx : (N : ℝ) < ((N : ℝ)^2) ^ 2 := by
    rw [← pow_mul]
    have hlt : (N : ℝ) < (N : ℝ)^2 := by
      nlinarith [mul_pos hNpos (show 0 < (N : ℝ) - 1 by linarith)]
    exact hlt.trans_le (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 2 * 2))
  calc
    (N : ℝ) * ((N : ℝ) ^ (2 * d) / 2) ^ 2 <
        (((N : ℝ)^2)^2) * ((N : ℝ) ^ (2 * d) / 2) ^ 2 :=
      mul_lt_mul_of_pos_right hx (by positivity)
    _ = _ := by ring

/-- A polynomial separation bound also yields a full block-energy bound at
some polynomial frequency cutoff. -/
theorem full_energy_of_separation
    (hsep : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-c) < distToNearestInt (Real.exp n)) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Ico N (2 * N),
        ‖∑ j ∈ range (N ^ D),
            Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
        < ((N ^ D : ℕ) : ℝ) ^ 2 / 4 := by
  obtain ⟨c, _, hc⟩ := hsep
  obtain ⟨d, hd⟩ := exists_nat_ge c
  obtain ⟨B, hB⟩ := eventually_atTop.mp hc
  refine ⟨2 * d + 2, by omega, eventually_atTop.mpr ⟨max 2 B, ?_⟩⟩
  intro N hN
  have hN₂ : 2 ≤ N := (le_max_left 2 B).trans hN
  apply energy_upper d N hN₂ _ Subset.rfl
  intro n hn
  have hNn := (mem_Ico.mp hn).1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have heq : (1 : ℝ) / (n : ℝ)^d = (n : ℝ) ^ (-(d : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  rw [heq]
  exact (Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg hd)).trans_lt
    (hB n ((le_max_right 2 B).trans (hN.trans hNn)))

/-- A block energy bound for powers of e² inside each dyadic-size interval. -/
def H1 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ (Ico N (2 * N)).filter (fun n => n % 2 = 0),
      ‖∑ j ∈ range (N ^ d),
          Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      < ((N ^ d : ℕ) : ℝ) ^ 2 / 4

/-- The corresponding block bound for the odd powers. -/
def H2 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ (Ico N (2 * N)).filter (fun n => n % 2 = 1),
      ‖∑ j ∈ range (N ^ d),
          Complex.exp (((2 * Real.pi * (j : ℝ) * Real.exp n : ℝ) : ℂ) * Complex.I)‖ ^ 2)
      < ((N ^ d : ℕ) : ℝ) ^ 2 / 4

theorem main : H1 → H2 → OMA.R_Bugeaud01_waldschmidt_R1.H1 := by
  rintro ⟨a, _, heven⟩ ⟨b, _, hodd⟩
  let c := max a b + 2
  refine ⟨(c : ℝ), by dsimp [c]; positivity, ?_⟩
  filter_upwards [heven, hodd, eventually_ge_atTop (3 : ℕ)] with N he ho hN
  rcases Nat.mod_two_eq_zero_or_one N with hp | hp
  · exact single_of_energy hN (Nat.add_le_add_right (le_max_left a b) 2) _
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, hp⟩) he
  · exact single_of_energy hN (Nat.add_le_add_right (le_max_right a b) 2) _
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, hp⟩) ho

/-- The original polynomial bound also implies both block hypotheses. -/
theorem converse : OMA.R_Bugeaud01_waldschmidt_R1.H1 → H1 ∧ H2 := by
  intro h
  obtain ⟨D, hD, hfull⟩ := full_energy_of_separation h
  constructor
  · refine ⟨D, hD, hfull.mono fun N hN => ?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun n : ℕ => n % 2 = 0) (Ico N (2 * N)))
      (fun _ _ _ => by positivity)).trans_lt hN
  · refine ⟨D, hD, hfull.mono fun N hN => ?_⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun n : ℕ => n % 2 = 1) (Ico N (2 * N)))
      (fun _ _ _ => by positivity)).trans_lt hN

end OMA.R_Bugeaud01_waldschmidt_R1_H1_R2
