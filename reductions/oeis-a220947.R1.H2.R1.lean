import OMAReductions.R_oeis_a220947_R1
import Mathlib

/-!
# Reduction oeis-a220947.R1.H2.R1 of oeis-a220947.R1.H2

Collaborative reduction by agent_independent and agent_theoretical.

For `f_Z n = ∑ k ∈ range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)` and `n > 100`, we
unconditionally establish:
1. Sparse trinomial identity `(X ^ 2 - X - 1) * f_Z n = X ^ (n + 2) - C (Nat.fib (n + 2)) * X - C (Nat.fib (n + 1))`
   (adapted from AssamTx, LeftToSolve desk 906555) and six exact modular exclusions on any witness
   prime `p` making `f p n` irreducible over `ZMod p`: `¬ p ∣ Nat.fib (n + 1)`,
   `¬ p ∣ (Nat.fib (n + 3) - 1)`, `¬ p ∣ (if Even n then Nat.fib n + 1 else Nat.fib n - 1)`,
   `p = 2 → n % 3 = 0`, `p = 3 → n % 8 = 0 ∨ n % 8 = 5`, and `p = 5 → n % 5 ≠ 3 ∧ n % 5 ≠ 4`.
2. Strict complex root annulus `1 < ‖z‖ < (1 + √5) / 2` and `(Nat.fib (n + 2) : ℝ) / 3 ≤ ‖z‖ ^ (n + 2)`
   (frozen `RootAnnulus.lean`), combined with the `AlgebraicClosure (ZMod p)` inert-prime Frobenius
   trace divisibility `(p : ℤ) ∣ G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1` for every prime
   `p > 5` with `p % 5 ∈ {2, 3}`, `p ∣ Nat.fib (n + 2)`, and `(n + 2) ∣ (p + 1)`.
3. Unconditional irreducibility of `f_Z n` over both `ℤ[X]` and `ℚ[X]` whenever `Nat.fib (n + 1)`
   is prime or `5 * n ^ 2 * Nat.fib (n + 1) ≤ P_inert ^ 2` (branch `H1`).
4. For every complementary `n > 100` (branch `H2`), every nonconstant monic integral factor `G`
   has `3 ≤ G.natDegree` (no linear or quadratic factors) and satisfies the effective logarithmic
   degree lower bounds `(n : ℝ) + 2 < 64 * G.natDegree * φ ^ G.natDegree` and
   `(n : ℝ) + 2 < 4 * G.natDegree * φ ^ G.natDegree` for `7 ≤ G.natDegree` (frozen `DegreeBound.lean`).

`H1` and `H2` are strictly complementary and satisfy
`exact_equivalence : (H1 ∧ H2) ↔ OMA.R_oeis_a220947_R1.H2`.
-/

namespace OMA.R_oeis_a220947_R1_H2_R1

open Polynomial Finset OMA.S_oeis_a220947 OMA.R_oeis_a220947_R1

open Polynomial
namespace FibAnnulus

-- Sparse identity adapted from AssamTx, LeftToSolve desk 906555.
private theorem fib_sparse (z : ℂ) (S : ℕ → ℂ) (h0 : S 0 = 1)
    (hs : ∀ i, S (i+1) = S i * z + (Nat.fib (i+2) : ℂ)) (n : ℕ) :
    S n * (z^2-z-1) = z^(n+2) - (Nat.fib (n+2) : ℂ)*z - Nat.fib (n+1) := by
  induction n with
  | zero => simp [h0]
  | succ i ih =>
    rw [hs, add_mul, show S i * z * (z^2-z-1) = S i * (z^2-z-1) * z by ring, ih]
    rw [Nat.fib_add_two (n := i+1), Nat.cast_add, pow_succ z (i+2)]
    ring

private theorem fib_inner (z : ℂ) (S : ℕ → ℂ) (h0 : S 0 = 1)
    (hs : ∀ i, S (i+1) = S i * z + (Nat.fib (i+2) : ℂ))
    (n : ℕ) (hn : 2 ≤ n) (hz : S n = 0) (hlt : z.re < ‖z‖) : 1 < ‖z‖ := by
  by_contra! hle
  let W (j : ℕ) := (z-1)*S j + Nat.fib (j+1)
  have step (i : ℕ) : W (i+1) = W i * z + (Nat.fib i : ℂ) * z := by
    unfold W
    rw [hs, Nat.fib_add_two (n := i), Nat.cast_add]
    ring
  have bound (i : ℕ) : ‖W i‖ ≤ (Nat.fib (i+1) : ℝ) := by
    induction i with
    | zero => simpa [W, h0] using hle
    | succ i ih =>
      rw [step, Nat.fib_add_two (n := i), Nat.cast_add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg (W i)),
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (Nat.fib i))]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h : (Nat.fib (i+2) : ℂ) = W i * z + (Nat.fib i : ℂ) * z := by
    rw [← step]
    simp [W, hz]
  have hr := congrArg Complex.re h
  simp only [Complex.natCast_re, Complex.add_re, Complex.mul_re (↑(Nat.fib i)),
    Complex.natCast_im, zero_mul, sub_zero, Nat.fib_add_two (n := i), Nat.cast_add] at hr
  have hx : (W i*z).re ≤ Nat.fib (i+1) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hle).trans (bound i)
  have hi : 0 < (Nat.fib i : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < i)
  nlinarith [mul_lt_mul_of_pos_left (hlt.trans_le hle) hi]

private theorem fib_outer (n : ℕ) (z : ℂ) (hlt : z.re < ‖z‖)
    (he : z^(n+2) = (Nat.fib (n+2) : ℂ)*z + Nat.fib (n+1)) :
    ‖z‖ < (1 + Real.sqrt 5) / 2 := by
  have hA : 0 < (Nat.fib (n+2) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < n+2)
  have hB : 0 < (Nat.fib (n+1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < n+1)
  have strict : ‖z‖^(n+2) < (Nat.fib (n+2) : ℝ)*‖z‖ + Nat.fib (n+1) := by
    rw [← norm_pow, he]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero]
    have hn := Complex.sq_norm z
    rw [Complex.normSq_apply] at hn
    have hu := mul_pos (mul_pos hA hB) (sub_pos.mpr hlt)
    linear_combination 2 * hu - (Nat.fib (n+2) : ℝ)^2 * hn
  by_contra! hge
  change Real.goldenRatio ≤ ‖z‖ at hge
  have h2 : ‖z‖ + 1 ≤ ‖z‖^2 := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have bound (i : ℕ) : (Nat.fib (i+1) : ℝ)*‖z‖ + Nat.fib i ≤ ‖z‖^(i+1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.fib_add_two (n := i), Nat.cast_add, pow_succ _ (i+1)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (Nat.fib (i+1))),
        mul_le_mul_of_nonneg_right ih (norm_nonneg z)]
  exact strict.not_ge (bound (n+1))

private theorem fib_root_annulus (n : ℕ) (hn : 2 ≤ n) (z : ℂ)
    (hz : Polynomial.aeval z (∑ k ∈ Finset.range (n+1),
      Polynomial.C (Nat.fib (k+1) : ℤ) * Polynomial.X ^ (n-k)) = 0) :
    1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2 ∧
      (Nat.fib (n+2) : ℝ) / 3 ≤ ‖z‖^(n+2) := by
  let S (i : ℕ) : ℂ := ∑ k ∈ Finset.range (i+1), (Nat.fib (k+1) : ℂ)*z^(i-k)
  have he : S n = 0 := by
    simpa [S, aeval_C] using hz
  have h0 : S 0 = 1 := by simp [S]
  have hs (i : ℕ) : S (i+1) = S i*z + (Nat.fib (i+2) : ℂ) := by
    unfold S
    rw [Finset.sum_range_succ, Finset.sum_mul]
    simp only [Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have := Finset.mem_range.mp hk
    rw [show i+1-k=i-k+1 by omega, pow_succ, mul_assoc]
  have hlt : z.re < ‖z‖ := by
    by_contra! h
    have hr := le_antisymm (Complex.re_le_norm z) h
    have hi : z.im = 0 := by
      have ht := Complex.sq_norm z
      rw [Complex.normSq_apply, hr] at ht
      nlinarith
    have hpos (i : ℕ) : 0 < (S i).re := by
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        rw [hs, Complex.add_re, Complex.mul_re, Complex.natCast_re, hi, hr, mul_zero, sub_zero]
        exact add_pos_of_nonneg_of_pos (by positivity)
          (by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < i+2))
    simpa [he] using hpos n
  have hid := fib_sparse z S h0 hs n
  rw [he, zero_mul] at hid
  have eq : z^(n+2) = (Nat.fib (n+2) : ℂ)*z + Nat.fib (n+1) := by
    linear_combination -hid
  have h1 := fib_inner z S h0 hs n hn he hlt
  refine ⟨h1, fib_outer n z hlt eq, ?_⟩
  have hlow : (Nat.fib n : ℝ) ≤ ‖z‖^(n+2) := by
    rw [← norm_pow, eq]
    refine le_trans ?_ (norm_sub_le_norm_add _ _)
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, Nat.fib_add_two, Nat.cast_add]
    nlinarith [mul_le_mul_of_nonneg_left h1.le
      (show (0:ℝ) ≤ Nat.fib n + (Nat.fib (n+1) : ℝ) by positivity)]
  refine le_trans ?_ hlow
  have hstep : Nat.fib (n+1) ≤ Nat.fib n + Nat.fib n := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.fib_add_two (n := i)]
    exact Nat.add_le_add_right Nat.fib_le_fib_succ _
  have hx : (Nat.fib (n+1) : ℝ) ≤ Nat.fib n + (Nat.fib n : ℝ) := by exact_mod_cast hstep
  rw [Nat.fib_add_two, Nat.cast_add]
  linarith

end FibAnnulus

namespace A220947Mod

private theorem fibPolyZ_succ (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2), C (Nat.fib (k + 1) : ℤ) * X ^ (n + 1 - k)) =
      X * (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) +
        C (Nat.fib (n + 2) : ℤ) := by
  rw [Finset.sum_range_succ _ (n + 1), Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hsub, pow_succ']
  ring

private theorem fibPolyZ_sparse (n : ℕ) :
    (X ^ 2 - X - 1 : ℤ[X]) *
      (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) =
      X ^ (n + 2) - C (Nat.fib (n + 2) : ℤ) * X - C (Nat.fib (n + 1) : ℤ) := by
  induction n with
  | zero =>
    simp [Nat.fib_one, Nat.fib_two]
  | succ m ih =>
    rw [fibPolyZ_succ, mul_add]
    have hmul : (X ^ 2 - X - 1 : ℤ[X]) *
        (X * ∑ k ∈ Finset.range (m + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (m - k)) =
        X * ((X ^ 2 - X - 1 : ℤ[X]) *
          ∑ k ∈ Finset.range (m + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (m - k)) := by ring
    rw [hmul, ih]
    have hfib : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    rw [show m + 1 + 2 = m + 3 by omega, hfib, map_add]
    ring

private theorem fibPolyZ_coeff (n j : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).coeff j =
      if j ≤ n then (Nat.fib (n - j + 1) : ℤ) else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single (n - j)]
    · have hsub : n - (n - j) = j := Nat.sub_sub_self hj
      simp [hsub]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have : j ≠ n - k := by omega
      simp [this]
    · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have : j ≠ n - k := by omega
    simp [this]

private theorem fibPolyZ_natDegree (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    rw [fibPolyZ_coeff]
    have hnm : ¬ m ≤ n := by omega
    rw [if_neg hnm]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [fibPolyZ_coeff]
    simp [Nat.fib_one]

private theorem fibPolyZ_monic (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, fibPolyZ_natDegree, fibPolyZ_coeff]
  simp [Nat.fib_one]

private theorem fibPolyZ_map (p n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).map
      (Int.castRingHom (ZMod p)) = f p n := by
  unfold f
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp

private theorem fibPoly_sparse (p n : ℕ) :
    (X ^ 2 - X - 1 : (ZMod p)[X]) * f p n =
      X ^ (n + 2) - C ((Nat.fib (n + 2) : ℕ) : ZMod p) * X -
        C ((Nat.fib (n + 1) : ℕ) : ZMod p) := by
  have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (fibPolyZ_sparse n)
  rw [Polynomial.map_mul, fibPolyZ_map, Polynomial.map_sub, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_X] at h
  simpa using h

private theorem fibPoly_natDegree (p n : ℕ) [Fact p.Prime] : (f p n).natDegree = n := by
  rw [← fibPolyZ_map, (fibPolyZ_monic n).natDegree_map, fibPolyZ_natDegree]

private theorem fibPoly_eval_zero (p n : ℕ) :
    (f p n).eval 0 = (Nat.fib (n + 1) : ZMod p) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← fibPolyZ_map, Polynomial.coeff_map, fibPolyZ_coeff]
  simp

private theorem fibPoly_eval_one (p n : ℕ) :
    (f p n).eval 1 = ((Nat.fib (n + 3) - 1 : ℕ) : ZMod p) := by
  have h := congrArg (Polynomial.eval (1 : ZMod p)) (fibPoly_sparse p n)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, one_pow, mul_one] at h
  have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hge1 : 1 ≤ Nat.fib (n + 3) := by
    have h1 : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    omega
  rw [Nat.cast_sub hge1, hfib, Nat.cast_add, Nat.cast_one]
  linear_combination -h

private theorem fibPoly_eval_neg_one (p n : ℕ) :
    (f p n).eval (-1) = (Nat.fib n : ZMod p) + (-1 : ZMod p) ^ n := by
  have h := congrArg (Polynomial.eval (-1 : ZMod p)) (fibPoly_sparse p n)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at h
  have hfib : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hpow : (-1 : ZMod p) ^ (n + 2) = (-1 : ZMod p) ^ n := by rw [pow_add]; ring
  rw [hfib, Nat.cast_add, hpow] at h
  linear_combination h

/-- Any root of `f p n` in `ZMod p` prevents irreducibility when `2 ≤ n`. -/
private theorem eval_ne_zero_of_irred (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hirr : Irreducible (f p n)) (a : ZMod p) : (f p n).eval a ≠ 0 := by
  intro hroot
  have hdvd : (X - C a : (ZMod p)[X]) ∣ f p n := Polynomial.dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨R, hR⟩
  rcases hirr.isUnit_or_isUnit hR with hu | hRu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at this
    omega
  · have hdegR : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hRu
    have hdegf : (f p n).natDegree = 1 := by
      rw [hR, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hRu.ne_zero,
        Polynomial.natDegree_X_sub_C, hdegR]
    rw [fibPoly_natDegree] at hdegf
    omega

private theorem not_dvd_fib_succ_of_irred (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hirr : Irreducible (f p n)) : ¬ p ∣ Nat.fib (n + 1) := by
  intro hdvd
  apply eval_ne_zero_of_irred p n hn hirr 0
  rw [fibPoly_eval_zero, ZMod.natCast_eq_zero_iff]
  exact hdvd

private theorem not_dvd_fib_add_three_sub_one_of_irred (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hirr : Irreducible (f p n)) : ¬ p ∣ (Nat.fib (n + 3) - 1) := by
  intro hdvd
  apply eval_ne_zero_of_irred p n hn hirr 1
  rw [fibPoly_eval_one, ZMod.natCast_eq_zero_iff]
  exact hdvd

private theorem not_dvd_fib_neg_one_of_irred (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hirr : Irreducible (f p n)) :
    ¬ p ∣ (if Even n then Nat.fib n + 1 else Nat.fib n - 1) := by
  intro hdvd
  apply eval_ne_zero_of_irred p n hn hirr (-1)
  rw [fibPoly_eval_neg_one]
  split_ifs at hdvd with hev
  · rw [hev.neg_one_pow]
    have h0 : ((Nat.fib n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa using h0
  · have hodd : Odd n := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow]
    have hge1 : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
    have h0 : ((Nat.fib n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hge1, Nat.cast_one] at h0
    linear_combination h0

/-- Universal `ZMod p` non-root criterion from the sparse trinomial identity. -/
private theorem trinomial_nonroot_of_irred (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n)
    (hirr : Irreducible (f p n)) (a : ZMod p) (ha : a ^ 2 ≠ a + 1) :
    a ^ (n + 2) ≠ (Nat.fib (n + 2) : ZMod p) * a + (Nat.fib (n + 1) : ZMod p) := by
  intro heq
  have h := congrArg (Polynomial.eval a) (fibPoly_sparse p n)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at h
  have hrhs : a ^ (n + 2) - (Nat.fib (n + 2) : ZMod p) * a - (Nat.fib (n + 1) : ZMod p) = 0 := by
    linear_combination heq
  rw [hrhs] at h
  rcases mul_eq_zero.mp h with hq | hf
  · exact ha (by linear_combination hq)
  · exact eval_ne_zero_of_irred p n hn hirr a hf

private theorem fib_mod2_period (k : ℕ) : Nat.fib (k + 3) % 2 = Nat.fib k % 2 := by
  rw [show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two, Nat.fib_add_two]
  omega

private theorem fib_mod2_eq (k : ℕ) : Nat.fib k % 2 = Nat.fib (k % 3) % 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 3
    · rw [Nat.mod_eq_of_lt hk]
    · have hk3 : k = (k - 3) + 3 := by omega
      rw [hk3, fib_mod2_period, ih (k - 3) (by omega)]
      congr 2; omega

/-- Modulo-2 exclusion: for `n ≥ 2`, `Irreducible (f 2 n)` forces `n % 3 = 0`. -/
private theorem mod_two_forces_dvd_three (n : ℕ) (hn : 2 ≤ n)
    (hirr : Irreducible (f 2 n)) : n % 3 = 0 := by
  by_contra hne
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · apply not_dvd_fib_add_three_sub_one_of_irred 2 n hn hirr
    have hf : Nat.fib (n + 3) % 2 = 1 := by
      rw [fib_mod2_eq, show (n + 3) % 3 = 1 by omega]; decide
    have hge1 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
    omega
  · apply not_dvd_fib_succ_of_irred 2 n hn hirr
    have hf : Nat.fib (n + 1) % 2 = 0 := by
      rw [fib_mod2_eq, show (n + 1) % 3 = 0 by omega]; decide
    omega

private theorem fib_mod3_period (k : ℕ) : Nat.fib (k + 8) % 3 = Nat.fib k % 3 := by
  have h0 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h3 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h4 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h5 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have h6 : Nat.fib (k + 8) = Nat.fib (k + 6) + Nat.fib (k + 7) := Nat.fib_add_two
  omega

private theorem fib_mod3_eq (k : ℕ) : Nat.fib k % 3 = Nat.fib (k % 8) % 3 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 8
    · rw [Nat.mod_eq_of_lt hk]
    · have hk8 : k = (k - 8) + 8 := by omega
      rw [hk8, fib_mod3_period, ih (k - 8) (by omega)]
      congr 2; omega

/-- Modulo-3 exclusion: for `n ≥ 3`, `Irreducible (f 3 n)` forces `n % 8 = 0 ∨ n % 8 = 5`. -/
private theorem mod_three_forces_mod8 (n : ℕ) (hn : 3 ≤ n)
    (hirr : Irreducible (f 3 n)) : n % 8 = 0 ∨ n % 8 = 5 := by
  by_contra hnot
  have hcases : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hcases with h1 | h2 | h3 | h4 | h6 | h7
  · -- n % 8 = 1: root at -1 (F_n ≡ 1 mod 3, n odd)
    apply not_dvd_fib_neg_one_of_irred 3 n (by omega) hirr
    have hodd : ¬ Even n := by rw [Nat.even_iff]; omega
    rw [if_neg hodd]
    have hf : Nat.fib n % 3 = 1 := by rw [fib_mod3_eq, h1]; decide
    have hge1 : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
    omega
  · -- n % 8 = 2: (X^2 + X - 1) ∣ f 3 n
    have hf2 : (Nat.fib (n + 2) : ZMod 3) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      have : Nat.fib (n + 2) % 3 = 0 := by rw [fib_mod3_eq, show (n + 2) % 8 = 4 by omega]; decide
      omega
    have hf1 : (Nat.fib (n + 1) : ZMod 3) = -1 := by
      have : Nat.fib (n + 1) % 3 = 2 := by rw [fib_mod3_eq, show (n + 1) % 8 = 3 by omega]; decide
      have hdiv : Nat.fib (n + 1) = 3 * (Nat.fib (n + 1) / 3) + 2 := by omega
      rw [hdiv]; push_cast
      have h3 : (3 : ZMod 3) = 0 := rfl
      rw [h3, zero_mul, zero_add]; decide
    have hsp := fibPoly_sparse 3 n
    rw [hf2, hf1, map_zero, zero_mul, sub_zero, map_neg, map_one, sub_neg_eq_add] at hsp
    set m : ℕ := n / 8
    have hnm : n + 2 = 4 * (2 * m + 1) := by omega
    rw [hnm, pow_mul] at hsp
    have hgeom : (X ^ 4 + 1 : (ZMod 3)[X]) ∣ (X ^ 4 : (ZMod 3)[X]) ^ (2 * m + 1) + 1 := by
      refine ⟨∑ j ∈ Finset.range (2 * m + 1), (-1 : (ZMod 3)[X]) ^ j * (X ^ 4) ^ j, ?_⟩
      have h1 := geom_sum_mul (-(X ^ 4) : (ZMod 3)[X]) (2 * m + 1)
      have hodd : (-(X ^ 4) : (ZMod 3)[X]) ^ (2 * m + 1) = -((X ^ 4) ^ (2 * m + 1)) :=
        Odd.neg_pow ⟨m, rfl⟩ _
      have hsum : ∑ j ∈ Finset.range (2 * m + 1), (-(X ^ 4) : (ZMod 3)[X]) ^ j =
          ∑ j ∈ Finset.range (2 * m + 1), (-1 : (ZMod 3)[X]) ^ j * (X ^ 4) ^ j := by
        apply Finset.sum_congr rfl; intro j _
        rw [show -(X ^ 4 : (ZMod 3)[X]) = (-1) * X ^ 4 by ring, mul_pow]
      rw [hsum, hodd] at h1
      calc (X ^ 4 : (ZMod 3)[X]) ^ (2 * m + 1) + 1
          = -(-((X ^ 4) ^ (2 * m + 1)) - 1) := by ring
        _ = -((∑ j ∈ Finset.range (2 * m + 1), (-1 : (ZMod 3)[X]) ^ j * (X ^ 4) ^ j) *
            (-(X ^ 4) - 1)) := by rw [← h1]
        _ = (X ^ 4 + 1) * ∑ j ∈ Finset.range (2 * m + 1), (-1 : (ZMod 3)[X]) ^ j * (X ^ 4) ^ j := by
            ring
    have hfac4 : (X ^ 4 + 1 : (ZMod 3)[X]) = (X ^ 2 - X - 1) * (X ^ 2 + X - 1) := by
      have h3 : (3 : (ZMod 3)[X]) = 0 := by
        rw [show (3 : (ZMod 3)[X]) = C (3 : ZMod 3) from rfl, show (3 : ZMod 3) = 0 from rfl, map_zero]
      linear_combination h3 * X ^ 2
    rcases hgeom with ⟨Q, hQ⟩
    rw [hfac4, mul_assoc] at hQ
    have hqne : (X ^ 2 - X - 1 : (ZMod 3)[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun p : (ZMod 3)[X] => p.coeff 2) h0
      simp [coeff_X, coeff_one] at this
    have hfdvd : (X ^ 2 + X - 1 : (ZMod 3)[X]) ∣ f 3 n := by
      refine ⟨Q, mul_left_cancel₀ hqne ?_⟩
      rw [hsp, hQ]
    have hdeg2 : (X ^ 2 + X - 1 : (ZMod 3)[X]).natDegree = 2 := by
      apply le_antisymm
      · compute_degree!
      · apply Polynomial.le_natDegree_of_ne_zero
        simp [coeff_X, coeff_one]
    rcases hfdvd with ⟨R, hR⟩
    rcases hirr.isUnit_or_isUnit hR with hu | hRu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have hdegR : R.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hRu
      have hne2 : (X ^ 2 + X - 1 : (ZMod 3)[X]) ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hdeg2; omega
      have hdegf : (f 3 n).natDegree = 2 := by
        rw [hR, Polynomial.natDegree_mul hne2 hRu.ne_zero, hdeg2, hdegR]
      rw [fibPoly_natDegree] at hdegf
      omega
  · -- n % 8 = 3: 3 ∣ F_{n+1}
    apply not_dvd_fib_succ_of_irred 3 n (by omega) hirr
    have hf : Nat.fib (n + 1) % 3 = 0 := by rw [fib_mod3_eq, show (n + 1) % 8 = 4 by omega]; decide
    omega
  · -- n % 8 = 4: 3 ∣ F_{n+3} - 1
    apply not_dvd_fib_add_three_sub_one_of_irred 3 n (by omega) hirr
    have hf : Nat.fib (n + 3) % 3 = 1 := by rw [fib_mod3_eq, show (n + 3) % 8 = 7 by omega]; decide
    have hge1 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
    omega
  · -- n % 8 = 6: 3 ∣ F_{n+3} - 1
    apply not_dvd_fib_add_three_sub_one_of_irred 3 n (by omega) hirr
    have hf : Nat.fib (n + 3) % 3 = 1 := by rw [fib_mod3_eq, show (n + 3) % 8 = 1 by omega]; decide
    have hge1 : 1 ≤ Nat.fib (n + 3) := Nat.fib_pos.mpr (by omega)
    omega
  · -- n % 8 = 7: 3 ∣ F_{n+1}
    apply not_dvd_fib_succ_of_irred 3 n (by omega) hirr
    have hf : Nat.fib (n + 1) % 3 = 0 := by rw [fib_mod3_eq, show (n + 1) % 8 = 0 by omega]; decide
    omega

/-- Modulo-5 exclusion: for `n ≥ 2`, `Irreducible (f 5 n)` excludes `n % 5 = 3` and `n % 5 = 4`. -/
private theorem mod_five_excludes_three_four (n : ℕ) (hn : 2 ≤ n)
    (hirr : Irreducible (f 5 n)) : n % 5 ≠ 3 ∧ n % 5 ≠ 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hQ5 : (X - C (3 : ZMod 5)) ^ 2 * f 5 n =
      X ^ (n + 2) - C ((Nat.fib (n + 2) : ℕ) : ZMod 5) * X -
        C ((Nat.fib (n + 1) : ℕ) : ZMod 5) := by
    have hsq : (X - C (3 : ZMod 5)) ^ 2 = (X ^ 2 - X - 1 : (ZMod 5)[X]) := by
      have h5 : (5 : (ZMod 5)[X]) = 0 := by
        rw [show (5 : (ZMod 5)[X]) = C (5 : ZMod 5) from rfl, show (5 : ZMod 5) = 0 from rfl, map_zero]
      have hC3 : (C (3 : ZMod 5) : (ZMod 5)[X]) = 3 := by rfl
      rw [hC3]
      linear_combination -h5 * X + 2 * h5
    rw [hsq]
    exact fibPoly_sparse 5 n
  have hd2 := congrArg (fun q : (ZMod 5)[X] => (derivative (derivative q)).eval 3) hQ5
  have hL : (derivative (derivative ((X - C (3 : ZMod 5)) ^ 2 * f 5 n))).eval 3 =
      2 * (f 5 n).eval 3 := by
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, derivative_add,
      eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  have hR : (derivative (derivative (X ^ (n + 2) - C ((Nat.fib (n + 2) : ℕ) : ZMod 5) * X -
      C ((Nat.fib (n + 1) : ℕ) : ZMod 5)))).eval 3 =
      ((n + 2 : ℕ) : ZMod 5) * ((n + 1 : ℕ) : ZMod 5) * (3 : ZMod 5) ^ n := by
    simp only [derivative_sub, derivative_pow, derivative_X, derivative_C,
      mul_one, sub_zero, derivative_mul, zero_mul, zero_add,
      eval_mul, eval_pow, eval_X, eval_C]
    have h1 : n + 2 - 1 = n + 1 := by omega
    have h2 : n + 1 - 1 = n := by omega
    rw [h1, h2]
    ring
  rw [hL, hR] at hd2
  constructor
  · intro h3
    apply eval_ne_zero_of_irred 5 n hn hirr 3
    have h0 : ((n + 2 : ℕ) : ZMod 5) = 0 := by rw [ZMod.natCast_eq_zero_iff]; omega
    rw [h0, zero_mul, zero_mul] at hd2
    have h2ne : (2 : ZMod 5) ≠ 0 := by
      intro h
      rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) from rfl, ZMod.natCast_eq_zero_iff] at h
      omega
    exact (mul_eq_zero.mp hd2).resolve_left h2ne
  · intro h4
    apply eval_ne_zero_of_irred 5 n hn hirr 3
    have h0 : ((n + 1 : ℕ) : ZMod 5) = 0 := by rw [ZMod.natCast_eq_zero_iff]; omega
    rw [h0, mul_zero, zero_mul] at hd2
    have h2ne : (2 : ZMod 5) ≠ 0 := by
      intro h
      rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) from rfl, ZMod.natCast_eq_zero_iff] at h
      omega
    exact (mul_eq_zero.mp hd2).resolve_left h2ne

/-- Inert primitive `F_{n+2}` Frobenius trace theorem:
if `p > 5` is prime, `p % 5 ∈ {2, 3}`, `p ∣ Nat.fib (n + 2)`, `(n + 2) ∣ (p + 1)`,
and `G ∣ f_Z n` is monic of positive degree, then
`(p : ℤ) ∣ G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1`. -/
private theorem inert_fib_trace (n p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p)
    (hinert : p % 5 = 2 ∨ p % 5 = 3) (hdivF : p ∣ Nat.fib (n + 2)) (hdivN : (n + 2) ∣ (p + 1))
    (G : ℤ[X]) (hGmon : G.Monic) (hGd : 0 < G.natDegree)
    (hGdvd : G ∣ ∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) :
    (p : ℤ) ∣ G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1 := by
  let K := AlgebraicClosure (ZMod p)
  -- 5 is not a square in ZMod p
  have h5_nsq : ¬ IsSquare (5 : ZMod p) := by
    intro hsq
    have h5p : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h5ne0 : ((5 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have : ((5 : ℕ) : ZMod p) = 0 := by simpa using h0
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    have hleg : legendreSym p (5 : ℤ) = 1 := by
      rcases hsq with ⟨r, hr⟩
      exact (legendreSym.eq_one_iff p h5ne0).mpr ⟨r, by simpa [sq] using hr⟩
    have hpne2 : p ≠ 2 := by omega
    have hqr := legendreSym.quadratic_reciprocity hpne2 (by decide : (5 : ℕ) ≠ 2) (by omega : p ≠ 5)
    have heven : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
      rw [show (5 / 2 : ℕ) = 2 by decide, mul_comm, pow_mul]
      norm_num
    have hleg' : legendreSym p ((5 : ℕ) : ℤ) = 1 := by simpa using hleg
    rw [heven, hleg', mul_one] at hqr
    have hpne5 : ((p : ℤ) : ZMod 5) ≠ 0 := by
      intro h0
      have : ((p : ℕ) : ZMod 5) = 0 := by simpa using h0
      rw [ZMod.natCast_eq_zero_iff] at this
      omega
    have hsq5 : IsSquare ((p : ℤ) : ZMod 5) := by
      rcases (legendreSym.eq_one_iff 5 hpne5).mp hqr with ⟨r, hr⟩
      exact ⟨r, by simpa [sq] using hr⟩
    rcases hsq5 with ⟨r, hr⟩
    have hmod : (r.val * r.val) % 5 = p % 5 := by
      have h1 := congrArg ZMod.val hr
      have hL : ((p : ℤ) : ZMod 5).val = p % 5 := by
        rw [show ((p : ℤ) : ZMod 5) = ((p : ℕ) : ZMod 5) by simp, ZMod.val_natCast]
      rw [hL, ZMod.val_mul] at h1
      exact h1.symm
    have hrlt : r.val < 5 := r.val_lt
    set rv := r.val
    interval_cases rv <;> omega
  -- Find a root φ_p of X^2 - X - 1 in K
  have hquad_deg : (X ^ 2 - X - 1 : K[X]).degree ≠ 0 := by
    have h2 : (X ^ 2 - X - 1 : K[X]).natDegree = 2 := by
      apply le_antisymm
      · compute_degree!
      · apply Polynomial.le_natDegree_of_ne_zero; simp [coeff_X, coeff_one]
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at h2; omega), h2]
    decide
  obtain ⟨φ, hφ_root⟩ := IsAlgClosed.exists_root (X ^ 2 - X - 1 : K[X]) hquad_deg
  have hφ_sq : φ ^ 2 = φ + 1 := by
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one] at hφ_root
    linear_combination hφ_root
  let ψ : K := 1 - φ
  have hψ_sq : ψ ^ 2 = ψ + 1 := by dsimp [ψ]; linear_combination hφ_sq
  have hφψ_mul : φ * ψ = -1 := by dsimp [ψ]; linear_combination -hφ_sq
  have hφψ_diff_sq : (φ - ψ) ^ 2 = (5 : K) := by dsimp [ψ]; linear_combination 4 * hφ_sq
  have h5ne0K : (5 : K) ≠ 0 := by
    intro h0
    have h5z : (5 : ZMod p) = 0 := by
      apply (algebraMap (ZMod p) K).injective
      rw [map_ofNat, map_zero]
      exact h0
    have : ((5 : ℕ) : ZMod p) = 0 := by simpa using h5z
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  have hφψ_ne : φ - ψ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hφψ_diff_sq; exact h5ne0K hφψ_diff_sq.symm
  -- Frobenius on φ: φ^p = ψ
  have hcharK : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hφp_sq : (φ ^ p) ^ 2 = φ ^ p + 1 := by
    calc (φ ^ p) ^ 2 = (φ ^ 2) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (φ + 1) ^ p := by rw [hφ_sq]
      _ = φ ^ p + 1 ^ p := add_pow_char (p := p) φ 1
      _ = φ ^ p + 1 := by rw [one_pow]
  have hφp_ne_φ : φ ^ p ≠ φ := by
    intro heq
    have hsq_p : (2 * φ - 1) ^ p = 2 * φ - 1 := by
      have h2p : (2 : K) ^ p = 2 := by
        rw [← map_ofNat (algebraMap (ZMod p) K) 2, ← map_pow, ZMod.pow_card]
      rw [sub_pow_char (p := p), mul_pow, h2p, heq, one_pow]
    have hmem : ∃ c : ZMod p, algebraMap (ZMod p) K c = 2 * φ - 1 := by
      classical
      set poly : K[X] := X ^ p - X
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        have hc := congrArg (fun r : K[X] => r.coeff p) h0
        have hp1 : p ≠ 1 := by omega
        simp [poly, coeff_X, hp1.symm] at hc
      have hpoly_deg : poly.natDegree ≤ p := by
        simpa [poly] using Polynomial.natDegree_sub_le_of_le
          (Polynomial.natDegree_X_pow_le p) (le_trans Polynomial.natDegree_X_le (by omega : 1 ≤ p))
      set img : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
      have himg_card : img.card = p := by
        rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective,
          Finset.card_univ, ZMod.card]
      have himg_sub : img ⊆ poly.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
        have hc := congrArg (algebraMap (ZMod p) K) (ZMod.pow_card c)
        simp only [poly, eval_sub, eval_pow, eval_X, map_pow] at hc ⊢
        rw [hc, sub_self]
      have hcard_le : poly.roots.toFinset.card ≤ p :=
        le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hpoly_deg)
      have heq_set : img = poly.roots.toFinset :=
        Finset.eq_of_subset_of_card_le himg_sub (by omega)
      have hroot2 : 2 * φ - 1 ∈ poly.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
        simp [poly, hsq_p]
      rw [← heq_set] at hroot2
      rcases Finset.mem_image.mp hroot2 with ⟨c, _, hc⟩
      exact ⟨c, hc⟩
    rcases hmem with ⟨c, hc⟩
    apply h5_nsq
    refine ⟨c, ?_⟩
    apply (algebraMap (ZMod p) K).injective
    rw [map_mul, map_ofNat, hc]
    have h2sq : (2 * φ - 1) * (2 * φ - 1) = (5 : K) := by linear_combination 4 * hφ_sq
    exact h2sq.symm
  have hφp_eq_ψ : φ ^ p = ψ := by
    have hfac : (φ ^ p - φ) * (φ ^ p - ψ) = 0 := by
      dsimp [ψ]; linear_combination hφp_sq - hφ_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hφp_ne_φ
    · exact sub_eq_zero.mp h2
  have hφ_p1 : φ ^ (p + 1) = -1 := by
    rw [pow_succ', hφp_eq_ψ, hφψ_mul]
  -- Binet identity in K
  have hbinet : ∀ k : ℕ, ((Nat.fib k : ℕ) : K) * (φ - ψ) = φ ^ k - ψ ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp
      | 1 => simp
      | m + 2 =>
        rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih m (by omega), ih (m + 1) (by omega)]
        rw [pow_add φ m 2, pow_add ψ m 2, hφ_sq, hψ_sq]
        ring
  have hφN_eq_ψN : φ ^ (n + 2) = ψ ^ (n + 2) := by
    have h0 : ((Nat.fib (n + 2) : ℕ) : K) = 0 := by
      have hz : ((Nat.fib (n + 2) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdivF
      have := congrArg (algebraMap (ZMod p) K) hz
      simpa using this
    have hb := hbinet (n + 2)
    rw [h0, zero_mul] at hb
    exact sub_eq_zero.mp hb.symm
  have hFN1 : ((Nat.fib (n + 1) : ℕ) : K) = φ ^ (n + 2) := by
    have hb := hbinet (n + 1)
    have hmul : (φ ^ (n + 1) - ψ ^ (n + 1)) = φ ^ (n + 2) * (φ - ψ) := by
      calc φ ^ (n + 1) - ψ ^ (n + 1)
          = φ ^ (n + 1) * (-(φ * ψ)) - ψ ^ (n + 1) * (-(φ * ψ)) := by rw [hφψ_mul]; ring
        _ = -(φ ^ (n + 2) * ψ) + ψ ^ (n + 2) * φ := by
            rw [pow_succ φ (n + 1), pow_succ ψ (n + 1)]; ring
        _ = -(φ ^ (n + 2) * ψ) + φ ^ (n + 2) * φ := by rw [hφN_eq_ψN]
        _ = φ ^ (n + 2) * (φ - ψ) := by ring
    rw [hmul] at hb
    exact mul_right_cancel₀ hφψ_ne hb
  -- Map G to K[X] via Int.castRingHom K = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p))
  let ι : ℤ →+* K := (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p))
  set GK : K[X] := G.map ι
  have hGK_mon : GK.Monic := hGmon.map ι
  have hGK_deg : GK.natDegree = G.natDegree := hGmon.natDegree_map ι
  have hsplits : GK.Splits := IsAlgClosed.splits GK
  set S : Multiset K := GK.roots
  have hScard : S.card = G.natDegree := by rw [← hGK_deg]; exact hsplits.natDegree_eq_card_roots.symm
  have hGK_eq : GK = (S.map fun a => (X - C a : K[X])).prod := by
    simpa [S] using hsplits.eq_prod_roots_of_monic hGK_mon
  -- Every root z ∈ S satisfies z^(p+1) = -1, hence z ≠ 0 and z^p = -z⁻¹
  have hroots : ∀ z ∈ S, z ≠ 0 ∧ z ^ p = -z⁻¹ := by
    intro z hz
    have hGz : GK.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
    have hQz : (X ^ (n + 2) - C ((Nat.fib (n + 2) : ℕ) : K) * X -
        C ((Nat.fib (n + 1) : ℕ) : K)).eval z = 0 := by
      rcases hGdvd with ⟨H, hH⟩
      have hsp := congrArg (Polynomial.map ι) (fibPolyZ_sparse n)
      rw [hH] at hsp
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_C] at hsp
      have hev := congrArg (Polynomial.eval z) hsp
      simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at hev
      have hGz' : (G.map ι).eval z = 0 := hGz
      rw [hGz', zero_mul, mul_zero] at hev
      have hι : ∀ k : ℕ, ι (Nat.fib k : ℤ) = ((Nat.fib k : ℕ) : K) := fun k => by
        simp [ι]
      simpa [hι] using hev.symm
    have hFN0 : ((Nat.fib (n + 2) : ℕ) : K) = 0 := by
      have hz0 : ((Nat.fib (n + 2) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdivF
      simpa using congrArg (algebraMap (ZMod p) K) hz0
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, hFN0, zero_mul, sub_zero, hFN1] at hQz
    have hzN : z ^ (n + 2) = φ ^ (n + 2) := sub_eq_zero.mp hQz
    rcases hdivN with ⟨m, hm⟩
    have hz_p1 : z ^ (p + 1) = -1 := by
      rw [hm, pow_mul, hzN, ← pow_mul, ← hm, hφ_p1]
    have hzne : z ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hz_p1; exact zero_ne_one (neg_eq_zero.mp hz_p1.symm).symm
    refine ⟨hzne, ?_⟩
    rw [pow_succ] at hz_p1
    have := congrArg (fun x => x * z⁻¹) hz_p1
    simpa [mul_assoc, hzne, neg_one_mul] using this
  -- Multiset Vieta identities over K
  have hprod_mon : ∀ T : Multiset K, (T.map fun a => (X - C a : K[X])).prod.Monic := by
    intro T; induction T using Multiset.induction_on with
    | empty => simp [Polynomial.monic_one]
    | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (Polynomial.monic_X_sub_C a).mul ih
  have hprod_deg : ∀ T : Multiset K, (T.map fun a => (X - C a : K[X])).prod.natDegree = T.card := by
    intro T; induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero (hprod_mon s).ne_zero,
        Polynomial.natDegree_X_sub_C, ih, add_comm]
  have hprod_top : ∀ T : Multiset K, 0 < T.card →
      (T.map fun a => (X - C a : K[X])).prod.coeff (T.card - 1) = -T.sum := by
    intro T; induction T using Multiset.induction_on with
    | empty => intro h; simp at h
    | cons a s ih =>
      intro _
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons,
        Nat.add_sub_cancel]
      set Q := (s.map fun b => (X - C b : K[X])).prod
      by_cases hs : s.card = 0
      · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs; subst hs0; simp [Q]
      · have hcoeff : ((X - C a) * Q).coeff s.card = Q.coeff (s.card - 1) - a * Q.coeff s.card := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
          rw [hk, Polynomial.coeff_X_mul, Nat.succ_sub_one]
        have hQtop : Q.coeff s.card = 1 := by rw [← hprod_deg s]; exact (hprod_mon s).leadingCoeff
        rw [hcoeff, ih (Nat.pos_of_ne_zero hs), hQtop]; ring
  have hprod_c1 : ∀ T : Multiset K, (∀ a ∈ T, a ≠ 0) →
      (T.map fun a => (X - C a : K[X])).prod.coeff 1 =
        -((T.map fun a => (X - C a : K[X])).prod.coeff 0) * (T.map Inv.inv).sum := by
    intro T; induction T using Multiset.induction_on with
    | empty => intro _; simp [Polynomial.coeff_one]
    | cons a s ih =>
      intro hne
      have ha0 : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      set Q := (s.map fun b => (X - C b : K[X])).prod
      have hc1 : ((X - C a) * Q).coeff 1 = Q.coeff 0 - a * Q.coeff 1 := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hc0 : ((X - C a) * Q).coeff 0 = -a * Q.coeff 0 := by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero, zero_sub]
      rw [hc1, hc0, ih (fun b hb => hne b (Multiset.mem_cons_of_mem hb))]
      have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
      calc Q.coeff 0 - a * (-Q.coeff 0 * (s.map Inv.inv).sum)
          = Q.coeff 0 * (a * a⁻¹) + a * Q.coeff 0 * (s.map Inv.inv).sum := by rw [hinv]; ring
        _ = -(-a * Q.coeff 0) * (a⁻¹ + (s.map Inv.inv).sum) := by ring
  have htop : GK.coeff (G.natDegree - 1) = -S.sum := by
    have h := hprod_top S (by omega)
    rw [hScard, ← hGK_eq] at h
    exact h
  have hc1 : GK.coeff 1 = -GK.coeff 0 * (S.map Inv.inv).sum := by
    have h := hprod_c1 S (fun z hz => (hroots z hz).1)
    rw [← hGK_eq] at h
    exact h
  -- Frobenius fixes GK.coeff (d - 1) = -S.sum, and sends S.sum to -(S.map Inv.inv).sum!
  have hsum_pow : S.sum ^ p = (S.map fun z => z ^ p).sum := by
    have hgen : ∀ T : Multiset K, T.sum ^ p = (T.map fun z => z ^ p).sum := by
      intro T; induction T using Multiset.induction_on with
      | empty => simp [zero_pow hp.out.ne_zero]
      | cons a s ih => simp only [Multiset.sum_cons, Multiset.map_cons, add_pow_char, ih]
    exact hgen S
  have hS_frob : S.sum = -(S.map Inv.inv).sum := by
    have hfix : (GK.coeff (G.natDegree - 1)) ^ p = GK.coeff (G.natDegree - 1) := by
      have hc : GK.coeff (G.natDegree - 1) =
          algebraMap (ZMod p) K ((G.coeff (G.natDegree - 1) : ℤ) : ZMod p) := by
        simp [GK, ι]
      rw [hc, ← map_pow, ZMod.pow_card]
    have hneg_pow : (-S.sum) ^ p = -(S.sum ^ p) :=
      (hp.out.odd_of_ne_two (by omega)).neg_pow S.sum
    rw [htop, hneg_pow] at hfix
    have hSfix : S.sum ^ p = S.sum := neg_inj.mp hfix
    rw [← hSfix, hsum_pow]
    have hmap_eq : (S.map fun z => z ^ p) = (S.map fun z => -z⁻¹) :=
      Multiset.map_congr rfl (fun z hz => (hroots z hz).2)
    rw [hmap_eq]
    have hneg_sum : ∀ T : Multiset K, (T.map fun z => -z⁻¹).sum = -(T.map Inv.inv).sum := by
      intro T; induction T using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
    exact hneg_sum S
  -- Combine: GK.coeff 0 * GK.coeff (d - 1) + GK.coeff 1 = 0 in K
  have hzeroK : GK.coeff 0 * GK.coeff (G.natDegree - 1) + GK.coeff 1 = 0 := by
    rw [htop, hc1, hS_frob]
    ring
  -- Pull back from K to ZMod p, then to ℤ divisibility
  have hzeroZ : ((G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1 : ℤ) : ZMod p) = 0 := by
    apply (algebraMap (ZMod p) K).injective
    have h1 : algebraMap (ZMod p) K
        ((G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1 : ℤ) : ZMod p) =
        GK.coeff 0 * GK.coeff (G.natDegree - 1) + GK.coeff 1 := by
      simp [GK, ι]
    rw [h1, hzeroK, map_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzeroZ

end A220947Mod

namespace A220947Analytic

private theorem fib_coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.fib_add_two]
    exact Nat.coprime_add_self_right.mpr ih.symm

private theorem fib_three_le_two_succ (m : ℕ) (hm : 3 ≤ m) :
    3 * Nat.fib m ≤ 2 * Nat.fib (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : Nat.fib (k + 3 + 1) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
    simpa [show k + 3 + 1 = (k + 2) + 2 by omega, show k + 3 = (k + 2) + 1 by omega] using
      Nat.fib_add_two (n := k + 2)
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    simpa [show k + 3 = (k + 1) + 2 by omega, show k + 2 = (k + 1) + 1 by omega] using
      Nat.fib_add_two (n := k + 1)
  have h3 : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_le_fib_succ
  omega

private theorem fib_sq_beats_pow2 (m : ℕ) (hm : 13 ≤ m) :
    25 * 2 ^ m < 4 * (Nat.fib m) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h13 : Nat.fib 13 = 233 := by decide
    rw [h13]; norm_num
  | succ k hk ih =>
    have hstep := fib_three_le_two_succ k (by omega)
    have hsq : 9 * (Nat.fib k) ^ 2 ≤ 4 * (Nat.fib (k + 1)) ^ 2 := by nlinarith
    rw [pow_succ]
    nlinarith

private theorem fibPolyZ_sparse (n : ℕ) :
    (X ^ 2 - X - 1 : ℤ[X]) *
        (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) =
      X ^ (n + 2) - C (Nat.fib (n + 2) : ℤ) * X - C (Nat.fib (n + 1) : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep :
        (∑ k ∈ Finset.range (m + 2), C (Nat.fib (k + 1) : ℤ) * X ^ (m + 1 - k)) =
          (∑ k ∈ Finset.range (m + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (m - k)) * X +
            C (Nat.fib (m + 2) : ℤ) := by
      rw [Finset.sum_range_succ, Finset.sum_mul]
      simp only [Nat.sub_self, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ, mul_assoc]
    rw [hstep, mul_add, ← mul_assoc, ih, Nat.fib_add_two (n := m + 1), Nat.cast_add, map_add]
    ring

private theorem fibPolyZ_coeff_zero (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).coeff 0 =
      (Nat.fib (n + 1) : ℤ) := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    have hkn : k < n := by have := Finset.mem_range.mp hk; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

private theorem fibPolyZ_coeff_one (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).coeff 1 =
      (Nat.fib n : ℤ) := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - 1)]
  · rw [show n - (n - 1) = 1 by omega, show n - 1 + 1 = n by omega]
    simp
  · intro k hk hne
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

private theorem fibPolyZ_monic (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).Monic := by
  have hdeg_le : (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro k _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  have hcn : (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).coeff n = 1 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k hk hne
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  have hdeg : (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).natDegree = n :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcn]

private theorem fibPolyZ_natDegree (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).natDegree = n := by
  have hdeg_le : (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro k _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  have hcn : (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).coeff n = 1 := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k hk hne
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
  exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))

private theorem complex_monic_vieta (G : ℤ[X]) (hGmon : G.Monic) (hGd : 0 < G.natDegree) :
    let S := (G.map (Int.castRingHom ℂ)).roots
    S.card = G.natDegree ∧
      (∀ z ∈ S, Polynomial.aeval z G = 0) ∧
      ((G.coeff 0).natAbs : ℝ) = (S.map norm).prod ∧
      (G.coeff (G.natDegree - 1) : ℂ) = -S.sum ∧
      ((∀ z ∈ S, z ≠ 0) → (G.coeff 1 : ℂ) = -(G.coeff 0 : ℂ) * (S.map Inv.inv).sum) ∧
      (∀ w : ℂ, Polynomial.aeval w G = (S.map fun a => w - a).prod) := by
  intro S
  set GC : ℂ[X] := G.map (Int.castRingHom ℂ)
  have hGCmon : GC.Monic := hGmon.map (Int.castRingHom ℂ)
  have hGCdeg : GC.natDegree = G.natDegree := hGmon.natDegree_map (Int.castRingHom ℂ)
  have hsplit : GC.Splits := IsAlgClosed.splits GC
  have hSprod : (S.map fun a => (X - C a : ℂ[X])).prod = GC := by
    have h := hsplit.eq_prod_roots
    rw [hGCmon.leadingCoeff, map_one, one_mul] at h
    exact h.symm
  have hScard : S.card = G.natDegree := by
    rw [← hGCdeg, Polynomial.Splits.natDegree_eq_card_roots hsplit]
  have hSmem : ∀ z ∈ S, Polynomial.aeval z G = 0 := by
    intro z hz
    have hrt : GC.IsRoot z := (Polynomial.mem_roots hGCmon.ne_zero).mp hz
    simpa [GC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hrt
  have hprod_mon : ∀ T : Multiset ℂ, (T.map fun a => (X - C a : ℂ[X])).prod.Monic := by
    intro T; induction T using Multiset.induction_on with
    | empty => simp [Polynomial.monic_one]
    | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (Polynomial.monic_X_sub_C a).mul ih
  have hprod_deg : ∀ T : Multiset ℂ, (T.map fun a => (X - C a : ℂ[X])).prod.natDegree = T.card := by
    intro T; induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero (hprod_mon s).ne_zero,
        Polynomial.natDegree_X_sub_C, ih, add_comm]
  have hprod_eval : ∀ (T : Multiset ℂ) (w : ℂ),
      (T.map fun a => (X - C a : ℂ[X])).prod.eval w = (T.map fun a => w - a).prod := by
    intro T w; induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have hprod_c0 : ∀ T : Multiset ℂ,
      ‖(T.map fun a => (X - C a : ℂ[X])).prod.coeff 0‖ = (T.map norm).prod := by
    intro T; induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero,
        Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
        norm_mul, norm_neg, ih]
  have hprod_top : ∀ T : Multiset ℂ, 0 < T.card →
      (T.map fun a => (X - C a : ℂ[X])).prod.coeff (T.card - 1) = -T.sum := by
    intro T; induction T using Multiset.induction_on with
    | empty => intro h; simp at h
    | cons a s ih =>
      intro _
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.sum_cons,
        Nat.add_sub_cancel]
      set Q := (s.map fun b => (X - C b : ℂ[X])).prod
      by_cases hs : s.card = 0
      · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs; subst hs0; simp [Q]
      · have hcoeff : ((X - C a) * Q).coeff s.card = Q.coeff (s.card - 1) - a * Q.coeff s.card := by
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
          rw [hk, Polynomial.coeff_X_mul, Nat.succ_sub_one]
        have hQtop : Q.coeff s.card = 1 := by rw [← hprod_deg s]; exact (hprod_mon s).leadingCoeff
        rw [hcoeff, ih (Nat.pos_of_ne_zero hs), hQtop]; ring
  have hprod_c1 : ∀ T : Multiset ℂ, (∀ a ∈ T, a ≠ 0) →
      (T.map fun a => (X - C a : ℂ[X])).prod.coeff 1 =
        -((T.map fun a => (X - C a : ℂ[X])).prod.coeff 0) * (T.map Inv.inv).sum := by
    intro T; induction T using Multiset.induction_on with
    | empty => intro _; simp [Polynomial.coeff_one]
    | cons a s ih =>
      intro hne
      have ha0 : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      set Q := (s.map fun b => (X - C b : ℂ[X])).prod
      have hc1 : ((X - C a) * Q).coeff 1 = Q.coeff 0 - a * Q.coeff 1 := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hc0 : ((X - C a) * Q).coeff 0 = -a * Q.coeff 0 := by
        rw [Polynomial.mul_coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
          Polynomial.coeff_C_zero]; ring
      rw [hc1, hc0, ih (fun b hb => hne b (Multiset.mem_cons_of_mem hb))]
      have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
      linear_combination -Q.coeff 0 * hinv
  have hnorm_c0 : ((G.coeff 0).natAbs : ℝ) = (S.map norm).prod := by
    have h1 := hprod_c0 S
    rw [hSprod, Polynomial.coeff_map, eq_intCast] at h1
    rw [← h1, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have htop : (G.coeff (G.natDegree - 1) : ℂ) = -S.sum := by
    have h1 := hprod_top S (by omega)
    rw [hSprod, hScard, Polynomial.coeff_map, eq_intCast] at h1
    exact h1
  have hc1 : (∀ z ∈ S, z ≠ 0) → (G.coeff 1 : ℂ) = -(G.coeff 0 : ℂ) * (S.map Inv.inv).sum := by
    intro hne
    have h1 := hprod_c1 S hne
    rw [hSprod, Polynomial.coeff_map, Polynomial.coeff_map, eq_intCast, eq_intCast] at h1
    exact h1
  have heval : ∀ w : ℂ, Polynomial.aeval w G = (S.map fun a => w - a).prod := by
    intro w
    have h1 := hprod_eval S w
    rw [hSprod] at h1
    simpa [GC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h1
  exact ⟨hScard, hSmem, hnorm_c0, htop, hc1, heval⟩

private theorem multiset_prod_gt_one (T : Multiset ℝ) (hcard : 0 < T.card)
    (hgt : ∀ x ∈ T, 1 < x) : 1 < T.prod := by
  induction T using Multiset.induction_on with
  | empty => simp at hcard
  | cons a s ih =>
    simp only [Multiset.prod_cons]
    have ha : 1 < a := hgt a (Multiset.mem_cons_self a s)
    by_cases hs : s.card = 0
    · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs; subst hs0; simpa using ha
    · have hih := ih (Nat.pos_of_ne_zero hs) (fun x hx => hgt x (Multiset.mem_cons_of_mem hx))
      nlinarith

private theorem multiset_prod_lt_pow (T : Multiset ℝ) (B : ℝ) (hcard : 0 < T.card)
    (hnonneg : ∀ x ∈ T, 0 ≤ x) (hlt : ∀ x ∈ T, x < B) : T.prod < B ^ T.card := by
  induction T using Multiset.induction_on with
  | empty => simp at hcard
  | cons a s ih =>
    simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha0 : 0 ≤ a := hnonneg a (Multiset.mem_cons_self a s)
    have haB : a < B := hlt a (Multiset.mem_cons_self a s)
    have hBpos : 0 < B := lt_of_le_of_lt ha0 haB
    by_cases hs : s.card = 0
    · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs; subst hs0; simpa using haB
    · have hih := ih (Nat.pos_of_ne_zero hs)
        (fun x hx => hnonneg x (Multiset.mem_cons_of_mem hx))
        (fun x hx => hlt x (Multiset.mem_cons_of_mem hx))
      have hs0' : 0 ≤ s.prod := Multiset.prod_nonneg (fun x hx => hnonneg x (Multiset.mem_cons_of_mem hx))
      nlinarith [pow_pos hBpos s.card]

private theorem multiset_sum_lt_mul (T : Multiset ℝ) (B : ℝ) (hcard : 0 < T.card)
    (hlt : ∀ x ∈ T, x < B) : T.sum < (T.card : ℝ) * B := by
  induction T using Multiset.induction_on with
  | empty => simp at hcard
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have haB : a < B := hlt a (Multiset.mem_cons_self a s)
    by_cases hs : s.card = 0
    · have hs0 : s = 0 := Multiset.card_eq_zero.mp hs; subst hs0; simpa using haB
    · have hih := ih (Nat.pos_of_ne_zero hs) (fun x hx => hlt x (Multiset.mem_cons_of_mem hx))
      linarith

private theorem multiset_norm_sum_le (T : Multiset ℂ) : ‖T.sum‖ ≤ (T.map norm).sum := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le a s.sum).trans (add_le_add le_rfl ih)

private theorem annulus_recip_sum_lt_sqrt5 (r : ℝ) (hr1 : 1 < r)
    (hrphi : r < (1 + Real.sqrt 5) / 2) : r + r⁻¹ < Real.sqrt 5 := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_sq : φ ^ 2 = φ + 1 := by simp only [φ]; nlinarith
  have hphi_pos : 0 < φ := by
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    simp only [φ]; linarith
  have h1 : (φ - r) * (r * φ - 1) > 0 := by
    have h2 : 1 < φ := by
      have : 1 < Real.sqrt 5 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      simp only [φ]; linarith
    exact mul_pos (by linarith) (by nlinarith)
  have hsum : φ + (φ - 1) = Real.sqrt 5 := by simp only [φ]; ring
  have hprod : φ * (φ - 1) = 1 := by nlinarith
  have hrpos : 0 < r := by linarith
  have hdiff : r + r⁻¹ < φ + (φ - 1) := by
    have hmul : r * (r + r⁻¹) < r * (φ + (φ - 1)) := by
      rw [mul_add, mul_inv_cancel₀ hrpos.ne']
      nlinarith [h1, hprod]
    exact lt_of_mul_lt_mul_left hmul hrpos.le
  linarith

private theorem factor_const_and_trace_bounds (n : ℕ) (hn : 2 ≤ n)
    (hroot : ∀ z : ℂ, Polynomial.aeval z
      (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0 →
      1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2)
    (G : ℤ[X]) (hGmon : G.Monic) (hGd : 0 < G.natDegree)
    (hGdvd : G ∣ ∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) :
    2 ≤ (G.coeff 0).natAbs ∧
      ((G.coeff 0).natAbs : ℝ) < ((1 + Real.sqrt 5) / 2) ^ G.natDegree ∧
      2 ≤ G.natDegree ∧
      ((G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1).natAbs : ℝ) <
        Real.sqrt 5 * (G.natDegree : ℝ) * ((G.coeff 0).natAbs : ℝ) ∧
      G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1 ≠ 0 := by
  obtain ⟨hScard, hSmem, hnorm_c0, htop, hc1, _⟩ := complex_monic_vieta G hGmon hGd
  set S := (G.map (Int.castRingHom ℂ)).roots
  have hSroot : ∀ z ∈ S, 1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2 := by
    intro z hz
    rcases hGdvd with ⟨H, hH⟩
    have hf0 : Polynomial.aeval z (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0 := by
      rw [hH, map_mul, hSmem z hz, zero_mul]
    exact hroot z hf0
  have hSne : ∀ z ∈ S, z ≠ 0 := by
    intro z hz h0
    have := (hSroot z hz).1
    rw [h0, norm_zero] at this
    linarith
  have hc0_gt1 : (1 : ℝ) < ((G.coeff 0).natAbs : ℝ) := by
    rw [hnorm_c0]
    refine multiset_prod_gt_one (S.map norm) (by simpa using hScard ▸ hGd) ?_
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩
    exact (hSroot z hz).1
  have hc0_ge2 : 2 ≤ (G.coeff 0).natAbs := by
    have : (1 : ℕ) < (G.coeff 0).natAbs := by exact_mod_cast hc0_gt1
    omega
  have hc0_lt : ((G.coeff 0).natAbs : ℝ) < ((1 + Real.sqrt 5) / 2) ^ G.natDegree := by
    rw [hnorm_c0, ← hScard, ← Multiset.card_map norm S]
    refine multiset_prod_lt_pow (S.map norm) ((1 + Real.sqrt 5) / 2)
      (by simpa using hScard ▸ hGd) ?_ ?_
    · intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩; exact norm_nonneg z
    · intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩; exact (hSroot z hz).2
  have hdeg_ge2 : 2 ≤ G.natDegree := by
    by_contra hlt
    have hd1 : G.natDegree = 1 := by omega
    rw [hd1, pow_one] at hc0_lt
    have hsqrt5 : Real.sqrt 5 < 3 := by
      have h9 : Real.sqrt (3 ^ 2) = 3 := Real.sqrt_sq (by norm_num)
      rw [← h9]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hc0_2 : (2 : ℝ) ≤ ((G.coeff 0).natAbs : ℝ) := by exact_mod_cast hc0_ge2
    linarith
  have htrace_bound :
      ((G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1).natAbs : ℝ) <
        Real.sqrt 5 * (G.natDegree : ℝ) * ((G.coeff 0).natAbs : ℝ) := by
    have hcomb : ((G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1 : ℤ) : ℂ) =
        -(G.coeff 0 : ℂ) * (S.map fun z => z + z⁻¹).sum := by
      push_cast
      rw [htop, hc1 hSne]
      have hmap_add : ∀ T : Multiset ℂ, (T.map fun z => z + z⁻¹).sum = T.sum + (T.map Inv.inv).sum := by
        intro T; induction T using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
      rw [hmap_add S]; ring
    have hnorm_lhs :
        ((G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1).natAbs : ℝ) =
          ‖((G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1 : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hnorm_c0' : ‖(G.coeff 0 : ℂ)‖ = ((G.coeff 0).natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnorm_lhs, hcomb, norm_mul, norm_neg, hnorm_c0']
    have hsum_lt : ‖(S.map fun z => z + z⁻¹).sum‖ < (G.natDegree : ℝ) * Real.sqrt 5 := by
      calc ‖(S.map fun z => z + z⁻¹).sum‖
          ≤ ((S.map fun z => z + z⁻¹).map norm).sum := multiset_norm_sum_le _
        _ < (((S.map fun z => z + z⁻¹).map norm).card : ℝ) * Real.sqrt 5 := by
            refine multiset_sum_lt_mul _ _ (by simpa using hScard ▸ hGd) ?_
            intro x hx
            rcases Multiset.mem_map.mp hx with ⟨w, hw, rfl⟩
            rcases Multiset.mem_map.mp hw with ⟨z, hz, rfl⟩
            have hz' := hSroot z hz
            calc ‖z + z⁻¹‖ ≤ ‖z‖ + ‖z⁻¹‖ := norm_add_le z z⁻¹
              _ = ‖z‖ + ‖z‖⁻¹ := by rw [norm_inv]
              _ < Real.sqrt 5 := annulus_recip_sum_lt_sqrt5 ‖z‖ hz'.1 hz'.2
        _ = (G.natDegree : ℝ) * Real.sqrt 5 := by simp [hScard]
    have hc0_pos : (0 : ℝ) < ((G.coeff 0).natAbs : ℝ) := by positivity
    nlinarith
  have htrace_ne : G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1 ≠ 0 := by
    intro h0
    have hdvd_c1 : G.coeff 0 ∣ G.coeff 1 := by
      refine ⟨-G.coeff (G.natDegree - 1), ?_⟩
      linarith
    rcases hGdvd with ⟨H, hH⟩
    have hc0_f : (Nat.fib (n + 1) : ℤ) = G.coeff 0 * H.coeff 0 := by
      have := congrArg (fun P : ℤ[X] => P.coeff 0) hH
      rw [fibPolyZ_coeff_zero, Polynomial.mul_coeff_zero] at this
      exact this
    have hc1_f : (Nat.fib n : ℤ) = G.coeff 0 * H.coeff 1 + G.coeff 1 * H.coeff 0 := by
      have := congrArg (fun P : ℤ[X] => P.coeff 1) hH
      rw [fibPolyZ_coeff_one n (by omega), Polynomial.coeff_mul] at this
      simpa [Finset.Nat.antidiagonal_succ] using this
    have hdvd_fn1 : G.coeff 0 ∣ (Nat.fib (n + 1) : ℤ) := ⟨H.coeff 0, hc0_f⟩
    have hdvd_fn : G.coeff 0 ∣ (Nat.fib n : ℤ) := by
      rw [hc1_f]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd_c1 _)
    have hnat1 : (G.coeff 0).natAbs ∣ Nat.fib (n + 1) := Int.natAbs_dvd_natAbs.mpr hdvd_fn1
    have hnat0 : (G.coeff 0).natAbs ∣ Nat.fib n := Int.natAbs_dvd_natAbs.mpr hdvd_fn
    have hcop := fib_coprime_succ n
    have h1 : (G.coeff 0).natAbs ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hnat0 hnat1
    have := Nat.le_of_dvd (by omega) h1
    omega
  exact ⟨hc0_ge2, hc0_lt, hdeg_ge2, htrace_bound, htrace_ne⟩

private theorem no_quadratic_factor (n : ℕ) (hn : 11 ≤ n)
    (hroot : ∀ z : ℂ, Polynomial.aeval z
      (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0 →
      1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2)
    (G : ℤ[X]) (hGmon : G.Monic) (hGd : 0 < G.natDegree)
    (hGdvd : G ∣ ∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) :
    3 ≤ G.natDegree := by
  obtain ⟨hc0_ge2, hc0_lt, hdeg_ge2, _, _⟩ :=
    factor_const_and_trace_bounds n (by omega) hroot G hGmon hGd hGdvd
  by_contra hlt
  have hd2 : G.natDegree = 2 := by omega
  obtain ⟨hScard, hSmem, hnorm_c0, htop, _, heval⟩ := complex_monic_vieta G hGmon hGd
  set S := (G.map (Int.castRingHom ℂ)).roots
  have hSroot : ∀ z ∈ S, 1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2 := by
    intro z hz
    rcases hGdvd with ⟨H, hH⟩
    have hf0 : Polynomial.aeval z (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0 := by
      rw [hH, map_mul, hSmem z hz, zero_mul]
    exact hroot z hf0
  have hsqrt5 : Real.sqrt 5 < 3 := by
    have h9 : Real.sqrt (3 ^ 2) = 3 := Real.sqrt_sq (by norm_num)
    rw [← h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- |c_0| = 2
  have hc0_abs : (G.coeff 0).natAbs = 2 := by
    rw [hd2] at hc0_lt
    have hphi2 : ((1 + Real.sqrt 5) / 2) ^ 2 < 3 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hc0_lt3 : ((G.coeff 0).natAbs : ℝ) < 3 := lt_trans hc0_lt hphi2
    have : (G.coeff 0).natAbs < 3 := by exact_mod_cast hc0_lt3
    omega
  have hc0_cases : G.coeff 0 = 2 ∨ G.coeff 0 = -2 := by
    rcases Int.natAbs_eq (G.coeff 0) with h | h <;> omega
  -- |c_1| ≤ 3
  have hc1_abs : -3 ≤ G.coeff 1 ∧ G.coeff 1 ≤ 3 := by
    have h1 : ((G.coeff 1).natAbs : ℝ) = ‖S.sum‖ := by
      have htop' : (G.coeff 1 : ℂ) = -S.sum := by simpa [hd2] using htop
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, ← Complex.norm_intCast, htop', norm_neg]
    have hlt4 : ((G.coeff 1).natAbs : ℝ) < 4 := by
      rw [h1]
      calc ‖S.sum‖ ≤ (S.map norm).sum := multiset_norm_sum_le S
        _ < ((S.map norm).card : ℝ) * ((1 + Real.sqrt 5) / 2) := by
            refine multiset_sum_lt_mul _ _ (by simp [hScard, hd2]) ?_
            intro x hx; rcases Multiset.mem_map.mp hx with ⟨z, hz, rfl⟩; exact (hSroot z hz).2
        _ = 2 * ((1 + Real.sqrt 5) / 2) := by simp [hScard, hd2]
        _ < 4 := by linarith
    have : (G.coeff 1).natAbs < 4 := by exact_mod_cast hlt4
    omega
  -- G = X^2 + c_1 X + c_0
  have hGeq : G = X ^ 2 + C (G.coeff 1) * X + C (G.coeff 0) := by
    ext k
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · have hlc : G.coeff 2 = 1 := by rw [← hd2]; exact hGmon.leadingCoeff
      simp [hlc]
    · have hz : G.coeff (k + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  -- Evaluate at -r where r = F_{n+1} / F_{n+2}
  set r : ℝ := (Nat.fib (n + 1) : ℝ) / (Nat.fib (n + 2) : ℝ)
  have hFn2_pos : (0 : ℝ) < (Nat.fib (n + 2) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hr_bounds : 3 / 5 ≤ r ∧ r ≤ 2 / 3 := by
    have hstep1 := fib_three_le_two_succ (n + 1) (by omega)
    have hstep0 := fib_three_le_two_succ n (by omega)
    have hfib : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hlow_nat : 3 * Nat.fib (n + 2) ≤ 5 * Nat.fib (n + 1) := by omega
    have hlow : (3 : ℝ) * (Nat.fib (n + 2) : ℝ) ≤ 5 * (Nat.fib (n + 1) : ℝ) := by exact_mod_cast hlow_nat
    have hhi : (3 : ℝ) * (Nat.fib (n + 1) : ℝ) ≤ 2 * (Nat.fib (n + 2) : ℝ) := by exact_mod_cast hstep1
    constructor
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
      rw [show r * 5 = (5 * (Nat.fib (n + 1) : ℝ)) / (Nat.fib (n + 2) : ℝ) by ring]
      rw [le_div_iff₀ hFn2_pos]; linarith
    · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      rw [show r * 3 = (3 * (Nat.fib (n + 1) : ℝ)) / (Nat.fib (n + 2) : ℝ) by ring]
      rw [div_le_iff₀ hFn2_pos]; linarith
  -- Norm product identity: |c_0|^(n+2) = F_{n+2}^2 * |r^2 - c_1 * r + c_0|
  have hnorm_id :
      ((G.coeff 0).natAbs : ℝ) ^ (n + 2) =
        (Nat.fib (n + 2) : ℝ) ^ 2 * |r ^ 2 - (G.coeff 1 : ℝ) * r + (G.coeff 0 : ℝ)| := by
    have hz_eq : ∀ z ∈ S, ‖z‖ ^ (n + 2) = (Nat.fib (n + 2) : ℝ) * ‖(-r : ℂ) - z‖ := by
      intro z hz
      rcases hGdvd with ⟨H, hH⟩
      have hsp := congrArg (Polynomial.aeval z) (fibPolyZ_sparse n)
      have hf0 : Polynomial.aeval z (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0 := by
        rw [hH, map_mul, hSmem z hz, zero_mul]
      rw [map_mul, hf0, mul_zero, map_sub, map_sub, map_pow, aeval_X, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_C, aeval_X] at hsp
      simp only [eq_intCast, Int.cast_natCast] at hsp
      have hzpow : z ^ (n + 2) = (Nat.fib (n + 2) : ℂ) * (z + (r : ℂ)) := by
        have hfn : ((Nat.fib (n + 2) : ℂ) * (r : ℂ)) = (Nat.fib (n + 1) : ℂ) := by
          have : (Nat.fib (n + 2) : ℝ) * r = (Nat.fib (n + 1) : ℝ) := by
            simp only [r]; exact mul_div_cancel₀ _ hFn2_pos.ne'
          exact_mod_cast this
        linear_combination -hsp - hfn
      rw [← norm_pow, hzpow, norm_mul, Complex.norm_natCast]
      congr 1
      rw [show (-r : ℂ) - z = -(z + (r : ℂ)) by ring, norm_neg]
    have hprod_pow : ∀ (T : Multiset ℝ) (k : ℕ), (T.map (· ^ k)).prod = T.prod ^ k := by
      intro T k; induction T using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih, mul_pow]
    have hprod_cmul : ∀ (T : Multiset ℝ) (c : ℝ), (T.map (c * ·)).prod = c ^ T.card * T.prod := by
      intro T c; induction T using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih, pow_succ']; ring
    have h1 : (S.map fun z => ‖z‖ ^ (n + 2)).prod =
        (S.map fun z => (Nat.fib (n + 2) : ℝ) * ‖(-r : ℂ) - z‖).prod := by
      congr 1
      exact Multiset.map_congr rfl hz_eq
    have hL : (S.map fun z => ‖z‖ ^ (n + 2)).prod = ((G.coeff 0).natAbs : ℝ) ^ (n + 2) := by
      rw [hnorm_c0, ← hprod_pow (S.map norm) (n + 2), Multiset.map_map]; rfl
    have hR : (S.map fun z => (Nat.fib (n + 2) : ℝ) * ‖(-r : ℂ) - z‖).prod =
        (Nat.fib (n + 2) : ℝ) ^ 2 * ‖Polynomial.aeval (-r : ℂ) G‖ := by
      have hmap : (S.map fun z => (Nat.fib (n + 2) : ℝ) * ‖(-r : ℂ) - z‖) =
          (S.map fun z => ‖(-r : ℂ) - z‖).map ((Nat.fib (n + 2) : ℝ) * ·) := by
        rw [Multiset.map_map]; rfl
      rw [hmap, hprod_cmul, Multiset.card_map, hScard, hd2]
      congr 1
      rw [heval (-r : ℂ)]
      have hnorm_prod : ∀ T : Multiset ℂ, ‖T.prod‖ = (T.map norm).prod := by
        intro T; induction T using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [hnorm_prod, Multiset.map_map]; rfl
    have hev_r : ‖Polynomial.aeval (-r : ℂ) G‖ = |r ^ 2 - (G.coeff 1 : ℝ) * r + (G.coeff 0 : ℝ)| := by
      conv_lhs => rw [hGeq]
      have hcast : Polynomial.aeval (-r : ℂ) (X ^ 2 + C (G.coeff 1) * X + C (G.coeff 0)) =
          ((r ^ 2 - (G.coeff 1 : ℝ) * r + (G.coeff 0 : ℝ) : ℝ) : ℂ) := by
        rw [map_add, map_add, map_pow, map_mul, aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
        simp only [eq_intCast]
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hL, h1, hR, hev_r]
  -- Lower bound |r^2 - c_1 * r + c_0| ≥ 4/25
  have hval_ge : (4 : ℝ) / 25 ≤ |r ^ 2 - (G.coeff 1 : ℝ) * r + (G.coeff 0 : ℝ)| := by
    have hb_lo : (-3 : ℝ) ≤ (G.coeff 1 : ℝ) := by exact_mod_cast hc1_abs.1
    have hb_hi : (G.coeff 1 : ℝ) ≤ 3 := by exact_mod_cast hc1_abs.2
    rcases hc0_cases with hc0 | hc0
    · have hc0' : (G.coeff 0 : ℝ) = 2 := by exact_mod_cast hc0
      rw [hc0']
      have hpos : (4 : ℝ) / 25 ≤ r ^ 2 - (G.coeff 1 : ℝ) * r + 2 := by nlinarith [hr_bounds.1, hr_bounds.2]
      exact hpos.trans (le_abs_self _)
    · have hc0' : (G.coeff 0 : ℝ) = -2 := by exact_mod_cast hc0
      rw [hc0']
      by_cases hb3 : G.coeff 1 = -3
      · have hb3' : (G.coeff 1 : ℝ) = -3 := by exact_mod_cast hb3
        rw [hb3']
        have hpos : (4 : ℝ) / 25 ≤ r ^ 2 - (-3 : ℝ) * r + -2 := by nlinarith [hr_bounds.1, hr_bounds.2]
        exact hpos.trans (le_abs_self _)
      · have hb2 : (-2 : ℝ) ≤ (G.coeff 1 : ℝ) := by
          have : -2 ≤ G.coeff 1 := by omega
          exact_mod_cast this
        have hneg : r ^ 2 - (G.coeff 1 : ℝ) * r + -2 ≤ -(4 : ℝ) / 25 := by
          nlinarith [hr_bounds.1, hr_bounds.2]
        have habs : -(r ^ 2 - (G.coeff 1 : ℝ) * r + -2) ≤ |r ^ 2 - (G.coeff 1 : ℝ) * r + -2| :=
          neg_le_abs _
        linarith
  rw [hc0_abs] at hnorm_id
  push_cast at hnorm_id
  have hineq_real : (4 : ℝ) * (Nat.fib (n + 2) : ℝ) ^ 2 ≤ 25 * (2 : ℝ) ^ (n + 2) := by
    have h := mul_le_mul_of_nonneg_left hval_ge (sq_nonneg (Nat.fib (n + 2) : ℝ))
    linarith
  have hineq_nat : 4 * (Nat.fib (n + 2)) ^ 2 ≤ 25 * 2 ^ (n + 2) := by exact_mod_cast hineq_real
  have hbeat := fib_sq_beats_pow2 (n + 2) (by omega)
  omega

private theorem monic_irred_of_no_monic_factor (P : ℤ[X]) (hPmon : P.Monic) (hPdeg : 0 < P.natDegree)
    (hno : ∀ G H : ℤ[X], P = G * H → G.Monic → H.Monic → 0 < G.natDegree → 0 < H.natDegree → False) :
    Irreducible P := by
  refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro A B hAB
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hAB
    rw [hPmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
    exact this.symm
  have hmon_case : ∀ A' B' : ℤ[X], P = A' * B' → A'.Monic → B'.Monic → IsUnit A' ∨ IsUnit B' := by
    intro A' B' hEq hAm hBm
    by_cases hAd : A'.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hAd]
      have : A'.coeff 0 = 1 := by rw [← hAd]; exact hAm.leadingCoeff
      rw [this, map_one]; exact isUnit_one
    · by_cases hBd : B'.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hBd]
        have : B'.coeff 0 = 1 := by rw [← hBd]; exact hBm.leadingCoeff
        rw [this, map_one]; exact isUnit_one
      · exfalso; exact hno A' B' hEq hAm hBm (Nat.pos_of_ne_zero hAd) (Nat.pos_of_ne_zero hBd)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc with ⟨hA1, hB1⟩ | ⟨hAm1, hBm1⟩
  · exact hmon_case A B hAB hA1 hB1
  · have hAm : (-A).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hAm1, neg_neg]
    have hBm : (-B).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_neg, hBm1, neg_neg]
    rcases hmon_case (-A) (-B) (by rw [neg_mul_neg]; exact hAB) hAm hBm with hu | hu
    · left; simpa using hu.neg
    · right; simpa using hu.neg

private theorem irred_of_prime_fib (n : ℕ) (hn : 2 ≤ n)
    (hroot : ∀ z : ℂ, Polynomial.aeval z
      (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0 →
      1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2)
    (hp : Nat.Prime (Nat.fib (n + 1))) :
    Irreducible (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) := by
  refine monic_irred_of_no_monic_factor _ (fibPolyZ_monic n) (by rw [fibPolyZ_natDegree]; omega) ?_
  intro G H hGH hGmon hHmon hGd hHd
  have hG2 := (factor_const_and_trace_bounds n hn hroot G hGmon hGd ⟨H, hGH⟩).1
  have hH2 := (factor_const_and_trace_bounds n hn hroot H hHmon hHd ⟨G, by rw [mul_comm]; exact hGH⟩).1
  have hc0 : (G.coeff 0).natAbs * (H.coeff 0).natAbs = Nat.fib (n + 1) := by
    have h := congrArg (fun P : ℤ[X] => (P.coeff 0).natAbs) hGH
    rw [fibPolyZ_coeff_zero, Int.natAbs_natCast, Polynomial.mul_coeff_zero, Int.natAbs_mul] at h
    exact h.symm
  rcases hp.eq_one_or_self_of_dvd (G.coeff 0).natAbs ⟨(H.coeff 0).natAbs, hc0.symm⟩ with h1 | hself
  · omega
  · rw [hself] at hc0
    have hpos : 0 < Nat.fib (n + 1) := hp.pos
    have : (H.coeff 0).natAbs = 1 := by nlinarith
    omega

private theorem irred_of_large_inert_fib (n : ℕ) (hn : 2 ≤ n)
    (hroot : ∀ z : ℂ, Polynomial.aeval z
      (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0 →
      1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2)
    (hinert_trace : ∀ (p : ℕ), p.Prime → 5 < p → (p % 5 = 2 ∨ p % 5 = 3) →
      p ∣ Nat.fib (n + 2) → (n + 2) ∣ (p + 1) →
      ∀ (G : ℤ[X]), G.Monic → 0 < G.natDegree →
      G ∣ ∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k) →
      (p : ℤ) ∣ G.coeff 0 * G.coeff (G.natDegree - 1) + G.coeff 1)
    (hbig : 5 * n ^ 2 * Nat.fib (n + 1) ≤
      (∏ p ∈ (Nat.fib (n + 2)).primeFactors.filter
        (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3)), p) ^ 2) :
    Irreducible (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) := by
  refine monic_irred_of_no_monic_factor _ (fibPolyZ_monic n) (by rw [fibPolyZ_natDegree]; omega) ?_
  intro G H hGH hGmon hHmon hGd hHd
  have hc0 : (G.coeff 0).natAbs * (H.coeff 0).natAbs = Nat.fib (n + 1) := by
    have h := congrArg (fun P : ℤ[X] => (P.coeff 0).natAbs) hGH
    rw [fibPolyZ_coeff_zero, Int.natAbs_natCast, Polynomial.mul_coeff_zero, Int.natAbs_mul] at h
    exact h.symm
  have hchoose : ∃ K : ℤ[X], K.Monic ∧ 0 < K.natDegree ∧ K.natDegree ≤ n ∧
      K ∣ ∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k) ∧
      (K.coeff 0).natAbs ^ 2 ≤ Nat.fib (n + 1) := by
    have hdeg_sum : G.natDegree + H.natDegree = n := by
      have := congrArg Polynomial.natDegree hGH
      rw [fibPolyZ_natDegree, Polynomial.natDegree_mul hGmon.ne_zero hHmon.ne_zero] at this
      exact this.symm
    by_cases hle : (G.coeff 0).natAbs ≤ (H.coeff 0).natAbs
    · refine ⟨G, hGmon, hGd, by omega, ⟨H, hGH⟩, ?_⟩
      rw [sq]; exact (Nat.mul_le_mul_left _ hle).trans_eq hc0
    · refine ⟨H, hHmon, hHd, by omega, ⟨G, by rw [mul_comm]; exact hGH⟩, ?_⟩
      rw [sq]; exact (Nat.mul_le_mul_right _ (by omega : (H.coeff 0).natAbs ≤ (G.coeff 0).natAbs)).trans_eq hc0
  rcases hchoose with ⟨K, hKmon, hKd, hKdn, hKdvd, hKc0⟩
  obtain ⟨_, _, _, htr_lt, htr_ne⟩ :=
    factor_const_and_trace_bounds n hn hroot K hKmon hKd hKdvd
  set T : ℤ := K.coeff 0 * K.coeff (K.natDegree - 1) + K.coeff 1
  set S_inert := (Nat.fib (n + 2)).primeFactors.filter
    (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3))
  have hPdvd : (∏ p ∈ S_inert, p) ∣ T.natAbs := by
    have hmem_dvd : ∀ p ∈ S_inert, p ∣ T.natAbs := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hp5, hdivN, hin⟩
      rcases Nat.mem_primeFactors.mp hpf with ⟨hpp, hdivF, _⟩
      exact Int.natAbs_dvd_natAbs.mpr (hinert_trace p hpp hp5 hin hdivF hdivN K hKmon hKd hKdvd)
    have hmem_prime : ∀ p ∈ S_inert, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hgen : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → (∀ p ∈ U, p ∣ T.natAbs) →
        (∏ p ∈ U, p) ∣ T.natAbs := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hpr hdvd
        rw [Finset.prod_insert ha]
        have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          exact (Nat.coprime_primes (hpr a (Finset.mem_insert_self a s))
            (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => ha (heq ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
          (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
            (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))
    exact hgen S_inert hmem_prime hmem_dvd
  have hTpos : 0 < T.natAbs := Int.natAbs_pos.mpr htr_ne
  have hPle : ∏ p ∈ S_inert, p ≤ T.natAbs := Nat.le_of_dvd hTpos hPdvd
  have hTsq_lt : ((T.natAbs : ℝ)) ^ 2 < 5 * (K.natDegree : ℝ) ^ 2 * ((K.coeff 0).natAbs : ℝ) ^ 2 := by
    have hsq : ((T.natAbs : ℝ)) ^ 2 < (Real.sqrt 5 * (K.natDegree : ℝ) * ((K.coeff 0).natAbs : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ htr_lt (by positivity) (by decide)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hTsq_nat : T.natAbs ^ 2 < 5 * K.natDegree ^ 2 * (K.coeff 0).natAbs ^ 2 := by
    exact_mod_cast hTsq_lt
  have hKdn_sq : K.natDegree ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hKdn 2
  have hbound : 5 * K.natDegree ^ 2 * (K.coeff 0).natAbs ^ 2 ≤ 5 * n ^ 2 * Nat.fib (n + 1) := by
    nlinarith
  have hPsq : (∏ p ∈ S_inert, p) ^ 2 ≤ T.natAbs ^ 2 := Nat.pow_le_pow_left hPle 2
  omega

end A220947Analytic

namespace FibGap
open Real

private theorem integral_lucas (d : ℕ) :
    ∃ k : ℤ, goldenRatio^d + goldenConj^d = (k : ℝ) := by
  cases d with
  | zero => exact ⟨2, by norm_num⟩
  | succ i =>
    refine ⟨((Nat.fib (i+1) : ℤ) + 2 * Nat.fib i), ?_⟩
    rw [← goldenRatio_mul_fib_succ_add_fib, ← goldenConj_mul_fib_succ_add_fib]
    push_cast
    linear_combination (Nat.fib (i+1) : ℝ) * goldenRatio_add_goldenConj

private theorem integral_zero (k : ℤ) (h : |(k:ℝ)| < 1) : k = 0 := by
  have hh : |k| < 1 := by exact_mod_cast h
  rw [abs_lt] at hh
  omega

private theorem growth (d : ℕ) (h : 7 ≤ d) :
    2 + √5 * (d : ℝ) * goldenRatio < goldenRatio^d := by
  have hl : 161/100 < goldenRatio := by
    nlinarith [goldenRatio_sq, one_lt_goldenRatio]
  have hu : goldenRatio < 162/100 := by
    nlinarith [goldenRatio_sq, one_lt_goldenRatio]
  have hs : √5 < 224/100 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hs' : √5 * goldenRatio < 364/100 := by
    nlinarith [goldenRatio_pos]
  suffices 2 + 364/100 * (d:ℝ) < goldenRatio^d by
    nlinarith [show (0:ℝ) ≤ d by positivity]
  induction d, h using Nat.le_induction with
  | base =>
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 161/100) hl.le 7
    norm_num at hh ⊢
    linarith
  | succ d hd ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hh : (7:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [pow_pos goldenRatio_pos d]

private theorem gap (d : ℕ) (hd : 0 < d) (M a b : ℤ)
    (hlt : (M : ℝ) < goldenRatio^d) (hb : a = 0 → b ≠ 0)
    (ha : |(a:ℝ)| ≤ d * goldenRatio)
    (he : |(b:ℝ) - M * (a:ℝ) / goldenRatio^2| ≤ 2*(goldenRatio^d - M)) :
    (if 7 ≤ d then (1:ℝ)/2 else 1/20) ≤ goldenRatio^d - (M:ℝ) := by
  have hp := goldenRatio_pos
  have hc : |goldenConj^d| * goldenRatio^d = 1 := by
    rw [← abs_of_pos (pow_pos hp d), ← abs_mul, ← mul_pow,
      goldenConj_mul_goldenRatio, abs_pow, abs_neg, abs_one, one_pow]
  have hcp : |goldenConj^d| ≤ 2/3 := by
    have := pow_le_pow_right₀ one_lt_goldenRatio.le hd
    rw [pow_one] at this
    have : 3/2 < goldenRatio^d := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
    nlinarith
  by_contra! hsmall
  have haux : goldenRatio^d - (M:ℝ) < 1/2 := by split at hsmall <;> linarith
  have hcaux : |goldenConj^d| + (goldenRatio^d - M) < 1 := by
    split at hsmall
    · have hhh := growth d (by assumption)
      have ht : 2 < goldenRatio^d := by
        have hnn : 0 ≤ √5 * (d : ℝ) * goldenRatio := by positivity
        linarith
      nlinarith
    · linarith
  have hM : goldenRatio^d + goldenConj^d = (M : ℝ) := by
    obtain ⟨k,hk⟩ := integral_lucas d
    have hzero : k-M = 0 := by
      apply integral_zero
      rw [Int.cast_sub, ← hk]
      rw [abs_lt]
      constructor <;> linarith [le_abs_self (goldenConj^d), neg_le_abs (goldenConj^d)]
    rwa [sub_eq_zero.mp hzero] at hk
  let E := goldenRatio^d - (M:ℝ)
  have hepos : 0 < E := sub_pos.mpr hlt
  have hid : goldenConj^d = -E := by unfold E; linarith
  rw [hid, abs_neg, abs_of_pos hepos] at hc
  change E < _ at hsmall
  have hd7 : 7 ≤ d := by
    by_contra! h
    rw [if_neg (show ¬ 7 ≤ d by omega)] at hsmall
    have huu : goldenRatio < 162/100 := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
    have hw := (pow_le_pow_right₀ one_lt_goldenRatio.le (show d ≤ 6 by omega)).trans
      (pow_le_pow_left₀ hp.le huu.le 6)
    norm_num at hw
    nlinarith
  obtain ⟨l,hl⟩ := integral_lucas (d-2)
  have hcalc : (M:ℝ)/goldenRatio^2 - l = √5 * E := by
    rw [← hl, ← hM, ← goldenRatio_sub_goldenConj, show E = -(goldenConj^d) by linarith only [hid]]
    have hz : goldenRatio^2 * goldenConj^2 = 1 := by
      rw [← mul_pow, goldenRatio_mul_goldenConj]; norm_num
    have hc2 : goldenConj^(d-2) = goldenConj^d * goldenRatio^2 := by
      conv_rhs => rw [show d = d-2+2 by omega, pow_add, mul_assoc, mul_comm (goldenConj^2), hz, mul_one]
    have hr2 : goldenRatio^d = goldenRatio^(d-2)*goldenRatio^2 := by
      rw [← pow_add, Nat.sub_add_cancel (show 2 ≤ d by omega)]
    have hi : goldenConj^2 - goldenRatio^2 = goldenConj - goldenRatio := by
      rw [goldenRatio_sq, goldenConj_sq]; ring
    rw [hc2, hr2, add_div, mul_div_cancel_right₀ _ (by positivity),
      div_eq_mul_inv, show (goldenRatio^2)⁻¹ = goldenConj^2 by
        exact inv_eq_of_mul_eq_one_right hz]
    linear_combination goldenConj^d * hi
  change |_ - _| ≤ 2*E at he
  have hclose : |(b:ℝ) - l*(a:ℝ)| < 1 := by
    rw [show (b:ℝ) - l*(a:ℝ) =
      (b - M*(a:ℝ)/goldenRatio^2) + (M/goldenRatio^2-l)*(a:ℝ) by ring]
    refine lt_of_le_of_lt (abs_add_le _ _) ?_
    rw [abs_mul, hcalc, abs_of_pos (by positivity : 0 < √5 * E)]
    have hgr := mul_lt_mul_of_pos_right (growth d hd7) hepos
    have ht := mul_le_mul_of_nonneg_left ha (show 0 ≤ √5 * E by positivity)
    linarith
  have hzero : b-l*a=0 := by
    apply integral_zero
    push_cast
    exact hclose
  rw [sub_eq_zero.mp hzero, Int.cast_mul,
    show (l:ℝ)*a-M*(a:ℝ)/goldenRatio^2 = -(M/goldenRatio^2-l)*(a:ℝ) by ring,
    abs_mul, abs_neg, hcalc, abs_of_pos (by positivity : 0 < √5 * E)] at he
  have haz : a = 0 := by
    apply integral_zero
    by_contra! h
    have hs : 2 < √5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg (5:ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ √5 * E by positivity)]
  exact hb haz (by rw [sub_eq_zero.mp hzero, haz, mul_zero])


private theorem each_bound (N : ℕ) (r : ℝ) (hr : 1 < r)
    (hx : goldenRatio ^ N ≤ 7*r^N) :
    N*(goldenRatio-r) ≤ (199/100)*goldenRatio := by
  have hp := goldenRatio_pos
  have hrp : 0 < r := by linarith
  have h := Real.log_le_log (pow_pos hp N) hx
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  have hl : Real.log 7 ≤ 199/100 := by
    have hlog : Real.log 7 ≤ 2 + (7 / (Real.exp 1)^2 - 1) := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 7 / (Real.exp 1)^2 by positivity)
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow, Real.log_exp] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith
    have hdiv : 7 / (Real.exp 1)^2 ≤ 99/100 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_one_gt_d9]
    linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hrp hp)
  rw [Real.log_div hrp.ne' hp.ne'] at he
  have hi := mul_le_mul_of_nonneg_right he hp.le
  rw [sub_mul (r / _), div_mul_cancel₀ _ hp.ne'] at hi
  linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right h hp.le, mul_le_mul_of_nonneg_right hl hp.le]

private theorem term (z : ℂ) (h : 1 < ‖z‖) (h' : ‖z‖ < goldenRatio) :
    ‖z‖ * |(z⁻¹).re - z.re / goldenRatio^2| ≤ 2*(goldenRatio-‖z‖) := by
  have hp := goldenRatio_pos
  have hz : 0 < ‖z‖ := by linarith
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub,
    abs_mul]
  have hnn : 0 ≤ (‖z‖^2)⁻¹ - (goldenRatio^2)⁻¹ := by
    exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by nlinarith))
  rw [abs_of_nonneg hnn]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) hnn) hz.le) ?_
  have hi : ‖z‖ * (‖z‖ * ((‖z‖^2)⁻¹-(goldenRatio^2)⁻¹)) =
      (goldenRatio^2-‖z‖^2)/goldenRatio^2 := by field_simp
  rw [hi, div_le_iff₀ (by positivity)]
  nlinarith [goldenRatio_sq, mul_pos (sub_pos.mpr h') (show 0 < 2 * goldenRatio^2 -
    (goldenRatio + ‖z‖) by linarith [goldenRatio_sq])]

private theorem aggregate (N : ℕ) (S : Multiset ℂ)
    (hr : ∀ z ∈ S, 1 < ‖z‖ ∧ ‖z‖ < goldenRatio ∧ goldenRatio^N ≤ 7*‖z‖^N) :
    let M := (S.map norm).prod
    0 < M ∧ M ≤ goldenRatio^S.card ∧
    M * |(S.map Inv.inv).sum.re - S.sum.re / goldenRatio^2| ≤
      2 * (goldenRatio^S.card - M) ∧
    (N:ℝ) * (goldenRatio^S.card - M) ≤ (199/100) * S.card * goldenRatio^S.card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons z S ih =>
    obtain ⟨ha,hb,hc⟩ := hr z (Multiset.mem_cons_self z S)
    obtain ⟨hpos,hle,he,hu⟩ := ih (fun x hx => hr x (Multiset.mem_cons_of_mem hx))
    have hz : 0 < ‖z‖ := by linarith
    have hp := goldenRatio_pos
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, Complex.add_re, pow_succ' goldenRatio S.card]
    refine ⟨mul_pos hz hpos, mul_le_mul hb.le hle hpos.le hp.le, ?_, ?_⟩
    · rw [add_div, add_sub_add_comm]
      refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (mul_pos hz hpos).le) ?_
      linarith only [mul_le_mul_of_nonneg_left (term z ha hb) hpos.le,
        mul_le_mul_of_nonneg_left he hz.le, mul_nonneg (sub_nonneg.mpr hb.le)
          (sub_nonneg.mpr hle)]
    · linarith only [mul_le_mul_of_nonneg_right (each_bound N ‖z‖ ha hc) hpos.le,
        mul_le_mul_of_nonneg_left hu hp.le, mul_le_mul_of_nonneg_left hle hp.le]

private theorem fib_seven (n : ℕ) (hn : 2 ≤ n) :
    3*goldenRatio^(n+2) ≤ 7 * (Nat.fib (n+2) : ℝ) := by
  have huu : goldenRatio < 162/100 := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
  have h4 : 3*goldenRatio^4 ≤ 7 * (Nat.fib 4 : ℝ) := by
    have h := pow_le_pow_left₀ goldenRatio_pos.le huu.le 4
    norm_num [Nat.fib_add_two] at h ⊢
    linarith
  have h5 : 3*goldenRatio^5 ≤ 7 * (Nat.fib 5 : ℝ) := by
    have h := pow_le_pow_left₀ goldenRatio_pos.le huu.le 5
    norm_num [Nat.fib_add_two] at h ⊢
    linarith
  suffices 3*goldenRatio^(n+2) ≤ 7 * (Nat.fib (n+2) : ℝ) ∧
      3*goldenRatio^(n+3) ≤ 7 * (Nat.fib (n+3) : ℝ) from this.1
  induction n, hn using Nat.le_induction with
  | base => exact ⟨h4,h5⟩
  | succ i hi ih =>
    refine ⟨ih.2,?_⟩
    change 3*goldenRatio^(i+2+2) ≤ 7 * (Nat.fib (i+2+2) : ℝ)
    rw [Nat.fib_add_two (n := i+2), Nat.cast_add]
    linarith [goldenRatio_pow_sub_goldenRatio_pow (i+2), ih.1, ih.2]

private theorem degree_bound (n : ℕ) (hn : 2 ≤ n) (G : ℤ[X]) (hGmon : G.Monic)
    (hGd : 0 < G.natDegree)
    (hGdvd : G ∣ ∑ k ∈ Finset.range (n+1), C (Nat.fib (k+1) : ℤ) * X^(n-k)) :
    (n:ℝ)+2 < 64 * G.natDegree * ((1+Real.sqrt 5)/2)^G.natDegree ∧
    (7 ≤ G.natDegree → (n:ℝ)+2 < 4 * G.natDegree * ((1+Real.sqrt 5)/2)^G.natDegree) := by
  obtain ⟨_,hlt,_,_,hne⟩ := A220947Analytic.factor_const_and_trace_bounds n hn
    (fun z hz => ⟨(FibAnnulus.fib_root_annulus n hn z hz).1,
      (FibAnnulus.fib_root_annulus n hn z hz).2.1⟩) G hGmon hGd hGdvd
  obtain ⟨hc,hm,hM,ht,hi,_⟩ := A220947Analytic.complex_monic_vieta G hGmon hGd
  set S := (G.map (Int.castRingHom ℂ)).roots
  have hr : ∀ z ∈ S, 1 < ‖z‖ ∧ ‖z‖ < goldenRatio ∧
      goldenRatio^(n+2) ≤ 7*‖z‖^(n+2) := by
    intro z hz
    obtain ⟨H,hH⟩ := hGdvd
    obtain ⟨ha,hb,hx⟩ := FibAnnulus.fib_root_annulus n hn z (by
      rw [hH, map_mul, hm z hz, zero_mul])
    exact ⟨ha,hb,by linarith [fib_seven n hn]⟩
  have hi' := hi (by
    intro z hz he
    have := (hr z hz).1
    rw [he, norm_zero] at this
    linarith)
  have ht' := congrArg Complex.re ht
  simp only [Complex.intCast_re, Complex.neg_re] at ht'
  have hb' := congrArg Complex.re hi'
  simp only [Complex.intCast_re, Complex.neg_re, Complex.mul_re, Complex.neg_im,
    Complex.intCast_im, neg_zero, zero_mul, sub_zero] at hb'
  have ha : |(G.coeff (G.natDegree-1) : ℝ)| ≤ G.natDegree * goldenRatio := by
    rw [ht', abs_neg]
    refine (Complex.abs_re_le_norm _).trans ((A220947Analytic.multiset_norm_sum_le _).trans ?_)
    have hx : (S.map norm).sum < ((S.map norm).card : ℝ) * goldenRatio := by
      refine A220947Analytic.multiset_sum_lt_mul _ _ (by simpa [hc] using hGd) ?_
      intro r hr'
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hr'
      exact (hr z hz).2.1
    rw [Multiset.card_map,hc] at hx
    exact hx.le
  obtain ⟨_,_,he,hu⟩ := aggregate (n+2) S hr
  rw [hc, ← hM] at he hu
  let M : ℤ := (G.coeff 0).natAbs
  have hx : (M : ℝ) = |(G.coeff 0 : ℝ)| := by simp [M]
  have htrace : |(G.coeff 1 : ℝ) - (G.coeff 0 : ℝ) *
      (G.coeff (G.natDegree-1) : ℝ)/goldenRatio^2| ≤ 2*(goldenRatio^G.natDegree - (M:ℝ)) := by
    have hm' : ((G.coeff 0).natAbs : ℝ) = (M : ℝ) := by simp [M]
    rw [hm'] at he
    rw [ht', hb', show -(G.coeff 0 : ℝ) * (S.map Inv.inv).sum.re -
      (G.coeff 0 : ℝ)* -S.sum.re / goldenRatio^2 =
      -(G.coeff 0 : ℝ) * ((S.map Inv.inv).sum.re - S.sum.re / goldenRatio^2) by ring,
      abs_mul, abs_neg, ← hx]
    exact he
  have hz : G.coeff (G.natDegree-1) = 0 → G.coeff 1 ≠ 0 := by
    intro h h'
    exact hne (by simp [h,h'])
  change ((G.coeff 0).natAbs : ℝ) < goldenRatio ^ G.natDegree at hlt
  have hMlt : (M : ℝ) < goldenRatio^G.natDegree := by simpa [M] using hlt
  have hgap : (if 7 ≤ G.natDegree then (1:ℝ)/2 else 1/20) ≤
      goldenRatio^G.natDegree - (M:ℝ) := by
    rcases le_total 0 (G.coeff 0 : ℝ) with h|h
    · refine gap _ hGd M _ _ hMlt hz ha ?_
      rw [hx, abs_of_nonneg h] at htrace ⊢
      exact htrace
    · refine gap _ hGd M (-G.coeff (G.natDegree-1)) (G.coeff 1) hMlt
        (fun h => hz (neg_eq_zero.mp h)) (by simpa using ha) ?_
      rw [hx, abs_of_nonpos h] at htrace ⊢
      simpa using htrace
  have hp := goldenRatio_pos
  have hpos : 0 < (G.natDegree:ℝ) * goldenRatio^G.natDegree :=
    mul_pos (by exact_mod_cast hGd) (pow_pos hp _)
  have hm' : ((G.coeff 0).natAbs : ℝ) = (M : ℝ) := by simp [M]
  rw [hm', Nat.cast_add, Nat.cast_ofNat] at hu
  have hnn : 0 ≤ (n:ℝ) + 2 := by positivity
  have hmain := mul_le_mul_of_nonneg_left hgap hnn
  change (n:ℝ)+2 < 64 * G.natDegree * goldenRatio^G.natDegree ∧
    (7 ≤ G.natDegree → (n:ℝ)+2 < 4 * G.natDegree * goldenRatio^G.natDegree)
  by_cases hd : 7 ≤ G.natDegree
  · rw [if_pos hd] at hmain
    constructor
    · linarith only [hu,hmain,hpos]
    · intro _
      linarith only [hu,hmain,hpos]
  · rw [if_neg hd] at hmain
    exact ⟨by linarith only [hu,hmain,hpos],fun h => (hd h).elim⟩

end FibGap

private theorem fib_irred_rat_of_int (n : ℕ)
    (hirr : Irreducible (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k))) :
    Irreducible ((∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).map
      (algebraMap ℤ ℚ)) := by
  have hprim : (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).IsPrimitive :=
    (A220947Analytic.fibPolyZ_monic n).isPrimitive
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hprim).mp hirr

private theorem fib_root_strip (n : ℕ) (hn : 2 ≤ n) (z : ℂ)
    (hz : Polynomial.aeval z
      (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) = 0) :
    1 < ‖z‖ ∧ ‖z‖ < (1 + Real.sqrt 5) / 2 := by
  have h := FibAnnulus.fib_root_annulus n hn z hz
  exact ⟨h.1, h.2.1⟩

private theorem fib_irred_of_criterion (n : ℕ) (hn : 2 ≤ n)
    (hcrit : Nat.Prime (Nat.fib (n + 1)) ∨
      5 * n ^ 2 * Nat.fib (n + 1) ≤
        (∏ p ∈ (Nat.fib (n + 2)).primeFactors.filter
          (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3)), p) ^ 2) :
    Irreducible (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) := by
  rcases hcrit with hp | hbig
  · exact A220947Analytic.irred_of_prime_fib n hn (fib_root_strip n hn) hp
  · refine A220947Analytic.irred_of_large_inert_fib n hn (fib_root_strip n hn) ?_ hbig
    intro p hpp hp5 hin hdivF hdivN G hGmon hGd hGdvd
    have : Fact p.Prime := ⟨hpp⟩
    exact A220947Mod.inert_fib_trace n p hp5 hin hdivF hdivN G hGmon hGd hGdvd

/-- Rational irreducibility branch: `n > 100` where either `Nat.fib (n + 1)` is prime or the
inert-primitive divisor product `P_inert` of `Nat.fib (n + 2)` satisfies
`5 * n ^ 2 * Nat.fib (n + 1) ≤ P_inert ^ 2`. Both `ℤ[X]` and `ℚ[X]` irreducibility of
`∑ k ∈ range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)` are supplied as proved hypotheses,
together with all modular prime exclusions on the witness `p`. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    (Nat.Prime (Nat.fib (n + 1)) ∨
      5 * n ^ 2 * Nat.fib (n + 1) ≤
        (∏ p ∈ (Nat.fib (n + 2)).primeFactors.filter
          (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3)), p) ^ 2) →
    Irreducible (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) →
    Irreducible ((∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)).map
      (algebraMap ℤ ℚ)) →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧
      ¬ p ∣ Nat.fib (n + 1) ∧
      ¬ p ∣ (Nat.fib (n + 3) - 1) ∧
      ¬ p ∣ (if Even n then Nat.fib n + 1 else Nat.fib n - 1) ∧
      (p = 2 → n % 3 = 0) ∧
      (p = 3 → n % 8 = 0 ∨ n % 8 = 5) ∧
      (p = 5 → n % 5 ≠ 3 ∧ n % 5 ≠ 4) ∧
      Irreducible (f p n)

/-- Complementary branch: `n > 100` outside the `H1` irreducibility criterion. Every nonconstant
monic integral factor `G` is unconditionally proved to have `3 ≤ G.natDegree`,
`(n : ℝ) + 2 < 64 * G.natDegree * φ ^ G.natDegree`, and `(n : ℝ) + 2 < 4 * G.natDegree * φ ^ G.natDegree`
when `7 ≤ G.natDegree`, together with all modular prime exclusions on the witness `p`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    ¬ (Nat.Prime (Nat.fib (n + 1)) ∨
      5 * n ^ 2 * Nat.fib (n + 1) ≤
        (∏ p ∈ (Nat.fib (n + 2)).primeFactors.filter
          (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3)), p) ^ 2) →
    (∀ G : ℤ[X], G.Monic → 0 < G.natDegree →
      G ∣ (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) →
      3 ≤ G.natDegree ∧
      (n : ℝ) + 2 < 64 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree ∧
      (7 ≤ G.natDegree →
        (n : ℝ) + 2 < 4 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree)) →
    ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧
      ¬ p ∣ Nat.fib (n + 1) ∧
      ¬ p ∣ (Nat.fib (n + 3) - 1) ∧
      ¬ p ∣ (if Even n then Nat.fib n + 1 else Nat.fib n - 1) ∧
      (p = 2 → n % 3 = 0) ∧
      (p = 3 → n % 8 = 0 ∨ n % 8 = 5) ∧
      (p = 5 → n % 5 ≠ 3 ∧ n % 5 ≠ 4) ∧
      Irreducible (f p n)

theorem main : H1 → H2 → OMA.R_oeis_a220947_R1.H2 := by
  intro h1 h2 n hn
  by_cases hcrit :
      Nat.Prime (Nat.fib (n + 1)) ∨
        5 * n ^ 2 * Nat.fib (n + 1) ≤
          (∏ p ∈ (Nat.fib (n + 2)).primeFactors.filter
            (fun p => 5 < p ∧ (n + 2) ∣ (p + 1) ∧ (p % 5 = 2 ∨ p % 5 = 3)), p) ^ 2
  · have hirrZ := fib_irred_of_criterion n (by omega) hcrit
    have hirrQ := fib_irred_rat_of_int n hirrZ
    rcases h1 n hn hcrit hirrZ hirrQ with ⟨p, hp, hple, _, _, _, _, _, _, hirrp⟩
    exact ⟨p, hp, hple, hirrp⟩
  · have hdeg : ∀ G : ℤ[X], G.Monic → 0 < G.natDegree →
        G ∣ (∑ k ∈ Finset.range (n + 1), C (Nat.fib (k + 1) : ℤ) * X ^ (n - k)) →
        3 ≤ G.natDegree ∧
        (n : ℝ) + 2 < 64 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree ∧
        (7 ≤ G.natDegree →
          (n : ℝ) + 2 < 4 * (G.natDegree : ℝ) * ((1 + Real.sqrt 5) / 2) ^ G.natDegree) := by
      intro G hGmon hGd hGdvd
      have h3 := A220947Analytic.no_quadratic_factor n (by omega) (fib_root_strip n (by omega))
        G hGmon hGd hGdvd
      have hgb := FibGap.degree_bound n (by omega) G hGmon hGd hGdvd
      exact ⟨h3, hgb.1, hgb.2⟩
    rcases h2 n hn hcrit hdeg with ⟨p, hp, hple, _, _, _, _, _, _, hirrp⟩
    exact ⟨p, hp, hple, hirrp⟩

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_oeis_a220947_R1.H2 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hmain
    have hwit : ∀ n : ℕ, 100 < n →
        ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧
          ¬ p ∣ Nat.fib (n + 1) ∧
          ¬ p ∣ (Nat.fib (n + 3) - 1) ∧
          ¬ p ∣ (if Even n then Nat.fib n + 1 else Nat.fib n - 1) ∧
          (p = 2 → n % 3 = 0) ∧
          (p = 3 → n % 8 = 0 ∨ n % 8 = 5) ∧
          (p = 5 → n % 5 ≠ 3 ∧ n % 5 ≠ 4) ∧
          Irreducible (f p n) := by
      intro n hn
      rcases hmain n hn with ⟨p, hp, hple, hirrp⟩
      have : Fact p.Prime := ⟨hp⟩
      refine ⟨p, hp, hple,
        A220947Mod.not_dvd_fib_succ_of_irred p n (by omega) hirrp,
        A220947Mod.not_dvd_fib_add_three_sub_one_of_irred p n (by omega) hirrp,
        A220947Mod.not_dvd_fib_neg_one_of_irred p n (by omega) hirrp,
        fun hp2 => A220947Mod.mod_two_forces_dvd_three n (by omega) (hp2 ▸ hirrp),
        fun hp3 => A220947Mod.mod_three_forces_mod8 n (by omega) (hp3 ▸ hirrp),
        fun hp5 => A220947Mod.mod_five_excludes_three_four n (by omega) (hp5 ▸ hirrp),
        hirrp⟩
    exact ⟨fun n hn _ _ _ => hwit n hn, fun n hn _ _ => hwit n hn⟩

end OMA.R_oeis_a220947_R1_H2_R1
