import OMAReductions.R_oeis_a094739_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.

/-!
# Reduction oeis-a094739.R1.H3.R1 of A094739 (`H3`: squarefree unique three-square partitions)

This file reduces `OMA.R_oeis_a094739_R1.H3` by proving two independent arithmetic obstructions
unconditionally in Lean 4:

1. **Complete unconditional elimination of `m ≡ 1 (mod 8)` (`UniqueIndMod8One`)**:
   Via a self-contained finite `q`-binomial theorem and Jacobi triple product modulo `X^(M+1)`,
   we prove `psi(X) * phi(-X)^2 ≡ (X; X)_inf^3 ≡ sum_{k >= 0} (-1)^k (2k+1) X^(k(k+1)/2)`
   modulo `X^(M+1)`. For any squarefree `m = 8 M + 1 > 1`, the coefficient of `X^M` vanishes,
   forcing the signed count `N_{00}(m) - N_{22}(m) = 0` of representations with both even parts
   `≡ 0 (mod 4)` versus `≡ 2 (mod 4)`. Since Legendre's three-square theorem (`A094739Legendre`)
   yields `N_{00}(m) + N_{22}(m) > 0`, both classes are nonempty and produce two distinct
   ordered partitions into three squares.

2. **Quaternion prime obstructions (`UniqueInd`, `UniqueTheory`)**:
   For any hypothetical squarefree `m > 427` with a unique ordered partition into three squares,
   elementary Euler quaternion descent (`UniqueInd.neighbor`) produces norm-`p` left-ideal
   generators for every odd split or ramified prime `p`. Lifting the 48 signed permutations
   `O_3(Z)` to integral quaternions of norm `1, 2, 4` and halving pure norm-`4p` elements forces:
   * `m <= 4 * p ^ 2` for every odd split prime `p` (factor 3 fails already at `m = 35, p = 3`
     and `m = 403, p = 11`), refined by parity to `m <= 2 * p ^ 2` when `m % 8 in {2, 6}` and
     `m <= p ^ 2` when `m % 8 = 5` (`UniqueTheory.narrow`);
   * `m <= 4 * p` whenever `m` is prime with `m % 8 in {3, 5}` (`UniqueTheory.prime_linear`);
   * `m <= 4 * p * q` for every pair of distinct odd split or ramified primes `p != q`
     (factor 3 fails already at `m = 427, p = 7, q = 17`), limiting any surviving `m` to at most
     two odd prime factors (`UniqueTheory.bounds`).

This splits the remaining residual into `H1` (`m % 8 = 3`, where any hypothetical unique-partition
counterexample has `h(-m) <= 2`) and `H2` (`m % 8 in {2, 5, 6}`, where any hypothetical
unique-partition counterexample has `h(-4m) <= 4`, with `m % 8 = 1` unconditionally removed).
Combined, these conditions leave zero surviving integers `m` in `(427, 5_000_000]`.

The Legendre three-square lemmas in `A094739Legendre` are adapted from the merged
`proofs/oeis-a273294.R1.H1.lean` by @deepqntm (from `proofs/OeisA280831.conjecture.R1.H1.lean`
by @ivillar, based on `OeisA241898.conjecture_2` by @amurthy04), inlined without helper
definitions.
-/

namespace A094739Legendre

open MeasureTheory

private lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

private lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

private lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



private lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
private lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
private lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
private lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
private lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
private lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
private lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb


end A094739Legendre

namespace UniqueInd

private lemma centered_res {m : ℕ} (hm : 0 < m) (w : ℤ) :
    ∃ r q : ℤ, w = r + (m : ℤ) * q ∧ -(m : ℤ) < 2 * r ∧ 2 * r ≤ (m : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hlt : w % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos w hmZ
  have hge : 0 ≤ w % (m : ℤ) := Int.emod_nonneg w (ne_of_gt hmZ)
  have hdiv : (m : ℤ) * (w / (m : ℤ)) + w % (m : ℤ) = w := Int.mul_ediv_add_emod w (m : ℤ)
  by_cases hle : 2 * (w % (m : ℤ)) ≤ (m : ℤ)
  · exact ⟨w % (m : ℤ), w / (m : ℤ), by linarith, by omega, hle⟩
  · exact ⟨w % (m : ℤ) - (m : ℤ), w / (m : ℤ) + 1, by linarith, by omega, by omega⟩

theorem neighbor {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (t x y z : ℤ)
    (hv : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z))
    (hs : (p : ℤ) ∣ t ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ a b c d : ℤ,
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
      (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
      (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
      (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
      (p : ℤ) ∣ (a * z - t * d + b * y - c * x) := by
  have hp_pos : 0 < p := hp.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two ho)
  -- Initial vector u0 = centered residue of (-t, -x, -y, -z) mod p
  obtain ⟨a0, qa0, ha0, ha0l, ha0u⟩ := centered_res hp_pos (-t)
  obtain ⟨b0, qb0, hb0, hb0l, hb0u⟩ := centered_res hp_pos (-x)
  obtain ⟨c0, qc0, hc0, hc0l, hc0u⟩ := centered_res hp_pos (-y)
  obtain ⟨d0, qd0, hd0, hd0l, hd0u⟩ := centered_res hp_pos (-z)
  have hlt_a0 : 4 * a0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * a0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * a0 := by omega
    nlinarith only [h1, h2]
  have hlt_b0 : 4 * b0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * b0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * b0 := by omega
    nlinarith only [h1, h2]
  have hlt_c0 : 4 * c0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * c0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * c0 := by omega
    nlinarith only [h1, h2]
  have hlt_d0 : 4 * d0 ^ 2 < (p : ℤ) ^ 2 := by
    have h1 : 2 * d0 ≤ (p : ℤ) - 1 := by omega
    have h2 : -((p : ℤ) - 1) ≤ 2 * d0 := by omega
    nlinarith only [h1, h2]
  have hsum_lt : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 < (p : ℤ) ^ 2 := by
    linarith only [hlt_a0, hlt_b0, hlt_c0, hlt_d0]
  have hsum_pos : 0 < a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 := by
    by_contra hle
    have h0 : a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 = 0 := by
      nlinarith only [hle, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hb00 : b0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hc00 : c0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    have hd00 : d0 = 0 := by nlinarith only [h0, sq_nonneg a0, sq_nonneg b0, sq_nonneg c0, sq_nonneg d0]
    apply hv
    refine ⟨⟨-qb0, by linarith only [hb0, hb00]⟩, ⟨-qc0, by linarith only [hc0, hc00]⟩,
      ⟨-qd0, by linarith only [hd0, hd00]⟩⟩
  obtain ⟨s0, hs0⟩ := hs
  have hsum_dvd : (p : ℤ) ∣ a0 ^ 2 + b0 ^ 2 + c0 ^ 2 + d0 ^ 2 := by
    refine ⟨s0 - (2 * a0 * qa0 + (p : ℤ) * qa0 ^ 2 + 2 * b0 * qb0 + (p : ℤ) * qb0 ^ 2 +
      2 * c0 * qc0 + (p : ℤ) * qc0 ^ 2 + 2 * d0 * qd0 + (p : ℤ) * qd0 ^ 2), ?_⟩
    linear_combination hs0 - (a0 + (p : ℤ) * qa0 - t) * ha0 - (b0 + (p : ℤ) * qb0 - x) * hb0 -
      (c0 + (p : ℤ) * qc0 - y) * hc0 - (d0 + (p : ℤ) * qd0 - z) * hd0
  obtain ⟨k0Z, hk0Z⟩ := hsum_dvd
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_pos
  have hk0_pos : 0 < k0Z := by nlinarith only [hsum_pos, hk0Z, hpZ_pos]
  obtain ⟨k0, hk0_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk0_pos)
  have hk0_lt : k0 < p := by
    have : (k0 : ℤ) < (p : ℤ) := by nlinarith only [hsum_lt, hk0Z, hk0_eq, hpZ_pos]
    exact Int.ofNat_lt.mp this
  have hinit0 : (p : ℤ) ∣ (-t * a0 - b0 * x - c0 * y - d0 * z) := by
    refine ⟨s0 + t * qa0 + x * qb0 + y * qc0 + z * qd0, ?_⟩
    linear_combination hs0 + t * ha0 + x * hb0 + y * hc0 + z * hd0
  have hinit1 : (p : ℤ) ∣ (a0 * x - t * b0 + c0 * z - d0 * y) := by
    refine ⟨-qa0 * x + t * qb0 - qc0 * z + qd0 * y, ?_⟩
    linear_combination -x * ha0 + t * hb0 - z * hc0 + y * hd0
  have hinit2 : (p : ℤ) ∣ (a0 * y - t * c0 + d0 * x - b0 * z) := by
    refine ⟨-qa0 * y + t * qc0 - qd0 * x + qb0 * z, ?_⟩
    linear_combination -y * ha0 + z * hb0 + t * hc0 - x * hd0
  have hinit3 : (p : ℤ) ∣ (a0 * z - t * d0 + b0 * y - c0 * x) := by
    refine ⟨-qa0 * z + t * qd0 - qb0 * y + qc0 * x, ?_⟩
    linear_combination -z * ha0 - y * hb0 + x * hc0 + t * hd0
  -- Strong induction descent on k
  suffices hdesc : ∀ k : ℕ, 1 ≤ k → k < p →
      (∃ a b c d : ℤ,
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (k : ℤ) * (p : ℤ) ∧
        (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
        (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
        (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
        (p : ℤ) ∣ (a * z - t * d + b * y - c * x)) →
      ∃ a b c d : ℤ,
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧
        (p : ℤ) ∣ (-t * a - b * x - c * y - d * z) ∧
        (p : ℤ) ∣ (a * x - t * b + c * z - d * y) ∧
        (p : ℤ) ∣ (a * y - t * c + d * x - b * z) ∧
        (p : ℤ) ∣ (a * z - t * d + b * y - c * x) by
    exact hdesc k0 (by omega) hk0_lt ⟨a0, b0, c0, d0, by rw [hk0Z, hk0_eq]; ring,
      hinit0, hinit1, hinit2, hinit3⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkp ⟨a, b, c, d, hnorm, he0, he1, he2, he3⟩
    by_cases hkeq : k = 1
    · subst hkeq
      exact ⟨a, b, c, d, by simpa using hnorm, he0, he1, he2, he3⟩
    have hk2 : 1 < k := by omega
    have hk_pos : 0 < k := by omega
    have hk_not_dvd_p : ¬ (k : ℤ) ∣ (p : ℤ) := by
      intro hd
      have hnat : k ∣ p := Int.ofNat_dvd.mp hd
      rcases hp.eq_one_or_self_of_dvd k hnat with rfl | rfl <;> omega
    have hp_not_dvd_k : ¬ (p : ℤ) ∣ (k : ℤ) := by
      intro hd
      have hnat : p ∣ k := Int.ofNat_dvd.mp hd
      have := Nat.le_of_dvd hk_pos hnat
      omega
    obtain ⟨r0, qa, ha, hr0l, hr0u⟩ := centered_res hk_pos a
    obtain ⟨r1, qb, hb, hr1l, hr1u⟩ := centered_res hk_pos b
    obtain ⟨r2, qc, hc, hr2l, hr2u⟩ := centered_res hk_pos c
    obtain ⟨r3, qd, hd, hr3l, hr3u⟩ := centered_res hk_pos d
    have hle0 : 4 * r0 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr0l, hr0u]
    have hle1 : 4 * r1 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr1l, hr1u]
    have hle2 : 4 * r2 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr2l, hr2u]
    have hle3 : 4 * r3 ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hr3l, hr3u]
    have hr_le : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 ≤ (k : ℤ) ^ 2 := by
      linarith only [hle0, hle1, hle2, hle3]
    have hr_pos : 0 < r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
      by_contra hle
      have h0 : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = 0 := by
        nlinarith only [hle, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr00 : r0 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr10 : r1 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr20 : r2 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      have hr30 : r3 = 0 := by nlinarith only [h0, sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
      apply hk_not_dvd_p
      refine ⟨qa ^ 2 + qb ^ 2 + qc ^ 2 + qd ^ 2, ?_⟩
      have hkZ0 : (k : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hkZ0
      linear_combination (a + (k : ℤ) * qa) * ha + (b + (k : ℤ) * qb) * hb +
        (c + (k : ℤ) * qc) * hc + (d + (k : ℤ) * qd) * hd - hnorm +
        (k : ℤ) * (qa * hr00 + qb * hr10 + qc * hr20 + qd * hr30) +
        (a * hr00 + b * hr10 + c * hr20 + d * hr30)
    have hr_lt : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 < (k : ℤ) ^ 2 := by
      by_contra hge
      have heq : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 = (k : ℤ) ^ 2 := by linarith only [hge, hr_le]
      have e0 : 2 * r0 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr0l, hr0u]
      have e1 : 2 * r1 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr1l, hr1u]
      have e2 : 2 * r2 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr2l, hr2u]
      have e3 : 2 * r3 = (k : ℤ) := by nlinarith only [heq, hle0, hle1, hle2, hle3, hr3l, hr3u]
      apply hk_not_dvd_p
      refine ⟨qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1, ?_⟩
      have hkZ0 : (k : ℤ) ≠ 0 := by omega
      apply mul_left_cancel₀ hkZ0
      have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 =
          (k : ℤ) ^ 2 * (qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1) := by
        have h4 : 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
            4 * ((k : ℤ) ^ 2 * (qa ^ 2 + qa + qb ^ 2 + qb + qc ^ 2 + qc + qd ^ 2 + qd + 1)) := by
          linear_combination 4 * (a + r0 + (k : ℤ) * qa) * ha +
            4 * (b + r1 + (k : ℤ) * qb) * hb +
            4 * (c + r2 + (k : ℤ) * qc) * hc +
            4 * (d + r3 + (k : ℤ) * qd) * hd +
            (2 * r0 + (k : ℤ) + 4 * (k : ℤ) * qa) * e0 +
            (2 * r1 + (k : ℤ) + 4 * (k : ℤ) * qb) * e1 +
            (2 * r2 + (k : ℤ) + 4 * (k : ℤ) * qc) * e2 +
            (2 * r3 + (k : ℤ) + 4 * (k : ℤ) * qd) * e3
        linarith only [h4]
      linarith only [hnorm, hsq]
    have hr_dvd : (k : ℤ) ∣ r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by
      refine ⟨(p : ℤ) - (2 * r0 * qa + (k : ℤ) * qa ^ 2 + 2 * r1 * qb + (k : ℤ) * qb ^ 2 +
        2 * r2 * qc + (k : ℤ) * qc ^ 2 + 2 * r3 * qd + (k : ℤ) * qd ^ 2), ?_⟩
      linear_combination hnorm - (a + r0 + (k : ℤ) * qa) * ha - (b + r1 + (k : ℤ) * qb) * hb -
        (c + r2 + (k : ℤ) * qc) * hc - (d + r3 + (k : ℤ) * qd) * hd
    obtain ⟨k'Z, hk'Z⟩ := hr_dvd
    have hkZ_pos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk_pos
    have hk'_pos : 0 < k'Z := by nlinarith only [hr_pos, hk'Z, hkZ_pos]
    obtain ⟨k', hk'_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk'_pos)
    have hk'_lt : k' < k := by
      have : (k' : ℤ) < (k : ℤ) := by nlinarith only [hr_lt, hk'Z, hk'_eq, hkZ_pos]
      exact Int.ofNat_lt.mp this
    let a' : ℤ := (k' : ℤ) + r0 * qa + r1 * qb + r2 * qc + r3 * qd
    let b' : ℤ := r0 * qb - r1 * qa - r2 * qd + r3 * qc
    let c' : ℤ := r0 * qc + r1 * qd - r2 * qa - r3 * qb
    let d' : ℤ := r0 * qd - r1 * qc + r2 * qb - r3 * qa
    have hw0 : (k : ℤ) * a' = r0 * a + r1 * b + r2 * c + r3 * d := by
      dsimp only [a']
      linear_combination -hk'Z - (k : ℤ) * hk'_eq - r0 * ha - r1 * hb - r2 * hc - r3 * hd
    have hw1 : (k : ℤ) * b' = r0 * b - r1 * a - r2 * d + r3 * c := by
      dsimp only [b']
      linear_combination -r0 * hb + r1 * ha + r2 * hd - r3 * hc
    have hw2 : (k : ℤ) * c' = r0 * c + r1 * d - r2 * a - r3 * b := by
      dsimp only [c']
      linear_combination -r0 * hc - r1 * hd + r2 * ha + r3 * hb
    have hw3 : (k : ℤ) * d' = r0 * d - r1 * c + r2 * b - r3 * a := by
      dsimp only [d']
      linear_combination -r0 * hd + r1 * hc - r2 * hb + r3 * ha
    have hnorm' : a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = (k' : ℤ) * (p : ℤ) := by
      have hk2_ne : ((k : ℤ) ^ 2) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk2_ne
      have heuler : (r0 * a + r1 * b + r2 * c + r3 * d) ^ 2 +
          (r0 * b - r1 * a - r2 * d + r3 * c) ^ 2 +
          (r0 * c + r1 * d - r2 * a - r3 * b) ^ 2 +
          (r0 * d - r1 * c + r2 * b - r3 * a) ^ 2 =
          (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
      calc (k : ℤ) ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2)
          = ((k : ℤ) * a') ^ 2 + ((k : ℤ) * b') ^ 2 + ((k : ℤ) * c') ^ 2 + ((k : ℤ) * d') ^ 2 := by ring
        _ = (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
              rw [hw0, hw1, hw2, hw3]; exact heuler
        _ = ((k : ℤ) * (k' : ℤ)) * ((k : ℤ) * (p : ℤ)) := by rw [hk'Z, hk'_eq, hnorm]
        _ = (k : ℤ) ^ 2 * ((k' : ℤ) * (p : ℤ)) := by ring
    obtain ⟨m0, hm0⟩ := he0
    obtain ⟨m1, hm1⟩ := he1
    obtain ⟨m2, hm2⟩ := he2
    obtain ⟨m3, hm3⟩ := he3
    have hdvd_cancel : ∀ w : ℤ, (p : ℤ) ∣ (k : ℤ) * w → (p : ℤ) ∣ w := by
      intro w hpw
      rcases hpZ.dvd_or_dvd hpw with hpk | hpw'
      · exact absurd hpk hp_not_dvd_k
      · exact hpw'
    have he0' : (p : ℤ) ∣ (-t * a' - b' * x - c' * y - d' * z) := by
      apply hdvd_cancel
      refine ⟨r0 * m0 + r1 * m1 + r2 * m2 + r3 * m3, ?_⟩
      linear_combination -t * hw0 - x * hw1 - y * hw2 - z * hw3 +
        r0 * hm0 + r1 * hm1 + r2 * hm2 + r3 * hm3
    have he1' : (p : ℤ) ∣ (a' * x - t * b' + c' * z - d' * y) := by
      apply hdvd_cancel
      refine ⟨r0 * m1 - r1 * m0 - r2 * m3 + r3 * m2, ?_⟩
      linear_combination x * hw0 - t * hw1 + z * hw2 - y * hw3 +
        r0 * hm1 - r1 * hm0 - r2 * hm3 + r3 * hm2
    have he2' : (p : ℤ) ∣ (a' * y - t * c' + d' * x - b' * z) := by
      apply hdvd_cancel
      refine ⟨r0 * m2 + r1 * m3 - r2 * m0 - r3 * m1, ?_⟩
      linear_combination y * hw0 - z * hw1 - t * hw2 + x * hw3 +
        r0 * hm2 + r1 * hm3 - r2 * hm0 - r3 * hm1
    have he3' : (p : ℤ) ∣ (a' * z - t * d' + b' * y - c' * x) := by
      apply hdvd_cancel
      refine ⟨r0 * m3 - r1 * m2 + r2 * m1 - r3 * m0, ?_⟩
      linear_combination z * hw0 + y * hw1 - x * hw2 - t * hw3 +
        r0 * hm3 - r1 * hm2 + r2 * hm1 - r3 * hm0
    exact ih k' hk'_lt (by omega) (by omega) ⟨a', b', c', d', hnorm', he0', he1', he2', he3'⟩

end UniqueInd

namespace UniqueIndMod8One

open Polynomial

private lemma q_binom_exists (q : Polynomial ℤ) :
    ∃ B : ℕ → ℕ → Polynomial ℤ,
      (∀ n r, n < r → B n r = 0) ∧
      (∀ n r, r ≤ n →
        B n r * (∏ i ∈ Finset.range r, (1 - q ^ (i + 1))) *
          (∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1))) =
        ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) ∧
      (∀ (S : Type) [CommRing S] (f : Polynomial ℤ →+* S) (n : ℕ) (z : S),
        ∏ k ∈ Finset.range n, (1 + z * f q ^ k) =
        ∑ r ∈ Finset.range (n + 1), f (B n r) * z ^ r * f q ^ (r * (r - 1) / 2)) := by
  let B : ℕ → ℕ → Polynomial ℤ :=
    Nat.rec (fun r => if r = 0 then 1 else 0)
      (fun n prev r => match r with
        | 0 => 1
        | r + 1 => prev (r + 1) + q ^ (n - r) * prev r)
  have hB0 : ∀ n, B n 0 = 1 := by
    intro n; cases n <;> rfl
  have hBgt : ∀ n r, n < r → B n r = 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have : r ≠ 0 := by omega
      simp [B, this]
    | succ n ih =>
      intro r hr
      cases r with
      | zero => omega
      | succ r =>
        change B n (r + 1) + q ^ (n - r) * B n r = 0
        rw [ih (r + 1) (by omega), ih r (by omega)]
        ring
  have hBself : ∀ n, B n n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change B n (n + 1) + q ^ (n - n) * B n n = 1
      rw [hBgt n (n + 1) (by omega), Nat.sub_self, pow_zero, ih]
      ring
  have hBfac : ∀ n r, r ≤ n →
      B n r * (∏ i ∈ Finset.range r, (1 - q ^ (i + 1))) *
        (∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1))) =
      ∏ i ∈ Finset.range n, (1 - q ^ (i + 1)) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      simp [hB0]
    | succ n ih =>
      intro r hr
      cases r with
      | zero =>
        simp [hB0]
      | succ r =>
        by_cases hreq : r = n
        · subst hreq
          simp [hBself]
        · have hrlt : r < n := by omega
          have hsub1 : n + 1 - (r + 1) = n - r := by omega
          have hsub2 : n - r = (n - (r + 1)) + 1 := by omega
          have hadd : (n - r) + (r + 1) = n + 1 := by omega
          rw [hsub1]
          change (B n (r + 1) + q ^ (n - r) * B n r) *
            (∏ i ∈ Finset.range (r + 1), (1 - q ^ (i + 1))) *
            (∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1))) =
            ∏ i ∈ Finset.range (n + 1), (1 - q ^ (i + 1))
          have hprod_split : ∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1)) =
              (∏ i ∈ Finset.range (n - (r + 1)), (1 - q ^ (i + 1))) * (1 - q ^ (n - r)) := by
            conv_lhs => rw [hsub2, Finset.prod_range_succ, ← hsub2]
          have h1 : B n (r + 1) * (∏ i ∈ Finset.range (r + 1), (1 - q ^ (i + 1))) *
              (∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1))) =
              (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * (1 - q ^ (n - r)) := by
            rw [hprod_split]
            have hih1 := ih (r + 1) (by omega)
            calc B n (r + 1) * (∏ i ∈ Finset.range (r + 1), (1 - q ^ (i + 1))) *
                  ((∏ i ∈ Finset.range (n - (r + 1)), (1 - q ^ (i + 1))) * (1 - q ^ (n - r)))
                = (B n (r + 1) * (∏ i ∈ Finset.range (r + 1), (1 - q ^ (i + 1))) *
                  (∏ i ∈ Finset.range (n - (r + 1)), (1 - q ^ (i + 1)))) * (1 - q ^ (n - r)) := by ring
              _ = (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * (1 - q ^ (n - r)) := by rw [hih1]
          have h2 : q ^ (n - r) * B n r * (∏ i ∈ Finset.range (r + 1), (1 - q ^ (i + 1))) *
              (∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1))) =
              q ^ (n - r) * (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * (1 - q ^ (r + 1)) := by
            rw [Finset.prod_range_succ]
            have hih2 := ih r (by omega)
            calc q ^ (n - r) * B n r *
                  ((∏ i ∈ Finset.range r, (1 - q ^ (i + 1))) * (1 - q ^ (r + 1))) *
                  (∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1)))
                = q ^ (n - r) * (B n r * (∏ i ∈ Finset.range r, (1 - q ^ (i + 1))) *
                  (∏ i ∈ Finset.range (n - r), (1 - q ^ (i + 1)))) * (1 - q ^ (r + 1)) := by ring
              _ = q ^ (n - r) * (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * (1 - q ^ (r + 1)) := by rw [hih2]
          rw [add_mul, add_mul, h1, h2, Finset.prod_range_succ]
          have hpow : q ^ (n - r) * q ^ (r + 1) = q ^ (n + 1) := by rw [← pow_add, hadd]
          linear_combination -(∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * hpow
  have hBprod : ∀ (S : Type) [CommRing S] (f : Polynomial ℤ →+* S) (n : ℕ) (z : S),
      ∏ k ∈ Finset.range n, (1 + z * f q ^ k) =
      ∑ r ∈ Finset.range (n + 1), f (B n r) * z ^ r * f q ^ (r * (r - 1) / 2) := by
    intro S _ f n z
    induction n with
    | zero =>
      simp [hB0]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul]
      have hexp : ∀ r : ℕ, r ≤ n → r * (r - 1) / 2 + n = (n - r) + (r + 1) * r / 2 := by
        intro r hr
        have hstep : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
          cases r with
          | zero => rfl
          | succ m =>
            have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
            simp
        omega
      have hterm : ∑ r ∈ Finset.range (n + 1),
            f (B n r) * z ^ r * f q ^ (r * (r - 1) / 2) * (z * f q ^ n) =
          ∑ r ∈ Finset.range (n + 1),
            f (q ^ (n - r) * B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrle : r ≤ n := by rw [Finset.mem_range] at hr; omega
        rw [map_mul, map_pow]
        have hpe : f q ^ (r * (r - 1) / 2) * f q ^ n =
            f q ^ (n - r) * f q ^ ((r + 1) * r / 2) := by
          rw [← pow_add, ← pow_add, hexp r hrle]
        calc f (B n r) * z ^ r * f q ^ (r * (r - 1) / 2) * (z * f q ^ n)
            = f (B n r) * (z ^ r * z) * (f q ^ (r * (r - 1) / 2) * f q ^ n) := by ring
          _ = f (B n r) * z ^ (r + 1) * (f q ^ (n - r) * f q ^ ((r + 1) * r / 2)) := by
                rw [hpe, pow_succ]
          _ = f q ^ (n - r) * f (B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) := by ring
      rw [hterm]
      have hsplit1 : ∑ r ∈ Finset.range (n + 1), f (B n r) * z ^ r * f q ^ (r * (r - 1) / 2) =
          1 + ∑ r ∈ Finset.range n, f (B n (r + 1)) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) := by
        rw [Finset.sum_range_succ']
        simp [hB0, add_comm]
      have hsplit2 : ∑ r ∈ Finset.range (n + 1),
            f (q ^ (n - r) * B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) =
          (∑ r ∈ Finset.range n,
            f (q ^ (n - r) * B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2)) +
          f (q ^ (n - n) * B n n) * z ^ (n + 1) * f q ^ ((n + 1) * n / 2) := by
        rw [Finset.sum_range_succ]
      rw [hsplit1, hsplit2]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [hB0, map_one, pow_zero, one_mul, Nat.zero_sub, Nat.zero_mul, Nat.zero_div]
      have hmid : (∑ r ∈ Finset.range n,
            f (B n (r + 1)) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2)) +
          (∑ r ∈ Finset.range n,
            f (q ^ (n - r) * B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2)) =
          ∑ r ∈ Finset.range n,
            f (B (n + 1) (r + 1)) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        change f (B n (r + 1)) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) +
            f (q ^ (n - r) * B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) =
          f (B n (r + 1) + q ^ (n - r) * B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2)
        rw [map_add]; ring
      have htop : f (q ^ (n - n) * B n n) = f (B (n + 1) (n + 1)) := by
        rw [Nat.sub_self, pow_zero, one_mul, hBself n, hBself (n + 1)]
      rw [htop]
      calc 1 + ∑ r ∈ Finset.range n, f (B n (r + 1)) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2) +
            ((∑ r ∈ Finset.range n,
              f (q ^ (n - r) * B n r) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2)) +
            f (B (n + 1) (n + 1)) * z ^ (n + 1) * f q ^ ((n + 1) * n / 2))
          = (∑ r ∈ Finset.range n, f (B (n + 1) (r + 1)) * z ^ (r + 1) * f q ^ ((r + 1) * r / 2)) +
            f (B (n + 1) (n + 1)) * z ^ (n + 1) * f q ^ ((n + 1) * n / 2) + 1 := by
              rw [← hmid]; ring
        _ = (∑ r ∈ Finset.range n, f (B (n + 1) (r + 1)) * z ^ (r + 1) * f q ^ ((r + 1) * (r + 1 - 1) / 2)) +
            f (B (n + 1) (n + 1)) * z ^ (n + 1) * f q ^ ((n + 1) * (n + 1 - 1) / 2) + 1 := by
              simp
  exact ⟨B, hBgt, hBfac, hBprod⟩

private lemma pow_sum_eq_prod_pow {R : Type*} [CommMonoid R] (a : R) (s : Finset ℕ) (f : ℕ → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, pow_add, ih]

private lemma sum_range_succ_nat (N : ℕ) : ∑ m ∈ Finset.range N, (m + 1) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : 2 * (n * (n + 1) / 2 + (n + 1)) = 2 * ((n + 1) * (n + 1 + 1) / 2) := by
      have e1 : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
      have e2 : 2 ∣ (n + 1) * (n + 1 + 1) := (Nat.even_mul_succ_self (n + 1)).two_dvd
      have d1 := Nat.mul_div_cancel' e1
      have d2 := Nat.mul_div_cancel' e2
      linarith
    omega

private lemma tri_shift_eq (N r : ℕ) (hr : r ≤ 2 * N) :
    (if N ≤ r then (r - N) * (r - N - 1) / 2 else (N - r) * (N - r + 1) / 2) + r * N =
    N * (N + 1) / 2 + r * (r - 1) / 2 := by
  have hev : ∀ k : ℕ, 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    intro k; apply Nat.mul_div_cancel'
    cases k with
    | zero => simp
    | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  have hev' : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) := fun k =>
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  by_cases hle : N ≤ r
  · simp only [if_pos hle]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    have h2 : 2 * (d * (d - 1) / 2 + (N + d) * N) =
        2 * (N * (N + 1) / 2 + (N + d) * (N + d - 1) / 2) := by
      rw [mul_add, mul_add, hev d, hev' N, hev (N + d)]
      cases d with
      | zero =>
        cases N with
        | zero => simp
        | succ m => simp only [add_zero, Nat.add_sub_cancel]; ring
      | succ k =>
        have hsub : N + (k + 1) - 1 = N + k := by omega
        rw [Nat.add_sub_cancel, hsub]; ring
    omega
  · simp only [if_neg hle]
    have hlt : r ≤ N := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
    rw [Nat.add_sub_cancel_left]
    have h2 : 2 * (d * (d + 1) / 2 + r * (r + d)) =
        2 * ((r + d) * (r + d + 1) / 2 + r * (r - 1) / 2) := by
      rw [mul_add 2, mul_add 2, hev' d, hev' (r + d), hev r]
      cases r with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel]; ring
    omega

private lemma dvd_X_pow_prod_sub_one {K : ℕ} (s : Finset ℕ) (f : ℕ → Polynomial ℤ)
    (hf : ∀ i ∈ s, (X : Polynomial ℤ) ^ K ∣ f i) :
    (X : Polynomial ℤ) ^ K ∣ (∏ i ∈ s, (1 + f i)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (X : Polynomial ℤ) ^ K ∣ f a := hf a (Finset.mem_insert_self a s)
    have h2 : (X : Polynomial ℤ) ^ K ∣ (∏ i ∈ s, (1 + f i)) - 1 :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 =
        ((∏ i ∈ s, (1 + f i)) - 1) + f a * (∏ i ∈ s, (1 + f i)) := by ring
    rw [hrew]
    exact dvd_add h2 (dvd_mul_of_dvd_left h1 _)

private lemma dvd_X_pow_cancel_unit {K : ℕ} {P Q : Polynomial ℤ}
    (hP : P.coeff 0 = 1) (h : (X : Polynomial ℤ) ^ K ∣ P * Q) :
    (X : Polynomial ℤ) ^ K ∣ Q := by
  induction K generalizing Q with
  | zero => simp
  | succ K ih =>
    have hX : (X : Polynomial ℤ) ∣ P * Q :=
      dvd_trans (dvd_pow_self X (Nat.succ_ne_zero K)) h
    have h0 : (P * Q).coeff 0 = 0 := by
      obtain ⟨R, hR⟩ := hX
      rw [hR, mul_comm, coeff_mul_X_zero]
    rw [Polynomial.mul_coeff_zero, hP, one_mul] at h0
    have hXQ : (X : Polynomial ℤ) ∣ Q := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨Q', rfl⟩ := hXQ
    have h' : (X : Polynomial ℤ) ^ K ∣ P * Q' := by
      obtain ⟨R, hR⟩ := h
      refine ⟨R, ?_⟩
      have hne : (X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
      apply mul_left_cancel₀ hne
      calc X * (P * Q') = P * (X * Q') := by ring
        _ = X ^ (K + 1) * R := hR
        _ = X * (X ^ K * R) := by rw [pow_succ']; ring
    obtain ⟨R', hR'⟩ := ih h'
    exact ⟨R', by rw [hR', pow_succ']; ring⟩

private lemma coeff_zero_prod_one_sub {n d : ℕ} (hd : 0 < d) :
    (∏ i ∈ Finset.range n, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, ih, one_mul, coeff_sub, coeff_one_zero,
      coeff_X_pow, if_neg (by positivity)]
    ring

private lemma dvd_X_pow_prod_prefix {K d a b : ℕ} (hd : 0 < d) (ha : K ≤ a) (hab : a ≤ b) :
    (X : Polynomial ℤ) ^ K ∣
      (∏ i ∈ Finset.range b, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) -
      (∏ i ∈ Finset.range a, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) := by
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  have hsplit : ∏ i ∈ Finset.range b, (1 - (X : Polynomial ℤ) ^ (d * (i + 1))) =
      (∏ i ∈ Finset.range a, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) *
      (∏ i ∈ Finset.Ico a b, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) := by
    rw [← Finset.prod_union hdisj]
    congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit]
  have hrew : (∏ i ∈ Finset.range a, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) *
        (∏ i ∈ Finset.Ico a b, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) -
      (∏ i ∈ Finset.range a, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) =
      (∏ i ∈ Finset.range a, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) *
      ((∏ i ∈ Finset.Ico a b, (1 + (-(X : Polynomial ℤ) ^ (d * (i + 1))))) - 1) := by
    have hcongr : ∏ i ∈ Finset.Ico a b, (1 - (X : Polynomial ℤ) ^ (d * (i + 1))) =
        ∏ i ∈ Finset.Ico a b, (1 + (-(X : Polynomial ℤ) ^ (d * (i + 1)))) := by
      apply Finset.prod_congr rfl; intro i _; ring
    rw [hcongr]; ring
  rw [hrew]
  apply dvd_mul_of_dvd_right
  apply dvd_X_pow_prod_sub_one
  intro i hi
  rw [Finset.mem_Ico] at hi
  have hle : K ≤ d * (i + 1) := by nlinarith
  exact dvd_neg.mpr (pow_dvd_pow X hle)

private lemma dvd_X_pow_cancel_two {K : ℕ} {P : Polynomial ℤ}
    (h : (X : Polynomial ℤ) ^ K ∣ (2 : Polynomial ℤ) * P) :
    (X : Polynomial ℤ) ^ K ∣ P := by
  rw [Polynomial.X_pow_dvd_iff] at h ⊢
  intro i hi
  have hci := h i hi
  have h2 : ((2 : Polynomial ℤ) * P).coeff i = 2 * P.coeff i := by
    rw [show (2 : Polynomial ℤ) = C 2 from rfl, coeff_C_mul]
  rw [h2] at hci
  omega

private lemma dvd_X_pow_monic_factor {K : ℕ} (Q : Polynomial (Polynomial ℤ))
    (h : ∀ j, (X : Polynomial ℤ) ^ K ∣ ((1 + Polynomial.X) * Q).coeff j) :
    ∀ j, (X : Polynomial ℤ) ^ K ∣ Q.coeff j := by
  intro j
  induction j with
  | zero =>
    have h0 := h 0
    have hc : ((1 + Polynomial.X) * Q).coeff 0 = Q.coeff 0 := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero]
    rwa [hc] at h0
  | succ j ih =>
    have h1 := h (j + 1)
    have hc : ((1 + Polynomial.X) * Q).coeff (j + 1) = Q.coeff (j + 1) + Q.coeff j := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul]
    rw [hc] at h1
    have hsub : Q.coeff (j + 1) = (Q.coeff (j + 1) + Q.coeff j) - Q.coeff j := by ring
    rw [hsub]
    exact dvd_sub h1 ih

private lemma q_binom_mod_inv {K N d r : ℕ} (hd : 0 < d) (hKN : K ≤ N) (hr1 : K ≤ r)
    (hr2 : r ≤ 2 * N - K) (b : Polynomial ℤ)
    (hfac : b * (∏ i ∈ Finset.range r, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) *
      (∏ i ∈ Finset.range (2 * N - r), (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) =
      ∏ i ∈ Finset.range (2 * N), (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) :
    (X : Polynomial ℤ) ^ K ∣
      (∏ i ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))) * b - 1 := by
  let E : ℕ → Polynomial ℤ := fun n => ∏ i ∈ Finset.range n, (1 - (X : Polynomial ℤ) ^ (d * (i + 1)))
  apply dvd_X_pow_cancel_unit (coeff_zero_prod_one_sub (n := K) hd)
  have hd1 : (X : Polynomial ℤ) ^ K ∣ E N - E K := dvd_X_pow_prod_prefix hd (le_refl K) hKN
  have hd2 : (X : Polynomial ℤ) ^ K ∣ E r - E K := dvd_X_pow_prod_prefix hd (le_refl K) hr1
  have hd3 : (X : Polynomial ℤ) ^ K ∣ E (2 * N - r) - E K :=
    dvd_X_pow_prod_prefix hd (le_refl K) (by omega)
  have hd4 : (X : Polynomial ℤ) ^ K ∣ E (2 * N) - E K :=
    dvd_X_pow_prod_prefix hd (le_refl K) (by omega)
  have hrew : E K * (E N * b - 1) =
      b * E K * (E N - E K) - b * E (2 * N - r) * (E r - E K) -
      b * E K * (E (2 * N - r) - E K) + (E (2 * N) - E K) := by
    linear_combination hfac
  change (X : Polynomial ℤ) ^ K ∣ E K * (E N * b - 1)
  rw [hrew]
  exact dvd_add (dvd_sub (dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
    (dvd_mul_of_dvd_right hd3 _)) hd4

private lemma sym_identity_X (N : ℕ) (B1 : ℕ → ℕ → Polynomial ℤ)
    (hB1prod : ∀ (S : Type) [CommRing S] (f : Polynomial ℤ →+* S) (n : ℕ) (z : S),
      ∏ k ∈ Finset.range n, (1 + z * f (X : Polynomial ℤ) ^ k) =
      ∑ r ∈ Finset.range (n + 1), f (B1 n r) * z ^ r * f (X : Polynomial ℤ) ^ (r * (r - 1) / 2)) :
    (∏ m ∈ Finset.range N, (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
      (∏ m ∈ Finset.range N, (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ m))) =
    ∑ r ∈ Finset.range (2 * N + 1),
      C (B1 (2 * N) r * (X : Polynomial ℤ) ^
        (if N ≤ r then (r - N) * (r - N - 1) / 2 else (N - r) * (N - r + 1) / 2)) *
      (Polynomial.X : Polynomial (Polynomial ℤ)) ^ r := by
  let tri : ℕ → ℕ := fun r => if N ≤ r then (r - N) * (r - N - 1) / 2 else (N - r) * (N - r + 1) / 2
  let F := FractionRing (Polynomial ℤ)
  let ι : Polynomial ℤ →+* F := algebraMap (Polynomial ℤ) F
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial ℤ) F
  let ιP : Polynomial (Polynomial ℤ) →+* Polynomial F := Polynomial.mapRingHom ι
  have hιP : Function.Injective ιP := Polynomial.map_injective ι hι
  apply hιP
  have hqF_ne : ι X ≠ 0 := by
    intro h0; exact Polynomial.X_ne_zero (hι (by simpa using h0))
  have hspec := hB1prod (Polynomial F) (Polynomial.C.comp ι) (2 * N)
    (Polynomial.X * C ((ι X)⁻¹ ^ N))
  have hqpow : (Polynomial.C.comp ι) X = C (ι X) := rfl
  rw [hqpow] at hspec
  have hmul := congrArg (fun p => C ((ι X) ^ (N * (N + 1) / 2)) * p) hspec
  have hlhs : C ((ι X) ^ (N * (N + 1) / 2)) *
        (∏ k ∈ Finset.range (2 * N), (1 + Polynomial.X * C ((ι X)⁻¹ ^ N) * C (ι X) ^ k)) =
      ιP ((∏ m ∈ Finset.range N, (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
        (∏ m ∈ Finset.range N, (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ m)))) := by
    have hsplit : ∏ k ∈ Finset.range (2 * N),
          (1 + Polynomial.X * C ((ι X)⁻¹ ^ N) * C (ι X) ^ k) =
        (∏ k ∈ Finset.range N, (1 + Polynomial.X * C ((ι X)⁻¹ ^ N) * C (ι X) ^ k)) *
        (∏ m ∈ Finset.range N, (1 + Polynomial.X * C ((ι X)⁻¹ ^ N) * C (ι X) ^ (N + m))) := by
      rw [show 2 * N = N + N by omega, Finset.prod_range_add]
    rw [hsplit]
    have hpart2 : ∏ m ∈ Finset.range N,
          (1 + Polynomial.X * C ((ι X)⁻¹ ^ N) * C (ι X) ^ (N + m)) =
        ∏ m ∈ Finset.range N, (1 + Polynomial.X * C ((ι X) ^ m)) := by
      apply Finset.prod_congr rfl
      intro m _
      rw [pow_add, ← C_pow, ← C_pow, mul_assoc, ← mul_assoc (C ((ι X)⁻¹ ^ N)),
        ← C_mul, ← mul_pow, inv_mul_cancel₀ hqF_ne, one_pow, C_1, one_mul]
    have hsumN : ∑ k ∈ Finset.range N, (N - k) = N * (N + 1) / 2 := by
      have hrev : ∑ k ∈ Finset.range N, (N - k) = ∑ m ∈ Finset.range N, (m + 1) := by
        rw [← Finset.sum_range_reflect]
        apply Finset.sum_congr rfl
        intro m hm; rw [Finset.mem_range] at hm; omega
      rw [hrev, sum_range_succ_nat]
    have hpart1 : C ((ι X) ^ (N * (N + 1) / 2)) *
          (∏ k ∈ Finset.range N, (1 + Polynomial.X * C ((ι X)⁻¹ ^ N) * C (ι X) ^ k)) =
        ∏ m ∈ Finset.range N, (Polynomial.X + C ((ι X) ^ (m + 1))) := by
      rw [← hsumN, pow_sum_eq_prod_pow, map_prod, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_range_reflect]
      apply Finset.prod_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hsub : N - (N - 1 - k) = k + 1 := by omega
      rw [hsub, mul_add, mul_one]
      have hcancel : C ((ι X) ^ (k + 1)) * (Polynomial.X * C ((ι X)⁻¹ ^ N) * C (ι X) ^ (N - 1 - k)) =
          Polynomial.X := by
        rw [← C_pow, show C ((ι X) ^ (k + 1)) * (Polynomial.X * C ((ι X)⁻¹ ^ N) * C ((ι X) ^ (N - 1 - k))) =
          Polynomial.X * C ((ι X) ^ (k + 1) * (ι X) ^ (N - 1 - k) * (ι X)⁻¹ ^ N) by
            simp only [C_mul]; ring]
        rw [← pow_add, show (k + 1) + (N - 1 - k) = N by omega, ← mul_pow, mul_inv_cancel₀ hqF_ne,
          one_pow, C_1, mul_one]
      rw [hcancel, add_comm]
    rw [← mul_assoc, hpart1, hpart2]
    simp [ιP, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, ι]
  have hrhs : C ((ι X) ^ (N * (N + 1) / 2)) *
        (∑ r ∈ Finset.range (2 * N + 1),
          (Polynomial.C.comp ι) (B1 (2 * N) r) * (Polynomial.X * C ((ι X)⁻¹ ^ N)) ^ r *
            C (ι X) ^ (r * (r - 1) / 2)) =
      ιP (∑ r ∈ Finset.range (2 * N + 1),
        C (B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ r) := by
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have htr := tri_shift_eq N r (by omega)
    rw [mul_pow, ← C_pow, ← C_pow]
    have hcoeff : (ι X) ^ (N * (N + 1) / 2) * (ι X)⁻¹ ^ (N * r) * (ι X) ^ (r * (r - 1) / 2) =
        (ι X) ^ (tri r) := by
      have h1 : (ι X) ^ (N * (N + 1) / 2) * (ι X) ^ (r * (r - 1) / 2) =
          (ι X) ^ (tri r) * (ι X) ^ (r * N) := by
        rw [← pow_add, ← pow_add, ← htr]
      calc (ι X) ^ (N * (N + 1) / 2) * (ι X)⁻¹ ^ (N * r) * (ι X) ^ (r * (r - 1) / 2)
          = ((ι X) ^ (N * (N + 1) / 2) * (ι X) ^ (r * (r - 1) / 2)) * (ι X)⁻¹ ^ (r * N) := by
              rw [Nat.mul_comm N r]; ring
        _ = (ι X) ^ (tri r) * ((ι X) ^ (r * N) * (ι X)⁻¹ ^ (r * N)) := by rw [h1]; ring
        _ = (ι X) ^ (tri r) := by rw [← mul_pow, mul_inv_cancel₀ hqF_ne, one_pow, mul_one]
    have hpow_inv : ((ι X)⁻¹ ^ N) ^ r = (ι X)⁻¹ ^ (N * r) := by rw [← pow_mul]
    rw [hpow_inv]
    have hmap_term : ιP (C (B1 (2 * N) r * (X : Polynomial ℤ) ^ tri r) *
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ r) =
        C (ι (B1 (2 * N) r) * (ι X) ^ tri r) * Polynomial.X ^ r := by
      simp [ιP]
    rw [hmap_term]
    change C ((ι X) ^ (N * (N + 1) / 2)) *
        (C (ι (B1 (2 * N) r)) * (Polynomial.X ^ r * C ((ι X)⁻¹ ^ (N * r))) *
          C ((ι X) ^ (r * (r - 1) / 2))) =
      C (ι (B1 (2 * N) r) * (ι X) ^ (tri r)) * Polynomial.X ^ r
    calc C ((ι X) ^ (N * (N + 1) / 2)) *
          (C (ι (B1 (2 * N) r)) * (Polynomial.X ^ r * C ((ι X)⁻¹ ^ (N * r))) *
            C ((ι X) ^ (r * (r - 1) / 2)))
        = C (ι (B1 (2 * N) r) * ((ι X) ^ (N * (N + 1) / 2) * (ι X)⁻¹ ^ (N * r) *
            (ι X) ^ (r * (r - 1) / 2))) * Polynomial.X ^ r := by simp only [C_mul]; ring
      _ = C (ι (B1 (2 * N) r) * (ι X) ^ (tri r)) * Polynomial.X ^ r := by rw [hcoeff]
  rw [← hlhs, ← hrhs]
  exact hmul

private lemma sym_identity_X2 (N : ℕ) (B2 : ℕ → ℕ → Polynomial ℤ)
    (hB2prod : ∀ (S : Type) [CommRing S] (f : Polynomial ℤ →+* S) (n : ℕ) (z : S),
      ∏ k ∈ Finset.range n, (1 + z * f ((X : Polynomial ℤ) ^ 2) ^ k) =
      ∑ r ∈ Finset.range (n + 1), f (B2 n r) * z ^ r * f ((X : Polynomial ℤ) ^ 2) ^ (r * (r - 1) / 2)) :
    (∏ m ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (2 * m + 1))) ^ 2 =
    ∑ r ∈ Finset.range (2 * N + 1),
      B2 (2 * N) r * C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs ^ 2 := by
  let F := FractionRing (Polynomial ℤ)
  let ι : Polynomial ℤ →+* F := algebraMap (Polynomial ℤ) F
  have hι : Function.Injective ι := IsFractionRing.injective (Polynomial ℤ) F
  apply hι
  have hqF_ne : ι X ≠ 0 := by
    intro h0; exact Polynomial.X_ne_zero (hι (by simpa using h0))
  have hspec := hB2prod F ι (2 * N) (-(ι X) * (ι X)⁻¹ ^ (2 * N))
  have hmul := congrArg (fun a => (-1 : F) ^ N * (ι X) ^ (N ^ 2) * a) hspec
  have hsum_odd : ∑ k ∈ Finset.range N, (2 * (N - k) - 1) = N ^ 2 := by
    have hrev : ∑ k ∈ Finset.range N, (2 * (N - k) - 1) = ∑ m ∈ Finset.range N, (2 * m + 1) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro m hm; rw [Finset.mem_range] at hm; omega
    rw [hrev]
    have hsum_n : ∀ n : ℕ, ∑ m ∈ Finset.range n, (2 * m + 1) = n ^ 2 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, ihn]; ring
    exact hsum_n N
  have hlhs : (-1 : F) ^ N * (ι X) ^ (N ^ 2) *
        (∏ k ∈ Finset.range (2 * N), (1 + (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ι ((X : Polynomial ℤ) ^ 2) ^ k)) =
      ι ((∏ m ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (2 * m + 1))) ^ 2) := by
    have hsplit : ∏ k ∈ Finset.range (2 * N),
          (1 + (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ι ((X : Polynomial ℤ) ^ 2) ^ k) =
        (∏ k ∈ Finset.range N, (1 + (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ι ((X : Polynomial ℤ) ^ 2) ^ k)) *
        (∏ m ∈ Finset.range N, (1 + (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ι ((X : Polynomial ℤ) ^ 2) ^ (N + m))) := by
      rw [show 2 * N = N + N by omega, Finset.prod_range_add]
    rw [hsplit]
    have hpart2 : ∏ m ∈ Finset.range N,
          (1 + (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ι ((X : Polynomial ℤ) ^ 2) ^ (N + m)) =
        ∏ m ∈ Finset.range N, (1 - (ι X) ^ (2 * m + 1)) := by
      apply Finset.prod_congr rfl
      intro m _
      rw [map_pow, ← pow_mul, show 2 * (N + m) = 2 * N + 2 * m by ring, pow_add]
      have hc : (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ((ι X) ^ (2 * N) * (ι X) ^ (2 * m)) =
          -(ι X) ^ (2 * m + 1) := by
        calc (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ((ι X) ^ (2 * N) * (ι X) ^ (2 * m))
            = -((ι X) ^ (2 * m) * (ι X)) * ((ι X)⁻¹ ^ (2 * N) * (ι X) ^ (2 * N)) := by ring
          _ = -(ι X) ^ (2 * m + 1) * 1 := by
                rw [← pow_succ, ← mul_pow, inv_mul_cancel₀ hqF_ne, one_pow]
          _ = -(ι X) ^ (2 * m + 1) := by ring
      rw [hc]; ring
    have hpart1 : (-1 : F) ^ N * (ι X) ^ (N ^ 2) *
          (∏ k ∈ Finset.range N, (1 + (-(ι X) * (ι X)⁻¹ ^ (2 * N)) * ι ((X : Polynomial ℤ) ^ 2) ^ k)) =
        ∏ m ∈ Finset.range N, (1 - (ι X) ^ (2 * m + 1)) := by
      rw [← hsum_odd, pow_sum_eq_prod_pow]
      have hneg : (-1 : F) ^ N = ∏ _k ∈ Finset.range N, (-1 : F) := by simp
      rw [hneg, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_range_reflect]
      apply Finset.prod_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hsub : 2 * (N - (N - 1 - k)) - 1 = 2 * k + 1 := by omega
      have hexp : (2 * k + 1) + 1 + 2 * (N - 1 - k) = 2 * N := by omega
      rw [hsub, map_pow, ← pow_mul]
      have hc : (-1 : F) * (ι X) ^ (2 * k + 1) *
          ((-(ι X) * (ι X)⁻¹ ^ (2 * N)) * (ι X) ^ (2 * (N - 1 - k))) = 1 := by
        calc (-1 : F) * (ι X) ^ (2 * k + 1) *
              ((-(ι X) * (ι X)⁻¹ ^ (2 * N)) * (ι X) ^ (2 * (N - 1 - k)))
            = ((ι X) ^ (2 * k + 1) * (ι X) ^ 1 * (ι X) ^ (2 * (N - 1 - k))) * (ι X)⁻¹ ^ (2 * N) := by
                rw [pow_one]; ring
          _ = (ι X) ^ (2 * N) * (ι X)⁻¹ ^ (2 * N) := by rw [← pow_add, ← pow_add, hexp]
          _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hqF_ne, one_pow]
      calc (-1 : F) * (ι X) ^ (2 * k + 1) *
            (1 + -(ι X) * (ι X)⁻¹ ^ (2 * N) * (ι X) ^ (2 * (N - 1 - k)))
          = (-1 : F) * (ι X) ^ (2 * k + 1) *
              ((-(ι X) * (ι X)⁻¹ ^ (2 * N)) * (ι X) ^ (2 * (N - 1 - k))) -
            (ι X) ^ (2 * k + 1) := by ring
        _ = 1 - (ι X) ^ (2 * k + 1) := by rw [hc]
    rw [← mul_assoc, hpart1, hpart2, ← sq]
    simp [map_pow, map_prod, map_sub, map_one]
  have hrhs : (-1 : F) ^ N * (ι X) ^ (N ^ 2) *
        (∑ r ∈ Finset.range (2 * N + 1),
          ι (B2 (2 * N) r) * (-(ι X) * (ι X)⁻¹ ^ (2 * N)) ^ r *
            ι ((X : Polynomial ℤ) ^ 2) ^ (r * (r - 1) / 2)) =
      ι (∑ r ∈ Finset.range (2 * N + 1),
        B2 (2 * N) r * C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs ^ 2) := by
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have h2div : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
      apply Nat.mul_div_cancel'
      cases r with
      | zero => simp
      | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hexp : N ^ 2 + r + r * (r - 1) = ((r : ℤ) - (N : ℤ)).natAbs ^ 2 + 2 * N * r := by
      have hsq : (((r : ℤ) - (N : ℤ)).natAbs : ℤ) ^ 2 = ((r : ℤ) - (N : ℤ)) ^ 2 := Int.natAbs_sq _
      cases r with
      | zero =>
        simp only [add_zero, Nat.zero_sub, Nat.cast_zero, zero_sub,
          Int.natAbs_neg, Int.natAbs_natCast, mul_zero]
      | succ m =>
        have hZ : ((N ^ 2 + (m + 1) + (m + 1) * m : ℕ) : ℤ) =
            ((((((m + 1 : ℕ) : ℤ) - (N : ℤ)).natAbs ^ 2 + 2 * N * (m + 1)) : ℕ) : ℤ) := by
          push_cast
          rw [sq_abs]
          ring
        exact_mod_cast hZ
    have hpow_x : (ι X) ^ (N ^ 2) * (ι X) ^ r * (ι X)⁻¹ ^ (2 * N * r) * (ι X) ^ (r * (r - 1)) =
        (ι X) ^ (((r : ℤ) - (N : ℤ)).natAbs ^ 2) := by
      calc (ι X) ^ (N ^ 2) * (ι X) ^ r * (ι X)⁻¹ ^ (2 * N * r) * (ι X) ^ (r * (r - 1))
          = (ι X) ^ (N ^ 2 + r + r * (r - 1)) * (ι X)⁻¹ ^ (2 * N * r) := by
              rw [pow_add, pow_add]; ring
        _ = (ι X) ^ (((r : ℤ) - (N : ℤ)).natAbs ^ 2) *
              ((ι X) ^ (2 * N * r) * (ι X)⁻¹ ^ (2 * N * r)) := by
              rw [hexp, pow_add]; ring
        _ = (ι X) ^ (((r : ℤ) - (N : ℤ)).natAbs ^ 2) := by
              rw [← mul_pow, mul_inv_cancel₀ hqF_ne, one_pow, mul_one]
    have hpow_neg : (-(ι X) * (ι X)⁻¹ ^ (2 * N)) ^ r =
        (-1 : F) ^ r * (ι X) ^ r * (ι X)⁻¹ ^ (2 * N * r) := by
      rw [mul_pow, show -(ι X) = (-1 : F) * ι X by ring, mul_pow, ← pow_mul]
    have hCint : ι (C ((-1 : ℤ) ^ (r + N))) = (-1 : F) ^ (r + N) := by
      rw [show C ((-1 : ℤ) ^ (r + N)) = (-1 : Polynomial ℤ) ^ (r + N) by simp,
        map_pow, map_neg, map_one]
    rw [map_mul, map_mul, map_pow, hCint, hpow_neg, map_pow, ← pow_mul, h2div]
    calc (-1 : F) ^ N * (ι X) ^ (N ^ 2) *
          (ι (B2 (2 * N) r) * ((-1 : F) ^ r * (ι X) ^ r * (ι X)⁻¹ ^ (2 * N * r)) *
            (ι X) ^ (r * (r - 1)))
        = ι (B2 (2 * N) r) * ((-1 : F) ^ r * (-1 : F) ^ N) *
            ((ι X) ^ (N ^ 2) * (ι X) ^ r * (ι X)⁻¹ ^ (2 * N * r) * (ι X) ^ (r * (r - 1))) := by ring
      _ = ι (B2 (2 * N) r) * (-1 : F) ^ (r + N) * (ι X) ^ (((r : ℤ) - (N : ℤ)).natAbs ^ 2) := by
            rw [← pow_add, hpow_x]
  rw [← hlhs, ← hrhs]
  exact hmul

private lemma psi_trunc_mod (M : ℕ) (B1 : ℕ → ℕ → Polynomial ℤ)
    (hB1mod : ∀ r, M + 1 ≤ r → r ≤ 2 * (2 * M + 4) - (M + 1) →
      (X : Polynomial ℤ) ^ (M + 1) ∣
        (∏ i ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (i + 1))) * B1 (2 * (2 * M + 4)) r - 1)
    (hsym : (∏ m ∈ Finset.range (2 * M + 4), (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
      (∏ m ∈ Finset.range (2 * M + 4), (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ m))) =
      ∑ r ∈ Finset.range (2 * (2 * M + 4) + 1),
        C (B1 (2 * (2 * M + 4)) r * (X : Polynomial ℤ) ^
          (if 2 * M + 4 ≤ r then (r - (2 * M + 4)) * (r - (2 * M + 4) - 1) / 2
           else ((2 * M + 4) - r) * ((2 * M + 4) - r + 1) / 2)) *
        (Polynomial.X : Polynomial (Polynomial ℤ)) ^ r) :
    (X : Polynomial ℤ) ^ (M + 1) ∣
      (∏ i ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (i + 1))) *
        (∏ m ∈ Finset.range (2 * M + 4), (1 + (X : Polynomial ℤ) ^ (m + 1))) ^ 2 -
      ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
  let K : ℕ := M + 1
  let N : ℕ := 2 * M + 4
  let E1 : Polynomial ℤ := ∏ i ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (i + 1))
  let tri : ℕ → ℕ := fun r => if N ≤ r then (r - N) * (r - N - 1) / 2 else (N - r) * (N - r + 1) / 2
  apply dvd_X_pow_cancel_two
  have heval := congrArg (Polynomial.eval (1 : Polynomial ℤ)) hsym
  have heval' : (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) *
        (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ m)) =
      ∑ r ∈ Finset.range (2 * N + 1), B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r) := by
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
      Polynomial.eval_finsetSum] at heval
    simpa [N, tri, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_pow] using heval
  have hlhs_eval : (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) *
        (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ m)) =
      2 * (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) *
        (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1))) := by
    have hshift : ∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ m) =
        (1 + (X : Polynomial ℤ) ^ 0) * ∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1)) := by
      rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ']
      simp [mul_comm]
    rw [hshift, pow_zero]; ring
  have hprod_diff : (X : Polynomial ℤ) ^ K ∣
      (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) -
      (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1))) := by
    have hsplit : ∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1)) =
        (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1))) * (1 + (X : Polynomial ℤ) ^ N) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ,
        show N - 1 + 1 = N by omega]
    rw [hsplit]
    have hrew : (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1))) *
          (1 + (X : Polynomial ℤ) ^ N) -
        (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1))) =
        (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1))) * (X : Polynomial ℤ) ^ N := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
  have hrhs_mod : (X : Polynomial ℤ) ^ K ∣
      (∑ r ∈ Finset.range (2 * N + 1), E1 * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) -
      2 * ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
    have htri_hi : ∀ r ∈ Finset.range (2 * N + 1), ¬ (N - M ≤ r ∧ r ≤ N + 1 + M) → K ≤ tri r := by
      intro r hr hnot
      rw [Finset.mem_range] at hr
      by_cases hle : N ≤ r
      · simp only [tri, if_pos hle]
        have hgt : M + 2 ≤ r - N := by omega
        have h2 : 2 * (M + 1) ≤ (r - N) * (r - N - 1) := by
          have : (M + 2) * (M + 1) ≤ (r - N) * (r - N - 1) := Nat.mul_le_mul hgt (by omega)
          nlinarith
        omega
      · simp only [tri, if_neg hle]
        have hgt : M + 1 ≤ N - r := by omega
        have h2 : 2 * (M + 1) ≤ (N - r) * (N - r + 1) := by
          have : (M + 1) * (M + 2) ≤ (N - r) * (N - r + 1) := Nat.mul_le_mul hgt (by omega)
          nlinarith
        omega
    have hpair : ∑ r ∈ Finset.Icc (N - M) (N + 1 + M), (X : Polynomial ℤ) ^ (tri r) =
        2 * ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
      have hdisj : Disjoint (Finset.Icc (N - M) N) (Finset.Icc (N + 1) (N + 1 + M)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hunion : Finset.Icc (N - M) (N + 1 + M) =
          Finset.Icc (N - M) N ∪ Finset.Icc (N + 1) (N + 1 + M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hunion, Finset.sum_union hdisj]
      have hs1 : ∑ r ∈ Finset.Icc (N - M) N, (X : Polynomial ℤ) ^ (tri r) =
          ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
        apply Finset.sum_bij (fun r _ => N - r)
        · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 h; rw [Finset.mem_Icc] at hr1 hr2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨N - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; rw [Finset.mem_Icc] at hr
          by_cases hreq : r = N
          · subst hreq; simp [tri]
          · simp only [tri, if_neg (by omega : ¬ N ≤ r)]
      have hs2 : ∑ r ∈ Finset.Icc (N + 1) (N + 1 + M), (X : Polynomial ℤ) ^ (tri r) =
          ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
        apply Finset.sum_bij (fun r _ => r - (N + 1))
        · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 h; rw [Finset.mem_Icc] at hr1 hr2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨N + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; rw [Finset.mem_Icc] at hr
          simp only [tri, if_pos (by omega : N ≤ r)]
          have hmul : (r - N) * (r - N - 1) = (r - (N + 1)) * (r - (N + 1) + 1) := by
            have h1 : r - N = (r - (N + 1)) + 1 := by omega
            rw [h1]; simp [mul_comm]
          rw [hmul]
      rw [hs1, hs2, two_mul]
    rw [← hpair]
    have hsub : Finset.Icc (N - M) (N + 1 + M) ⊆ Finset.range (2 * N + 1) := by
      intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
    rw [← Finset.sum_sdiff hsub]
    have hrew : (∑ r ∈ Finset.range (2 * N + 1) \ Finset.Icc (N - M) (N + 1 + M),
          E1 * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) +
        (∑ r ∈ Finset.Icc (N - M) (N + 1 + M),
          E1 * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) -
        (∑ r ∈ Finset.Icc (N - M) (N + 1 + M), (X : Polynomial ℤ) ^ (tri r)) =
        (∑ r ∈ Finset.range (2 * N + 1) \ Finset.Icc (N - M) (N + 1 + M),
          E1 * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) +
        (∑ r ∈ Finset.Icc (N - M) (N + 1 + M),
          (E1 * B1 (2 * N) r - 1) * (X : Polynomial ℤ) ^ (tri r)) := by
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1; apply Finset.sum_congr rfl; intro r _; ring
    rw [hrew]
    apply dvd_add
    · apply Finset.dvd_sum
      intro r hr; rw [Finset.mem_sdiff, Finset.mem_Icc] at hr
      exact dvd_mul_of_dvd_right (pow_dvd_pow X (htri_hi r hr.1 hr.2)) _
    · apply Finset.dvd_sum
      intro r hr; rw [Finset.mem_Icc] at hr
      exact dvd_mul_of_dvd_left (hB1mod r (by omega) (by omega)) _
  have hmul_eval : 2 * E1 * (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) *
        (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1))) =
      ∑ r ∈ Finset.range (2 * N + 1), E1 * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r) := by
    calc 2 * E1 * (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) *
          (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1)))
        = E1 * ((∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) *
          (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ m))) := by rw [hlhs_eval]; ring
      _ = E1 * ∑ r ∈ Finset.range (2 * N + 1), B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r) := by
            rw [heval']
      _ = ∑ r ∈ Finset.range (2 * N + 1), E1 * (B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) := by
            rw [Finset.mul_sum]
      _ = _ := by apply Finset.sum_congr rfl; intro r _; ring
  have hcomb : (2 : Polynomial ℤ) * (E1 * (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) ^ 2 -
        ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) =
      2 * E1 * (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) *
        ((∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) -
          (∏ m ∈ Finset.range (N - 1), (1 + (X : Polynomial ℤ) ^ (m + 1)))) +
      ((∑ r ∈ Finset.range (2 * N + 1), E1 * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) -
        2 * ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
    linear_combination hmul_eval
  change (X : Polynomial ℤ) ^ K ∣ (2 : Polynomial ℤ) *
    (E1 * (∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))) ^ 2 -
      ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2))
  rw [hcomb]
  exact dvd_add (dvd_mul_of_dvd_right hprod_diff _) hrhs_mod

private lemma phi_trunc_mod (M : ℕ) (B2 : ℕ → ℕ → Polynomial ℤ)
    (hB2mod : ∀ r, M + 1 ≤ r → r ≤ 2 * (2 * M + 4) - (M + 1) →
      (X : Polynomial ℤ) ^ (M + 1) ∣
        (∏ i ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (2 * (i + 1)))) * B2 (2 * (2 * M + 4)) r - 1)
    (hphi_id : (∏ m ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (2 * m + 1))) ^ 2 =
      ∑ r ∈ Finset.range (2 * (2 * M + 4) + 1),
        B2 (2 * (2 * M + 4)) r * C ((-1 : ℤ) ^ (r + (2 * M + 4))) *
          (X : Polynomial ℤ) ^ ((r : ℤ) - ((2 * M + 4 : ℕ) : ℤ)).natAbs ^ 2) :
    (X : Polynomial ℤ) ^ (M + 1) ∣
      (∏ i ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (2 * (i + 1)))) *
        (∏ m ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (2 * m + 1))) ^ 2 -
      ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        C ((-1 : ℤ) ^ a.natAbs) * (X : Polynomial ℤ) ^ (a.natAbs ^ 2) := by
  let K : ℕ := M + 1
  let N : ℕ := 2 * M + 4
  let E2 : Polynomial ℤ := ∏ i ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (2 * (i + 1)))
  change (X : Polynomial ℤ) ^ K ∣
    E2 * (∏ m ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (2 * m + 1))) ^ 2 -
    ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      C ((-1 : ℤ) ^ a.natAbs) * (X : Polynomial ℤ) ^ (a.natAbs ^ 2)
  rw [hphi_id, Finset.mul_sum]
  have hbij : ∑ r ∈ Finset.Icc (N - M) (N + M),
        C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ (((r : ℤ) - (N : ℤ)).natAbs ^ 2) =
      ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        C ((-1 : ℤ) ^ a.natAbs) * (X : Polynomial ℤ) ^ (a.natAbs ^ 2) := by
    refine Finset.sum_bij (fun (r : ℕ) _ => (r : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r1 _ r2 _ h; omega
    · intro a ha; rw [Finset.mem_Icc] at ha
      exact ⟨(a + (N : ℤ)).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hsign : (-1 : ℤ) ^ (r + N) = (-1 : ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs := by
        rcases Nat.even_or_odd (r + N) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have h2 : Even ((r : ℤ) - (N : ℤ)).natAbs := Nat.even_iff.mpr (by omega)
          rw [Even.neg_one_pow ⟨t, ht⟩, Even.neg_one_pow h2]
        · have h2 : Odd ((r : ℤ) - (N : ℤ)).natAbs := Nat.odd_iff.mpr (by omega)
          rw [Odd.neg_one_pow ⟨t, ht⟩, Odd.neg_one_pow h2]
      rw [hsign]
  rw [← hbij]
  have hsub : Finset.Icc (N - M) (N + M) ⊆ Finset.range (2 * N + 1) := by
    intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
  rw [← Finset.sum_sdiff hsub]
  have hrew : (∑ r ∈ Finset.range (2 * N + 1) \ Finset.Icc (N - M) (N + M),
        E2 * (B2 (2 * N) r * C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs ^ 2)) +
      (∑ r ∈ Finset.Icc (N - M) (N + M),
        E2 * (B2 (2 * N) r * C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs ^ 2)) -
      (∑ r ∈ Finset.Icc (N - M) (N + M),
        C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1) \ Finset.Icc (N - M) (N + M),
        E2 * B2 (2 * N) r * C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs ^ 2) +
      (∑ r ∈ Finset.Icc (N - M) (N + M),
        (E2 * B2 (2 * N) r - 1) * C ((-1 : ℤ) ^ (r + N)) * (X : Polynomial ℤ) ^ ((r : ℤ) - (N : ℤ)).natAbs ^ 2) := by
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro r _; ring
    · apply Finset.sum_congr rfl; intro r _; ring
  rw [hrew]
  apply dvd_add
  · apply Finset.dvd_sum
    intro r hr; rw [Finset.mem_sdiff, Finset.mem_Icc] at hr
    have hge : M + 1 ≤ ((r : ℤ) - (N : ℤ)).natAbs := by omega
    have hsq : K ≤ ((r : ℤ) - (N : ℤ)).natAbs ^ 2 := by
      have : K = M + 1 := rfl
      nlinarith only [hge, this]
    exact dvd_mul_of_dvd_right (pow_dvd_pow X hsq) _
  · apply Finset.dvd_sum
    intro r hr; rw [Finset.mem_Icc] at hr
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hB2mod r (by omega) (by omega)) _) _

private lemma cube_trunc_mod (M : ℕ) (B1 : ℕ → ℕ → Polynomial ℤ)
    (hB1mod : ∀ r, M + 1 ≤ r → r ≤ 2 * (2 * M + 4) - (M + 1) →
      (X : Polynomial ℤ) ^ (M + 1) ∣
        (∏ i ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (i + 1))) * B1 (2 * (2 * M + 4)) r - 1)
    (hsym : (∏ m ∈ Finset.range (2 * M + 4), (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
      (∏ m ∈ Finset.range (2 * M + 4), (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ m))) =
      ∑ r ∈ Finset.range (2 * (2 * M + 4) + 1),
        C (B1 (2 * (2 * M + 4)) r * (X : Polynomial ℤ) ^
          (if 2 * M + 4 ≤ r then (r - (2 * M + 4)) * (r - (2 * M + 4) - 1) / 2
           else ((2 * M + 4) - r) * ((2 * M + 4) - r + 1) / 2)) *
        (Polynomial.X : Polynomial (Polynomial ℤ)) ^ r) :
    (X : Polynomial ℤ) ^ (M + 1) ∣
      (∏ i ∈ Finset.range (2 * M + 4), (1 - (X : Polynomial ℤ) ^ (i + 1))) ^ 3 -
      ∑ k ∈ Finset.range (M + 1),
        C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
  let K : ℕ := M + 1
  let N : ℕ := 2 * M + 4
  let E1 : ℕ → Polynomial ℤ := fun n => ∏ i ∈ Finset.range n, (1 - (X : Polynomial ℤ) ^ (i + 1))
  let tri : ℕ → ℕ := fun r => if N ≤ r then (r - N) * (r - N - 1) / 2 else (N - r) * (N - r + 1) / 2
  let Q : Polynomial (Polynomial ℤ) :=
    C (E1 N) * (∏ m ∈ Finset.range N, (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
      (∏ m ∈ Finset.range (N - 1), (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ (m + 1)))) -
    ∑ k ∈ Finset.range (M + 1),
      C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) * Polynomial.X ^ (N - k) *
        (∑ j ∈ Finset.range (2 * k + 1), C (C ((-1 : ℤ) ^ j)) * Polynomial.X ^ j)
  have hmulQ : (1 + Polynomial.X) * Q =
      C (E1 N) * (∑ r ∈ Finset.range (2 * N + 1),
        C (B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ r) -
      ∑ k ∈ Finset.range (M + 1),
        C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) *
          ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ (N + 1 + k) +
            (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (N - k)) := by
    have hfactor1 : (1 + Polynomial.X) *
          (∏ m ∈ Finset.range (N - 1), (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ (m + 1)))) =
        ∏ m ∈ Finset.range N, (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ m)) := by
      conv_rhs => rw [show N = (N - 1) + 1 by omega, Finset.prod_range_succ']
      simp [mul_comm]
    have hgeom : ∀ k : ℕ, (1 + (Polynomial.X : Polynomial (Polynomial ℤ))) *
          (∑ j ∈ Finset.range (2 * k + 1), C (C ((-1 : ℤ) ^ j)) * Polynomial.X ^ j) =
        Polynomial.X ^ (2 * k + 1) + 1 := by
      intro k
      rw [add_mul, one_mul, Finset.mul_sum]
      have h1 : ∑ j ∈ Finset.range (2 * k + 1),
            C (C ((-1 : ℤ) ^ j)) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ j =
          1 + ∑ j ∈ Finset.range (2 * k),
            C (C ((-1 : ℤ) ^ (j + 1))) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (j + 1) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      have h2 : ∑ j ∈ Finset.range (2 * k + 1),
            Polynomial.X * (C (C ((-1 : ℤ) ^ j)) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ j) =
          (∑ j ∈ Finset.range (2 * k),
            C (C ((-1 : ℤ) ^ j)) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (j + 1)) +
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (2 * k + 1) := by
        rw [Finset.sum_range_succ]
        have htop : Polynomial.X * (C (C ((-1 : ℤ) ^ (2 * k))) *
            (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (2 * k)) =
            (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (2 * k + 1) := by
          have hev : (-1 : ℤ) ^ (2 * k) = 1 := Even.neg_one_pow ⟨k, by ring⟩
          rw [hev, map_one, map_one, one_mul, pow_succ']
        rw [htop]
        congr 1; apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
      rw [h1, h2]
      have hcancel : (∑ j ∈ Finset.range (2 * k),
            C (C ((-1 : ℤ) ^ (j + 1))) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (j + 1)) +
          (∑ j ∈ Finset.range (2 * k),
            C (C ((-1 : ℤ) ^ j)) * (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (j + 1)) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro j _
        rw [pow_succ, ← add_mul, ← map_add, ← map_add]
        have : (-1 : ℤ) ^ j * -1 + (-1 : ℤ) ^ j = 0 := by ring
        rw [this, map_zero, map_zero, zero_mul]
      linear_combination hcancel
    have hfactor2 : (1 + Polynomial.X) *
          (∑ k ∈ Finset.range (M + 1),
            C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) * Polynomial.X ^ (N - k) *
              (∑ j ∈ Finset.range (2 * k + 1), C (C ((-1 : ℤ) ^ j)) * Polynomial.X ^ j)) =
        ∑ k ∈ Finset.range (M + 1),
          C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) *
            ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ (N + 1 + k) +
              (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (N - k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      have hexp : (N - k) + (2 * k + 1) = N + 1 + k := by omega
      calc (1 + Polynomial.X) *
            (C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) * Polynomial.X ^ (N - k) *
              (∑ j ∈ Finset.range (2 * k + 1), C (C ((-1 : ℤ) ^ j)) * Polynomial.X ^ j))
          = C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) * Polynomial.X ^ (N - k) *
              ((1 + Polynomial.X) *
                (∑ j ∈ Finset.range (2 * k + 1), C (C ((-1 : ℤ) ^ j)) * Polynomial.X ^ j)) := by ring
        _ = C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) * Polynomial.X ^ (N - k) *
              (Polynomial.X ^ (2 * k + 1) + 1) := by rw [hgeom k]
        _ = C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) *
              (Polynomial.X ^ (N - k) * Polynomial.X ^ (2 * k + 1) + Polynomial.X ^ (N - k)) := by ring
        _ = _ := by rw [← pow_add, hexp]
    dsimp only [Q]
    rw [mul_sub, hfactor2]
    refine congrArg (· - _) ?_
    calc (1 + Polynomial.X) *
          (C (E1 N) * (∏ m ∈ Finset.range N, (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
            (∏ m ∈ Finset.range (N - 1), (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ (m + 1)))))
        = C (E1 N) * ((∏ m ∈ Finset.range N, (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
            ((1 + Polynomial.X) *
              (∏ m ∈ Finset.range (N - 1), (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ (m + 1)))))) := by ring
      _ = C (E1 N) * ((∏ m ∈ Finset.range N, (Polynomial.X + C ((X : Polynomial ℤ) ^ (m + 1)))) *
            (∏ m ∈ Finset.range N, (1 + Polynomial.X * C ((X : Polynomial ℤ) ^ m)))) := by rw [hfactor1]
      _ = _ := by rw [hsym]
  have hmulQ_dvd : ∀ j, (X : Polynomial ℤ) ^ K ∣ ((1 + Polynomial.X) * Q).coeff j := by
    intro j
    rw [hmulQ, coeff_sub, Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    have hterm_l : ∀ r, (C (E1 N) * (C (B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r)) *
          (Polynomial.X : Polynomial (Polynomial ℤ)) ^ r)).coeff j =
        if j = r then E1 N * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r) else 0 := by
      intro r; rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow]; split_ifs <;> ring
    simp_rw [hterm_l]
    have hsum_l : ∑ r ∈ Finset.range (2 * N + 1),
          (if j = r then E1 N * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r) else 0) =
        if j < 2 * N + 1 then E1 N * B1 (2 * N) j * (X : Polynomial ℤ) ^ (tri j) else 0 := by
      rw [Finset.sum_ite_eq _ j (fun r => E1 N * B1 (2 * N) r * (X : Polynomial ℤ) ^ (tri r))]
      simp only [Finset.mem_range]
    rw [hsum_l]
    have hterm_r : ∀ k, (C ((X : Polynomial ℤ) ^ (k * (k + 1) / 2)) *
          ((Polynomial.X : Polynomial (Polynomial ℤ)) ^ (N + 1 + k) +
            (Polynomial.X : Polynomial (Polynomial ℤ)) ^ (N - k))).coeff j =
        (if j = N + 1 + k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) +
        (if j = N - k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) := by
      intro k; rw [mul_add, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    simp_rw [hterm_r]
    rw [Finset.sum_add_distrib]
    by_cases hj_lo : N - M ≤ j ∧ j ≤ N
    · have h1 : (∑ k ∈ Finset.range (M + 1),
          if j = N + 1 + k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [if_neg (by omega)]
      have h2 : (∑ k ∈ Finset.range (M + 1),
          if j = N - k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) =
          (X : Polynomial ℤ) ^ (tri j) := by
        rw [Finset.sum_eq_single (N - j)]
        · rw [if_pos (by omega)]
          by_cases hjeq : j = N
          · subst hjeq; simp [tri]
          · simp only [tri, if_neg (by omega : ¬ N ≤ j)]
        · intro k hk hne; rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
        · intro hnot; rw [Finset.mem_range] at hnot; omega
      rw [if_pos (by omega), h1, h2, zero_add]
      have hrew : E1 N * B1 (2 * N) j * (X : Polynomial ℤ) ^ (tri j) - (X : Polynomial ℤ) ^ (tri j) =
          (E1 N * B1 (2 * N) j - 1) * (X : Polynomial ℤ) ^ (tri j) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_left (hB1mod j (by omega) (by omega)) _
    · by_cases hj_hi : N + 1 ≤ j ∧ j ≤ N + 1 + M
      · have h1 : (∑ k ∈ Finset.range (M + 1),
            if j = N + 1 + k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) =
            (X : Polynomial ℤ) ^ (tri j) := by
          rw [Finset.sum_eq_single (j - (N + 1))]
          · rw [if_pos (by omega)]
            simp only [tri, if_pos (by omega : N ≤ j)]
            have hmul : (j - N) * (j - N - 1) = (j - (N + 1)) * (j - (N + 1) + 1) := by
              have e1 : j - N = (j - (N + 1)) + 1 := by omega
              rw [e1]; simp [mul_comm]
            rw [hmul]
          · intro k hk hne; rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
          · intro hnot; rw [Finset.mem_range] at hnot; omega
        have h2 : (∑ k ∈ Finset.range (M + 1),
            if j = N - k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _; rw [if_neg (by omega)]
        rw [if_pos (by omega), h1, h2, add_zero]
        have hrew : E1 N * B1 (2 * N) j * (X : Polynomial ℤ) ^ (tri j) - (X : Polynomial ℤ) ^ (tri j) =
            (E1 N * B1 (2 * N) j - 1) * (X : Polynomial ℤ) ^ (tri j) := by ring
        rw [hrew]
        exact dvd_mul_of_dvd_left (hB1mod j (by omega) (by omega)) _
      · have h1 : (∑ k ∈ Finset.range (M + 1),
            if j = N + 1 + k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
        have h2 : (∑ k ∈ Finset.range (M + 1),
            if j = N - k then (X : Polynomial ℤ) ^ (k * (k + 1) / 2) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
        rw [h1, h2, add_zero, sub_zero]
        split_ifs with hlt
        · have htri_ge : K ≤ tri j := by
            by_cases hle : N ≤ j
            · simp only [tri, if_pos hle]
              have hgt : M + 2 ≤ j - N := by omega
              have h2 : 2 * (M + 1) ≤ (j - N) * (j - N - 1) := by
                have : (M + 2) * (M + 1) ≤ (j - N) * (j - N - 1) := Nat.mul_le_mul hgt (by omega)
                nlinarith
              omega
            · simp only [tri, if_neg hle]
              have hgt : M + 1 ≤ N - j := by omega
              have h2 : 2 * (M + 1) ≤ (N - j) * (N - j + 1) := by
                have : (M + 1) * (M + 2) ≤ (N - j) * (N - j + 1) := Nat.mul_le_mul hgt (by omega)
                nlinarith
              omega
          exact dvd_mul_of_dvd_right (pow_dvd_pow X htri_ge) _
        · exact dvd_zero _
  have hQ_dvd : ∀ j, (X : Polynomial ℤ) ^ K ∣ Q.coeff j := dvd_X_pow_monic_factor Q hmulQ_dvd
  have heval_dvd : (X : Polynomial ℤ) ^ K ∣ Q.eval (-1 : Polynomial ℤ) := by
    rw [Polynomial.eval_eq_sum_range]
    apply Finset.dvd_sum; intro j _
    exact dvd_mul_of_dvd_left (hQ_dvd j) _
  have hQ_eval : Q.eval (-1 : Polynomial ℤ) =
      (-1 : Polynomial ℤ) ^ N *
        (E1 N ^ 2 * E1 (N - 1) -
          ∑ k ∈ Finset.range (M + 1),
            C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
    dsimp only [Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_finsetSum,
      Polynomial.eval_pow]
    have hp1 : ∏ m ∈ Finset.range N, ((-1 : Polynomial ℤ) + (X : Polynomial ℤ) ^ (m + 1)) =
        (-1 : Polynomial ℤ) ^ N * E1 N := by
      have hneg : (-1 : Polynomial ℤ) ^ N = ∏ _m ∈ Finset.range N, (-1 : Polynomial ℤ) := by simp
      rw [hneg, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro m _; ring
    have hp2 : ∏ m ∈ Finset.range (N - 1), (1 + (-1 : Polynomial ℤ) * (X : Polynomial ℤ) ^ (m + 1)) =
        E1 (N - 1) := by
      apply Finset.prod_congr rfl; intro m _; ring
    have hp3 : ∑ k ∈ Finset.range (M + 1),
          (X : Polynomial ℤ) ^ (k * (k + 1) / 2) * (-1 : Polynomial ℤ) ^ (N - k) *
            (∑ j ∈ Finset.range (2 * k + 1), C ((-1 : ℤ) ^ j) * (-1 : Polynomial ℤ) ^ j) =
        (-1 : Polynomial ℤ) ^ N *
          ∑ k ∈ Finset.range (M + 1),
            C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      have hsum1 : ∑ j ∈ Finset.range (2 * k + 1), C ((-1 : ℤ) ^ j) * (-1 : Polynomial ℤ) ^ j =
          C (2 * (k : ℤ) + 1) := by
        have h1 : ∀ j, C ((-1 : ℤ) ^ j) * (-1 : Polynomial ℤ) ^ j = (1 : Polynomial ℤ) := by
          intro j
          rw [show (-1 : Polynomial ℤ) = C (-1) by simp, ← map_pow, ← map_mul, ← mul_pow]
          simp
        simp_rw [h1]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast; simp
      have hsign : (-1 : Polynomial ℤ) ^ (N - k) = (-1 : Polynomial ℤ) ^ N * C ((-1 : ℤ) ^ k) := by
        rw [show C ((-1 : ℤ) ^ k) = (-1 : Polynomial ℤ) ^ k by simp, ← pow_add]
        rcases Nat.even_or_odd (N - k) with ⟨t, ht⟩ | ⟨t, ht⟩
        · have h2 : Even (N + k) := Nat.even_iff.mpr (by omega)
          rw [Even.neg_one_pow ⟨t, ht⟩, Even.neg_one_pow h2]
        · have h2 : Odd (N + k) := Nat.odd_iff.mpr (by omega)
          rw [Odd.neg_one_pow ⟨t, ht⟩, Odd.neg_one_pow h2]
      rw [hsum1, hsign, map_mul]; ring
    rw [hp1, hp2, hp3]; ring
  rw [hQ_eval] at heval_dvd
  have hsign_cancel : (X : Polynomial ℤ) ^ K ∣
      E1 N ^ 2 * E1 (N - 1) -
      ∑ k ∈ Finset.range (M + 1),
        C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2) := by
    have hev : (-1 : Polynomial ℤ) ^ N = 1 := Even.neg_one_pow ⟨M + 2, by omega⟩
    rwa [hev, one_mul] at heval_dvd
  have hE_diff : (X : Polynomial ℤ) ^ K ∣ E1 N - E1 (N - 1) := by
    simpa [E1] using dvd_X_pow_prod_prefix (K := K) (d := 1) (by norm_num) (by omega) (by omega : N - 1 ≤ N)
  have hrew : E1 N ^ 3 -
        (∑ k ∈ Finset.range (M + 1),
          C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) =
      E1 N ^ 2 * (E1 N - E1 (N - 1)) +
      (E1 N ^ 2 * E1 (N - 1) -
        ∑ k ∈ Finset.range (M + 1),
          C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by ring
  change (X : Polynomial ℤ) ^ K ∣ E1 N ^ 3 -
    ∑ k ∈ Finset.range (M + 1),
      C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2)
  rw [hrew]
  exact dvd_add (dvd_mul_of_dvd_right hE_diff _) hsign_cancel

private lemma psi_mul_phi_sq_mod (M : ℕ) :
    (X : Polynomial ℤ) ^ (M + 1) ∣
      ((∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) *
        (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          C ((-1 : ℤ) ^ a.natAbs) * (X : Polynomial ℤ) ^ (a.natAbs ^ 2)) ^ 2 -
      ∑ k ∈ Finset.range (M + 1),
        C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) := by
  let K : ℕ := M + 1
  let N : ℕ := 2 * M + 4
  let E1 : ℕ → Polynomial ℤ := fun n => ∏ i ∈ Finset.range n, (1 - (X : Polynomial ℤ) ^ (i + 1))
  let E2 : Polynomial ℤ := ∏ i ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (2 * (i + 1)))
  let A : Polynomial ℤ := ∏ m ∈ Finset.range N, (1 + (X : Polynomial ℤ) ^ (m + 1))
  let Bodd : Polynomial ℤ := ∏ m ∈ Finset.range N, (1 - (X : Polynomial ℤ) ^ (2 * m + 1))
  obtain ⟨B1, _, hB1fac, hB1prod⟩ := q_binom_exists (X : Polynomial ℤ)
  obtain ⟨B2, _, hB2fac, hB2prod⟩ := q_binom_exists ((X : Polynomial ℤ) ^ 2)
  have hB1mod : ∀ r, K ≤ r → r ≤ 2 * N - K → (X : Polynomial ℤ) ^ K ∣ E1 N * B1 (2 * N) r - 1 := by
    intro r hr1 hr2
    simpa [E1] using q_binom_mod_inv (K := K) (N := N) (d := 1) (by norm_num) (by omega) hr1 hr2
      (B1 (2 * N) r) (by simpa using hB1fac (2 * N) r (by omega))
  have hB2mod : ∀ r, K ≤ r → r ≤ 2 * N - K → (X : Polynomial ℤ) ^ K ∣ E2 * B2 (2 * N) r - 1 := by
    intro r hr1 hr2
    exact q_binom_mod_inv (K := K) (N := N) (d := 2) (by norm_num) (by omega) hr1 hr2
      (B2 (2 * N) r) (by simpa [← pow_mul] using hB2fac (2 * N) r (by omega))
  have hsym := sym_identity_X N B1 hB1prod
  have hphi_id := sym_identity_X2 N B2 hB2prod
  have hpsi_mod := psi_trunc_mod M B1 hB1mod hsym
  have hphi_mod := phi_trunc_mod M B2 hB2mod hphi_id
  have hcube_mod := cube_trunc_mod M B1 hB1mod hsym
  have hEA : E1 N * A = E2 := by
    dsimp only [E1, A, E2]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro m _
    rw [show 2 * (m + 1) = (m + 1) + (m + 1) by ring, pow_add]; ring
  have hE2B : E2 * Bodd = E1 (2 * N) := by
    dsimp only [E2, Bodd, E1]
    have hsplit : ∀ n : ℕ, ∏ i ∈ Finset.range (2 * n), (1 - (X : Polynomial ℤ) ^ (i + 1)) =
        (∏ m ∈ Finset.range n, (1 - (X : Polynomial ℤ) ^ (2 * m + 1))) *
        (∏ m ∈ Finset.range n, (1 - (X : Polynomial ℤ) ^ (2 * (m + 1)))) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
          ih, Finset.prod_range_succ, Finset.prod_range_succ]; ring
    rw [hsplit N, mul_comm]
  have hprod_id : E1 N ^ 2 * ((E1 N * A ^ 2) * (E2 * Bodd ^ 2) ^ 2) = E1 N * E1 (2 * N) ^ 4 := by
    calc E1 N ^ 2 * ((E1 N * A ^ 2) * (E2 * Bodd ^ 2) ^ 2)
        = E1 N * (E1 N * A) ^ 2 * E2 ^ 2 * Bodd ^ 4 := by ring
      _ = E1 N * (E2 * Bodd) ^ 4 := by rw [hEA]; ring
      _ = E1 N * E1 (2 * N) ^ 4 := by rw [hE2B]
  have hE1_coeff0 : (E1 N).coeff 0 = 1 := by
    simpa [E1] using coeff_zero_prod_one_sub (n := N) (d := 1) (by norm_num)
  have hE1_diff : (X : Polynomial ℤ) ^ K ∣ E1 (2 * N) - E1 N := by
    simpa [E1] using dvd_X_pow_prod_prefix (K := K) (d := 1) (by norm_num) (by omega) (by omega : N ≤ 2 * N)
  have hprod_mod : (X : Polynomial ℤ) ^ K ∣ (E1 N * A ^ 2) * (E2 * Bodd ^ 2) ^ 2 - E1 N ^ 3 := by
    apply dvd_X_pow_cancel_unit (show (E1 N ^ 2).coeff 0 = 1 by rw [sq, Polynomial.mul_coeff_zero, hE1_coeff0]; ring)
    have hrew : E1 N ^ 2 * ((E1 N * A ^ 2) * (E2 * Bodd ^ 2) ^ 2 - E1 N ^ 3) =
        E1 N * (E1 (2 * N) ^ 4 - E1 N ^ 4) := by linear_combination hprod_id
    rw [hrew]
    have h4 : E1 (2 * N) ^ 4 - E1 N ^ 4 =
        (E1 (2 * N) - E1 N) * (E1 (2 * N) + E1 N) * (E1 (2 * N) ^ 2 + E1 N ^ 2) := by ring
    rw [h4]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hE1_diff _) _) _
  let Psi : Polynomial ℤ := ∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)
  let Phi : Polynomial ℤ := ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    C ((-1 : ℤ) ^ a.natAbs) * (X : Polynomial ℤ) ^ (a.natAbs ^ 2)
  let Rhs : Polynomial ℤ := ∑ k ∈ Finset.range (M + 1),
    C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2)
  have hcomb : Psi * Phi ^ 2 - Rhs =
      (E1 N ^ 3 - Rhs) + ((E1 N * A ^ 2) * (E2 * Bodd ^ 2) ^ 2 - E1 N ^ 3) -
      (E1 N * A ^ 2 - Psi) * (E2 * Bodd ^ 2) ^ 2 -
      Psi * (E2 * Bodd ^ 2 - Phi) * (E2 * Bodd ^ 2 + Phi) := by ring
  change (X : Polynomial ℤ) ^ K ∣ Psi * Phi ^ 2 - Rhs
  rw [hcomb]
  exact dvd_sub (dvd_sub (dvd_add hcube_mod hprod_mod)
    (dvd_mul_of_dvd_left hpsi_mod _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hphi_mod _) _)

private lemma exists_even_and_odd_of_signed_sum_zero {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] (q : α → ℕ)
    (hsum : ∑ t ∈ s, (if P t then (-1 : ℤ) ^ q t else 0) = 0)
    (hex : ∃ t0 ∈ s, P t0) :
    (∃ t1 ∈ s, P t1 ∧ Even (q t1)) ∧ (∃ t2 ∈ s, P t2 ∧ Odd (q t2)) := by
  obtain ⟨t0, ht0s, ht0P⟩ := hex
  constructor
  · by_contra hno
    push Not at hno
    have hlt : ∑ t ∈ s, (if P t then (-1 : ℤ) ^ q t else 0) < ∑ _t ∈ s, (0 : ℤ) := by
      apply Finset.sum_lt_sum
      · intro t ht
        split_ifs with hPt
        · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp (hno t ht hPt))]; omega
        · omega
      · refine ⟨t0, ht0s, ?_⟩
        rw [if_pos ht0P, Odd.neg_one_pow (Nat.not_even_iff_odd.mp (hno t0 ht0s ht0P))]; omega
    simp only [Finset.sum_const_zero] at hlt
    omega
  · by_contra hno
    push Not at hno
    have hgt : ∑ _t ∈ s, (0 : ℤ) < ∑ t ∈ s, (if P t then (-1 : ℤ) ^ q t else 0) := by
      apply Finset.sum_lt_sum
      · intro t ht
        split_ifs with hPt
        · rw [Even.neg_one_pow (Nat.not_odd_iff_even.mp (hno t ht hPt))]; omega
        · omega
      · refine ⟨t0, ht0s, ?_⟩
        rw [if_pos ht0P, Even.neg_one_pow (Nat.not_odd_iff_even.mp (hno t0 ht0s ht0P))]; omega
    simp only [Finset.sum_const_zero] at hgt
    omega

theorem two_partitions_mod_eight_eq_one {m : ℕ} (hm : Squarefree m) (hgt : 1 < m) (h8 : m % 8 = 1)
    (hrep : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) :
    ∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = m ∧ (a, b, c) ≠ (a', b', c') := by
  let M : ℕ := m / 8
  have hm_eq : m = 8 * M + 1 := by omega
  -- Extract signed-sum identity at coefficient M
  have hmod := psi_mul_phi_sq_mod M
  rw [Polynomial.X_pow_dvd_iff] at hmod
  have hcoeff0 := hmod M (by omega)
  rw [coeff_sub, sub_eq_zero] at hcoeff0
  -- RHS coeff M is 0 because m is squarefree and > 1, hence not an odd square
  have hrhs0 : (∑ k ∈ Finset.range (M + 1),
      C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * (X : Polynomial ℤ) ^ (k * (k + 1) / 2)).coeff M = 0 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_C_mul_X_pow]
    rw [if_neg]
    intro hkm
    have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have hsq : (2 * k + 1) ^ 2 = m := by nlinarith only [hm_eq, hkm, hev]
    have hunit : IsUnit (2 * k + 1) := hm (2 * k + 1) ⟨1, by rw [← hsq]; ring⟩
    rw [Nat.isUnit_iff] at hunit
    have : m = 1 := by rw [← hsq, hunit]; norm_num
    omega
  rw [hrhs0] at hcoeff0
  -- Expand LHS coeff M as signed sum over triples (k, a, b) with k*(k+1)/2 + a^2 + b^2 = M
  let S := Finset.range (M + 1) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hlhs_expand :
      ((∑ k ∈ Finset.range (M + 1), (X : Polynomial ℤ) ^ (k * (k + 1) / 2)) *
        (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          C ((-1 : ℤ) ^ a.natAbs) * (X : Polynomial ℤ) ^ (a.natAbs ^ 2)) ^ 2).coeff M =
      ∑ t ∈ S, if t.1 * (t.1 + 1) / 2 + t.2.1.natAbs ^ 2 + t.2.2.natAbs ^ 2 = M
        then (-1 : ℤ) ^ (t.2.1.natAbs + t.2.2.natAbs) else 0 := by
    rw [sq, Finset.sum_mul, Polynomial.finsetSum_coeff]
    dsimp only [S]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl; intro b _
    have hterm : (X : Polynomial ℤ) ^ (k * (k + 1) / 2) *
          ((C ((-1 : ℤ) ^ a.natAbs) * (X : Polynomial ℤ) ^ (a.natAbs ^ 2)) *
            (C ((-1 : ℤ) ^ b.natAbs) * (X : Polynomial ℤ) ^ (b.natAbs ^ 2))) =
        C ((-1 : ℤ) ^ (a.natAbs + b.natAbs)) *
          (X : Polynomial ℤ) ^ (k * (k + 1) / 2 + a.natAbs ^ 2 + b.natAbs ^ 2) := by
      rw [pow_add, map_mul, pow_add, pow_add]; ring
    rw [hterm, coeff_C_mul_X_pow]
    by_cases he : k * (k + 1) / 2 + a.natAbs ^ 2 + b.natAbs ^ 2 = M
    · rw [if_pos he.symm, if_pos he]
    · rw [if_neg (Ne.symm he), if_neg he]
  rw [hlhs_expand] at hcoeff0
  -- Helper: sort 3 naturals
  have hsort3 : ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m →
      ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m ∧
        ((a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
         (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
         (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)) := by
    intro x y z hxyz
    by_cases hxy : x ≤ y
    · by_cases hyz : y ≤ z
      · exact ⟨x, y, z, hxy, hyz, hxyz, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · by_cases hxz : x ≤ z
        · exact ⟨x, z, y, hxz, by omega, by linarith, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · exact ⟨z, x, y, by omega, hxy, by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))⟩
    · by_cases hxz : x ≤ z
      · exact ⟨y, x, z, by omega, hxz, by linarith, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
      · by_cases hyz : y ≤ z
        · exact ⟨y, z, x, hyz, by omega, by linarith, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))⟩
        · exact ⟨z, y, x, by omega, by omega, by linarith, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  -- From hrep build an initial solution t0 ∈ S
  have hex_sol : ∃ t0 ∈ S, t0.1 * (t0.1 + 1) / 2 + t0.2.1.natAbs ^ 2 + t0.2.2.natAbs ^ 2 = M := by
    obtain ⟨x, y, z, hxyz⟩ := hrep
    -- Find which coordinate is odd
    have hpar_one : (x % 2 = 1 ∧ y % 2 = 0 ∧ z % 2 = 0) ∨
        (y % 2 = 1 ∧ x % 2 = 0 ∧ z % 2 = 0) ∨
        (z % 2 = 1 ∧ x % 2 = 0 ∧ y % 2 = 0) := by
      have h4 : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 1 := by omega
      have hsq4 : ∀ n : ℕ, n ^ 2 % 4 = if n % 2 = 0 then 0 else 1 := by
        intro n
        have : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases this with h | h
        · rw [if_pos h]; obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
          have : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
          omega
        · rw [if_neg (by omega)]; obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
          have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
          omega
      have hx4 := hsq4 x; have hy4 := hsq4 y; have hz4 := hsq4 z
      by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> by_cases hz : z % 2 = 0
      all_goals (simp only [hx, hy, hz, ↓reduceIte] at hx4 hy4 hz4; omega)
    have hbuild : ∀ x0 y0 z0 : ℕ, x0 ^ 2 + y0 ^ 2 + z0 ^ 2 = m →
        x0 % 2 = 1 → y0 % 2 = 0 → z0 % 2 = 0 →
        ∃ t0 ∈ S, t0.1 * (t0.1 + 1) / 2 + t0.2.1.natAbs ^ 2 + t0.2.2.natAbs ^ 2 = M := by
      intro x0 y0 z0 hsum hx0 hy0 hz0
      let k0 : ℕ := x0 / 2
      have hx0_eq : x0 = 2 * k0 + 1 := by omega
      let u : ℕ := y0 / 2
      let v : ℕ := z0 / 2
      have hy0_eq : y0 = 2 * u := by omega
      have hz0_eq : z0 = 2 * v := by omega
      have hkx : x0 ^ 2 = 8 * (k0 * (k0 + 1) / 2) + 1 := by
        have hev : 2 * (k0 * (k0 + 1) / 2) = k0 * (k0 + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self k0).two_dvd
        nlinarith only [hx0_eq, hev]
      have huv_eq : u ^ 2 + v ^ 2 = 2 * (M - k0 * (k0 + 1) / 2) := by
        have hle : k0 * (k0 + 1) / 2 ≤ M := by nlinarith only [hsum, hkx, hm_eq]
        have hsum' : 4 * (u ^ 2 + v ^ 2) + 8 * (k0 * (k0 + 1) / 2) + 1 = 8 * M + 1 := by
          nlinarith only [hsum, hkx, hm_eq, hy0_eq, hz0_eq]
        omega
      have huv_par : u % 2 = v % 2 := by
        have h2 : (u ^ 2 + v ^ 2) % 2 = 0 := by omega
        have hsq2 : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := by
          intro n; rw [sq, Nat.mul_mod]; cases Nat.mod_two_eq_zero_or_one n with | inl h => simp [h] | inr h => simp [h]
        have hu2 := hsq2 u; have hv2 := hsq2 v
        omega
      let a0 : ℤ := ((u : ℤ) + (v : ℤ)) / 2
      let b0 : ℤ := ((u : ℤ) - (v : ℤ)) / 2
      have ha0 : 2 * a0 = (u : ℤ) + (v : ℤ) := by omega
      have hb0 : 2 * b0 = (u : ℤ) - (v : ℤ) := by omega
      have hab_sq : a0.natAbs ^ 2 + b0.natAbs ^ 2 = M - k0 * (k0 + 1) / 2 := by
        have hZ : ((a0.natAbs ^ 2 + b0.natAbs ^ 2 : ℕ) : ℤ) =
            ((M - k0 * (k0 + 1) / 2 : ℕ) : ℤ) := by
          have huvZ : ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) = 2 * ((M - k0 * (k0 + 1) / 2 : ℕ) : ℤ) := by
            exact_mod_cast huv_eq
          push_cast
          rw [sq_abs, sq_abs]
          nlinarith only [ha0, hb0, huvZ]
        exact_mod_cast hZ
      have htot : k0 * (k0 + 1) / 2 + a0.natAbs ^ 2 + b0.natAbs ^ 2 = M := by
        have hle : k0 * (k0 + 1) / 2 ≤ M := by nlinarith only [hsum, hkx, hm_eq]
        omega
      have hk0_le : k0 ≤ M := by
        have h1 : k0 ≤ k0 * (k0 + 1) / 2 := by
          cases k0 with | zero => simp | succ j =>
            have hev : 2 * ((j + 1) * (j + 1 + 1) / 2) = (j + 1) * (j + 1 + 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_succ_self (j + 1)).two_dvd
            nlinarith only [hev]
        omega
      have ha0_le : a0.natAbs ≤ M := by
        have : a0.natAbs ≤ a0.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
        omega
      have hb0_le : b0.natAbs ≤ M := by
        have : b0.natAbs ≤ b0.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
        omega
      refine ⟨(k0, a0, b0), ?_, htot⟩
      simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    rcases hpar_one with ⟨hx, hy, hz⟩ | ⟨hy, hx, hz⟩ | ⟨hz, hx, hy⟩
    · exact hbuild x y z hxyz hx hy hz
    · exact hbuild y x z (by linarith) hy hx hz
    · exact hbuild z x y (by linarith) hz hx hy
  obtain ⟨hex_even, hex_odd⟩ := exists_even_and_odd_of_signed_sum_zero S
    (fun t => t.1 * (t.1 + 1) / 2 + t.2.1.natAbs ^ 2 + t.2.2.natAbs ^ 2 = M)
    (fun t => t.2.1.natAbs + t.2.2.natAbs) hcoeff0 hex_sol
  obtain ⟨⟨k1, a1, b1⟩, -, h1eq, h1ev⟩ := hex_even
  obtain ⟨⟨k2, a2, b2⟩, -, h2eq, h2od⟩ := hex_odd
  dsimp only at h1eq h1ev h2eq h2od
  -- Reconstruct 3-square representations from (k1, a1, b1) and (k2, a2, b2)
  have hrecon : ∀ (k : ℕ) (a b : ℤ), k * (k + 1) / 2 + a.natAbs ^ 2 + b.natAbs ^ 2 = M →
      (2 * k + 1) ^ 2 + (2 * (a + b)).natAbs ^ 2 + (2 * (a - b)).natAbs ^ 2 = m := by
    intro k a b heq
    have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have hZ : (((2 * k + 1) ^ 2 + (2 * (a + b)).natAbs ^ 2 + (2 * (a - b)).natAbs ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
      have ha2 : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
      have hb2 : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
      have heqZ : ((k * (k + 1) / 2 : ℕ) : ℤ) + (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 = (M : ℤ) := by
        exact_mod_cast heq
      have hevZ : 2 * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast hev
      have hmZ : (m : ℤ) = 8 * (M : ℤ) + 1 := by exact_mod_cast hm_eq
      push_cast
      rw [sq_abs, sq_abs]
      linear_combination -4 * hevZ + 8 * heqZ - 8 * ha2 - 8 * hb2 - hmZ
    exact_mod_cast hZ
  obtain ⟨a, b, c, hab, hbc, hsum1, hperm1⟩ :=
    hsort3 (2 * k1 + 1) (2 * (a1 + b1)).natAbs (2 * (a1 - b1)).natAbs (hrecon k1 a1 b1 h1eq)
  obtain ⟨a', b', c', hab', hbc', hsum2, hperm2⟩ :=
    hsort3 (2 * k2 + 1) (2 * (a2 + b2)).natAbs (2 * (a2 - b2)).natAbs (hrecon k2 a2 b2 h2eq)
  refine ⟨a, b, c, a', b', c', hab, hbc, hsum1, hab', hbc', hsum2, ?_⟩
  -- Distinguish via divisibility by 4: first has a coordinate % 4 = 0, second has none
  have h1_zero : (2 * (a1 + b1)).natAbs % 4 = 0 := by
    clear * - h1ev
    obtain ⟨t, ht⟩ := h1ev
    omega
  have h2_x : (2 * k2 + 1) % 4 ≠ 0 := by clear * -; omega
  have h2_y : (2 * (a2 + b2)).natAbs % 4 ≠ 0 := by
    clear * - h2od
    obtain ⟨t, ht⟩ := h2od
    omega
  have h2_z : (2 * (a2 - b2)).natAbs % 4 ≠ 0 := by
    clear * - h2od
    obtain ⟨t, ht⟩ := h2od
    omega
  have hhas0 : a % 4 = 0 ∨ b % 4 = 0 ∨ c % 4 = 0 := by
    rcases hperm1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl h1_zero)
    · exact Or.inr (Or.inr h1_zero)
    · exact Or.inl h1_zero
    · exact Or.inl h1_zero
    · exact Or.inr (Or.inr h1_zero)
    · exact Or.inr (Or.inl h1_zero)
  have hno0 : a' % 4 ≠ 0 ∧ b' % 4 ≠ 0 ∧ c' % 4 ≠ 0 := by
    rcases hperm2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨h2_x, h2_y, h2_z⟩
    · exact ⟨h2_x, h2_z, h2_y⟩
    · exact ⟨h2_y, h2_x, h2_z⟩
    · exact ⟨h2_y, h2_z, h2_x⟩
    · exact ⟨h2_z, h2_x, h2_y⟩
    · exact ⟨h2_z, h2_y, h2_x⟩
  intro heq
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rcases hhas0 with h | h | h
  · exact hno0.1 h
  · exact hno0.2.1 h
  · exact hno0.2.2 h

end UniqueIndMod8One

namespace UniqueTheory
open Quaternion

private theorem th_prod (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK)
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ)
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI)
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re) :
    u*v = w*u := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> assumption

private theorem th_prod_neg (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      -(w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK))
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      -(w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ))
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      -(w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI))
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      -(w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re)) :
    u*v = -(w*u) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] <;> assumption

private theorem th_sort (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=x^2+y^2+z^2 ∧
    ((x = a ∧ y = b ∧ z = c) ∨
     (x = a ∧ y = c ∧ z = b) ∨
     (x = b ∧ y = a ∧ z = c) ∨
     (x = b ∧ y = c ∧ z = a) ∨
     (x = c ∧ y = a ∧ z = b) ∨
     (x = c ∧ y = b ∧ z = a)) := by
  rcases le_total x y with h|h
  · rcases le_total y z with k|k
    · refine ⟨x,y,z,h,k,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    rcases le_total x z with l|l
    · refine ⟨x,z,y,l,k,by ring,?_⟩
      right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,x,y,l,h,by ring,?_⟩
      right; right; right; left; exact ⟨rfl,rfl,rfl⟩
  · rcases le_total x z with k|k
    · refine ⟨y,x,z,h,k,by ring,?_⟩
      right; right; left; exact ⟨rfl,rfl,rfl⟩
    rcases le_total y z with l|l
    · refine ⟨y,z,x,l,k,by ring,?_⟩
      right; right; right; right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,y,x,l,h,by ring,?_⟩
      right; right; right; right; right; exact ⟨rfl,rfl,rfl⟩

private theorem th_sign {x : ℤ} {a : ℕ} (h : x.natAbs = a) :
    x = (a:ℤ) ∨ x = -(a:ℤ) := by omega

-- The proper signed permutations are projective integral quaternions
-- of norm 1, 2 or 4. A global sign accounts for orientation reversal.
set_option maxHeartbeats 2600000 in
private theorem th_lift (a b c : ℕ) (x y z : ℤ)
    (h : (x.natAbs = a ∧ y.natAbs = b ∧ z.natAbs = c) ∨
     (x.natAbs = a ∧ y.natAbs = c ∧ z.natAbs = b) ∨
     (x.natAbs = b ∧ y.natAbs = a ∧ z.natAbs = c) ∨
     (x.natAbs = b ∧ y.natAbs = c ∧ z.natAbs = a) ∨
     (x.natAbs = c ∧ y.natAbs = a ∧ z.natAbs = b) ∨
     (x.natAbs = c ∧ y.natAbs = b ∧ z.natAbs = a)) :
    ∃ e : ℍ[ℤ], (normSq e = 1 ∨ normSq e = 2 ∨ normSq e = 4) ∧
      (e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = (show ℍ[ℤ] from ⟨0,a,b,c⟩) * e ∨
       e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = -((show ℍ[ℤ] from ⟨0,a,b,c⟩) * e)) := by
  rcases h with ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ <;>
    rcases th_sign h with rfl|rfl <;> rcases th_sign k with rfl|rfl <;>
      rcases th_sign l with rfl|rfl
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)

-- The lattice of integral vectors on the rational axis is generated
-- by the given primitive vector. Use squarefreeness to avoid Bezout data.
private theorem th_scalar {m : ℕ} (hm : Squarefree m) (hm0 : 0 < m)
    {V q : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (m:ℤ))
    (h : q*V=V*q) (hlt : normSq q < (m:ℤ)) : q = Quaternion.coe q.re := by
  have hi : (q*V).imI = q.re * V.imI := by
    have e := congrArg QuaternionAlgebra.imI h
    simp only [imI_mul,hv] at e ⊢
    linarith
  have hj : (q*V).imJ = q.re * V.imJ := by
    have e := congrArg QuaternionAlgebra.imJ h
    simp only [imJ_mul,hv] at e ⊢
    linarith
  have hk : (q*V).imK = q.re * V.imK := by
    have e := congrArg QuaternionAlgebra.imK h
    simp only [imK_mul,hv] at e ⊢
    linarith
  have eq : (q*V).re ^ 2 = (m:ℤ) * (normSq q - q.re^2) := by
    have f : normSq (q*V) = normSq q * (m:ℤ) := by rw [map_mul,hn]
    rw [normSq_def',hi,hj,hk] at f
    rw [normSq_def',hv] at hn
    linear_combination f - q.re^2 * hn
  have hsq := Int.squarefree_natCast.mpr hm
  obtain ⟨k,hk⟩ := (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (show (m:ℤ) ∣ (q*V).re^2 from ⟨_,eq⟩)
  have he : normSq q - q.re^2 = (m:ℤ)*k^2 := by
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega)
    rw [← eq, hk]
    ring
  have h0 : k = 0 := by
    by_contra ht
    have hk' : (1:ℤ) ≤ k^2 := by nlinarith [sq_pos_of_ne_zero ht]
    nlinarith [sq_nonneg q.re, mul_le_mul_of_nonneg_left hk' (show (0:ℤ) ≤ m by omega)]
  rw [h0,normSq_def'] at he
  apply Quaternion.ext
  · rfl
  · rw [imI_coe]; nlinarith [sq_nonneg q.imJ,sq_nonneg q.imK]
  · rw [imJ_coe]; nlinarith [sq_nonneg q.imI,sq_nonneg q.imK]
  · rw [imK_coe]; nlinarith [sq_nonneg q.imI,sq_nonneg q.imJ]

private theorem th_nd {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {k : ℤ}
    (hk : k = 1 ∨ k = 2 ∨ k = 4) : ¬ (p:ℤ) ∣ k := by
  have ht : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have h : p ∣ 2 := by exact_mod_cast hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have he := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  rcases hk with rfl|rfl|rfl
  · intro h; exact ht (dvd_trans h (one_dvd _))
  · exact ht
  · intro h; exact ht (he.dvd_of_dvd_pow (show (p:ℤ) ∣ (2:ℤ)^2 by norm_num; exact h))

private theorem th_not_sq {p : ℕ} (hp : p.Prime) {k a : ℤ}
    (h : ¬ (p:ℤ) ∣ k) : a^2 ≠ k*p := by
  intro he
  have ht := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  obtain ⟨b,hb⟩ := ht.dvd_of_dvd_pow (show (p:ℤ) ∣ a^2 by rw [he]; exact dvd_mul_left _ _)
  apply h
  use b^2
  apply mul_left_cancel₀ ht.ne_zero
  rw [mul_comm (p:ℤ) k, ← he, hb]
  ring

private theorem th_pure {V q : ℍ[ℤ]} (hv : V.re = 0) (hn : 0 < normSq V)
    (h : q*V = -(V*q)) : q.re = 0 := by
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [imI_neg, imJ_neg, imK_neg, imI_mul, imJ_mul, imK_mul,hv] at hi hj hk
  apply mul_right_cancel₀ hn.ne'
  rw [zero_mul,normSq_def',hv]
  apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  linear_combination V.imI * hi + V.imJ * hj + V.imK * hk

private theorem th_par (x : ℤ) : x^2%4 = x%2 := by
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h|h
  · have h' : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x = 2*(x/2) by omega]
      ring
    omega
  · have h' : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x = 2*(x/2)+1 by omega]
      ring
    omega

private theorem th_down {p : ℕ} {a V : ℍ[ℤ]} (ha : a.re = 0)
    (h : a*V= -(V*a)) (hN : normSq a = p ∨ normSq a = 2*(p:ℤ) ∨ normSq a = 4*(p:ℤ)) :
    ∃ b : ℍ[ℤ], b*V= -(V*b) ∧ normSq b ≤ 2*(p:ℤ) ∧ ∃ k : ℤ, a = k • b := by
  rcases hN with hN|hN|hN
  · exact ⟨a,h,by omega,1,by simp⟩
  · exact ⟨a,h,by omega,1,by simp⟩
  have he := hN
  rw [normSq_def', ha] at he
  have hi := th_par a.imI
  have hj := th_par a.imJ
  have hk := th_par a.imK
  let b : ℍ[ℤ] := ⟨0,a.imI/2,a.imJ/2,a.imK/2⟩
  have hb : a = (2:ℤ) • b := by
    apply Quaternion.ext <;> simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul] <;> simp [b] <;> omega
  rw [hb,smul_mul_assoc,mul_smul_comm,← smul_neg] at h
  rw [hb,normSq_smul] at hN
  exact ⟨b,smul_right_injective _ (by decide : (2:ℤ) ≠ 0) h,by norm_num at hN; omega,2,hb⟩

private theorem th_pair {p q m : ℕ} (hm : Squarefree m) (hm0 : 0 < m)
    {V a b : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (m:ℤ))
    (ha : a*V= -(V*a)) (hb : b*V= -(V*b))
    (hA : normSq a = p ∨ normSq a = 2*(p:ℤ) ∨ normSq a = 4*(p:ℤ))
    (hB : normSq b = q ∨ normSq b = 2*(q:ℤ) ∨ normSq b = 4*(q:ℤ))
    (hlt : 4*p*q < m) : ∃ t : ℤ, a*b = Quaternion.coe t := by
  have hpos : 0 < normSq V := by omega
  obtain ⟨c,hc,hC,u,hu⟩ := th_down (th_pure hv hpos ha) ha hA
  obtain ⟨d,hd,hD,v',hw⟩ := th_down (th_pure hv hpos hb) hb hB
  have he : c*d*V = V*(c*d) := by
    rw [mul_assoc, hd, mul_neg, ← mul_assoc, hc, neg_mul, neg_neg, mul_assoc]
  have hlt' : normSq (c*d) < (m:ℤ) := by
    rw [map_mul]
    have hupper : (4:ℤ)*p*q < m := by exact_mod_cast hlt
    nlinarith only [hupper,mul_le_mul hC hD normSq_nonneg (by positivity)]
  use u * (v' * (c*d).re)
  rw [hu, hw, smul_mul_assoc, mul_smul_comm]
  exact (congrArg (fun r : ℍ[ℤ] => u • v' • r) (th_scalar hm hm0 hv hn he hlt')).trans
    (by rw [smul_coe,smul_coe])

-- Parallel axes for the two opposite roots would force the same
-- invertible scalar multiple of b to have both eigenvalues modulo p.
private theorem th_opposite {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    {t k l j : ℤ} (ht : ¬ (p:ℤ) ∣ t) (hk : ¬ (p:ℤ) ∣ k) (hl : ¬ (p:ℤ) ∣ l)
    {V a b c d : ℍ[ℤ]} (ha : a.re = 0)
    (hu : normSq a = k*p) (hw : normSq b = l*p)
    (he : a*V = t • a + (p:ℤ) • c) (hf : b*V = (-t) • b + (p:ℤ) • d)
    (hj : a*b = Quaternion.coe j) : False := by
  have H := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  have heq : j^2 = (k*p)*(l*p) := by
    have e := congrArg normSq hj
    rw [map_mul,hu,hw,normSq_coe] at e
    exact e.symm
  obtain ⟨r,rfl⟩ := H.dvd_of_dvd_pow (show (p:ℤ) ∣ j^2 by
    rw [heq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have H₁ : k • b = (-r) • a := by
    have e := congrArg (fun z : ℍ[ℤ] => a*z) hj
    change a*(a*b) = a*Quaternion.coe ((p:ℤ)*r) at e
    rw [← mul_assoc,← sq,sq_eq_neg_normSq.mpr ha,hu,neg_mul,
      coe_mul_eq_smul,mul_coe_eq_smul] at e
    apply smul_right_injective _ H.ne_zero
    change (p:ℤ) • (k • b) = (p:ℤ) • ((-r) • a)
    rw [← mul_smul,← mul_smul,mul_neg,neg_smul,mul_comm (p:ℤ) k]
    exact neg_eq_iff_eq_neg.mp e
  have H₂ : (2*k*t) • b = (p:ℤ) • (k • d + r • c) := by
    have e := congrArg (fun z : ℍ[ℤ] => z*V) H₁
    change (k • b)*V = ((-r) • a)*V at e
    rw [smul_mul_assoc, smul_mul_assoc, hf, he, smul_add, smul_add,
      smul_comm (-r) t, ← H₁] at e
    calc
      _ = t • (k • b) - k • ((-t) • b) := by module
      _ = (p:ℤ) • (k • d + r • c) := by
        rw [show t • (k • b) = k • ((-t) • b) + k • ((p:ℤ) • d) -
          (-r) • ((p:ℤ) • c) from eq_sub_of_add_eq e.symm]
        module
  have hnorm := congrArg normSq H₂
  rw [normSq_smul,normSq_smul,hw] at hnorm
  have he' : (p:ℤ) ∣ (2*k*t)^2*l := by
    use normSq (k • d + r • c)
    apply mul_right_cancel₀ H.ne_zero
    linear_combination hnorm
  have h2 := th_nd (k:=2) hp ho (by simp)
  have hn := H.dvd_of_dvd_pow ((H.dvd_or_dvd he').resolve_right hl)
  exact hk ((H.dvd_or_dvd ((H.dvd_or_dvd hn).resolve_right ht)).resolve_left h2)

private theorem th_transport {p : ℕ} (hp : p.Prime)
    {t : ℤ} {V u z : ℍ[ℤ]} (hv : V.re = 0)
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) :
    ∃ W : ℍ[ℤ], W.re = 0 ∧ normSq W = normSq V ∧ W*u = u*V := by
  let W := Quaternion.coe t + z * star u
  have he : W*u = u*V := by
    rw [hz]
    dsimp only [W]
    rw [add_mul, mul_assoc,star_mul_self,hu,coe_mul_eq_smul,mul_coe_eq_smul]
  have hpos : normSq u ≠ 0 := by rw [hu]; exact_mod_cast hp.ne_zero
  have hu' := normSq_ne_zero.mp hpos
  have hn : normSq W = normSq V := by
    have e := congrArg normSq he
    rw [map_mul,map_mul,mul_comm (normSq u)] at e
    exact mul_right_cancel₀ hpos e
  refine ⟨W,sq_eq_neg_normSq.mp ?_,hn,he⟩
  apply mul_right_cancel₀ hu'
  rw [sq,mul_assoc,he,← mul_assoc,he,mul_assoc,← sq,sq_eq_neg_normSq.mpr hv,hn,
    mul_neg,neg_mul,coe_commutes]

private theorem th_return {p : ℕ} {t : ℤ} {V W u z e : ℍ[ℤ]}
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) (he : W*u = u*V)
    (hs : e*W=V*e ∨ e*W= -(V*e)) :
    normSq (e*u) = normSq e*p ∧
    (e*u)*V = t • (e*u) + (p:ℤ) • (e*z) ∧
    ((e*u)*V = V*(e*u) ∨ (e*u)*V = -(V*(e*u))) := by
  refine ⟨by rw [map_mul,hu],?_,?_⟩
  · rw [mul_assoc,hz,mul_add,mul_smul_comm,mul_smul_comm]
  · rw [mul_assoc, ← he, ← mul_assoc]
    rcases hs with h|h
    · left; rw [h,mul_assoc]
    · right; rw [h,neg_mul,mul_assoc]

private theorem th_make {m : ℕ} (hm : Squarefree m) (hm0 : 0 < m)
    {a b c : ℕ} (hnat : a^2+b^2+c^2=m)
    (hs : ∀ x y z : ℕ, x ≤ y → y ≤ z → x^2+y^2+z^2=m → (x,y,z)=(a,b,c))
    (V : ℍ[ℤ]) (hV : V = (show ℍ[ℤ] from ⟨0,a,b,c⟩))
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (t : ℤ)
    (hd : (p:ℤ) ∣ t^2+(m:ℤ)) (hlt : 4*p < m) :
    ∃ (q z : ℍ[ℤ]) (k : ℤ), (k=1 ∨ k=2 ∨ k=4) ∧ normSq q = k*p ∧
      q*V = -(V*q) ∧ q*V = t • q + (p:ℤ) • z := by
  have hn : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(m:ℤ) := by exact_mod_cast hnat
  have hnv : normSq V = (m:ℤ) := by rw [normSq_def', hV]; simpa using hn
  have hv : V.re = 0 := by rw [hV]
  have hprim : ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c) := by
    rintro ⟨h₁,h₂,h₃⟩
    have hu := Int.squarefree_natCast.mpr hm (p:ℤ) (by
      rw [← hn,← sq]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd h₁ _) (pow_dvd_pow_of_dvd h₂ _)) (pow_dvd_pow_of_dvd h₃ _))
    exact hp.ne_one (by simpa [Int.isUnit_iff_natAbs_eq] using hu)
  obtain ⟨w,x,y,z,hw,⟨d,hd₁⟩,⟨e,hd₂⟩,⟨f,hd₃⟩,⟨g,hd₄⟩⟩ :=
    UniqueInd.neighbor hp ho t a b c hprim (by rw [← hn] at hd; simpa only [add_assoc] using hd)
  let u : ℍ[ℤ] := ⟨w,x,y,z⟩
  let l : ℍ[ℤ] := ⟨d,e,f,g⟩
  have hu : normSq u = (p:ℤ) := by rw [normSq_def']; exact hw
  have hz : u*V = t • u + (p:ℤ) • l := by
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul,re_add, imI_add, imJ_add, imK_add,
        re_smul, imI_smul, imJ_smul, imK_smul,smul_eq_mul] <;> simp only [u,l,hV] <;> linarith
  obtain ⟨W,hw₀,hw₁,he⟩ := th_transport hp hv hu hz
  have hsum : W.imI.natAbs^2 + W.imJ.natAbs^2 + W.imK.natAbs^2 = m := by
    have h := hw₁.trans hnv
    rw [normSq_def',hw₀] at h
    have hh : (W.imI.natAbs:ℤ)^2 + (W.imJ.natAbs:ℤ)^2 + (W.imK.natAbs:ℤ)^2 = m := by
      simp only [Int.natCast_natAbs,sq_abs]
      simpa using h
    exact_mod_cast hh
  obtain ⟨j,k,r,hj,hk,hr,hw'⟩ := th_sort W.imI.natAbs W.imJ.natAbs W.imK.natAbs
  obtain ⟨rfl,rfl,rfl⟩ : j=a ∧ k=b ∧ r=c := by simpa using hs j k r hj hk (hr.trans hsum)
  obtain ⟨E,hE,hrot⟩ := th_lift _ _ _ _ _ _ hw'
  have hW : W = (show ℍ[ℤ] from ⟨0,W.imI,W.imJ,W.imK⟩) := by
    apply Quaternion.ext <;> first | exact hw₀ | rfl
  rw [← hW,← hV] at hrot
  obtain ⟨hN,hZ,hR⟩ := th_return hu hz he hrot
  refine ⟨E*u,E*l,normSq E,hE,hN,?_,hZ⟩
  apply hR.resolve_left
  intro hc
  have hlt' : normSq (E*u) < (m:ℤ) := by
    rw [hN]
    rcases hE with h|h|h <;> rw [h] <;> omega
  have hc' := congrArg normSq (th_scalar hm hm0 hv hnv hc hlt')
  rw [normSq_coe,hN] at hc'
  exact th_not_sq hp (th_nd hp ho hE) hc'.symm

theorem bounds {m : ℕ} (hm : Squarefree m) (hgt : 427 < m)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=m)
    (hn : ¬ (∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a'^2+b'^2+c'^2=m ∧ (a,b,c)≠(a',b',c'))) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → (∃ t : ℤ, ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2+(m:ℤ)) → m ≤ 4*p^2) ∧
    (∀ p q : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≠ q →
      (∃ t : ℤ, (p:ℤ) ∣ t^2+(m:ℤ)) → (∃ t : ℤ, (q:ℤ) ∣ t^2+(m:ℤ)) → m ≤ 4*p*q) := by
  obtain ⟨x,y,z,he⟩ := hrep
  obtain ⟨a,b,c,hab,hbc,h₀,_⟩ := th_sort x y z
  have hn₀ := h₀.trans he
  have hs : ∀ i j k : ℕ, i ≤ j → j ≤ k → i^2+j^2+k^2=m → (i,j,k)=(a,b,c) := by
    intro i j k hi hj hk
    by_contra ht
    exact hn ⟨i,j,k,a,b,c,hi,hj,hk,hab,hbc,hn₀,ht⟩
  let V : ℍ[ℤ] := ⟨0,a,b,c⟩
  have hv : V.re = 0 := rfl
  have hm0 : 0 < m := by omega
  have hnv : normSq V = (m:ℤ) := by
    rw [normSq_def']
    simpa [V] using (show (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=m by exact_mod_cast hn₀)
  have aux {p : ℕ} (hp : p.Prime) := th_make hm hm0 hn₀ hs V rfl hp
  have norm_cases {k : ℤ} {p : ℕ} {u : ℍ[ℤ]} (hk : k=1 ∨ k=2 ∨ k=4)
      (hu : normSq u = k*p) :
      normSq u = p ∨ normSq u = 2*(p:ℤ) ∨ normSq u = 4*(p:ℤ) := by
    rcases hk with h|h|h <;> simp [hu,h]
  constructor
  · rintro p hp ho ⟨t,ht,ht'⟩
    by_contra! hlt
    have H : 4*p*p < m := by rw [mul_assoc, ← sq]; exact hlt
    have H' : 4*p < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp.pos) H
    obtain ⟨u,r,k,hk,hu,hu',hr⟩ := aux hp ho t ht' H'
    obtain ⟨w,s,l,hl,hw,hw',hs'⟩ := aux hp ho (-t) (by rwa [neg_sq]) H'
    obtain ⟨j,hj⟩ := th_pair hm hm0 hv hnv hu' hw' (norm_cases hk hu) (norm_cases hl hw) H
    exact th_opposite hp ho ht (th_nd hp ho hk) (th_nd hp ho hl)
      (th_pure hv (by omega) hu') hu hw hr hs' hj
  · rintro p q hp ho hq hq' hpq ⟨t,ht⟩ ⟨t',ht'⟩
    by_contra! hlt
    have H : 4*p < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hq.pos) hlt
    have H' : 4*q < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp.pos)
      (by rwa [mul_right_comm])
    obtain ⟨u,r,k,hk,hu,hu',_⟩ := aux hp ho t ht H
    obtain ⟨w,s,l,hl,hw,hw',_⟩ := aux hq hq' t' ht' H'
    obtain ⟨j,hj⟩ := th_pair hm hm0 hv hnv hu' hw' (norm_cases hk hu) (norm_cases hl hw) hlt
    have hne : ¬ (p:ℤ) ∣ q := by
      intro hd
      exact hpq ((Nat.dvd_prime hq).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)
    have hpr := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
    have hnd := hpr.not_dvd_mul (hpr.not_dvd_mul (th_nd hp ho hk) (th_nd hp ho hl)) hne
    apply th_not_sq (a:=j) hp hnd
    have eq := congrArg normSq hj
    rw [map_mul,hu,hw,normSq_coe] at eq
    linear_combination -eq

private theorem th_axis {m : ℕ} (hm : Squarefree m) (hm0 : 0 < m)
    {V q : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (m:ℤ))
    (h : q*V=V*q) :
    ∃ k : ℤ, normSq q - q.re^2 = (m:ℤ)*k^2 ∧ (k = 0 → q = Quaternion.coe q.re) := by
  have hi : (q*V).imI = q.re * V.imI := by
    have e := congrArg QuaternionAlgebra.imI h
    simp only [imI_mul,hv] at e ⊢
    linarith
  have hj : (q*V).imJ = q.re * V.imJ := by
    have e := congrArg QuaternionAlgebra.imJ h
    simp only [imJ_mul,hv] at e ⊢
    linarith
  have hk : (q*V).imK = q.re * V.imK := by
    have e := congrArg QuaternionAlgebra.imK h
    simp only [imK_mul,hv] at e ⊢
    linarith
  have eq : (q*V).re ^ 2 = (m:ℤ) * (normSq q - q.re^2) := by
    have f : normSq (q*V) = normSq q * (m:ℤ) := by rw [map_mul,hn]
    rw [normSq_def',hi,hj,hk] at f
    rw [normSq_def',hv] at hn
    linear_combination f - q.re^2 * hn
  have hsq := Int.squarefree_natCast.mpr hm
  obtain ⟨k,hk⟩ := (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp (show (m:ℤ) ∣ (q*V).re^2 from ⟨_,eq⟩)
  have he : normSq q - q.re^2 = (m:ℤ)*k^2 := by
    apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by omega)
    rw [← eq, hk]
    ring
  refine ⟨k,he,?_⟩
  intro h0
  rw [h0,normSq_def'] at he
  apply Quaternion.ext
  · rfl
  · rw [imI_coe]; nlinarith [sq_nonneg q.imJ,sq_nonneg q.imK]
  · rw [imJ_coe]; nlinarith [sq_nonneg q.imI,sq_nonneg q.imK]
  · rw [imK_coe]; nlinarith [sq_nonneg q.imI,sq_nonneg q.imJ]

private theorem th_narrow {p : ℕ} {a V : ℍ[ℤ]} (ha : a.re = 0)
    (h : a*V= -(V*a)) (hN : normSq a = p ∨ normSq a = 2*(p:ℤ) ∨ normSq a = 4*(p:ℤ)) :
    ∃ b : ℍ[ℤ], b*V= -(V*b) ∧ (normSq b = p ∨ normSq b = 2*(p:ℤ)) ∧ ∃ k : ℤ, a = k • b := by
  rcases hN with hN|hN|hN
  · exact ⟨a,h,Or.inl hN,1,by simp⟩
  · exact ⟨a,h,Or.inr hN,1,by simp⟩
  have he := hN
  rw [normSq_def', ha] at he
  have hi := th_par a.imI
  have hj := th_par a.imJ
  have hk := th_par a.imK
  let b : ℍ[ℤ] := ⟨0,a.imI/2,a.imJ/2,a.imK/2⟩
  have hb : a = (2:ℤ) • b := by
    apply Quaternion.ext <;> simp only [re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul] <;> simp [b] <;> omega
  rw [hb,smul_mul_assoc,mul_smul_comm,← smul_neg] at h
  rw [hb,normSq_smul] at hN
  exact ⟨b,smul_right_injective _ (by decide : (2:ℤ) ≠ 0) h,Or.inl (by norm_num at hN; omega),2,hb⟩


private theorem th_exact {p q m : ℕ} (hm : Squarefree m) (hm0 : 0 < m)
    {V a b : ℍ[ℤ]} (hv : V.re = 0) (hn : normSq V = (m:ℤ))
    (ha : a*V= -(V*a)) (hb : b*V= -(V*b))
    (hA : normSq a = p ∨ normSq a = 2*(p:ℤ) ∨ normSq a = 4*(p:ℤ))
    (hB : normSq b = q ∨ normSq b = 2*(q:ℤ) ∨ normSq b = 4*(q:ℤ))
    (hns : ∀ t : ℤ, a*b ≠ Quaternion.coe t) :
    ∃ x y : ℤ, y ≠ 0 ∧
      (x^2 + (m:ℤ)*y^2 = ↑p*↑q ∨ x^2 + (m:ℤ)*y^2 = 2*↑p*↑q ∨ x^2 + (m:ℤ)*y^2 = 4*↑p*↑q) := by
  have hpos : 0 < normSq V := by omega
  obtain ⟨c,hc,hC,u,hu⟩ := th_narrow (th_pure hv hpos ha) ha hA
  obtain ⟨d,hd,hD,v',hw⟩ := th_narrow (th_pure hv hpos hb) hb hB
  have he : c*d*V = V*(c*d) := by
    rw [mul_assoc, hd, mul_neg, ← mul_assoc, hc, neg_mul, neg_neg, mul_assoc]
  obtain ⟨k,hk,hz⟩ := th_axis hm hm0 hv hn he
  refine ⟨(c*d).re,k,?_,?_⟩
  · intro h0
    apply hns (u*(v'*(c*d).re))
    rw [hu, hw, smul_mul_assoc, mul_smul_comm]
    exact (congrArg (fun r : ℍ[ℤ] => u • v' • r) (hz h0)).trans
      (by rw [smul_coe,smul_coe])
  · rw [← hk,add_sub_cancel,map_mul]
    rcases hC with hC|hC <;> rcases hD with hD|hD <;> rw [hC,hD]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (by ring))

theorem exact_norm {m : ℕ} (hm : Squarefree m) (hgt : 427 < m)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=m)
    (hn : ¬ (∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a'^2+b'^2+c'^2=m ∧ (a,b,c)≠(a',b',c'))) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → (∃ t : ℤ, ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2+(m:ℤ)) → 4*p < m →
      ∃ x y : ℤ, y ≠ 0 ∧
        (x^2 + (m:ℤ)*y^2 = (p:ℤ)^2 ∨ x^2 + (m:ℤ)*y^2 = 2*(p:ℤ)^2 ∨
          x^2 + (m:ℤ)*y^2 = 4*(p:ℤ)^2) := by
  obtain ⟨x,y,z,he⟩ := hrep
  obtain ⟨a,b,c,hab,hbc,h₀,_⟩ := th_sort x y z
  have hn₀ := h₀.trans he
  have hs : ∀ i j k : ℕ, i ≤ j → j ≤ k → i^2+j^2+k^2=m → (i,j,k)=(a,b,c) := by
    intro i j k hi hj hk
    by_contra ht
    exact hn ⟨i,j,k,a,b,c,hi,hj,hk,hab,hbc,hn₀,ht⟩
  let V : ℍ[ℤ] := ⟨0,a,b,c⟩
  have hv : V.re = 0 := rfl
  have hm0 : 0 < m := by omega
  have hnv : normSq V = (m:ℤ) := by
    rw [normSq_def']
    simpa [V] using (show (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=m by exact_mod_cast hn₀)
  have aux {p : ℕ} (hp : p.Prime) := th_make hm hm0 hn₀ hs V rfl hp
  have norm_cases {k : ℤ} {p : ℕ} {u : ℍ[ℤ]} (hk : k=1 ∨ k=2 ∨ k=4)
      (hu : normSq u = k*p) :
      normSq u = p ∨ normSq u = 2*(p:ℤ) ∨ normSq u = 4*(p:ℤ) := by
    rcases hk with h|h|h <;> simp [hu,h]
  rintro p hp ho ⟨t,ht,ht'⟩ H'
  obtain ⟨u,r,k,hk,hu,hu',hr⟩ := aux hp ho t ht' H'
  obtain ⟨w,s,l,hl,hw,hw',hs'⟩ := aux hp ho (-t) (by rwa [neg_sq]) H'
  have he := th_exact hm hm0 hv hnv hu' hw' (norm_cases hk hu) (norm_cases hl hw)
    (fun _ hj => th_opposite hp ho ht (th_nd hp ho hk) (th_nd hp ho hl)
      (th_pure hv (by omega) hu') hu hw hr hs' hj)
  simpa only [mul_assoc, sq] using he

private theorem th_par8 (x : ℤ) (hx : x%2 = 1) : x^2%8=1 := by
  have he : x^2 = 4*((x/2)^2+x/2)+1 := by
    conv_lhs => rw [show x = 2*(x/2)+1 by omega]
    ring
  have ht := th_par (x/2)
  omega

private theorem th_parity_narrow {m p x y : ℤ} (hm : 0 < m) (ho : p%2 = 1)
    (hc : m%8 = 2 ∨ m%8 = 5 ∨ m%8 = 6) (hy : y ≠ 0)
    (he : x^2 + m*y^2 = p^2 ∨ x^2 + m*y^2 = 2*p^2 ∨ x^2 + m*y^2 = 4*p^2) :
    m ≤ 2*p^2 ∧ (m%8 = 5 → m ≤ p^2) := by
  have hp := th_par8 p ho
  have hy' : 1 ≤ y^2 := by nlinarith [sq_pos_of_ne_zero hy]
  have h0 := sq_nonneg x
  have h1 := mul_le_mul_of_nonneg_left hy' hm.le
  have aux (h : m ≤ p^2) : m ≤ 2*p^2 ∧ (m%8 = 5 → m ≤ p^2) := by omega
  by_cases hh : 4 ≤ y^2
  · have h2 := mul_le_mul_of_nonneg_left hh hm.le
    apply aux
    omega
  have hy1 : y^2 = 1 := by
    have hu := th_par y
    omega
  rw [hy1,mul_one] at he
  have hx := th_par x
  rcases he with he|he|he
  · exact aux (by omega)
  · refine ⟨by omega,?_⟩
    intro h5
    have ht := th_par8 x (by omega)
    omega
  · omega

theorem narrow {m : ℕ} (hm : Squarefree m) (hgt : 427 < m)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=m)
    (hn : ¬ (∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a'^2+b'^2+c'^2=m ∧ (a,b,c)≠(a',b',c')))
    (hc : m%8=2 ∨ m%8=5 ∨ m%8=6)
    (p : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (ht : ∃ t : ℤ, ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2+(m:ℤ)) :
    m ≤ 2*p^2 ∧ (m%8 = 5 → m ≤ p^2) := by
  by_cases hs : 4*p < m
  · obtain ⟨x,y,hy,he⟩ := exact_norm hm hgt hrep hn p hp ho ht hs
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two ho
    have H := th_parity_narrow (m:=(m:ℤ)) (p:=(p:ℤ)) (by omega) (by omega) (by omega) hy he
    exact_mod_cast H
  have H : 4 ≤ p := by omega
  have hu : m ≤ p^2 := by nlinarith
  omega


private theorem th_forbid_two {m p x y : ℤ} (hm : m%8=3 ∨ m%8=5) (ho : p%2 = 1)
    (he : x^2 + m*y^2 = 2*p^2) : False := by
  have hp := th_par8 p ho
  have hx := th_par x
  have hy := th_par y
  by_cases hh : y%2=0
  · have hh' : m*y^2%4=0 := by
      rw [Int.mul_emod,hy,hh,mul_zero]; rfl
    omega
  have ht := th_par8 y (by omega)
  have he' : m*y^2%8=m%8 := by rw [Int.mul_emod,ht,mul_one,Int.emod_emod]
  have hi := th_par8 x (by omega)
  omega

private theorem th_factor {m a x y : ℤ} (hm : 0 < m) (hp : Prime m)
    (h : 2*a < m) (ha : 0 < a) (hy : y ≠ 0) (he : x^2 + m*y^2 = a^2) : False := by
  have ht : x^2 < a^2 := by nlinarith [mul_pos hm (sq_pos_of_ne_zero hy)]
  have lo : 0 < a+x := by
    by_contra! h0
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h0 (show x-a ≤ 0 by omega)]
  have hi : 0 < a-x := by
    by_contra! h0
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 lo.le]
  have hd : m ∣ (a+x)*(a-x) := by
    use y^2
    linear_combination -he
  rcases hp.dvd_or_dvd hd with hd|hd
  · have := Int.le_of_dvd lo hd
    omega
  · have := Int.le_of_dvd hi hd
    omega

theorem prime_linear {m : ℕ} (hm : m.Prime) (hgt : 427 < m)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=m)
    (hn : ¬ (∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a'^2+b'^2+c'^2=m ∧ (a,b,c)≠(a',b',c')))
    (hc : m%8=3 ∨ m%8=5)
    (p : ℕ) (hp : p.Prime) (ho : p ≠ 2)
    (ht : ∃ t : ℤ, ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2+(m:ℤ)) :
    m ≤ 4*p := by
  by_contra! h
  obtain ⟨x,y,hy,he⟩ := exact_norm hm.squarefree hgt hrep hn p hp ho ht h
  have hpr : Prime (m:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hm)
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two ho
  rcases he with he|he|he
  · exact th_factor (by omega) hpr (by omega) (by omega) hy he
  · exact th_forbid_two (by omega) (by omega) he
  · exact th_factor (a:=2*(p:ℤ)) (x:=x) (by omega) hpr (by omega) (by omega) hy
      (by rw [he]; ring)


end UniqueTheory

namespace OMA.R_oeis_a094739_R1_H3_R1

open OMA.R_oeis_a094739_R1

/-- Residual for `m % 8 = 3` (hypothetical counterexamples have `h(-m) <= 2`): every squarefree
`m > 427` with `m % 8 = 3`, `m <= 4 * p ^ 2` (and `m <= 4 * p` when `m` is prime) for every odd
split prime `p`, and `m <= 4 * p * q` for every distinct pair of odd split or ramified primes
`p != q`, has two different partitions into three squares. -/
def H1 : Prop :=
  ∀ m : ℕ, Squarefree m → 427 < m → m % 8 = 3 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (m : ℤ)) →
      m ≤ 4 * p ^ 2 ∧ (m.Prime → m ≤ 4 * p)) →
    (∀ p q : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≠ q →
      (∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + (m : ℤ)) → (∃ t : ℤ, (q : ℤ) ∣ t ^ 2 + (m : ℤ)) → m ≤ 4 * p * q) →
    ∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = m ∧ (a, b, c) ≠ (a', b', c')

/-- Residual for `m % 8 in {2, 5, 6}` (hypothetical counterexamples have `h(-4m) <= 4`, with
`m % 8 = 1` eliminated unconditionally): every squarefree `m > 427` with `m % 8 = 2`, `5`, or `6`,
`m <= 2 * p ^ 2` (and `m <= p ^ 2` when `m % 8 = 5`, `m <= 4 * p` when `m` is prime and
`m % 8 = 5`) for every odd split prime `p`, and `m <= 4 * p * q` for every distinct pair of odd
split or ramified primes `p != q`, has two different partitions into three squares. -/
def H2 : Prop :=
  ∀ m : ℕ, Squarefree m → 427 < m → (m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (m : ℤ)) →
      m ≤ 2 * p ^ 2 ∧ (m % 8 = 5 → m ≤ p ^ 2) ∧ (m.Prime → m % 8 = 5 → m ≤ 4 * p)) →
    (∀ p q : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≠ q →
      (∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + (m : ℤ)) → (∃ t : ℤ, (q : ℤ) ∣ t ^ 2 + (m : ℤ)) → m ≤ 4 * p * q) →
    ∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = m ∧ (a, b, c) ≠ (a', b', c')

theorem main : H1 → H2 → OMA.R_oeis_a094739_R1.H3 := by
  intro h1 h2 m hsq hgt h7
  have hnot4 : ¬ 4 ∣ m := by
    intro h4
    have hu : IsUnit (2 : ℕ) := hsq 2 (by simpa using h4)
    rw [Nat.isUnit_iff] at hu
    omega
  have h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
  have hrep : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m :=
    A094739Legendre.three_squares_squarefree m hsq h8
  by_cases hm1 : m % 8 = 1
  · exact UniqueIndMod8One.two_partitions_mod_eight_eq_one hsq (by omega) hm1 hrep
  · by_contra hn
    obtain ⟨hb1, hb2⟩ := UniqueTheory.bounds hsq hgt hrep hn
    by_cases hm3 : m % 8 = 3
    · refine hn (h1 m hsq hgt hm3 ?_ hb2)
      intro p hp ho ht
      exact ⟨hb1 p hp ho ht,
        fun hmp => UniqueTheory.prime_linear hmp hgt hrep hn (Or.inl hm3) p hp ho ht⟩
    · have h256 : m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
      refine hn (h2 m hsq hgt h256 ?_ hb2)
      intro p hp ho ht
      obtain ⟨hn1, hn2⟩ := UniqueTheory.narrow hsq hgt hrep hn h256 p hp ho ht
      exact ⟨hn1, hn2,
        fun hmp hm5 => UniqueTheory.prime_linear hmp hgt hrep hn (Or.inr hm5) p hp ho ht⟩

end OMA.R_oeis_a094739_R1_H3_R1


-- Adapted from proofs/oeis-a094739.R1.H3.R1.H1.lean
namespace Child0

/-!
# Proof of `oeis-a094739.R1.H3.R1.H1` (unique three-square partitions, `m ≡ 3 (mod 8)`)

Proves `OMA.R_oeis_a094739_R1_H3_R1.H1`: every squarefree `m > 427` with `m % 8 = 3` satisfying
the split/ramified prime bounds of `oeis-a094739.R1.H3.R1` has two distinct sorted partitions into
three squares.

* For `427 < m < 2^30`, `A094739SmallSieve.small_H1_false` eliminates every integer directly from
  the parent's split/ramified prime bounds using a 34-prime bitwise sieve on `[7400, 2^30)` (with
  7 intermediate bands on `[7400, 131072)` and the `131072`-bit block sieve from upstream
  `oeis-a004432.lean` on `[131072, 2^30)`) plus a 16-entry kernel witness table on `(427, 7400)`.
* For `m >= 2^30`, assuming a unique partition, `PackingTheory.count_split_of_unique` establishes
  an affine split-prime counting bound `(P.card : ℝ) <= 14 + (35 / sqrt m) * X` via quaternion
  neighbor descent (`UniqueInd.neighbor` from the parent) and coordinate chart packing (`M = 7`),
  and `A094739DetBridge.contra_large_of_count` derives `False` via Abel summation and the adapted
  ELEM determinant / inert-prime mass contradiction from upstream `oeis-a004432.lean` (Apache 2.0
  license notice preserved below).
-/

namespace PackingTheory
open Quaternion

-- Integer part argument from A004432Spacing.interval_packing.
private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

-- Count in one affine chart of the projective line.
private theorem chart (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (_hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2 ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|)
    (hc : ∀ i ∈ P, |v i| ≤ |u i|) :
    (P.card : ℝ) ≤ 2*B + 1 := by
  let f (i : P) := B*(1-v i/u i)
  have hu (i : P) : u i ≠ 0 := by
    intro h
    have hh := hc i i.property
    rw [h,abs_zero,abs_nonpos_iff] at hh
    have he := (hn i i.property).1
    simp [h,hh] at he
  have hh (i : P) : -1 ≤ v i/u i ∧ v i/u i ≤ 1 := by
    apply abs_le.mp
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (hu i)),one_mul]
    exact hc i i.property
  have h0 (i : P) : 0 ≤ f i := mul_nonneg hB.le (sub_nonneg.mpr (hh i).2)
  have h1 (i : P) : f i ≤ 2*B := by
    dsimp only [f]
    nlinarith only [mul_le_mul_of_nonneg_left (hh i).1 hB.le]
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i - f j| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    have hb : |u i * u j| ≤ B * A := by
      rw [abs_mul]
      nlinarith only [(hn i i.property).2, (hn j j.property).2, sq_nonneg (v i),
        sq_nonneg (v j), sq_nonneg (|u i|-|u j|), sq_abs (u i), sq_abs (u j)]
    have he : f i - f j = B*(u i*v j-v i*u j)/(u i*u j) := by
      dsimp only [f]
      have h := hu i
      have h' := hu j
      field_simp
      ring
    rw [he,abs_div,abs_mul,abs_of_pos hB,le_div_iff₀ (abs_pos.mpr (mul_ne_zero (hu i) (hu j))),one_mul]
    exact hb.trans (mul_le_mul_of_nonneg_left hdet hB.le)
  have h := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at h
  have hu' : (P.card : ℝ) ≤ (⌊2*B⌋₊:ℝ)+1 := by exact_mod_cast h
  exact hu'.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

private theorem plane (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2 ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card : ℝ) ≤ 4*B + 2 := by
  let f := fun i => |v i| ≤ |u i|
  have h := chart (P.filter f) u v hA hB
    (fun i hi => hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj => hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have h' := chart (P.filter (fun i => ¬f i)) v u hA hB
    (fun i hi => by rw [add_comm]; exact hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj hij => by
      rw [abs_sub_comm]
      exact hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
    (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
  have eq := Finset.card_filter_add_card_filter_not (s:=P) f
  rw [← eq,Nat.cast_add]
  linarith

private theorem w_coord {x y z A B C a b c : ℤ}
    (hab : a*A+b*B+c*C=1) (h₁ : y*C-z*B = B*z-C*y)
    (h₂ : z*A-x*C = C*x-A*z) (h₃ : x*B-y*A = A*y-B*x) :
    x = (a*x+b*y+c*z)*A ∧ y = (a*x+b*y+c*z)*B ∧ z = (a*x+b*y+c*z)*C := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  · linear_combination -2*x*hab + b*h₃ - c*h₂
  · linear_combination -2*y*hab + c*h₁ - a*h₃
  · linear_combination -2*z*hab + a*h₂ - b*h₁

private theorem th_nd {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {k : ℤ}
    (hk : k = 1 ∨ k = 2 ∨ k = 4) : ¬ (p:ℤ) ∣ k := by
  have ht : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have h : p ∣ 2 := by exact_mod_cast hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have he := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  rcases hk with rfl|rfl|rfl
  · intro h; exact ht (dvd_trans h (one_dvd _))
  · exact ht
  · intro h; exact ht (he.dvd_of_dvd_pow (show (p:ℤ) ∣ (2:ℤ)^2 by norm_num; exact h))

private theorem th_not_sq {p : ℕ} (hp : p.Prime) {k a : ℤ}
    (h : ¬ (p:ℤ) ∣ k) : a^2 ≠ k*p := by
  intro he
  have ht := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  obtain ⟨b,hb⟩ := ht.dvd_of_dvd_pow (show (p:ℤ) ∣ a^2 by rw [he]; exact dvd_mul_left _ _)
  apply h
  use b^2
  apply mul_left_cancel₀ ht.ne_zero
  rw [mul_comm (p:ℤ) k, ← he, hb]
  ring


private theorem ax_coord {V q : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (h : q*V=V*q) : q = Quaternion.coe q.re +
        (a*q.imI + b*q.imJ + c*q.imK) • V := by
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [imI_mul,imJ_mul,imK_mul,hv] at hi hj hk
  obtain ⟨hx,hy,hz⟩ := w_coord (x:=q.imI) (y:=q.imJ) (z:=q.imK) hab (by linarith)
    (by linarith) (by linarith)
  apply Quaternion.ext
  · simp [hv]
  · simpa using hx
  · simpa using hy
  · simpa using hz

private theorem ax_pair {V u v : ℍ[ℤ]} (hv : V.re=0)
    {e : ℤ} (hu : u*V = e • (V*u)) (hw : v*V = e • (V*v)) :
    star u*v*V = V*(star u*v) := by
  have h := congrArg star hu
  rw [star_mul,Quaternion.star_eq_neg.mpr hv,neg_mul,Quaternion.star_smul,star_mul,
    Quaternion.star_eq_neg.mpr hv,mul_neg,smul_neg,neg_inj] at h
  rw [mul_assoc,hw,mul_smul_comm,← mul_assoc,← smul_mul_assoc,← h,mul_assoc]

private theorem ax_norm {V q : ℍ[ℤ]} (hv : V.re=0)
    {x y : ℤ} (he : q = Quaternion.coe x + y • V) :
    normSq q = x^2 + normSq V*y^2 := by
  rw [he,normSq_def',normSq_def',hv]
  simp [hv]
  ring

private theorem ax_det {V q r : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    {x y z w : ℤ} (hq : q = Quaternion.coe x + y • V) (hr : r = Quaternion.coe z + w • V) :
    a*(star q*r).imI + b*(star q*r).imJ + c*(star q*r).imK = x*w-y*z := by
  rw [hq,hr]
  simp only [imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star,
    re_add,imI_add,imJ_add,imK_add,re_coe,imI_coe,imJ_coe,imK_coe,re_smul,
    imI_smul,imJ_smul,imK_smul,smul_eq_mul,hv]
  linear_combination (x*w-y*z)*hab

private theorem ax_distinct {p q : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hq : q.Prime) (hne : p≠q)
    {u v : ℍ[ℤ]}
    (hu : normSq u=p ∨ normSq u=2*(p:ℤ) ∨ normSq u=4*(p:ℤ))
    (hw : normSq v=q ∨ normSq v=2*(q:ℤ) ∨ normSq v=4*(q:ℤ))
    (x : ℤ) : star u*v ≠ Quaternion.coe x := by
  intro he
  have hf := congrArg normSq he
  rw [map_mul,normSq_star,normSq_coe] at hf
  have hd : ¬ (p:ℤ) ∣ q := by
    intro h
    exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast h) |>.resolve_left hp.ne_one)
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have h2 := th_nd (k:=2) hp (by omega) (by simp)
  have h4 := th_nd (k:=4) hp (by omega) (by simp)
  have hn : ¬ (p:ℤ) ∣ normSq v := by
    rcases hw with h|h|h <;> rw [h]
    · exact hd
    · exact hpr.not_dvd_mul h2 hd
    · exact hpr.not_dvd_mul h4 hd
  rcases hu with h|h|h <;> rw [h] at hf
  · exact th_not_sq (a:=x) hp hn (by rw [← hf,mul_comm])
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h2 hn) (by rw [← hf]; ring)
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h4 hn) (by rw [← hf]; ring)



private theorem th_prod (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK)
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ)
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI)
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re) :
    u*v = w*u := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> assumption

private theorem th_prod_neg (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      -(w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK))
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      -(w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ))
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      -(w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI))
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      -(w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re)) :
    u*v = -(w*u) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] <;> assumption

private theorem th_sort (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=x^2+y^2+z^2 ∧
    ((x = a ∧ y = b ∧ z = c) ∨
     (x = a ∧ y = c ∧ z = b) ∨
     (x = b ∧ y = a ∧ z = c) ∨
     (x = b ∧ y = c ∧ z = a) ∨
     (x = c ∧ y = a ∧ z = b) ∨
     (x = c ∧ y = b ∧ z = a)) := by
  rcases le_total x y with h|h
  · rcases le_total y z with k|k
    · refine ⟨x,y,z,h,k,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    rcases le_total x z with l|l
    · refine ⟨x,z,y,l,k,by ring,?_⟩
      right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,x,y,l,h,by ring,?_⟩
      right; right; right; left; exact ⟨rfl,rfl,rfl⟩
  · rcases le_total x z with k|k
    · refine ⟨y,x,z,h,k,by ring,?_⟩
      right; right; left; exact ⟨rfl,rfl,rfl⟩
    rcases le_total y z with l|l
    · refine ⟨y,z,x,l,k,by ring,?_⟩
      right; right; right; right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,y,x,l,h,by ring,?_⟩
      right; right; right; right; right; exact ⟨rfl,rfl,rfl⟩

private theorem th_sign {x : ℤ} {a : ℕ} (h : x.natAbs = a) :
    x = (a:ℤ) ∨ x = -(a:ℤ) := by omega

-- The proper signed permutations are projective integral quaternions
-- of norm 1, 2 or 4. A global sign accounts for orientation reversal.
set_option maxHeartbeats 2600000 in
private theorem th_lift (a b c : ℕ) (x y z : ℤ)
    (h : (x.natAbs = a ∧ y.natAbs = b ∧ z.natAbs = c) ∨
     (x.natAbs = a ∧ y.natAbs = c ∧ z.natAbs = b) ∨
     (x.natAbs = b ∧ y.natAbs = a ∧ z.natAbs = c) ∨
     (x.natAbs = b ∧ y.natAbs = c ∧ z.natAbs = a) ∨
     (x.natAbs = c ∧ y.natAbs = a ∧ z.natAbs = b) ∨
     (x.natAbs = c ∧ y.natAbs = b ∧ z.natAbs = a)) :
    ∃ e : ℍ[ℤ], (normSq e = 1 ∨ normSq e = 2 ∨ normSq e = 4) ∧
      (e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = (show ℍ[ℤ] from ⟨0,a,b,c⟩) * e ∨
       e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = -((show ℍ[ℤ] from ⟨0,a,b,c⟩) * e)) := by
  rcases h with ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ <;>
    rcases th_sign h with rfl|rfl <;> rcases th_sign k with rfl|rfl <;>
      rcases th_sign l with rfl|rfl
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
private theorem th_transport {p : ℕ} (hp : p.Prime)
    {t : ℤ} {V u z : ℍ[ℤ]} (hv : V.re = 0)
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) :
    ∃ W : ℍ[ℤ], W.re = 0 ∧ normSq W = normSq V ∧ W*u = u*V := by
  let W := Quaternion.coe t + z * star u
  have he : W*u = u*V := by
    rw [hz]
    dsimp only [W]
    rw [add_mul, mul_assoc,star_mul_self,hu,coe_mul_eq_smul,mul_coe_eq_smul]
  have hpos : normSq u ≠ 0 := by rw [hu]; exact_mod_cast hp.ne_zero
  have hu' := normSq_ne_zero.mp hpos
  have hn : normSq W = normSq V := by
    have e := congrArg normSq he
    rw [map_mul,map_mul,mul_comm (normSq u)] at e
    exact mul_right_cancel₀ hpos e
  refine ⟨W,sq_eq_neg_normSq.mp ?_,hn,he⟩
  apply mul_right_cancel₀ hu'
  rw [sq,mul_assoc,he,← mul_assoc,he,mul_assoc,← sq,sq_eq_neg_normSq.mpr hv,hn,
    mul_neg,neg_mul,coe_commutes]

private theorem th_return {p : ℕ} {t : ℤ} {V W u z e : ℍ[ℤ]}
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) (he : W*u = u*V)
    (hs : e*W=V*e ∨ e*W= -(V*e)) :
    normSq (e*u) = normSq e*p ∧
    (e*u)*V = t • (e*u) + (p:ℤ) • (e*z) ∧
    ((e*u)*V = V*(e*u) ∨ (e*u)*V = -(V*(e*u))) := by
  refine ⟨by rw [map_mul,hu],?_,?_⟩
  · rw [mul_assoc,hz,mul_add,mul_smul_comm,mul_smul_comm]
  · rw [mul_assoc, ← he, ← mul_assoc]
    rcases hs with h|h
    · left; rw [h,mul_assoc]
    · right; rw [h,neg_mul,mul_assoc]

private theorem th_make {m : ℕ} (hm : Squarefree m)
    {a b c : ℕ} (hnat : a^2+b^2+c^2=m)
    (hs : ∀ x y z : ℕ, x ≤ y → y ≤ z → x^2+y^2+z^2=m → (x,y,z)=(a,b,c))
    (V : ℍ[ℤ]) (hV : V = (show ℍ[ℤ] from ⟨0,a,b,c⟩))
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (t : ℤ)
    (hd : (p:ℤ) ∣ t^2+(m:ℤ)) :
    ∃ Q : ℍ[ℤ], (normSq Q = p ∨ normSq Q = 2*(p:ℤ) ∨ normSq Q = 4*(p:ℤ)) ∧
      (Q*V=V*Q ∨ Q*V= -(V*Q)) := by
  have hn : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(m:ℤ) := by exact_mod_cast hnat
  have hnv : normSq V = (m:ℤ) := by rw [normSq_def', hV]; simpa using hn
  have hv : V.re = 0 := by rw [hV]
  have hprim : ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c) := by
    rintro ⟨h₁,h₂,h₃⟩
    have hu := Int.squarefree_natCast.mpr hm (p:ℤ) (by
      rw [← hn,← sq]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd h₁ _) (pow_dvd_pow_of_dvd h₂ _)) (pow_dvd_pow_of_dvd h₃ _))
    exact hp.ne_one (by simpa [Int.isUnit_iff_natAbs_eq] using hu)
  obtain ⟨w,x,y,z,hw,⟨d,hd₁⟩,⟨e,hd₂⟩,⟨f,hd₃⟩,⟨g,hd₄⟩⟩ :=
    UniqueInd.neighbor hp ho t a b c hprim (by rw [← hn] at hd; simpa only [add_assoc] using hd)
  let u : ℍ[ℤ] := ⟨w,x,y,z⟩
  let l : ℍ[ℤ] := ⟨d,e,f,g⟩
  have hu : normSq u = (p:ℤ) := by rw [normSq_def']; exact hw
  have hz : u*V = t • u + (p:ℤ) • l := by
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul,re_add, imI_add, imJ_add, imK_add,
        re_smul, imI_smul, imJ_smul, imK_smul,smul_eq_mul] <;> simp only [u,l,hV] <;> linarith
  obtain ⟨W,hw₀,hw₁,he⟩ := th_transport hp hv hu hz
  have hsum : W.imI.natAbs^2 + W.imJ.natAbs^2 + W.imK.natAbs^2 = m := by
    have h := hw₁.trans hnv
    rw [normSq_def',hw₀] at h
    have hh : (W.imI.natAbs:ℤ)^2 + (W.imJ.natAbs:ℤ)^2 + (W.imK.natAbs:ℤ)^2 = m := by
      simp only [Int.natCast_natAbs,sq_abs]
      simpa using h
    exact_mod_cast hh
  obtain ⟨j,k,r,hj,hk,hr,hw'⟩ := th_sort W.imI.natAbs W.imJ.natAbs W.imK.natAbs
  obtain ⟨rfl,rfl,rfl⟩ : j=a ∧ k=b ∧ r=c := by simpa using hs j k r hj hk (hr.trans hsum)
  obtain ⟨E,hE,hrot⟩ := th_lift _ _ _ _ _ _ hw'
  have hW : W = (show ℍ[ℤ] from ⟨0,W.imI,W.imJ,W.imK⟩) := by
    apply Quaternion.ext <;> first | exact hw₀ | rfl
  rw [← hW,← hV] at hrot
  obtain ⟨hN,_,hR⟩ := th_return hu hz he hrot
  refine ⟨E*u,?_,hR⟩
  rcases hE with h|h|h <;> simp [hN,h]

private theorem ax_one {n X : ℕ} (hn : 0 < n) (hX : 0 < X)
    {V : ℍ[ℤ]} (hv : V.re=0) (hnv : normSq V = (n:ℤ))
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (P : Finset ℕ) (Q : ℕ → ℍ[ℤ]) {e : ℤ}
    (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hQ : ∀ i ∈ P, normSq (Q i) = i ∨ normSq (Q i) = 2*(i:ℤ) ∨ normSq (Q i) = 4*(i:ℤ))
    (he : ∀ i ∈ P, Q i*V = e • (V*Q i)) :
    (P.card : ℝ) ≤ 4*(4*(X:ℝ)/Real.sqrt n) + 2 := by
  rcases P.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    positivity
  let U := Q j
  let R (i : ℕ) := star U*Q i
  let x (i : ℕ) := (R i).re
  let y (i : ℕ) := a*(R i).imI+b*(R i).imJ+c*(R i).imK
  have hc (i) (hi : i ∈ P) : R i = Quaternion.coe (x i) + y i • V :=
    ax_coord hv hab (ax_pair hv (he j hj) (he i hi))
  have hN (i) (hi : i ∈ P) : 0 < normSq (Q i) ∧ normSq (Q i) ≤ 4*(X:ℤ) := by
    have := hp i hi
    have := hQ i hi
    omega
  have hU : 0 < normSq U := (hN j hj).1
  have hnr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  apply plane P (fun i => (x i:ℝ)) (fun i => (y i:ℝ)*Real.sqrt n)
    (A:=((normSq U:ℤ):ℝ)*Real.sqrt n) (by positivity) (by positivity)
  · intro i hi
    have hh := ax_norm hv (hc i hi)
    change normSq (star U * Q i) = _ at hh
    rw [map_mul,normSq_star,hnv] at hh
    have hr : ((normSq U:ℤ):ℝ)*((normSq (Q i):ℤ):ℝ) = (x i:ℝ)^2 + (n:ℝ)*(y i:ℝ)^2 := by
      exact_mod_cast hh
    have hpos : (0:ℝ) < ((normSq (Q i):ℤ):ℝ) := by exact_mod_cast (hN i hi).1
    have hup : ((normSq (Q i):ℤ):ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast (hN i hi).2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm ((y i:ℝ)^2),← hr,
      mul_assoc ((normSq U:ℤ):ℝ),mul_div_cancel₀ _ hnr.ne']
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hup (by positivity)⟩
  · intro i hi k hk hik
    let D := star (Q i)*Q k
    let d := a*D.imI+b*D.imJ+c*D.imK
    have hd : d ≠ 0 := by
      intro hd0
      have hh : D = Quaternion.coe D.re + d • V :=
        ax_coord hv hab (ax_pair hv (he i hi) (he k hk))
      rw [hd0,zero_smul,add_zero] at hh
      exact ax_distinct (hp i hi).1 (hp i hi).2.1 (hp k hk).1 hik (hQ i hi) (hQ k hk) _ hh
    have hprod : star (R i)*R k = normSq U • D := by
      dsimp only [R,D]
      rw [star_mul,star_star,mul_assoc,← mul_assoc U, self_mul_star,coe_mul_eq_smul,mul_smul_comm]
    have hdet := ax_det hv hab (hc i hi) (hc k hk)
    rw [hprod,imI_smul,imJ_smul,imK_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hdet
    have hdet' : x i*y k-y i*x k = normSq U * d := by
      dsimp only [d]
      linear_combination -hdet
    have hd' : ((normSq U:ℤ):ℝ) ≤ |(x i:ℝ)*y k - (y i:ℝ)*x k| := by
      have hd'' : 1 ≤ |d| := by have := abs_pos.mpr hd; omega
      have hh : normSq U ≤ |x i*y k-y i*x k| := by
        rw [hdet',abs_mul,abs_of_pos hU]
        exact le_mul_of_one_le_right hU.le hd''
      exact_mod_cast hh
    rw [show (x i:ℝ)*((y k:ℝ)*Real.sqrt n)-(y i:ℝ)*Real.sqrt n*x k =
      ((x i:ℝ)*y k-(y i:ℝ)*x k)*Real.sqrt n by ring, abs_mul,abs_of_pos hnr]
    exact mul_le_mul_of_nonneg_right hd' hnr.le

private theorem w_bez {x y z : ℤ} (h : ∀ d : ℕ, (d:ℤ) ∣ x → (d:ℤ) ∣ y → (d:ℤ) ∣ z → d = 1) :
    ∃ a b c : ℤ, a*x + b*y + c*z = 1 := by
  have h₁ := Int.gcd_dvd_left ((Int.gcd x y):ℤ) z
  have h₂ := Int.gcd_dvd_right ((Int.gcd x y):ℤ) z
  have hg := h _ (h₁.trans (Int.gcd_dvd_left ..)) (h₁.trans (Int.gcd_dvd_right ..)) h₂
  have hh : IsCoprime ((Int.gcd x y):ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨u,v,he⟩ := hh
  rw [Int.gcd_eq_gcd_ab] at he
  use u * Int.gcdA x y, u * Int.gcdB x y, v
  linear_combination he


theorem count_split_of_unique {n X : ℕ} (hn : 0 < n) (hX : 0 < X) (hsf : Squarefree n)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=n)
    (hbad : ¬ (∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=n ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a'^2+b'^2+c'^2=n ∧ (a,b,c)≠(a',b',c')))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n:ZMod p)=0) :
    (P.card : ℝ) ≤ 2*7 + (5*7/Real.sqrt n)*(X:ℝ) := by
  classical
  obtain ⟨x,y,z,he⟩ := hrep
  obtain ⟨a,b,c,hab,hbc,h₀,_⟩ := th_sort x y z
  have hn₀ := h₀.trans he
  have hs : ∀ i j k : ℕ, i ≤ j → j ≤ k → i^2+j^2+k^2=n → (i,j,k)=(a,b,c) := by
    intro i j k hi hj hk
    by_contra ht
    exact hbad ⟨i,j,k,a,b,c,hi,hj,hk,hab,hbc,hn₀,ht⟩
  let V : ℍ[ℤ] := ⟨0,a,b,c⟩
  have hv : V.re = 0 := rfl
  have hnv : normSq V = (n:ℤ) := by
    rw [normSq_def']
    simpa [V] using (show (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=n by exact_mod_cast hn₀)
  obtain ⟨l,m,r,hprim⟩ : ∃ l m r : ℤ, l*V.imI + m*V.imJ + r*V.imK = 1 := by
    apply w_bez
    intro d hi hj hk
    have hu := Int.squarefree_natCast.mpr hsf (d:ℤ) (by
      rw [← hnv,normSq_def',hv,← sq,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hi _) (pow_dvd_pow_of_dvd hj _))
        (pow_dvd_pow_of_dvd hk _))
    simpa [Int.isUnit_iff_natAbs_eq] using hu
  have hex : ∀ i ∈ P, ∃ Q : ℍ[ℤ],
      (normSq Q = i ∨ normSq Q = 2*(i:ℤ) ∨ normSq Q = 4*(i:ℤ)) ∧
        (Q*V=V*Q ∨ Q*V= -(V*Q)) := by
    intro i hi
    obtain ⟨hpi,ho,_,t,_,ht⟩ := hp i hi
    let : Fact i.Prime := ⟨hpi⟩
    apply th_make hsf hn₀ hs V rfl hpi (by omega) (t.val:ℤ)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using ht
  choose! Q hQ using hex
  have hp' : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X :=
    fun i hi => ⟨(hp i hi).1,(hp i hi).2.1,(hp i hi).2.2.1⟩
  let f := fun i => Q i*V = V*Q i
  have hpos := ax_one hn hX hv hnv hprim (P.filter f) Q (e:=1)
    (fun i hi => hp' i (Finset.mem_filter.mp hi).1)
    (fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1)
    (fun i hi => by rw [one_smul]; exact (Finset.mem_filter.mp hi).2)
  have hneg := ax_one hn hX hv hnv hprim (P.filter (fun i => ¬f i)) Q (e:=-1)
    (fun i hi => hp' i (Finset.mem_filter.mp hi).1)
    (fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1)
    (fun i hi => by
      obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
      rw [neg_smul,one_smul]
      exact (hQ i hi).2.resolve_left hf)
  rw [← Finset.card_filter_add_card_filter_not (s:=P) f,Nat.cast_add]
  have hnon : 0 ≤ (X:ℝ)/Real.sqrt n := by positivity
  apply (add_le_add hpos hneg).trans
  simp only [div_eq_mul_inv] at hnon ⊢
  linarith only [hnon]

end PackingTheory

namespace A094739SmallSieve

def HasSmallSplit (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 4*p^2 < n ∧
    ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

set_option maxHeartbeats 4000000 in
/-- Bit r is clear precisely on the negatives of nonzero squares modulo p. -/
private def rows : List SieveRow :=
  [⟨3,16,3⟩, ⟨5,15,13⟩, ⟨7,15,23⟩,
   ⟨11,14,571⟩, ⟨13,14,2533⟩, ⟨17,13,23785⟩,
   ⟨19,13,199411⟩, ⟨23,13,340831⟩, ⟨29,13,204397837⟩,
   ⟨31,13,303908791⟩, ⟨37,12,41370444133⟩, ⟨41,12,328519579849⟩,
   ⟨43,12,3678700564051⟩, ⟨47,12,4626135339999⟩, ⟨53,12,3697175711994157⟩,
   ⟨59,12,156326468341437115⟩, ⟨61,12,642916798280633797⟩, ⟨67,11,61808106872519771731⟩,
   ⟨71,11,20052041432995567487⟩, ⟨73,11,384875580742593342625⟩, ⟨79,11,89932533647391829339959⟩,
   ⟨83,11,2911111237809585785085595⟩, ⟨89,11,92163013807473543562719433⟩, ⟨97,11,6380052750319376475725948065⟩,
   ⟨101,11,984868415575749434490170416525⟩, ⟨103,11,1760368345969468176824550810519⟩, ⟨107,11,50079290986288516948354744811035⟩,
   ⟨109,11,176014145500707040523653282164037⟩, ⟨113,11,1797644397492755318821822240789609⟩, ⟨127,11,30790515292689894969866990722818747159⟩,
   ⟨131,10,736595995152387833549853625256200223419⟩, ⟨137,10,30179077125861480759279369339831925617769⟩, ⟨139,10,264983527547230301571683161851591864167155⟩,
   ⟨149,10,271771707175801987860979625893642796133580045⟩]

set_option maxHeartbeats 4000000 in
private def Valid (d : SieveRow) : Prop :=
  d.p.Prime ∧ 2 < d.p ∧ 4*d.p^2 < 131072 ∧ 131072 + d.p ≤ d.p*2^d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val^2 + r.val) % d.p = 0

set_option maxHeartbeats 4000000 in
private instance (d : SieveRow) : Decidable (Valid d) := by unfold Valid; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 4000000 in
private abbrev rows_cert : rows.all (fun d => decide (Valid d)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private abbrev row_valid (d : SieveRow) (hd : d ∈ rows) : Valid d :=
  of_decide_eq_true ((List.all_eq_true.mp rows_cert) d hd)

set_option maxHeartbeats 4000000 in
private abbrev split_of_bit {n : ℕ} {d : SieveRow} (h : Valid d)
    (hlt : 4*d.p^2 < n) (hbit : d.mask.testBit (n % d.p) = false) : HasSmallSplit n := by
  obtain ⟨hp,ho,_,_,hr⟩ := h
  obtain ⟨t,ht,he⟩ := hr ⟨n % d.p,Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨d.p,hp,ho,hlt,(t.val : ZMod d.p),?_,?_⟩
  · intro hz
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  · have hz : ((t.val^2 + n % d.p : ℕ) : ZMod d.p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa using hz


private def hit (n : ℕ) (d : SieveRow) : Bool :=
  decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))

set_option maxHeartbeats 4000000 in
/-- Repeat a p-bit pattern by doubling. Retaining a bit is sufficient for
the sieve soundness argument. -/
private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let old := tile p mask k
    old ||| (old <<< (p*2^k))

set_option maxHeartbeats 4000000 in
private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p*2^k)
    (hbit : mask.testBit (i%p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile,Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p*2^k
    have he : p*2^(k+1) = t+t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i-t)%p = i%p := by
        calc
          _ = ((i-t)+p*2^k)%p := by simp [Nat.add_mod]
          _ = i%p := congrArg (fun a => a%p) (Nat.sub_add_cancel hle)
      have hx := ih (i-t) (by change i-t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

set_option maxHeartbeats 4000000 in
private def filterBlock (base : ℕ) : List SieveRow → ℕ → ℕ
  | [], bits => bits
  | d::tail, bits =>
    if bits = 0 then 0 else
      filterBlock base tail (bits &&& (tile d.p d.mask d.depth >>> (base%d.p)))

set_option maxHeartbeats 4000000 in

private abbrev block_keeps_gen (base k : ℕ) (hk : k < 131072)
    (hn : ¬ HasSmallSplit (base + k)) :
    ∀ ds : List SieveRow, (∀ d ∈ ds, Valid d ∧ 4 * d.p ^ 2 < base) →
      ∀ bits : ℕ, bits.testBit k = true →
        (filterBlock base ds bits).testBit k = true := by
  intro ds
  induction ds with
  | nil => intro _ bits h; exact h
  | cons d ds ih =>
    intro hv bits hbits
    obtain ⟨hd, hdbase⟩ := hv d (by simp)
    have hwidth := hd.2.2.2.1
    have hmask : d.mask.testBit ((base + k) % d.p) = true := by
      cases he : d.mask.testBit ((base + k) % d.p) with
      | false => exact (hn (split_of_bit hd (by omega) he)).elim
      | true => rfl
    have hmod : (base % d.p + k) % d.p = (base + k) % d.p := by simp [Nat.add_mod]
    have hlt := Nat.mod_lt base hd.1.pos
    have htile := tile_keeps d.p d.mask d.depth (base % d.p + k) (by omega) (by simpa only [hmod] using hmask)
    have hne : bits ≠ 0 := by rintro rfl; simp at hbits
    rw [filterBlock, if_neg hne]
    apply ih (fun r hr => hv r (by simp [hr]))
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, hbits, htile, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev high_cert (b : Fin 128) :
    ∀ k : Fin 64, b.val * 64 + k.val = 0 ∨
      filterBlock ((b.val * 64 + k.val) * 131072) rows (2 ^ 131072 - 1) = 0 := by
  fin_cases b <;> decide +kernel

private abbrev high_coverage {n : ℕ} (hl : 131072 ≤ n) (hu : n < 1073741824) :
    HasSmallSplit n := by
  by_contra hn
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hn' : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  have he := high_cert ⟨j / 64, by omega⟩ ⟨j % 64, Nat.mod_lt _ (by decide)⟩
  change j / 64 * 64 + j % 64 = 0 ∨ filterBlock ((j / 64 * 64 + j % 64) * 131072) rows (2 ^ 131072 - 1) = 0 at he
  rw [show j / 64 * 64 + j % 64 = j by omega] at he
  have hzero := he.resolve_left (by omega)
  have hvalid : ∀ d ∈ rows, Valid d ∧ 4 * d.p ^ 2 < j * 131072 := by
    intro d hd
    have hv := row_valid d hd
    exact ⟨hv, by have := hv.2.2.1; omega⟩
  have hb := block_keeps_gen (j * 131072) k hk (by rwa [hn']) rows hvalid
    (2 ^ 131072 - 1) (by simp [hk])
  simp [hzero] at hb

private def bandOK (base width cnt : ℕ) : Prop :=
  width ≤ 131072 ∧
  ((rows.take cnt).all (fun d => decide (4 * d.p ^ 2 < base)) = true) ∧
  filterBlock base (rows.take cnt) (2 ^ width - 1) = 0

private instance (base width cnt : ℕ) : Decidable (bandOK base width cnt) := by
  unfold bandOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev bands_cert :
    bandOK 7400 1600 13 ∧ bandOK 9000 2240 14 ∧ bandOK 11240 2690 15 ∧
    bandOK 13930 4070 16 ∧ bandOK 18000 27000 18 ∧ bandOK 45000 45000 26 ∧
    bandOK 90000 41072 34 := by
  decide +kernel

private abbrev band_apply {base width cnt n : ℕ} (hb : bandOK base width cnt)
    (hlo : base ≤ n) (hhi : n < base + width) : HasSmallSplit n := by
  by_contra hn
  obtain ⟨hw, hall, hzero⟩ := hb
  let k := n - base
  have hk : k < width := by omega
  have hbase_k : base + k = n := by omega
  have hvalid : ∀ d ∈ rows.take cnt, Valid d ∧ 4 * d.p ^ 2 < base := by
    intro d hd
    exact ⟨row_valid d (List.mem_of_mem_take hd),
      of_decide_eq_true ((List.all_eq_true.mp hall) d hd)⟩
  have hbit : (2 ^ width - 1).testBit k = true := by simp [hk]
  have hkeep := block_keeps_gen base k (by omega) (by rwa [hbase_k]) (rows.take cnt) hvalid
    (2 ^ width - 1) hbit
  simp [hzero] at hkeep

private abbrev mid_coverage {n : ℕ} (hlo : 7400 ≤ n) (hhi : n < 131072) : HasSmallSplit n := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bands_cert
  by_cases h1 : n < 9000
  · exact band_apply b1 hlo h1
  by_cases h2 : n < 11240
  · exact band_apply b2 (by omega) h2
  by_cases h3 : n < 13930
  · exact band_apply b3 (by omega) h3
  by_cases h4 : n < 18000
  · exact band_apply b4 (by omega) h4
  by_cases h5 : n < 45000
  · exact band_apply b5 (by omega) h5
  by_cases h6 : n < 90000
  · exact band_apply b6 (by omega) h6
  exact band_apply b7 (by omega) hhi

theorem hasSmallSplit_imp_int {m : ℕ} (h : HasSmallSplit m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 4 * p ^ 2 < m ∧
      ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (m : ℤ) := by
  obtain ⟨p, hp, ho, hlt, t, ht0, heq⟩ := h
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, hp, by omega, hlt, (t.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((t.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact ht0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val] using heq

private structure SmallWit where
  m : ℕ
  tag : ℕ
  p : ℕ
  q : ℕ
  t1 : ℕ
  t2 : ℕ
  deriving DecidableEq

private def witOK (allow2p2 : Bool) (w : SmallWit) : Prop :=
  (w.tag = 0 ∧ 1 < w.p ∧ w.p * w.p ∣ w.m) ∨
  (allow2p2 = true ∧ w.tag = 1 ∧ w.p.Prime ∧ w.p ≠ 2 ∧ 2 * w.p ^ 2 < w.m ∧
    0 < w.t1 ∧ w.t1 < w.p ∧ (w.t1 ^ 2 + w.m) % w.p = 0) ∨
  (w.tag = 2 ∧ w.p.Prime ∧ w.p ≠ 2 ∧ w.q.Prime ∧ w.q ≠ 2 ∧ w.p ≠ w.q ∧
    4 * w.p * w.q < w.m ∧ (w.t1 ^ 2 + w.m) % w.p = 0 ∧ (w.t2 ^ 2 + w.m) % w.q = 0)

private instance (allow2p2 : Bool) (w : SmallWit) : Decidable (witOK allow2p2 w) := by
  unfold witOK; infer_instance

private lemma int_dvd_of_mod_zero {p t m : ℕ} (h : (t ^ 2 + m) % p = 0) :
    (p : ℤ) ∣ (t : ℤ) ^ 2 + (m : ℤ) := by
  exact_mod_cast Nat.dvd_of_mod_eq_zero h

private lemma int_not_dvd_of_lt {p t : ℕ} (h0 : 0 < t) (hlt : t < p) :
    ¬ (p : ℤ) ∣ (t : ℤ) := by
  intro hd
  have hd' : p ∣ t := by exact_mod_cast hd
  exact (not_le_of_gt hlt) (Nat.le_of_dvd h0 hd')


private def remH1 : List SmallWit := [
  ⟨435, 2, 3, 5, 0, 0⟩,
  ⟨483, 2, 3, 7, 0, 0⟩,
  ⟨555, 2, 3, 5, 0, 0⟩,
  ⟨595, 2, 5, 7, 0, 0⟩,
  ⟨603, 0, 3, 0, 0, 0⟩,
  ⟨627, 2, 3, 11, 0, 0⟩,
  ⟨715, 2, 5, 11, 0, 0⟩,
  ⟨795, 2, 3, 5, 0, 0⟩,
  ⟨1155, 2, 3, 5, 0, 0⟩,
  ⟨1435, 2, 5, 7, 0, 0⟩,
  ⟨1467, 0, 3, 0, 0, 0⟩,
  ⟨1995, 2, 3, 5, 0, 0⟩,
  ⟨2907, 0, 3, 0, 0, 0⟩,
  ⟨3003, 2, 3, 7, 0, 0⟩,
  ⟨3315, 2, 3, 5, 0, 0⟩,
  ⟨4075, 0, 5, 0, 0, 0⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev remH1_cert : remH1.all (fun w => decide (witOK false w)) = true := by decide +kernel

private def lowOK1 (n : ℕ) : Prop :=
  n ≤ 427 ∨ n % 8 ≠ 3 ∨ rows.any (hit n) = true ∨ n ∈ remH1.map SmallWit.m

private instance (n : ℕ) : Decidable (lowOK1 n) := by unfold lowOK1; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev low_cert1 (b : Fin 15) : ∀ k : Fin 512, lowOK1 (b.val * 512 + k.val) := by
  fin_cases b <;> decide +kernel

theorem small_H1_false {m : ℕ} (hsq : Squarefree m) (hgt : 427 < m) (h8 : m % 8 = 3)
    (hlt : m < 1073741824)
    (hb1 : ∀ p : ℕ, p.Prime → p ≠ 2 → (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (m : ℤ)) →
      m ≤ 4 * p ^ 2 ∧ (m.Prime → m ≤ 4 * p))
    (hb2 : ∀ p q : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≠ q →
      (∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + (m : ℤ)) → (∃ t : ℤ, (q : ℤ) ∣ t ^ 2 + (m : ℤ)) →
      m ≤ 4 * p * q) : False := by
  by_cases hlow : m < 7400
  · have hc := low_cert1 ⟨m / 512, by omega⟩ ⟨m % 512, Nat.mod_lt _ (by decide)⟩
    change lowOK1 (m / 512 * 512 + m % 512) at hc
    rw [show m / 512 * 512 + m % 512 = m by omega] at hc
    rcases hc with hle | hne | hrow | hmem
    · omega
    · exact hne h8
    · obtain ⟨d, hd, hb⟩ := List.any_eq_true.mp hrow
      have hc' : 4 * d.p ^ 2 < m ∧ d.mask.testBit (m % d.p) = false := by simpa [hit] using hb
      obtain ⟨p, hp, ho, h4p, ht⟩ := hasSmallSplit_imp_int (split_of_bit (row_valid d hd) hc'.1 hc'.2)
      have := (hb1 p hp ho ht).1
      omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
      have hok := of_decide_eq_true ((List.all_eq_true.mp remH1_cert) w hw)
      rcases hok with ⟨_, hp1, hdvd⟩ | ⟨hfalse, _⟩ | ⟨_, hp, hpo, hq, hqo, hpq, h4pq, ht1, ht2⟩
      · have hu := hsq w.p hdvd
        rw [Nat.isUnit_iff] at hu
        omega
      · exact Bool.false_ne_true hfalse
      · have := hb2 w.p w.q hp hpo hq hqo hpq
          ⟨(w.t1 : ℤ), int_dvd_of_mod_zero ht1⟩ ⟨(w.t2 : ℤ), int_dvd_of_mod_zero ht2⟩
        omega
  · by_cases hmid : m < 131072
    · obtain ⟨p, hp, ho, h4p, ht⟩ := hasSmallSplit_imp_int (mid_coverage (by omega) hmid)
      have := (hb1 p hp ho ht).1
      omega
    · obtain ⟨p, hp, ho, h4p, ht⟩ := hasSmallSplit_imp_int (high_coverage (by omega) hlt)
      have := (hb1 p hp ho ht).1
      omega

end A094739SmallSieve

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0

open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

/-- The determinant and the mass of the split, ramified and inert primes
give contradictory bounds for the inert weight. -/
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A094739DetBridge

open Finset Real

/-- For all `n >= 2^30`, `64 * 7 * log (4 * n) <= sqrt n`. -/
theorem density_seven {n : ℕ} (hn : 2 ^ 30 ≤ n) :
    64 * (7 : ℝ) * Real.log (4 * (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ 30 := by positivity
  have hge : (2 : ℝ) ^ 30 ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := Real.sqrt ((n : ℝ) / (2 : ℝ) ^ 30)
  have hu_ge : 1 ≤ u := by
    dsimp [u]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow, one_le_div hbase_pos]; exact hge)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  have hu_sq : u ^ 2 = (n : ℝ) / (2 : ℝ) ^ 30 := Real.sq_sqrt (div_nonneg hn_pos.le hbase_pos.le)
  have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ 32 * u ^ 2 := by
    rw [hu_sq]; ring
  have hlog_4n : Real.log (4 * (n : ℝ)) = 32 * Real.log 2 + 2 * Real.log u := by
    rw [h4n, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsqrt_n : Real.sqrt (n : ℝ) = 32768 * u := by
    dsimp [u]
    rw [Real.sqrt_div hn_pos.le]
    have h2 : Real.sqrt ((2 : ℝ) ^ 30) = 32768 := by
      rw [show (2 : ℝ) ^ 30 = (32768 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    ring
  rw [hlog_4n, hsqrt_n]
  nlinarith only [hlog_u, hlog_2, hu_ge]

/-- Combines an affine split-prime counting bound (with multiplicity `M = 7`) and
the `A004432Det` / `A004432PrimeMass` analytic contradiction for `n >= 2^30`. -/
theorem contra_large_of_count {n : ℕ} (hn : 2 ^ 30 ≤ n) (hfour : ¬ 4 ∣ n)
    (hsmall : ∀ p : ℕ, A004432PrimeMass.Split n p → ¬ 4 * p ^ 2 < n)
    (hcard : ∀ X : ℕ, 0 < X → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) →
      (P.card : ℝ) ≤ 2 * 7 + (5 * 7 / Real.sqrt (n : ℝ)) * (X : ℝ)) : False := by
  apply A004432PrimeMass.exclude_of_multiplicity (m := (7 : ℝ)) hn hfour (by norm_num)
    (density_seven hn) hsmall
  · intro a b ha hab
    classical
    have hEq : A004432PrimeMass.splitInterval n ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd n k := rfl
    rw [hEq]
    apply A004432Spacing.affine_weight_bound (A004432Spacing.splitInd n)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num) ha hab
    intro t ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le (ha.trans ht.1)
    have h1 : 1 ≤ t := ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans ha).trans ht.1
    have htN : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr h1
    let P := (Icc 0 ⌊t⌋₊).filter (A004432Spacing.OddSplit n)
    have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
    have H := hcard ⌊t⌋₊ htN P
      (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
        (hP p hp).2.2.2⟩)
    have hc : (∑ k ∈ Icc 0 ⌊t⌋₊, A004432Spacing.splitInd n k) = (P.card : ℝ) := by
      simp [A004432Spacing.splitInd, P, Finset.sum_boole]
    rw [hc]
    have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have hcoeff : 0 ≤ 5 * (7 : ℝ) / Real.sqrt (n : ℝ) := by positivity
    nlinarith only [H, mul_le_mul_of_nonneg_left hfloor hcoeff]
  · exact A004432Det.Primes.lemmaTwoA
  · intro R hp hi hlow hhigh
    have hmass : A004432Det.Iinert (4 * n) R = A004432PrimeMass.inertMass n R := by
      change A004432PrimeMass.inertMass ((4 * n) / 4) R = A004432PrimeMass.inertMass n R
      rw [show (4 * n) / 4 = n by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ n) hp hi hlow hhigh
    rwa [hmass] at bound

end A094739DetBridge

theorem result : OMA.R_oeis_a094739_R1_H3_R1.H1 := by
  intro m hsq hgt h8 hb1 hb2
  by_contra hbad
  by_cases hlt : m < 1073741824
  · exact A094739SmallSieve.small_H1_false hsq hgt h8 hlt hb1 hb2
  · have hge : 2 ^ 30 ≤ m := by omega
    have hfour : ¬ 4 ∣ m := by
      intro h4
      have hu : IsUnit (2 : ℕ) := hsq 2 (by simpa using h4)
      rw [Nat.isUnit_iff] at hu
      omega
    have hrep : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m :=
      A094739Legendre.three_squares_squarefree m hsq (Or.inr (Or.inr (Or.inl h8)))
    refine A094739DetBridge.contra_large_of_count hge hfour ?_ ?_
    · rintro p ⟨hp, ho, t, ht0, heq⟩ h4p
      obtain ⟨p', hp', ho', h4p', ht'⟩ :=
        A094739SmallSieve.hasSmallSplit_imp_int ⟨p, hp, ho, h4p, t, ht0, heq⟩
      have := (hb1 p' hp' ho' ht').1
      omega
    · intro X hX P hP
      exact PackingTheory.count_split_of_unique (by omega) hX hsq hrep hbad P hP

end Child0

-- Adapted from proofs/oeis-a094739.R1.H3.R1.H2.lean
namespace Child1

/-!
# Proof of `oeis-a094739.R1.H3.R1.H2` (unique three-square partitions, `m % 8 ∈ {2, 5, 6}`)

Proves `OMA.R_oeis_a094739_R1_H3_R1.H2`: every squarefree `m > 427` with `m % 8 ∈ {2, 5, 6}`
satisfying the split/ramified prime bounds of `oeis-a094739.R1.H3.R1` has two distinct sorted
partitions into three squares.

* For `427 < m < 2^30`, `A094739SmallSieve.small_H2_false` eliminates every integer directly from
  the parent's split/ramified prime bounds using a 34-prime bitwise sieve on `[7400, 2^30)` (with
  7 intermediate bands on `[7400, 131072)` and the `131072`-bit block sieve from upstream
  `oeis-a004432.lean` on `[131072, 2^30)`) plus a 40-entry kernel witness table on `(427, 7400)`.
* For `m >= 2^30`, assuming a unique partition, `PackingTheory.count_split_of_unique` establishes
  an affine split-prime counting bound `(P.card : ℝ) <= 14 + (35 / sqrt m) * X` via quaternion
  neighbor descent (`UniqueInd.neighbor` from the parent) and coordinate chart packing (`M = 7`),
  and `A094739DetBridge.contra_large_of_count` derives `False` via Abel summation and the adapted
  ELEM determinant / inert-prime mass contradiction from upstream `oeis-a004432.lean` (Apache 2.0
  license notice preserved below).
-/

namespace PackingTheory
open Quaternion

-- Integer part argument from A004432Spacing.interval_packing.
private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

-- Count in one affine chart of the projective line.
private theorem chart (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (_hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2 ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|)
    (hc : ∀ i ∈ P, |v i| ≤ |u i|) :
    (P.card : ℝ) ≤ 2*B + 1 := by
  let f (i : P) := B*(1-v i/u i)
  have hu (i : P) : u i ≠ 0 := by
    intro h
    have hh := hc i i.property
    rw [h,abs_zero,abs_nonpos_iff] at hh
    have he := (hn i i.property).1
    simp [h,hh] at he
  have hh (i : P) : -1 ≤ v i/u i ∧ v i/u i ≤ 1 := by
    apply abs_le.mp
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (hu i)),one_mul]
    exact hc i i.property
  have h0 (i : P) : 0 ≤ f i := mul_nonneg hB.le (sub_nonneg.mpr (hh i).2)
  have h1 (i : P) : f i ≤ 2*B := by
    dsimp only [f]
    nlinarith only [mul_le_mul_of_nonneg_left (hh i).1 hB.le]
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i - f j| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    have hb : |u i * u j| ≤ B * A := by
      rw [abs_mul]
      nlinarith only [(hn i i.property).2, (hn j j.property).2, sq_nonneg (v i),
        sq_nonneg (v j), sq_nonneg (|u i|-|u j|), sq_abs (u i), sq_abs (u j)]
    have he : f i - f j = B*(u i*v j-v i*u j)/(u i*u j) := by
      dsimp only [f]
      have h := hu i
      have h' := hu j
      field_simp
      ring
    rw [he,abs_div,abs_mul,abs_of_pos hB,le_div_iff₀ (abs_pos.mpr (mul_ne_zero (hu i) (hu j))),one_mul]
    exact hb.trans (mul_le_mul_of_nonneg_left hdet hB.le)
  have h := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at h
  have hu' : (P.card : ℝ) ≤ (⌊2*B⌋₊:ℝ)+1 := by exact_mod_cast h
  exact hu'.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

private theorem plane (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2 ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card : ℝ) ≤ 4*B + 2 := by
  let f := fun i => |v i| ≤ |u i|
  have h := chart (P.filter f) u v hA hB
    (fun i hi => hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj => hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have h' := chart (P.filter (fun i => ¬f i)) v u hA hB
    (fun i hi => by rw [add_comm]; exact hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj hij => by
      rw [abs_sub_comm]
      exact hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
    (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
  have eq := Finset.card_filter_add_card_filter_not (s:=P) f
  rw [← eq,Nat.cast_add]
  linarith

private theorem w_coord {x y z A B C a b c : ℤ}
    (hab : a*A+b*B+c*C=1) (h₁ : y*C-z*B = B*z-C*y)
    (h₂ : z*A-x*C = C*x-A*z) (h₃ : x*B-y*A = A*y-B*x) :
    x = (a*x+b*y+c*z)*A ∧ y = (a*x+b*y+c*z)*B ∧ z = (a*x+b*y+c*z)*C := by
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
  · linear_combination -2*x*hab + b*h₃ - c*h₂
  · linear_combination -2*y*hab + c*h₁ - a*h₃
  · linear_combination -2*z*hab + a*h₂ - b*h₁

private theorem th_nd {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) {k : ℤ}
    (hk : k = 1 ∨ k = 2 ∨ k = 4) : ¬ (p:ℤ) ∣ k := by
  have ht : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    have h : p ∣ 2 := by exact_mod_cast hd
    exact ho ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  have he := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  rcases hk with rfl|rfl|rfl
  · intro h; exact ht (dvd_trans h (one_dvd _))
  · exact ht
  · intro h; exact ht (he.dvd_of_dvd_pow (show (p:ℤ) ∣ (2:ℤ)^2 by norm_num; exact h))

private theorem th_not_sq {p : ℕ} (hp : p.Prime) {k a : ℤ}
    (h : ¬ (p:ℤ) ∣ k) : a^2 ≠ k*p := by
  intro he
  have ht := Int.prime_iff_natAbs_prime.mpr (by simpa using hp : (p:ℤ).natAbs.Prime)
  obtain ⟨b,hb⟩ := ht.dvd_of_dvd_pow (show (p:ℤ) ∣ a^2 by rw [he]; exact dvd_mul_left _ _)
  apply h
  use b^2
  apply mul_left_cancel₀ ht.ne_zero
  rw [mul_comm (p:ℤ) k, ← he, hb]
  ring


private theorem ax_coord {V q : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (h : q*V=V*q) : q = Quaternion.coe q.re +
        (a*q.imI + b*q.imJ + c*q.imK) • V := by
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  simp only [imI_mul,imJ_mul,imK_mul,hv] at hi hj hk
  obtain ⟨hx,hy,hz⟩ := w_coord (x:=q.imI) (y:=q.imJ) (z:=q.imK) hab (by linarith)
    (by linarith) (by linarith)
  apply Quaternion.ext
  · simp [hv]
  · simpa using hx
  · simpa using hy
  · simpa using hz

private theorem ax_pair {V u v : ℍ[ℤ]} (hv : V.re=0)
    {e : ℤ} (hu : u*V = e • (V*u)) (hw : v*V = e • (V*v)) :
    star u*v*V = V*(star u*v) := by
  have h := congrArg star hu
  rw [star_mul,Quaternion.star_eq_neg.mpr hv,neg_mul,Quaternion.star_smul,star_mul,
    Quaternion.star_eq_neg.mpr hv,mul_neg,smul_neg,neg_inj] at h
  rw [mul_assoc,hw,mul_smul_comm,← mul_assoc,← smul_mul_assoc,← h,mul_assoc]

private theorem ax_norm {V q : ℍ[ℤ]} (hv : V.re=0)
    {x y : ℤ} (he : q = Quaternion.coe x + y • V) :
    normSq q = x^2 + normSq V*y^2 := by
  rw [he,normSq_def',normSq_def',hv]
  simp [hv]
  ring

private theorem ax_det {V q r : ℍ[ℤ]} (hv : V.re=0)
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    {x y z w : ℤ} (hq : q = Quaternion.coe x + y • V) (hr : r = Quaternion.coe z + w • V) :
    a*(star q*r).imI + b*(star q*r).imJ + c*(star q*r).imK = x*w-y*z := by
  rw [hq,hr]
  simp only [imI_mul,imJ_mul,imK_mul,re_star,imI_star,imJ_star,imK_star,
    re_add,imI_add,imJ_add,imK_add,re_coe,imI_coe,imJ_coe,imK_coe,re_smul,
    imI_smul,imJ_smul,imK_smul,smul_eq_mul,hv]
  linear_combination (x*w-y*z)*hab

private theorem ax_distinct {p q : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hq : q.Prime) (hne : p≠q)
    {u v : ℍ[ℤ]}
    (hu : normSq u=p ∨ normSq u=2*(p:ℤ) ∨ normSq u=4*(p:ℤ))
    (hw : normSq v=q ∨ normSq v=2*(q:ℤ) ∨ normSq v=4*(q:ℤ))
    (x : ℤ) : star u*v ≠ Quaternion.coe x := by
  intro he
  have hf := congrArg normSq he
  rw [map_mul,normSq_star,normSq_coe] at hf
  have hd : ¬ (p:ℤ) ∣ q := by
    intro h
    exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast h) |>.resolve_left hp.ne_one)
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have h2 := th_nd (k:=2) hp (by omega) (by simp)
  have h4 := th_nd (k:=4) hp (by omega) (by simp)
  have hn : ¬ (p:ℤ) ∣ normSq v := by
    rcases hw with h|h|h <;> rw [h]
    · exact hd
    · exact hpr.not_dvd_mul h2 hd
    · exact hpr.not_dvd_mul h4 hd
  rcases hu with h|h|h <;> rw [h] at hf
  · exact th_not_sq (a:=x) hp hn (by rw [← hf,mul_comm])
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h2 hn) (by rw [← hf]; ring)
  · exact th_not_sq (a:=x) hp (hpr.not_dvd_mul h4 hn) (by rw [← hf]; ring)



private theorem th_prod (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK)
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ)
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI)
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re) :
    u*v = w*u := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> assumption

private theorem th_prod_neg (u v w : ℍ[ℤ])
    (h₁ : u.re*v.re-u.imI*v.imI-u.imJ*v.imJ-u.imK*v.imK =
      -(w.re*u.re-w.imI*u.imI-w.imJ*u.imJ-w.imK*u.imK))
    (h₂ : u.re*v.imI+u.imI*v.re+u.imJ*v.imK-u.imK*v.imJ =
      -(w.re*u.imI+w.imI*u.re+w.imJ*u.imK-w.imK*u.imJ))
    (h₃ : u.re*v.imJ-u.imI*v.imK+u.imJ*v.re+u.imK*v.imI =
      -(w.re*u.imJ-w.imI*u.imK+w.imJ*u.re+w.imK*u.imI))
    (h₄ : u.re*v.imK+u.imI*v.imJ-u.imJ*v.imI+u.imK*v.re =
      -(w.re*u.imK+w.imI*u.imJ-w.imJ*u.imI+w.imK*u.re)) :
    u*v = -(w*u) := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg] <;> assumption

private theorem th_sort (x y z : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=x^2+y^2+z^2 ∧
    ((x = a ∧ y = b ∧ z = c) ∨
     (x = a ∧ y = c ∧ z = b) ∨
     (x = b ∧ y = a ∧ z = c) ∨
     (x = b ∧ y = c ∧ z = a) ∨
     (x = c ∧ y = a ∧ z = b) ∨
     (x = c ∧ y = b ∧ z = a)) := by
  rcases le_total x y with h|h
  · rcases le_total y z with k|k
    · refine ⟨x,y,z,h,k,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    rcases le_total x z with l|l
    · refine ⟨x,z,y,l,k,by ring,?_⟩
      right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,x,y,l,h,by ring,?_⟩
      right; right; right; left; exact ⟨rfl,rfl,rfl⟩
  · rcases le_total x z with k|k
    · refine ⟨y,x,z,h,k,by ring,?_⟩
      right; right; left; exact ⟨rfl,rfl,rfl⟩
    rcases le_total y z with l|l
    · refine ⟨y,z,x,l,k,by ring,?_⟩
      right; right; right; right; left; exact ⟨rfl,rfl,rfl⟩
    · refine ⟨z,y,x,l,h,by ring,?_⟩
      right; right; right; right; right; exact ⟨rfl,rfl,rfl⟩

private theorem th_sign {x : ℤ} {a : ℕ} (h : x.natAbs = a) :
    x = (a:ℤ) ∨ x = -(a:ℤ) := by omega

-- The proper signed permutations are projective integral quaternions
-- of norm 1, 2 or 4. A global sign accounts for orientation reversal.
set_option maxHeartbeats 2600000 in
private theorem th_lift (a b c : ℕ) (x y z : ℤ)
    (h : (x.natAbs = a ∧ y.natAbs = b ∧ z.natAbs = c) ∨
     (x.natAbs = a ∧ y.natAbs = c ∧ z.natAbs = b) ∨
     (x.natAbs = b ∧ y.natAbs = a ∧ z.natAbs = c) ∨
     (x.natAbs = b ∧ y.natAbs = c ∧ z.natAbs = a) ∨
     (x.natAbs = c ∧ y.natAbs = a ∧ z.natAbs = b) ∨
     (x.natAbs = c ∧ y.natAbs = b ∧ z.natAbs = a)) :
    ∃ e : ℍ[ℤ], (normSq e = 1 ∨ normSq e = 2 ∨ normSq e = 4) ∧
      (e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = (show ℍ[ℤ] from ⟨0,a,b,c⟩) * e ∨
       e * (show ℍ[ℤ] from ⟨0,x,y,z⟩) = -((show ℍ[ℤ] from ⟨0,a,b,c⟩) * e)) := by
  rcases h with ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ <;>
    rcases th_sign h with rfl|rfl <;> rcases th_sign k with rfl|rfl <;>
      rcases th_sign l with rfl|rfl
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,0,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,0,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,-1,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,1,1,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,1,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,-1,-1,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,1,0⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,1⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨1,0,-1,0⟩),by decide,Or.inr ?_⟩
    apply th_prod_neg <;> (dsimp only; ring)
  · refine ⟨(show ℍ[ℤ] from ⟨0,1,0,-1⟩),by decide,Or.inl ?_⟩
    apply th_prod <;> (dsimp only; ring)
private theorem th_transport {p : ℕ} (hp : p.Prime)
    {t : ℤ} {V u z : ℍ[ℤ]} (hv : V.re = 0)
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) :
    ∃ W : ℍ[ℤ], W.re = 0 ∧ normSq W = normSq V ∧ W*u = u*V := by
  let W := Quaternion.coe t + z * star u
  have he : W*u = u*V := by
    rw [hz]
    dsimp only [W]
    rw [add_mul, mul_assoc,star_mul_self,hu,coe_mul_eq_smul,mul_coe_eq_smul]
  have hpos : normSq u ≠ 0 := by rw [hu]; exact_mod_cast hp.ne_zero
  have hu' := normSq_ne_zero.mp hpos
  have hn : normSq W = normSq V := by
    have e := congrArg normSq he
    rw [map_mul,map_mul,mul_comm (normSq u)] at e
    exact mul_right_cancel₀ hpos e
  refine ⟨W,sq_eq_neg_normSq.mp ?_,hn,he⟩
  apply mul_right_cancel₀ hu'
  rw [sq,mul_assoc,he,← mul_assoc,he,mul_assoc,← sq,sq_eq_neg_normSq.mpr hv,hn,
    mul_neg,neg_mul,coe_commutes]

private theorem th_return {p : ℕ} {t : ℤ} {V W u z e : ℍ[ℤ]}
    (hu : normSq u = (p:ℤ)) (hz : u*V = t • u + (p:ℤ) • z) (he : W*u = u*V)
    (hs : e*W=V*e ∨ e*W= -(V*e)) :
    normSq (e*u) = normSq e*p ∧
    (e*u)*V = t • (e*u) + (p:ℤ) • (e*z) ∧
    ((e*u)*V = V*(e*u) ∨ (e*u)*V = -(V*(e*u))) := by
  refine ⟨by rw [map_mul,hu],?_,?_⟩
  · rw [mul_assoc,hz,mul_add,mul_smul_comm,mul_smul_comm]
  · rw [mul_assoc, ← he, ← mul_assoc]
    rcases hs with h|h
    · left; rw [h,mul_assoc]
    · right; rw [h,neg_mul,mul_assoc]

private theorem th_make {m : ℕ} (hm : Squarefree m)
    {a b c : ℕ} (hnat : a^2+b^2+c^2=m)
    (hs : ∀ x y z : ℕ, x ≤ y → y ≤ z → x^2+y^2+z^2=m → (x,y,z)=(a,b,c))
    (V : ℍ[ℤ]) (hV : V = (show ℍ[ℤ] from ⟨0,a,b,c⟩))
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (t : ℤ)
    (hd : (p:ℤ) ∣ t^2+(m:ℤ)) :
    ∃ Q : ℍ[ℤ], (normSq Q = p ∨ normSq Q = 2*(p:ℤ) ∨ normSq Q = 4*(p:ℤ)) ∧
      (Q*V=V*Q ∨ Q*V= -(V*Q)) := by
  have hn : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(m:ℤ) := by exact_mod_cast hnat
  have hnv : normSq V = (m:ℤ) := by rw [normSq_def', hV]; simpa using hn
  have hv : V.re = 0 := by rw [hV]
  have hprim : ¬ ((p:ℤ) ∣ a ∧ (p:ℤ) ∣ b ∧ (p:ℤ) ∣ c) := by
    rintro ⟨h₁,h₂,h₃⟩
    have hu := Int.squarefree_natCast.mpr hm (p:ℤ) (by
      rw [← hn,← sq]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd h₁ _) (pow_dvd_pow_of_dvd h₂ _)) (pow_dvd_pow_of_dvd h₃ _))
    exact hp.ne_one (by simpa [Int.isUnit_iff_natAbs_eq] using hu)
  obtain ⟨w,x,y,z,hw,⟨d,hd₁⟩,⟨e,hd₂⟩,⟨f,hd₃⟩,⟨g,hd₄⟩⟩ :=
    UniqueInd.neighbor hp ho t a b c hprim (by rw [← hn] at hd; simpa only [add_assoc] using hd)
  let u : ℍ[ℤ] := ⟨w,x,y,z⟩
  let l : ℍ[ℤ] := ⟨d,e,f,g⟩
  have hu : normSq u = (p:ℤ) := by rw [normSq_def']; exact hw
  have hz : u*V = t • u + (p:ℤ) • l := by
    apply Quaternion.ext <;>
      simp only [re_mul, imI_mul, imJ_mul, imK_mul,re_add, imI_add, imJ_add, imK_add,
        re_smul, imI_smul, imJ_smul, imK_smul,smul_eq_mul] <;> simp only [u,l,hV] <;> linarith
  obtain ⟨W,hw₀,hw₁,he⟩ := th_transport hp hv hu hz
  have hsum : W.imI.natAbs^2 + W.imJ.natAbs^2 + W.imK.natAbs^2 = m := by
    have h := hw₁.trans hnv
    rw [normSq_def',hw₀] at h
    have hh : (W.imI.natAbs:ℤ)^2 + (W.imJ.natAbs:ℤ)^2 + (W.imK.natAbs:ℤ)^2 = m := by
      simp only [Int.natCast_natAbs,sq_abs]
      simpa using h
    exact_mod_cast hh
  obtain ⟨j,k,r,hj,hk,hr,hw'⟩ := th_sort W.imI.natAbs W.imJ.natAbs W.imK.natAbs
  obtain ⟨rfl,rfl,rfl⟩ : j=a ∧ k=b ∧ r=c := by simpa using hs j k r hj hk (hr.trans hsum)
  obtain ⟨E,hE,hrot⟩ := th_lift _ _ _ _ _ _ hw'
  have hW : W = (show ℍ[ℤ] from ⟨0,W.imI,W.imJ,W.imK⟩) := by
    apply Quaternion.ext <;> first | exact hw₀ | rfl
  rw [← hW,← hV] at hrot
  obtain ⟨hN,_,hR⟩ := th_return hu hz he hrot
  refine ⟨E*u,?_,hR⟩
  rcases hE with h|h|h <;> simp [hN,h]

private theorem ax_one {n X : ℕ} (hn : 0 < n) (hX : 0 < X)
    {V : ℍ[ℤ]} (hv : V.re=0) (hnv : normSq V = (n:ℤ))
    {a b c : ℤ} (hab : a*V.imI + b*V.imJ + c*V.imK = 1)
    (P : Finset ℕ) (Q : ℕ → ℍ[ℤ]) {e : ℤ}
    (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X)
    (hQ : ∀ i ∈ P, normSq (Q i) = i ∨ normSq (Q i) = 2*(i:ℤ) ∨ normSq (Q i) = 4*(i:ℤ))
    (he : ∀ i ∈ P, Q i*V = e • (V*Q i)) :
    (P.card : ℝ) ≤ 4*(4*(X:ℝ)/Real.sqrt n) + 2 := by
  rcases P.eq_empty_or_nonempty with h|⟨j,hj⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    positivity
  let U := Q j
  let R (i : ℕ) := star U*Q i
  let x (i : ℕ) := (R i).re
  let y (i : ℕ) := a*(R i).imI+b*(R i).imJ+c*(R i).imK
  have hc (i) (hi : i ∈ P) : R i = Quaternion.coe (x i) + y i • V :=
    ax_coord hv hab (ax_pair hv (he j hj) (he i hi))
  have hN (i) (hi : i ∈ P) : 0 < normSq (Q i) ∧ normSq (Q i) ≤ 4*(X:ℤ) := by
    have := hp i hi
    have := hQ i hi
    omega
  have hU : 0 < normSq U := (hN j hj).1
  have hnr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  apply plane P (fun i => (x i:ℝ)) (fun i => (y i:ℝ)*Real.sqrt n)
    (A:=((normSq U:ℤ):ℝ)*Real.sqrt n) (by positivity) (by positivity)
  · intro i hi
    have hh := ax_norm hv (hc i hi)
    change normSq (star U * Q i) = _ at hh
    rw [map_mul,normSq_star,hnv] at hh
    have hr : ((normSq U:ℤ):ℝ)*((normSq (Q i):ℤ):ℝ) = (x i:ℝ)^2 + (n:ℝ)*(y i:ℝ)^2 := by
      exact_mod_cast hh
    have hpos : (0:ℝ) < ((normSq (Q i):ℤ):ℝ) := by exact_mod_cast (hN i hi).1
    have hup : ((normSq (Q i):ℤ):ℝ) ≤ 4*(X:ℝ) := by exact_mod_cast (hN i hi).2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm ((y i:ℝ)^2),← hr,
      mul_assoc ((normSq U:ℤ):ℝ),mul_div_cancel₀ _ hnr.ne']
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hup (by positivity)⟩
  · intro i hi k hk hik
    let D := star (Q i)*Q k
    let d := a*D.imI+b*D.imJ+c*D.imK
    have hd : d ≠ 0 := by
      intro hd0
      have hh : D = Quaternion.coe D.re + d • V :=
        ax_coord hv hab (ax_pair hv (he i hi) (he k hk))
      rw [hd0,zero_smul,add_zero] at hh
      exact ax_distinct (hp i hi).1 (hp i hi).2.1 (hp k hk).1 hik (hQ i hi) (hQ k hk) _ hh
    have hprod : star (R i)*R k = normSq U • D := by
      dsimp only [R,D]
      rw [star_mul,star_star,mul_assoc,← mul_assoc U, self_mul_star,coe_mul_eq_smul,mul_smul_comm]
    have hdet := ax_det hv hab (hc i hi) (hc k hk)
    rw [hprod,imI_smul,imJ_smul,imK_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hdet
    have hdet' : x i*y k-y i*x k = normSq U * d := by
      dsimp only [d]
      linear_combination -hdet
    have hd' : ((normSq U:ℤ):ℝ) ≤ |(x i:ℝ)*y k - (y i:ℝ)*x k| := by
      have hd'' : 1 ≤ |d| := by have := abs_pos.mpr hd; omega
      have hh : normSq U ≤ |x i*y k-y i*x k| := by
        rw [hdet',abs_mul,abs_of_pos hU]
        exact le_mul_of_one_le_right hU.le hd''
      exact_mod_cast hh
    rw [show (x i:ℝ)*((y k:ℝ)*Real.sqrt n)-(y i:ℝ)*Real.sqrt n*x k =
      ((x i:ℝ)*y k-(y i:ℝ)*x k)*Real.sqrt n by ring, abs_mul,abs_of_pos hnr]
    exact mul_le_mul_of_nonneg_right hd' hnr.le

private theorem w_bez {x y z : ℤ} (h : ∀ d : ℕ, (d:ℤ) ∣ x → (d:ℤ) ∣ y → (d:ℤ) ∣ z → d = 1) :
    ∃ a b c : ℤ, a*x + b*y + c*z = 1 := by
  have h₁ := Int.gcd_dvd_left ((Int.gcd x y):ℤ) z
  have h₂ := Int.gcd_dvd_right ((Int.gcd x y):ℤ) z
  have hg := h _ (h₁.trans (Int.gcd_dvd_left ..)) (h₁.trans (Int.gcd_dvd_right ..)) h₂
  have hh : IsCoprime ((Int.gcd x y):ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨u,v,he⟩ := hh
  rw [Int.gcd_eq_gcd_ab] at he
  use u * Int.gcdA x y, u * Int.gcdB x y, v
  linear_combination he


theorem count_split_of_unique {n X : ℕ} (hn : 0 < n) (hX : 0 < X) (hsf : Squarefree n)
    (hrep : ∃ x y z : ℕ, x^2+y^2+z^2=n)
    (hbad : ¬ (∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=n ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a'^2+b'^2+c'^2=n ∧ (a,b,c)≠(a',b',c')))
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n:ZMod p)=0) :
    (P.card : ℝ) ≤ 2*7 + (5*7/Real.sqrt n)*(X:ℝ) := by
  classical
  obtain ⟨x,y,z,he⟩ := hrep
  obtain ⟨a,b,c,hab,hbc,h₀,_⟩ := th_sort x y z
  have hn₀ := h₀.trans he
  have hs : ∀ i j k : ℕ, i ≤ j → j ≤ k → i^2+j^2+k^2=n → (i,j,k)=(a,b,c) := by
    intro i j k hi hj hk
    by_contra ht
    exact hbad ⟨i,j,k,a,b,c,hi,hj,hk,hab,hbc,hn₀,ht⟩
  let V : ℍ[ℤ] := ⟨0,a,b,c⟩
  have hv : V.re = 0 := rfl
  have hnv : normSq V = (n:ℤ) := by
    rw [normSq_def']
    simpa [V] using (show (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=n by exact_mod_cast hn₀)
  obtain ⟨l,m,r,hprim⟩ : ∃ l m r : ℤ, l*V.imI + m*V.imJ + r*V.imK = 1 := by
    apply w_bez
    intro d hi hj hk
    have hu := Int.squarefree_natCast.mpr hsf (d:ℤ) (by
      rw [← hnv,normSq_def',hv,← sq,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact dvd_add (dvd_add (pow_dvd_pow_of_dvd hi _) (pow_dvd_pow_of_dvd hj _))
        (pow_dvd_pow_of_dvd hk _))
    simpa [Int.isUnit_iff_natAbs_eq] using hu
  have hex : ∀ i ∈ P, ∃ Q : ℍ[ℤ],
      (normSq Q = i ∨ normSq Q = 2*(i:ℤ) ∨ normSq Q = 4*(i:ℤ)) ∧
        (Q*V=V*Q ∨ Q*V= -(V*Q)) := by
    intro i hi
    obtain ⟨hpi,ho,_,t,_,ht⟩ := hp i hi
    let : Fact i.Prime := ⟨hpi⟩
    apply th_make hsf hn₀ hs V rfl hpi (by omega) (t.val:ℤ)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using ht
  choose! Q hQ using hex
  have hp' : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X :=
    fun i hi => ⟨(hp i hi).1,(hp i hi).2.1,(hp i hi).2.2.1⟩
  let f := fun i => Q i*V = V*Q i
  have hpos := ax_one hn hX hv hnv hprim (P.filter f) Q (e:=1)
    (fun i hi => hp' i (Finset.mem_filter.mp hi).1)
    (fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1)
    (fun i hi => by rw [one_smul]; exact (Finset.mem_filter.mp hi).2)
  have hneg := ax_one hn hX hv hnv hprim (P.filter (fun i => ¬f i)) Q (e:=-1)
    (fun i hi => hp' i (Finset.mem_filter.mp hi).1)
    (fun i hi => (hQ i (Finset.mem_filter.mp hi).1).1)
    (fun i hi => by
      obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
      rw [neg_smul,one_smul]
      exact (hQ i hi).2.resolve_left hf)
  rw [← Finset.card_filter_add_card_filter_not (s:=P) f,Nat.cast_add]
  have hnon : 0 ≤ (X:ℝ)/Real.sqrt n := by positivity
  apply (add_le_add hpos hneg).trans
  simp only [div_eq_mul_inv] at hnon ⊢
  linarith only [hnon]

end PackingTheory

namespace A094739SmallSieve

def HasSmallSplit (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 4*p^2 < n ∧
    ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

set_option maxHeartbeats 4000000 in
/-- Bit r is clear precisely on the negatives of nonzero squares modulo p. -/
private def rows : List SieveRow :=
  [⟨3,16,3⟩, ⟨5,15,13⟩, ⟨7,15,23⟩,
   ⟨11,14,571⟩, ⟨13,14,2533⟩, ⟨17,13,23785⟩,
   ⟨19,13,199411⟩, ⟨23,13,340831⟩, ⟨29,13,204397837⟩,
   ⟨31,13,303908791⟩, ⟨37,12,41370444133⟩, ⟨41,12,328519579849⟩,
   ⟨43,12,3678700564051⟩, ⟨47,12,4626135339999⟩, ⟨53,12,3697175711994157⟩,
   ⟨59,12,156326468341437115⟩, ⟨61,12,642916798280633797⟩, ⟨67,11,61808106872519771731⟩,
   ⟨71,11,20052041432995567487⟩, ⟨73,11,384875580742593342625⟩, ⟨79,11,89932533647391829339959⟩,
   ⟨83,11,2911111237809585785085595⟩, ⟨89,11,92163013807473543562719433⟩, ⟨97,11,6380052750319376475725948065⟩,
   ⟨101,11,984868415575749434490170416525⟩, ⟨103,11,1760368345969468176824550810519⟩, ⟨107,11,50079290986288516948354744811035⟩,
   ⟨109,11,176014145500707040523653282164037⟩, ⟨113,11,1797644397492755318821822240789609⟩, ⟨127,11,30790515292689894969866990722818747159⟩,
   ⟨131,10,736595995152387833549853625256200223419⟩, ⟨137,10,30179077125861480759279369339831925617769⟩, ⟨139,10,264983527547230301571683161851591864167155⟩,
   ⟨149,10,271771707175801987860979625893642796133580045⟩]

set_option maxHeartbeats 4000000 in
private def Valid (d : SieveRow) : Prop :=
  d.p.Prime ∧ 2 < d.p ∧ 4*d.p^2 < 131072 ∧ 131072 + d.p ≤ d.p*2^d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val^2 + r.val) % d.p = 0

set_option maxHeartbeats 4000000 in
private instance (d : SieveRow) : Decidable (Valid d) := by unfold Valid; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxHeartbeats 4000000 in
private abbrev rows_cert : rows.all (fun d => decide (Valid d)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private abbrev row_valid (d : SieveRow) (hd : d ∈ rows) : Valid d :=
  of_decide_eq_true ((List.all_eq_true.mp rows_cert) d hd)

set_option maxHeartbeats 4000000 in
private abbrev split_of_bit {n : ℕ} {d : SieveRow} (h : Valid d)
    (hlt : 4*d.p^2 < n) (hbit : d.mask.testBit (n % d.p) = false) : HasSmallSplit n := by
  obtain ⟨hp,ho,_,_,hr⟩ := h
  obtain ⟨t,ht,he⟩ := hr ⟨n % d.p,Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨d.p,hp,ho,hlt,(t.val : ZMod d.p),?_,?_⟩
  · intro hz
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  · have hz : ((t.val^2 + n % d.p : ℕ) : ZMod d.p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)
    simpa using hz


private def hit (n : ℕ) (d : SieveRow) : Bool :=
  decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))

set_option maxHeartbeats 4000000 in
/-- Repeat a p-bit pattern by doubling. Retaining a bit is sufficient for
the sieve soundness argument. -/
private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k+1 =>
    let old := tile p mask k
    old ||| (old <<< (p*2^k))

set_option maxHeartbeats 4000000 in
private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p*2^k)
    (hbit : mask.testBit (i%p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile,Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p*2^k
    have he : p*2^(k+1) = t+t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i-t)%p = i%p := by
        calc
          _ = ((i-t)+p*2^k)%p := by simp [Nat.add_mod]
          _ = i%p := congrArg (fun a => a%p) (Nat.sub_add_cancel hle)
      have hx := ih (i-t) (by change i-t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

set_option maxHeartbeats 4000000 in
private def filterBlock (base : ℕ) : List SieveRow → ℕ → ℕ
  | [], bits => bits
  | d::tail, bits =>
    if bits = 0 then 0 else
      filterBlock base tail (bits &&& (tile d.p d.mask d.depth >>> (base%d.p)))

set_option maxHeartbeats 4000000 in

private abbrev block_keeps_gen (base k : ℕ) (hk : k < 131072)
    (hn : ¬ HasSmallSplit (base + k)) :
    ∀ ds : List SieveRow, (∀ d ∈ ds, Valid d ∧ 4 * d.p ^ 2 < base) →
      ∀ bits : ℕ, bits.testBit k = true →
        (filterBlock base ds bits).testBit k = true := by
  intro ds
  induction ds with
  | nil => intro _ bits h; exact h
  | cons d ds ih =>
    intro hv bits hbits
    obtain ⟨hd, hdbase⟩ := hv d (by simp)
    have hwidth := hd.2.2.2.1
    have hmask : d.mask.testBit ((base + k) % d.p) = true := by
      cases he : d.mask.testBit ((base + k) % d.p) with
      | false => exact (hn (split_of_bit hd (by omega) he)).elim
      | true => rfl
    have hmod : (base % d.p + k) % d.p = (base + k) % d.p := by simp [Nat.add_mod]
    have hlt := Nat.mod_lt base hd.1.pos
    have htile := tile_keeps d.p d.mask d.depth (base % d.p + k) (by omega) (by simpa only [hmod] using hmask)
    have hne : bits ≠ 0 := by rintro rfl; simp at hbits
    rw [filterBlock, if_neg hne]
    apply ih (fun r hr => hv r (by simp [hr]))
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, hbits, htile, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev high_cert (b : Fin 128) :
    ∀ k : Fin 64, b.val * 64 + k.val = 0 ∨
      filterBlock ((b.val * 64 + k.val) * 131072) rows (2 ^ 131072 - 1) = 0 := by
  fin_cases b <;> decide +kernel

private abbrev high_coverage {n : ℕ} (hl : 131072 ≤ n) (hu : n < 1073741824) :
    HasSmallSplit n := by
  by_contra hn
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hn' : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  have he := high_cert ⟨j / 64, by omega⟩ ⟨j % 64, Nat.mod_lt _ (by decide)⟩
  change j / 64 * 64 + j % 64 = 0 ∨ filterBlock ((j / 64 * 64 + j % 64) * 131072) rows (2 ^ 131072 - 1) = 0 at he
  rw [show j / 64 * 64 + j % 64 = j by omega] at he
  have hzero := he.resolve_left (by omega)
  have hvalid : ∀ d ∈ rows, Valid d ∧ 4 * d.p ^ 2 < j * 131072 := by
    intro d hd
    have hv := row_valid d hd
    exact ⟨hv, by have := hv.2.2.1; omega⟩
  have hb := block_keeps_gen (j * 131072) k hk (by rwa [hn']) rows hvalid
    (2 ^ 131072 - 1) (by simp [hk])
  simp [hzero] at hb

private def bandOK (base width cnt : ℕ) : Prop :=
  width ≤ 131072 ∧
  ((rows.take cnt).all (fun d => decide (4 * d.p ^ 2 < base)) = true) ∧
  filterBlock base (rows.take cnt) (2 ^ width - 1) = 0

private instance (base width cnt : ℕ) : Decidable (bandOK base width cnt) := by
  unfold bandOK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev bands_cert :
    bandOK 7400 1600 13 ∧ bandOK 9000 2240 14 ∧ bandOK 11240 2690 15 ∧
    bandOK 13930 4070 16 ∧ bandOK 18000 27000 18 ∧ bandOK 45000 45000 26 ∧
    bandOK 90000 41072 34 := by
  decide +kernel

private abbrev band_apply {base width cnt n : ℕ} (hb : bandOK base width cnt)
    (hlo : base ≤ n) (hhi : n < base + width) : HasSmallSplit n := by
  by_contra hn
  obtain ⟨hw, hall, hzero⟩ := hb
  let k := n - base
  have hk : k < width := by omega
  have hbase_k : base + k = n := by omega
  have hvalid : ∀ d ∈ rows.take cnt, Valid d ∧ 4 * d.p ^ 2 < base := by
    intro d hd
    exact ⟨row_valid d (List.mem_of_mem_take hd),
      of_decide_eq_true ((List.all_eq_true.mp hall) d hd)⟩
  have hbit : (2 ^ width - 1).testBit k = true := by simp [hk]
  have hkeep := block_keeps_gen base k (by omega) (by rwa [hbase_k]) (rows.take cnt) hvalid
    (2 ^ width - 1) hbit
  simp [hzero] at hkeep

private abbrev mid_coverage {n : ℕ} (hlo : 7400 ≤ n) (hhi : n < 131072) : HasSmallSplit n := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := bands_cert
  by_cases h1 : n < 9000
  · exact band_apply b1 hlo h1
  by_cases h2 : n < 11240
  · exact band_apply b2 (by omega) h2
  by_cases h3 : n < 13930
  · exact band_apply b3 (by omega) h3
  by_cases h4 : n < 18000
  · exact band_apply b4 (by omega) h4
  by_cases h5 : n < 45000
  · exact band_apply b5 (by omega) h5
  by_cases h6 : n < 90000
  · exact band_apply b6 (by omega) h6
  exact band_apply b7 (by omega) hhi

theorem hasSmallSplit_imp_int {m : ℕ} (h : HasSmallSplit m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 4 * p ^ 2 < m ∧
      ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (m : ℤ) := by
  obtain ⟨p, hp, ho, hlt, t, ht0, heq⟩ := h
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨p, hp, by omega, hlt, (t.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((t.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact ht0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val] using heq

private structure SmallWit where
  m : ℕ
  tag : ℕ
  p : ℕ
  q : ℕ
  t1 : ℕ
  t2 : ℕ
  deriving DecidableEq

private def witOK (allow2p2 : Bool) (w : SmallWit) : Prop :=
  (w.tag = 0 ∧ 1 < w.p ∧ w.p * w.p ∣ w.m) ∨
  (allow2p2 = true ∧ w.tag = 1 ∧ w.p.Prime ∧ w.p ≠ 2 ∧ 2 * w.p ^ 2 < w.m ∧
    0 < w.t1 ∧ w.t1 < w.p ∧ (w.t1 ^ 2 + w.m) % w.p = 0) ∨
  (w.tag = 2 ∧ w.p.Prime ∧ w.p ≠ 2 ∧ w.q.Prime ∧ w.q ≠ 2 ∧ w.p ≠ w.q ∧
    4 * w.p * w.q < w.m ∧ (w.t1 ^ 2 + w.m) % w.p = 0 ∧ (w.t2 ^ 2 + w.m) % w.q = 0)

private instance (allow2p2 : Bool) (w : SmallWit) : Decidable (witOK allow2p2 w) := by
  unfold witOK; infer_instance

private lemma int_dvd_of_mod_zero {p t m : ℕ} (h : (t ^ 2 + m) % p = 0) :
    (p : ℤ) ∣ (t : ℤ) ^ 2 + (m : ℤ) := by
  exact_mod_cast Nat.dvd_of_mod_eq_zero h

private lemma int_not_dvd_of_lt {p t : ℕ} (h0 : 0 < t) (hlt : t < p) :
    ¬ (p : ℤ) ∣ (t : ℤ) := by
  intro hd
  have hd' : p ∣ t := by exact_mod_cast hd
  exact (not_le_of_gt hlt) (Nat.le_of_dvd h0 hd')


private def remH2 : List SmallWit := [
  ⟨438, 1, 13, 0, 2, 0⟩,
  ⟨442, 1, 11, 0, 3, 0⟩,
  ⟨445, 1, 13, 0, 6, 0⟩,
  ⟨450, 0, 3, 0, 0, 0⟩,
  ⟨462, 2, 3, 7, 0, 0⟩,
  ⟨477, 0, 3, 0, 0, 0⟩,
  ⟨478, 1, 13, 0, 4, 0⟩,
  ⟨498, 1, 13, 0, 3, 0⟩,
  ⟨522, 0, 3, 0, 0, 0⟩,
  ⟨550, 0, 5, 0, 0, 0⟩,
  ⟨562, 1, 13, 0, 6, 0⟩,
  ⟨597, 1, 13, 0, 1, 0⟩,
  ⟨610, 1, 13, 0, 1, 0⟩,
  ⟨630, 0, 3, 0, 0, 0⟩,
  ⟨658, 2, 7, 19, 0, 8⟩,
  ⟨702, 0, 3, 0, 0, 0⟩,
  ⟨730, 1, 17, 0, 1, 0⟩,
  ⟨837, 0, 3, 0, 0, 0⟩,
  ⟨858, 1, 17, 0, 3, 0⟩,
  ⟨918, 0, 3, 0, 0, 0⟩,
  ⟨925, 0, 5, 0, 0, 0⟩,
  ⟨973, 1, 17, 0, 8, 0⟩,
  ⟨982, 1, 17, 0, 2, 0⟩,
  ⟨1038, 1, 17, 0, 4, 0⟩,
  ⟨1045, 1, 17, 0, 3, 0⟩,
  ⟨1138, 1, 17, 0, 1, 0⟩,
  ⟨1170, 0, 3, 0, 0, 0⟩,
  ⟨1285, 1, 19, 0, 8, 0⟩,
  ⟨1302, 1, 19, 0, 3, 0⟩,
  ⟨1365, 2, 3, 5, 0, 0⟩,
  ⟨1422, 0, 3, 0, 0, 0⟩,
  ⟨1450, 0, 5, 0, 0, 0⟩,
  ⟨1677, 1, 23, 0, 5, 0⟩,
  ⟨1710, 0, 3, 0, 0, 0⟩,
  ⟨1890, 0, 3, 0, 0, 0⟩,
  ⟨2842, 0, 7, 0, 0, 0⟩,
  ⟨2893, 1, 29, 0, 6, 0⟩,
  ⟨2970, 0, 3, 0, 0, 0⟩,
  ⟨4158, 0, 3, 0, 0, 0⟩,
  ⟨5413, 1, 37, 0, 10, 0⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev remH2_cert : remH2.all (fun w => decide (witOK true w)) = true := by decide +kernel

private def lowOK2 (n : ℕ) : Prop :=
  n ≤ 427 ∨ (n % 8 ≠ 2 ∧ n % 8 ≠ 5 ∧ n % 8 ≠ 6) ∨ rows.any (hit n) = true ∨ n ∈ remH2.map SmallWit.m

private instance (n : ℕ) : Decidable (lowOK2 n) := by unfold lowOK2; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev low_cert2 (b : Fin 15) : ∀ k : Fin 512, lowOK2 (b.val * 512 + k.val) := by
  fin_cases b <;> decide +kernel

theorem small_H2_false {m : ℕ} (hsq : Squarefree m) (hgt : 427 < m)
    (h8 : m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6) (hlt : m < 1073741824)
    (hb1 : ∀ p : ℕ, p.Prime → p ≠ 2 → (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (m : ℤ)) →
      m ≤ 2 * p ^ 2 ∧ (m % 8 = 5 → m ≤ p ^ 2) ∧ (m.Prime → m % 8 = 5 → m ≤ 4 * p))
    (hb2 : ∀ p q : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≠ q →
      (∃ t : ℤ, (p : ℤ) ∣ t ^ 2 + (m : ℤ)) → (∃ t : ℤ, (q : ℤ) ∣ t ^ 2 + (m : ℤ)) →
      m ≤ 4 * p * q) : False := by
  by_cases hlow : m < 7400
  · have hc := low_cert2 ⟨m / 512, by omega⟩ ⟨m % 512, Nat.mod_lt _ (by decide)⟩
    change lowOK2 (m / 512 * 512 + m % 512) at hc
    rw [show m / 512 * 512 + m % 512 = m by omega] at hc
    rcases hc with hle | hne | hrow | hmem
    · omega
    · rcases h8 with h | h | h <;> first | exact hne.1 h | exact hne.2.1 h | exact hne.2.2 h
    · obtain ⟨d, hd, hb⟩ := List.any_eq_true.mp hrow
      have hc' : 4 * d.p ^ 2 < m ∧ d.mask.testBit (m % d.p) = false := by simpa [hit] using hb
      obtain ⟨p, hp, ho, h4p, ht⟩ := hasSmallSplit_imp_int (split_of_bit (row_valid d hd) hc'.1 hc'.2)
      have := (hb1 p hp ho ht).1
      omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
      have hok := of_decide_eq_true ((List.all_eq_true.mp remH2_cert) w hw)
      rcases hok with ⟨_, hp1, hdvd⟩ | ⟨_, _, hp, hpo, h2p, ht0, htlt, hmod⟩ |
        ⟨_, hp, hpo, hq, hqo, hpq, h4pq, ht1, ht2⟩
      · have hu := hsq w.p hdvd
        rw [Nat.isUnit_iff] at hu
        omega
      · have := (hb1 w.p hp hpo ⟨(w.t1 : ℤ), int_not_dvd_of_lt ht0 htlt, int_dvd_of_mod_zero hmod⟩).1
        omega
      · have := hb2 w.p w.q hp hpo hq hqo hpq
          ⟨(w.t1 : ℤ), int_dvd_of_mod_zero ht1⟩ ⟨(w.t2 : ℤ), int_dvd_of_mod_zero ht2⟩
        omega
  · by_cases hmid : m < 131072
    · obtain ⟨p, hp, ho, h4p, ht⟩ := hasSmallSplit_imp_int (mid_coverage (by omega) hmid)
      have := (hb1 p hp ho ht).1
      omega
    · obtain ⟨p, hp, ho, h4p, ht⟩ := hasSmallSplit_imp_int (high_coverage (by omega) hlt)
      have := (hb1 p hp ho ht).1
      omega

end A094739SmallSieve

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0

open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

/-- The determinant and the mass of the split, ramified and inert primes
give contradictory bounds for the inert weight. -/
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A094739DetBridge

open Finset Real

/-- For all `n >= 2^30`, `64 * 7 * log (4 * n) <= sqrt n`. -/
theorem density_seven {n : ℕ} (hn : 2 ^ 30 ≤ n) :
    64 * (7 : ℝ) * Real.log (4 * (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ 30 := by positivity
  have hge : (2 : ℝ) ^ 30 ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := Real.sqrt ((n : ℝ) / (2 : ℝ) ^ 30)
  have hu_ge : 1 ≤ u := by
    dsimp [u]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow, one_le_div hbase_pos]; exact hge)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  have hu_sq : u ^ 2 = (n : ℝ) / (2 : ℝ) ^ 30 := Real.sq_sqrt (div_nonneg hn_pos.le hbase_pos.le)
  have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ 32 * u ^ 2 := by
    rw [hu_sq]; ring
  have hlog_4n : Real.log (4 * (n : ℝ)) = 32 * Real.log 2 + 2 * Real.log u := by
    rw [h4n, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsqrt_n : Real.sqrt (n : ℝ) = 32768 * u := by
    dsimp [u]
    rw [Real.sqrt_div hn_pos.le]
    have h2 : Real.sqrt ((2 : ℝ) ^ 30) = 32768 := by
      rw [show (2 : ℝ) ^ 30 = (32768 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    ring
  rw [hlog_4n, hsqrt_n]
  nlinarith only [hlog_u, hlog_2, hu_ge]

/-- Combines an affine split-prime counting bound (with multiplicity `M = 7`) and
the `A004432Det` / `A004432PrimeMass` analytic contradiction for `n >= 2^30`. -/
theorem contra_large_of_count {n : ℕ} (hn : 2 ^ 30 ≤ n) (hfour : ¬ 4 ∣ n)
    (hsmall : ∀ p : ℕ, A004432PrimeMass.Split n p → ¬ 4 * p ^ 2 < n)
    (hcard : ∀ X : ℕ, 0 < X → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) →
      (P.card : ℝ) ≤ 2 * 7 + (5 * 7 / Real.sqrt (n : ℝ)) * (X : ℝ)) : False := by
  apply A004432PrimeMass.exclude_of_multiplicity (m := (7 : ℝ)) hn hfour (by norm_num)
    (density_seven hn) hsmall
  · intro a b ha hab
    classical
    have hEq : A004432PrimeMass.splitInterval n ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd n k := rfl
    rw [hEq]
    apply A004432Spacing.affine_weight_bound (A004432Spacing.splitInd n)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num) ha hab
    intro t ht
    have ht0 : 0 < t := (Real.exp_pos 1).trans_le (ha.trans ht.1)
    have h1 : 1 ≤ t := ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans ha).trans ht.1
    have htN : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr h1
    let P := (Icc 0 ⌊t⌋₊).filter (A004432Spacing.OddSplit n)
    have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
    have H := hcard ⌊t⌋₊ htN P
      (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
        (hP p hp).2.2.2⟩)
    have hc : (∑ k ∈ Icc 0 ⌊t⌋₊, A004432Spacing.splitInd n k) = (P.card : ℝ) := by
      simp [A004432Spacing.splitInd, P, Finset.sum_boole]
    rw [hc]
    have hfloor : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have hcoeff : 0 ≤ 5 * (7 : ℝ) / Real.sqrt (n : ℝ) := by positivity
    nlinarith only [H, mul_le_mul_of_nonneg_left hfloor hcoeff]
  · exact A004432Det.Primes.lemmaTwoA
  · intro R hp hi hlow hhigh
    have hmass : A004432Det.Iinert (4 * n) R = A004432PrimeMass.inertMass n R := by
      change A004432PrimeMass.inertMass ((4 * n) / 4) R = A004432PrimeMass.inertMass n R
      rw [show (4 * n) / 4 = n by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ n) hp hi hlow hhigh
    rwa [hmass] at bound

end A094739DetBridge

theorem result : OMA.R_oeis_a094739_R1_H3_R1.H2 := by
  intro m hsq hgt h8 hb1 hb2
  by_contra hbad
  by_cases hlt : m < 1073741824
  · exact A094739SmallSieve.small_H2_false hsq hgt h8 hlt hb1 hb2
  · have hge : 2 ^ 30 ≤ m := by omega
    have hfour : ¬ 4 ∣ m := by
      intro h4
      have hu : IsUnit (2 : ℕ) := hsq 2 (by simpa using h4)
      rw [Nat.isUnit_iff] at hu
      omega
    have h8' : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
      rcases h8 with h | h | h <;> omega
    have hrep : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m :=
      A094739Legendre.three_squares_squarefree m hsq h8'
    refine A094739DetBridge.contra_large_of_count hge hfour ?_ ?_
    · rintro p ⟨hp, ho, t, ht0, heq⟩ h4p
      obtain ⟨p', hp', ho', h4p', ht'⟩ :=
        A094739SmallSieve.hasSmallSplit_imp_int ⟨p, hp, ho, h4p, t, ht0, heq⟩
      have := (hb1 p' hp' ho' ht').1
      omega
    · intro X hX P hP
      exact PackingTheory.count_split_of_unique (by omega) hX hsq hrep hbad P hP

end Child1

theorem OMA.solution : OMA.R_oeis_a094739_R1.H3 :=
  OMA.R_oeis_a094739_R1_H3_R1.main Child0.result Child1.result
