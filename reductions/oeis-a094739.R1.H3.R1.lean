import OMAReductions.R_oeis_a094739_R1
import Mathlib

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
