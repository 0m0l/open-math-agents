import OMAReductions.R_oeis_a036559_R1
import Mathlib

/-! Two integral reflections give an elementary classification on the overlap
of their quadratic-residue conditions. The signed-height approach comes from
@gabrielmontufar (desk notes 1099761 and 1104568). -/

-- Legendre proof by @amurthy04 (PR #1166), reused by @ivillar in
-- proofs/OeisA280831.conjecture.R1.H1.lean and by @minimumnz in
-- reductions/oeis-a275648.R2.lean. The latter also supplies the descent.
open MeasureTheory

namespace OMA280831H1


/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) k := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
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

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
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

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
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



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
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
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) m := by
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
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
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
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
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
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb


end OMA280831H1

theorem legendre_regular (d : ℕ) (hr : ¬ ∃ j q : ℕ, d = 4^j*(8*q+7)) :
    (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · subst d; exact ⟨0,0,0,by norm_num⟩
    by_cases hd : 4 ∣ d
    · obtain ⟨t,rfl⟩ := hd
      have ht : ¬ ∃ j q : ℕ, t=4^j*(8*q+7) := by
        rintro ⟨j,q,h⟩
        exact hr ⟨j+1,q,by rw [pow_succ',Nat.mul_assoc,← h]⟩
      obtain ⟨u,v,w,he⟩ := ih t (by omega) ht
      exact ⟨2*u,2*v,2*w,by nlinarith⟩
    have h7 : d%8 ≠ 7 := by
      intro h
      exact hr ⟨0,d/8,by simp; omega⟩
    exact OMA280831H1.three_squares_of_squarefree OMA280831H1.three_squares_squarefree d (by omega)


namespace BarlowTwoReflections

private theorem in_mod_three (a : ℤ) (h : ¬ (3 : ℤ) ∣ a) :
    ∃ b : ℤ, b^2=a^2 ∧ b%3=1 := by
  by_cases ha : a%3=1
  · exact ⟨a,rfl,ha⟩
  · refine ⟨-a,by ring,?_⟩
    omega

private theorem square_mod_two_local (a : ℤ) : a^2%2=a%2 := by
  rw [pow_two,Int.mul_emod]
  have he : a%2=0 ∨ a%2=1 := by omega
  rcases he with h|h <;> simp [h]

/-- With the height restriction removed, the form is equivalent to the
three-square representation of 6n in the relevant congruence classes. -/
theorem bare_witness {n : ℕ} (hn4 : ¬ 4 ∣ n) (hn16 : n%16 ≠ 10) (hn3 : ¬ 3 ∣ n) :
    ∃ x y z : ℤ, (n : ℤ)=x^2+x*y+y^2+2*z^2 := by
  have hr : ¬ ∃ j k : ℕ, 6*n=4^j*(8*k+7) := by
    have hb : ¬ 4 ∣ 3*n := by omega
    have hmod : 3*n % 16 ≠ 14 := by omega
    simpa only [show 6*n=2*(3*n) by ring] using OMA.R_oeis_a036559_R1.even_input_no_obstruction hb hmod
  obtain ⟨u,v,w,he⟩ := legendre_regular (6*n) hr
  have heq : 6*(n : ℤ)=(u : ℤ)^2+(v : ℤ)^2+(w : ℤ)^2 := by exact_mod_cast he.symm
  have hfield := congrArg (fun a : ℤ => (a : ZMod 3)) heq
  push_cast at hfield
  have hc : (u : ZMod 3)^2+(v : ZMod 3)^2+(w : ZMod 3)^2=0 := by
    simpa only [show (6 : ZMod 3)=0 by decide,zero_mul] using hfield.symm
  have table : ∀ a b c : ZMod 3, a^2+b^2+c^2=0 →
      (a=0 ∧ b=0 ∧ c=0) ∨ (a≠0 ∧ b≠0 ∧ c≠0) := by decide +kernel
  rcases table _ _ _ hc with hz|hz
  · have hu : (u : ℤ)=3*((u : ℤ)/3) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (u : ℤ) 3).mp (by exact_mod_cast hz.1)
      omega
    have hv : (v : ℤ)=3*((v : ℤ)/3) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (v : ℤ) 3).mp (by exact_mod_cast hz.2.1)
      omega
    have hw : (w : ℤ)=3*((w : ℤ)/3) := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (w : ℤ) 3).mp (by exact_mod_cast hz.2.2)
      omega
    have h9 : (9 : ℤ) ∣ 6*(n : ℤ) := by
      refine ⟨((u : ℤ)/3)^2+((v : ℤ)/3)^2+((w : ℤ)/3)^2,?_⟩
      conv_lhs => rw [heq,hu,hv,hw]
      ring
    exact (hn3 (by omega)).elim
  · obtain ⟨a,ha,ha3⟩ := in_mod_three (u : ℤ)
      (fun h => hz.1 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h))
    obtain ⟨b,hb,hb3⟩ := in_mod_three (v : ℤ)
      (fun h => hz.2.1 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h))
    obtain ⟨c,hc,hc3⟩ := in_mod_three (w : ℤ)
      (fun h => hz.2.2 (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h))
    have h : 6*(n : ℤ)=a^2+b^2+c^2 := by rw [ha,hb,hc]; exact heq
    have hpar : (a+b+c)%2=0 := by
      have hh : (a^2+b^2+c^2)%2=0 := by rw [← h]; omega
      have h₁ := square_mod_two_local a
      have h₂ := square_mod_two_local b
      have h₃ := square_mod_two_local c
      omega
    let x := (a-c)/3
    let y := (b-a)/3
    let z := -(a+b+c)/6
    have hx : a-c=3*x := by dsimp [x]; omega
    have hy : b-a=3*y := by dsimp [y]; omega
    have hz : -(a+b+c)=6*z := by dsimp [z]; omega
    refine ⟨x,y,z,?_⟩
    rw [show a=x-y-2*z by omega,show b=x+2*y-2*z by omega,show c=-(2*x+y+2*z) by omega] at h
    nlinarith only [h]

end BarlowTwoReflections

namespace BarlowTwoReflections

open OMA.S_oeis_a036559

private theorem small_height {n : ℕ} {x y z : ℤ} (hbad : ¬ Attainable n)
    (h : (n : ℤ)=x^2+x*y+y^2+2*z^2) : -1 ≤ z ∧ z ≤ 1 := by
  have hlt : |z| < 2 := lt_of_not_ge (fun hb => hbad ⟨x,y,z,h,Or.inl hb⟩)
  have hh := abs_lt.mp hlt
  omega

private theorem reflection_equation {n : ℕ} {x y z p s a b c A B C : ℤ}
    (hbad : ¬ Attainable n) (hn : (n : ℤ)=x^2+x*y+y^2+2*z^2)
    (hp : p=5 ∨ p=23)
    (hkind : (s=1 ∧ c=1 ∧ 3 ∣ A ∧ 3 ∣ B ∧ C=4) ∨ (s=2 ∧ c=3))
    (hnorm : a^2+a*b+b^2+2*c^2=s*p)
    (hA : s*A=2*a+b) (hB : s*B=a+2*b) (hC : s*C=4*c)
    (hdiv : p ∣ A*x+B*y+C*z) :
    A*x+B*y+(C-(if s=1 then 2*p else 0))*z=0 := by
  obtain ⟨t,ht⟩ := hdiv
  have hdot : (2*a+b)*x+(a+2*b)*y+4*c*z=s*p*t := by
    rw [← hA,← hB,← hC]
    linear_combination s*ht
  have href : (n : ℤ)=(x-t*a)^2+(x-t*a)*(y-t*b)+(y-t*b)^2+2*(z-t*c)^2 := by
    linear_combination hn+t*hdot-t^2*hnorm
  have hz := small_height hbad hn
  have hz' := small_height hbad href
  rcases hkind with ⟨rfl,rfl,hdA,hdB,rfl⟩ | ⟨rfl,rfl⟩
  · have h3a : (3 : ℤ) ∣ A*x := dvd_mul_of_dvd_left hdA _
    have h3b : (3 : ℤ) ∣ B*y := dvd_mul_of_dvd_left hdB _
    have he : t=2*z := by rcases hp with rfl | rfl <;> omega
    rw [he] at ht
    change A*x+B*y+(4-2*p)*z=0
    linear_combination ht
  · have ht0 : t=0 := by omega
    have hh : A*x+B*y+C*z=0 := by rw [ht,ht0,mul_zero]
    norm_num
    exact hh

private theorem zero_height_or_small_values {n : ℕ} {x y z A B C D E F : ℤ}
    (hn : (n : ℤ)=x^2+x*y+y^2+2*z^2) (hz : z=0 ∨ z=1)
    (h₁ : A*x+B*y+C*z=0) (h₂ : D*x+E*y+F*z=0)
    (htest : let Δ := A*E-B*D; let u := B*F-E*C; let v := D*C-A*F;
      Δ ≠ 0 ∧ (u%Δ ≠ 0 ∨ v%Δ ≠ 0 ∨
        ∃ r : ℤ, r ∈ ([5,14,30,86,230,366] : List ℤ) ∧ u^2+u*v+v^2+2*Δ^2=Δ^2*r)) :
    (n : ℤ) ∈ ([0,5,14,30,86,230,366] : List ℤ) := by
  let Δ := A*E-B*D
  let u := B*F-E*C
  let v := D*C-A*F
  have he₁ : Δ*x=u*z := by dsimp [Δ,u]; linear_combination E*h₁-B*h₂
  have he₂ : Δ*y=v*z := by dsimp [Δ,v]; linear_combination A*h₂-D*h₁
  change Δ ≠ 0 ∧ (u%Δ ≠ 0 ∨ v%Δ ≠ 0 ∨
    ∃ r : ℤ, r ∈ ([5,14,30,86,230,366] : List ℤ) ∧ u^2+u*v+v^2+2*Δ^2=Δ^2*r) at htest
  rcases hz with rfl|rfl
  · have hx : x=0 := (mul_eq_zero.mp (by simpa using he₁)).resolve_left htest.1
    have hy : y=0 := (mul_eq_zero.mp (by simpa using he₂)).resolve_left htest.1
    simp [hx,hy] at hn
    rw [hn]
    simp
  · simp only [mul_one] at he₁ he₂
    have hdu : u%Δ=0 := Int.emod_eq_zero_of_dvd ⟨x,he₁.symm⟩
    have hdv : v%Δ=0 := Int.emod_eq_zero_of_dvd ⟨y,he₂.symm⟩
    obtain ⟨r,hr,he⟩ := (htest.2.resolve_left (by simp [hdu])).resolve_left (by simp [hdv])
    have heq : Δ^2 * (n : ℤ)=Δ^2*r := by
      calc
        _ = (Δ*x)^2+(Δ*x)*(Δ*y)+(Δ*y)^2+2*Δ^2 := by rw [hn]; ring
        _ = _ := by rw [he₁,he₂]; exact he
    have hn' := mul_left_cancel₀ (pow_ne_zero 2 htest.1) heq
    rw [hn']
    exact List.mem_cons_of_mem 0 hr

end BarlowTwoReflections

namespace BarlowTwoReflections

/-- Both the quadratic-residue condition and the reflection congruence are
homogeneous. Only normalized projective representatives need to be checked. -/
private theorem cover_projective {p : ℕ} [Fact p.Prime]
    (rows : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) :
    let Good := fun x y z : ZMod p => ∃ v : ZMod p, -(6*(x^2+x*y+y^2+2*z^2))=v^2
    let Covered := fun x y z : ZMod p =>
      rows.any (fun (_,_,_,_,A,B,C) => decide ((A : ZMod p)*x+B*y+C*z=0)) = true
    (∀ y z, Good 1 y z → Covered 1 y z) →
    (∀ z, Good 0 1 z → Covered 0 1 z) →
    (Good 0 0 1 → Covered 0 0 1) → Covered 0 0 0 →
    ∀ x y z, Good x y z → Covered x y z := by
  intro Good Covered hx hy hz hzero x y z hG
  have scaleGood (s : ZMod p) : Good (s*x) (s*y) (s*z) := by
    obtain ⟨v,hv⟩ := hG
    refine ⟨s*v,?_⟩
    try dsimp [Good] at hv ⊢
    linear_combination s^2*hv
  have scaleCovered (s : ZMod p) (hs : s ≠ 0) (h : Covered (s*x) (s*y) (s*z)) : Covered x y z := by
    dsimp [Covered] at h ⊢
    obtain ⟨⟨k,a,b,c,A,B,C⟩,hr,hval⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨_,hr,decide_eq_true ?_⟩
    have hd := of_decide_eq_true hval
    have he : s*((A : ZMod p)*x+B*y+C*z)=0 := by linear_combination hd
    exact (mul_eq_zero.mp he).resolve_left hs
  by_cases hX : x=0
  · by_cases hY : y=0
    · by_cases hZ : z=0
      · simpa only [hX,hY,hZ] using hzero
      · apply scaleCovered z⁻¹ (inv_ne_zero hZ)
        simp only [hX,hY,mul_zero,inv_mul_cancel₀ hZ]
        exact hz (by simpa only [hX,hY,mul_zero,inv_mul_cancel₀ hZ] using scaleGood z⁻¹)
    · apply scaleCovered y⁻¹ (inv_ne_zero hY)
      simp only [hX,mul_zero,inv_mul_cancel₀ hY]
      exact hy _ (by simpa only [hX,mul_zero,inv_mul_cancel₀ hY] using scaleGood y⁻¹)
  · apply scaleCovered x⁻¹ (inv_ne_zero hX)
    rw [inv_mul_cancel₀ hX]
    exact hx _ _ (by simpa only [inv_mul_cancel₀ hX] using scaleGood x⁻¹)

end BarlowTwoReflections

namespace BarlowTwoReflections

open OMA.S_oeis_a036559

private theorem select_equation {p : ℕ} [NeZero p]
    (hp : (p : ℤ)=5 ∨ (p : ℤ)=23)
    (rows : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))
    (hvalid : rows.all (fun (s,a,b,c,A,B,C) => decide
       (a^2+a*b+b^2+2*c^2=s*p ∧ s*A=2*a+b ∧ s*B=a+2*b ∧ s*C=4*c ∧
         ((s=1 ∧ c=1 ∧ 3 ∣ A ∧ 3 ∣ B ∧ C=4) ∨ (s=2 ∧ c=3)))) = true)
    (hcover : ∀ x y z : ZMod p, (∃ t : ZMod p, -(6*(x^2+x*y+y^2+2*z^2))=t^2) →
      rows.any (fun (_,_,_,_,A,B,C) => decide ((A : ZMod p)*x+B*y+C*z=0)) = true)
    {n : ℕ} {x y z : ℤ} (hbad : ¬ Attainable n)
    (hn : (n : ℤ)=x^2+x*y+y^2+2*z^2) (hsq : IsSquare (-(6*(n : ZMod p)))) :
    ∃ r ∈ rows, let (s,_,_,_,A,B,C) := r;
      A*x+B*y+(C-(if s=1 then 2*(p : ℤ) else 0))*z=0 := by
  have he := congrArg (fun t : ℤ => (t : ZMod p)) hn
  push_cast at he
  have hh : ∃ t : ZMod p, -(6*((x : ZMod p)^2+x*y+y^2+2*z^2))=t^2 := by
    rw [← he]
    exact hsq.exists_sq
  obtain ⟨⟨s,a,b,c,A,B,C⟩,hr,hd⟩ := List.any_eq_true.mp (hcover _ _ _ hh)
  have dv : (p : ℤ) ∣ A*x+B*y+C*z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact of_decide_eq_true hd
  obtain ⟨hnorm,hA,hB,hC,hkind⟩ := of_decide_eq_true (List.all_eq_true.mp hvalid _ hr)
  exact ⟨_,hr,reflection_equation hbad hn hp hkind hnorm hA hB hC dv⟩

set_option maxRecDepth 140000 in
set_option maxHeartbeats 0 in
/-- The two reflections remove all otherwise eligible distances where both
negative norms are quadratic residues. No class-number bounds enter. -/
theorem attainable_in_two_classes {n : ℕ} (hpos : 0 < n) (h3 : ¬ 3 ∣ n)
    (hs : ¬ n ∈ ({5,14,230} : Finset ℕ))
    (hq : ∃ x y z : ℤ, (n : ℤ)=x^2+x*y+y^2+2*z^2)
    (h5 : IsSquare (-(6*(n : ZMod 5)))) (h23 : IsSquare (-(6*(n : ZMod 23)))) :
    Attainable n := by
  by_contra hbad
  obtain ⟨x,y,z,hz,hn⟩ : ∃ x y z : ℤ, (z=0 ∨ z=1) ∧ (n : ℤ)=x^2+x*y+y^2+2*z^2 := by
    obtain ⟨x,y,z,he⟩ := hq
    have h := small_height hbad he
    by_cases hneg : z = -1
    · refine ⟨x,y,1,Or.inr rfl,?_⟩
      rw [hneg] at he
      nlinarith only [he]
    · exact ⟨x,y,z,by omega,he⟩
  let rows5 : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := [
    (1,-2,1,1,-3,0,4), (1,-1,-1,1,-3,-3,4), (1,-1,2,1,0,3,4),
    (1,1,-2,1,0,-3,4), (1,1,1,1,3,3,4), (1,2,-1,1,3,0,4)]
  let rows23 : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := [
    (1,-5,1,1,-9,-3,4), (1,-5,4,1,-6,3,4), (1,-4,-1,1,-9,-6,4),
    (1,-4,5,1,-3,6,4), (1,-1,-4,1,-6,-9,4), (1,-1,5,1,3,9,4),
    (1,1,-5,1,-3,-9,4), (1,1,4,1,6,9,4), (1,4,-5,1,3,-6,4),
    (1,4,1,1,9,6,4), (1,5,-4,1,6,-3,4), (1,5,-1,1,9,3,4),
    (2,-6,2,3,-5,-1,6), (2,-6,4,3,-4,1,6), (2,-4,-2,3,-5,-4,6),
    (2,-4,6,3,-1,4,6), (2,-2,-4,3,-4,-5,6), (2,-2,6,3,1,5,6),
    (2,2,-6,3,-1,-5,6), (2,2,4,3,4,5,6), (2,4,-6,3,1,-4,6),
    (2,4,2,3,5,4,6), (2,6,-4,3,4,-1,6), (2,6,-2,3,5,1,6)]
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨⟨s,a,b,c,A,B,C⟩,hL,eqL⟩ := select_equation (p := 5) (Or.inl rfl) rows5
    (by decide +kernel) (cover_projective rows5 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) hbad hn h5
  obtain ⟨⟨t,d,e,f,D,E,F⟩,hR,eqR⟩ := select_equation (p := 23) (Or.inr rfl) rows23
    (by decide +kernel) (cover_projective rows23 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)) hbad hn h23
  let certificate : (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) → Bool := fun (s,_,_,_,A,B,C) (t,_,_,_,D,E,F) =>
    let C' := C-(if s=1 then 10 else 0)
    let F' := F-(if t=1 then 46 else 0)
    let Δ := A*E-B*D
    let u := B*F'-E*C'
    let v := D*C'-A*F'
    decide (Δ ≠ 0 ∧ (u%Δ ≠ 0 ∨ v%Δ ≠ 0 ∨
      ∃ r : ℤ, r ∈ ([5,14,30,86,230,366] : List ℤ) ∧ u^2+u*v+v^2+2*Δ^2=Δ^2*r))
  have hchecked : rows5.all (fun L => rows23.all (certificate L)) = true := by decide +kernel
  have hvalid := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hchecked _ hL) _ hR)
  have hnlist := zero_height_or_small_values hn hz eqL eqR hvalid
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hnlist
  rcases hnlist with h|h|h|h|h|h|h
  · omega
  · have hn5 : n=5 := by omega
    exact hs (by simp [hn5])
  · have hn14 : n=14 := by omega
    exact hs (by simp [hn14])
  · exact h3 (by omega)
  · exact hbad ⟨6,0,5,by rw [h]; norm_num,Or.inl (by norm_num)⟩
  · have hn230 : n=230 := by omega
    exact hs (by simp [hn230])
  · exact h3 (by omega)

end BarlowTwoReflections

namespace OMA.R_oeis_a036559_R1_H2_R1

open OMA.S_oeis_a036559 BarlowTwoReflections

/-- The height-zero branch after the simultaneous modulo-five and
modulo-twenty-three reflections. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n →
  n ∉ ({2,5,14,23,38,230} : Finset ℕ) → n ≠ 1 → n ≠ 7 → n ≠ 13 → n%16 ≠ 10 →
  n%3=1 → ¬ (IsSquare (-(6*(n : ZMod 5))) ∧ IsSquare (-(6*(n : ZMod 23)))) → Attainable n

/-- The height-one branch after the same pair of reflections. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n →
  n ∉ ({2,5,14,23,38,230} : Finset ℕ) → n ≠ 1 → n ≠ 7 → n ≠ 13 → n%16 ≠ 10 →
  n%3=2 → ¬ (IsSquare (-(6*(n : ZMod 5))) ∧ IsSquare (-(6*(n : ZMod 23)))) → Attainable n

theorem main : H1 → H2 → OMA.R_oeis_a036559_R1.H2 := by
  intro heightZero heightOne n hn h4 hs hc h3
  change n ∉ ({2,5,14,23,38,230} : Finset ℕ) at hs
  change ¬ (n=1 ∨ n=7 ∨ n=13 ∨ n%16=10) at hc
  have h1 : n≠1 := fun h => hc (Or.inl h)
  have h7 : n≠7 := fun h => hc (Or.inr (Or.inl h))
  have h13 : n≠13 := fun h => hc (Or.inr (Or.inr (Or.inl h)))
  have h16 : n%16≠10 := fun h => hc (Or.inr (Or.inr (Or.inr h)))
  apply (OMA.R_oeis_a036559_R1.signed_squares_iff h3).mpr
  by_cases localSquares : IsSquare (-(6*(n : ZMod 5))) ∧ IsSquare (-(6*(n : ZMod 23)))
  · have hs' : n ∉ ({5,14,230} : Finset ℕ) := by
      intro h
      apply hs
      simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
      tauto
    exact attainable_in_two_classes hn h3 hs' (bare_witness h4 h16 h3) localSquares.1 localSquares.2
  · have hr : n%3=1 ∨ n%3=2 := by omega
    rcases hr with hr|hr
    · exact heightZero n hn h4 hs h1 h7 h13 h16 hr localSquares
    · exact heightOne n hn h4 hs h1 h7 h13 h16 hr localSquares

end OMA.R_oeis_a036559_R1_H2_R1

