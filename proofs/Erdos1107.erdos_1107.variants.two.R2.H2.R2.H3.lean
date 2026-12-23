import OMAReductions.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2
import Mathlib

/-!
A constructive prime-power scaling argument for three powerful numbers.
The Legendre theorem below is reused from the merged main reduction
reductions/Erdos1107.erdos_1107.variants.two.R2.H2.R1.lean
at commit 0c7c846c7687eee3d969604d6ac182f8461f74a6, under Apache-2.0.
That proof credits @R0kett, @amurthy04, and @JamesSlash for the
Ankeny implementation using Dirichlet and Minkowski.
The quaternion rotation and coordinate adjustment are new.
-/

open MeasureTheory

namespace OMA1107R2H1Legendre

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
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



/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMA1107R2H1Legendre


/-!
Integer quaternion rotations used in the prime-power construction.
-/

namespace PowerfulRotation

def norm (v : ℤ × ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

def rotate (a b c d : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * v.1 +
      2 * (b * c - a * d) * v.2.1 + 2 * (b * d + a * c) * v.2.2,
    2 * (b * c + a * d) * v.1 +
      (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) * v.2.1 + 2 * (c * d - a * b) * v.2.2,
    2 * (b * d - a * c) * v.1 + 2 * (c * d + a * b) * v.2.1 +
      (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) * v.2.2)

theorem norm_rotate (a b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    norm (rotate a b c d v) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * norm v := by
  simp only [norm, rotate]
  ring

def realFive (P : ℤ) : ℤ :=
  16 * (P - 20) ^ 5 - 20 * (P - 20) ^ 3 * P ^ 2 + 5 * (P - 20) * P ^ 4

def imagFive (P : ℤ) : ℤ :=
  16 * (P - 20) ^ 4 - 12 * (P - 20) ^ 2 * P ^ 2 + P ^ 4

theorem norm_five (P b c d : ℤ)
    (h : (P - 20) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = P ^ 2) :
    realFive P ^ 2 + (imagFive P * b) ^ 2 + (imagFive P * c) ^ 2 +
      (imagFive P * d) ^ 2 = P ^ 10 := by
  have hi : b ^ 2 + c ^ 2 + d ^ 2 = P ^ 2 - (P - 20) ^ 2 := by linarith
  calc
    _ = realFive P ^ 2 + imagFive P ^ 2 * (b ^ 2 + c ^ 2 + d ^ 2) := by ring
    _ = realFive P ^ 2 + imagFive P ^ 2 * (P ^ 2 - (P - 20) ^ 2) := by rw [hi]
    _ = P ^ 10 := by simp only [realFive, imagFive]; ring

theorem realFive_mod (P : ℤ) : (realFive P : ZMod 25) = (P : ZMod 25) ^ 5 := by
  have hd : (25 : ℤ) ∣ realFive P - P ^ 5 := by
    refine ⟨-20 * P ^ 4 + 1600 * P ^ 3 - 44800 * P ^ 2 + 512000 * P - 2048000, ?_⟩
    simp only [realFive]
    ring
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (realFive P - P ^ 5) 25).mpr hd
  push_cast at hz
  exact sub_eq_zero.mp hz

theorem imagFive_mod (P : ℤ) :
    (imagFive P : ZMod 25) = 5 * (P : ZMod 25) ^ 4 := by
  have hd : (25 : ℤ) ∣ imagFive P - 5 * P ^ 4 := by
    refine ⟨-32 * P ^ 3 + 1344 * P ^ 2 - 20480 * P + 102400, ?_⟩
    simp only [imagFive]
    ring
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (imagFive P - 5 * P ^ 4) 25).mpr hd
  push_cast at hz
  exact sub_eq_zero.mp hz

def act (P b c d : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  rotate (realFive P) (imagFive P * b) (imagFive P * c) (imagFive P * d) v

def step (P b c d : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  act P b c d (act P b c d v)

theorem norm_act (P b c d : ℤ)
    (h : (P - 20) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = P ^ 2)
    (v : ℤ × ℤ × ℤ) : norm (act P b c d v) = P ^ 20 * norm v := by
  rw [act, norm_rotate, norm_five P b c d h]
  ring

theorem norm_step (P b c d : ℤ)
    (h : (P - 20) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = P ^ 2)
    (v : ℤ × ℤ × ℤ) : norm (step P b c d v) = P ^ 40 * norm v := by
  rw [step, norm_act P b c d h, norm_act P b c d h]
  ring

theorem act_mod_x (P b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    ((act P b c d v).1 : ZMod 25) =
      (P : ZMod 25) ^ 10 * v.1 + 10 * (P : ZMod 25) ^ 9 *
        ((c : ZMod 25) * v.2.2 - (d : ZMod 25) * v.2.1) := by
  simp only [act, rotate, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, realFive_mod, imagFive_mod]
  ring_nf <;> simp only [show (25 : ZMod 25) = 0 from rfl,
    show (50 : ZMod 25) = 0 from rfl, show (100 : ZMod 25) = 0 from rfl,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]

theorem act_mod_y (P b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    ((act P b c d v).2.1 : ZMod 25) =
      (P : ZMod 25) ^ 10 * v.2.1 + 10 * (P : ZMod 25) ^ 9 *
        ((d : ZMod 25) * v.1 - (b : ZMod 25) * v.2.2) := by
  simp only [act, rotate, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, realFive_mod, imagFive_mod]
  ring_nf <;> simp only [show (25 : ZMod 25) = 0 from rfl,
    show (50 : ZMod 25) = 0 from rfl, show (100 : ZMod 25) = 0 from rfl,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]

theorem act_mod_z (P b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    ((act P b c d v).2.2 : ZMod 25) =
      (P : ZMod 25) ^ 10 * v.2.2 + 10 * (P : ZMod 25) ^ 9 *
        ((b : ZMod 25) * v.2.1 - (c : ZMod 25) * v.1) := by
  simp only [act, rotate, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, realFive_mod, imagFive_mod]
  ring_nf <;> simp only [show (25 : ZMod 25) = 0 from rfl,
    show (50 : ZMod 25) = 0 from rfl, show (100 : ZMod 25) = 0 from rfl,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]

theorem step_mod_x (P b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    ((step P b c d v).1 : ZMod 25) =
      (P : ZMod 25) ^ 20 * v.1 + 20 * (P : ZMod 25) ^ 19 *
        ((c : ZMod 25) * v.2.2 - (d : ZMod 25) * v.2.1) := by
  simp only [step, act_mod_x, act_mod_y, act_mod_z]
  ring_nf <;> simp only [show (25 : ZMod 25) = 0 from rfl,
    show (50 : ZMod 25) = 0 from rfl, show (100 : ZMod 25) = 0 from rfl,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]

theorem step_mod_y (P b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    ((step P b c d v).2.1 : ZMod 25) =
      (P : ZMod 25) ^ 20 * v.2.1 + 20 * (P : ZMod 25) ^ 19 *
        ((d : ZMod 25) * v.1 - (b : ZMod 25) * v.2.2) := by
  simp only [step, act_mod_x, act_mod_y, act_mod_z]
  ring_nf <;> simp only [show (25 : ZMod 25) = 0 from rfl,
    show (50 : ZMod 25) = 0 from rfl, show (100 : ZMod 25) = 0 from rfl,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]

theorem step_mod_z (P b c d : ℤ) (v : ℤ × ℤ × ℤ) :
    ((step P b c d v).2.2 : ZMod 25) =
      (P : ZMod 25) ^ 20 * v.2.2 + 20 * (P : ZMod 25) ^ 19 *
        ((b : ZMod 25) * v.2.1 - (c : ZMod 25) * v.1) := by
  simp only [step, act_mod_x, act_mod_y, act_mod_z]
  ring_nf <;> simp only [show (25 : ZMod 25) = 0 from rfl,
    show (50 : ZMod 25) = 0 from rfl, show (100 : ZMod 25) = 0 from rfl,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, neg_zero]

theorem pow_twenty (P : ℤ) (hP : ¬ (5 : ℤ) ∣ P) : (P : ZMod 25) ^ 20 = 1 := by
  have hfinite : ∀ x : ZMod 25, 5 * x ≠ 0 → x ^ 20 = 1 := by decide
  apply hfinite
  intro h
  have hz : ((5 * P : ℤ) : ZMod 25) = 0 := by simpa using h
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (5 * P) 25).mp hz
  norm_num at ha
  exact hP ⟨a, by linarith⟩

theorem step_mod_z_simple (P b c d : ℤ) (hP : ¬ (5 : ℤ) ∣ P)
    (hb : (5 : ℤ) ∣ b) (v : ℤ × ℤ × ℤ) :
    ((step P b c d v).2.2 : ZMod 25) =
      (v.2.2 : ZMod 25) + 5 * ((-4 * P ^ 19 * c : ℤ) : ZMod 25) * v.1 := by
  rw [step_mod_z, pow_twenty P hP, one_mul]
  obtain ⟨e, rfl⟩ := hb
  push_cast
  ring_nf
  simp only [show (100 : ZMod 25) = 0 from rfl, mul_zero, add_zero]

theorem step_x_congruence (P b c d : ℤ) (hP : ¬ (5 : ℤ) ∣ P)
    (v : ℤ × ℤ × ℤ) : Int.ModEq 5 (step P b c d v).1 v.1 := by
  have hmod : Int.ModEq 25 (step P b c d v).1
      (v.1 + 20 * P ^ 19 * (c * v.2.2 - d * v.2.1)) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 25).mp
    push_cast
    rw [step_mod_x, pow_twenty P hP, one_mul]
  apply (hmod.of_dvd (by norm_num : (5 : ℤ) ∣ 25)).trans
  apply Int.modEq_of_dvd
  refine ⟨-4 * P ^ 19 * (c * v.2.2 - d * v.2.1), ?_⟩
  ring

theorem step_z_congruence (P b c d : ℤ) (hP : ¬ (5 : ℤ) ∣ P)
    (hb : (5 : ℤ) ∣ b) (v : ℤ × ℤ × ℤ) :
    Int.ModEq 25 (step P b c d v).2.2 (v.2.2 + 5 * (-4 * P ^ 19 * c) * v.1) := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 25).mp
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
    step_mod_z_simple P b c d hP hb v

end PowerfulRotation


/-! Arithmetic adjustment of a coordinate modulo twenty-five. -/

namespace H3Adjustment

lemma choose_five (a b : ℤ) (hb : ¬ 5 ∣ b) :
    ∃ j : ℕ, j < 5 ∧ 5 ∣ a + b * j := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hb' : (b : ZMod 5) ≠ 0 := by
    intro h
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp h)
  let w : ZMod 5 := -(a : ZMod 5) * (b : ZMod 5)⁻¹
  refine ⟨w.val, ZMod.val_lt w, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [w]
  have hbb : (b : ZMod 5)⁻¹ * (b : ZMod 5) = 1 := inv_mul_cancel₀ hb'
  rw [mul_comm (b : ZMod 5), mul_assoc, hbb]
  ring

lemma choose_twenty_five (z a : ℤ) (hz : 5 ∣ z) (ha : ¬ 5 ∣ a) :
    ∃ j : ℕ, j < 5 ∧ 25 ∣ z + 5 * a * j := by
  obtain ⟨t, rfl⟩ := hz
  obtain ⟨j, hj, b, hb⟩ := choose_five t a ha
  refine ⟨j, hj, b, ?_⟩
  linear_combination 5 * hb

lemma iterate_congruences {α : Type*} (F : α → α) (X Z : α → ℤ) (a : ℤ)
    (hx : ∀ v, Int.ModEq 5 (X (F v)) (X v))
    (hz : ∀ v, Int.ModEq 25 (Z (F v)) (Z v + 5 * a * X v))
    (v : α) (j : ℕ) :
    Int.ModEq 5 (X (F^[j] v)) (X v) ∧
      Int.ModEq 25 (Z (F^[j] v)) (Z v + 5 * a * j * X v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(hx _).trans ih.1, ?_⟩
    have lift : Int.ModEq 25 (5 * a * X (F^[j] v)) (5 * a * X v) := by
      have hh := ih.1.mul_left' (c := 5)
      have hhh := hh.mul_left a
      convert hhh using 1 <;> ring
    have h := (hz (F^[j] v)).trans (ih.2.add lift)
    convert h using 1 <;> push_cast <;> ring

lemma adjust {α : Type*} (F : α → α) (X Z : α → ℤ) (a : ℤ)
    (hx : ∀ v, Int.ModEq 5 (X (F v)) (X v))
    (hz : ∀ v, Int.ModEq 25 (Z (F v)) (Z v + 5 * a * X v))
    (v : α) (hz0 : 5 ∣ Z v) (ha : ¬ 5 ∣ a * X v) :
    ∃ j : ℕ, j < 5 ∧ 25 ∣ Z (F^[j] v) := by
  obtain ⟨j, hj, hd⟩ := choose_twenty_five (Z v) (a * X v) hz0 ha
  refine ⟨j, hj, ?_⟩
  have hc := (iterate_congruences F X Z a hx hz v j).2
  have he : Z v + 5 * a * j * X v = Z v + 5 * (a * X v) * j := by ring
  rw [he] at hc
  exact Int.modEq_zero_iff_dvd.mp (hc.trans hd.modEq_zero_int)

lemma iterate_norm {α : Type*} (F : α → α) (N : α → ℤ) (r : ℤ)
    (hn : ∀ v, N (F v) = r * N v) (v : α) (j : ℕ) :
    N (F^[j] v) = r ^ j * N v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', hn, ih, pow_succ]
    ring

end H3Adjustment


/-! Integer divisibility and natural-number conversion for the fixed coefficient 125. -/

namespace H3Conversion

lemma integer_form {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * N)
    (hz : (25 : ℤ) ∣ z)
    (ha : (5 : ℤ) ∣ x + 2 * y)
    (hb : (5 : ℤ) ∣ 2 * x - y) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 125 * c ^ 2 = N := by
  obtain ⟨c, hc⟩ := hz
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hx : x = a + 2 * b := by omega
  have hy : y = 2 * a - b := by omega
  refine ⟨a, b, c, ?_⟩
  rw [hx, hy, hc] at hn
  nlinarith [hn]

lemma choose_sign {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * N)
    (hz : (5 : ℤ) ∣ z) :
    ((5 : ℤ) ∣ x + 2 * y ∧ (5 : ℤ) ∣ 2 * x - y) ∨
      ((5 : ℤ) ∣ x - 2 * y ∧ (5 : ℤ) ∣ 2 * x + y) := by
  have hxy : (5 : ℤ) ∣ x ^ 2 + y ^ 2 := by
    obtain ⟨t, ht⟩ := hz
    refine ⟨N - 5 * t ^ 2, ?_⟩
    rw [ht] at hn
    nlinarith [hn]
  have hmod : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2) 5).mpr hxy
    push_cast at hh
    exact hh
  have tab : ∀ a b : ZMod 5, a ^ 2 + b ^ 2 = 0 →
      (a + 2 * b = 0 ∧ 2 * a - b = 0) ∨
        (a - 2 * b = 0 ∧ 2 * a + b = 0) := by decide
  rcases tab x y hmod with h | h
  · left
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.1
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.2
  · right
    constructor
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.1
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      push_cast
      exact h.2

lemma natural_form {x y z : ℤ} {N : ℕ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * (N : ℤ))
    (hz : (25 : ℤ) ∣ z) :
    ∃ a b c : ℕ, a ^ 2 + b ^ 2 + 125 * c ^ 2 = N := by
  have h5z : (5 : ℤ) ∣ z := dvd_trans (by norm_num) hz
  have hex : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 125 * c ^ 2 = (N : ℤ) := by
    rcases choose_sign hn h5z with h | h
    · exact integer_form hn hz h.1 h.2
    · apply integer_form (x := x) (y := -y) (z := z) (N := N)
      · simpa using hn
      · exact hz
      · simpa [sub_eq_add_neg] using h.1
      · simpa using h.2
  obtain ⟨a, b, c, habc⟩ := hex
  refine ⟨a.natAbs, b.natAbs, c.natAbs, ?_⟩
  have hh : ((a.natAbs : ℕ) : ℤ) ^ 2 + ((b.natAbs : ℕ) : ℤ) ^ 2 +
      125 * ((c.natAbs : ℕ) : ℤ) ^ 2 = (N : ℤ) := by
    simpa only [Int.natCast_natAbs, sq_abs] using habc
  exact_mod_cast hh

lemma arrange_mod_five {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = 5 * N)
    (hprim : ¬ ((5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y ∧ (5 : ℤ) ∣ z)) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 5 * N ∧
      ¬ (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ c := by
  have hh : (x : ZMod 5) ^ 2 + (y : ZMod 5) ^ 2 + (z : ZMod 5) ^ 2 = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 5)) hn
    push_cast at h
    simpa only [show (5 : ZMod 5) = 0 from rfl, zero_mul] using h
  have tab : ∀ a b c : ZMod 5, a ^ 2 + b ^ 2 + c ^ 2 = 0 →
      (a = 0 ∧ b = 0 ∧ c = 0) ∨
      (a ≠ 0 ∧ c = 0) ∨ (a ≠ 0 ∧ b = 0) ∨
      (b ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ a = 0) ∨
      (c ≠ 0 ∧ b = 0) ∨ (c ≠ 0 ∧ a = 0) := by decide
  have zero (a : ℤ) (h : (a : ZMod 5) = 0) : (5 : ℤ) ∣ a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp h
  have nonzero (a : ℤ) (h : (a : ZMod 5) ≠ 0) : ¬ (5 : ℤ) ∣ a := by
    intro ha
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mpr ha)
  rcases tab x y z hh with h | h | h | h | h | h | h
  · exact (hprim ⟨zero x h.1, zero y h.2.1, zero z h.2.2⟩).elim
  · exact ⟨x, y, z, hn, nonzero x h.1, zero z h.2⟩
  · exact ⟨x, z, y, by nlinarith [hn], nonzero x h.1, zero y h.2⟩
  · exact ⟨y, x, z, by nlinarith [hn], nonzero y h.1, zero z h.2⟩
  · exact ⟨y, z, x, by nlinarith [hn], nonzero y h.1, zero x h.2⟩
  · exact ⟨z, x, y, by nlinarith [hn], nonzero z h.1, zero y h.2⟩
  · exact ⟨z, y, x, by nlinarith [hn], nonzero z h.1, zero x h.2⟩

lemma middle_unit {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = N) (hN : ¬ (5 : ℤ) ∣ N) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = N ∧ ¬ (5 : ℤ) ∣ b := by
  by_cases hy : (5 : ℤ) ∣ y
  · by_cases hz : (5 : ℤ) ∣ z
    · have hx : ¬ (5 : ℤ) ∣ x := by
        intro hx
        apply hN
        rw [← hn]
        exact dvd_add (dvd_add (dvd_pow hx (by decide : 2 ≠ 0))
          (dvd_pow hy (by decide : 2 ≠ 0))) (dvd_pow hz (by decide : 2 ≠ 0))
      exact ⟨y, x, z, by nlinarith [hn], hx⟩
    · exact ⟨x, z, y, by nlinarith [hn], hz⟩
  · exact ⟨x, y, z, hn, hy⟩

lemma sign_for_lift {y z : ℤ} (hy : ¬ (5 : ℤ) ∣ y) :
    ¬ (5 : ℤ) ∣ 2 * y + z ∨ ¬ (5 : ℤ) ∣ 2 * y - z := by
  by_cases h : (5 : ℤ) ∣ 2 * y + z
  · right
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := h
    apply hy
    refine ⟨y - a - b, ?_⟩
    omega
  · exact Or.inl h

lemma lift_five {x y z N : ℤ}
    (hn : x ^ 2 + y ^ 2 + z ^ 2 = N)
    (hy : ¬ (5 : ℤ) ∣ 2 * y + z) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 25 * N ∧
      ¬ (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ c := by
  refine ⟨-3 * y - 4 * z, 4 * y - 3 * z, 5 * x, ?_, ?_, dvd_mul_right 5 x⟩
  · nlinarith [hn]
  · rintro ⟨t, ht⟩
    apply hy
    refine ⟨t + y + z, ?_⟩
    omega

lemma three_squares_three_mod_eight
    (L : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)
    (n : ℕ) (hn : n % 8 = 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  apply L n
  intro a b he
  cases a with
  | zero =>
      simp only [pow_zero, one_mul] at he
      omega
  | succ a =>
      rw [pow_succ, Nat.mul_right_comm] at he
      omega

lemma primitiveInitial
    (L : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)
    {s : ℕ} (hs : Squarefree s) (hs8 : s % 8 = 7) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 5 * (s : ℤ) ∧
      ¬ (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ z := by
  by_cases hs5 : 5 ∣ s
  · obtain ⟨m, hm⟩ := hs5
    have hm8 : m % 8 = 3 := by omega
    have hm5 : ¬ (5 : ℤ) ∣ (m : ℤ) := by
      intro h
      have hnat : 5 ∣ m := by exact_mod_cast h
      obtain ⟨t, ht⟩ := hnat
      apply (Nat.squarefree_iff_prime_squarefree.mp hs) 5 (by decide)
      refine ⟨t, ?_⟩
      rw [hm, ht]
      ring
    obtain ⟨a, b, c, habc⟩ := three_squares_three_mod_eight L m hm8
    have hi : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (m : ℤ) := by
      exact_mod_cast habc
    obtain ⟨x, y, z, hxyz, hy⟩ := middle_unit hi hm5
    have hh : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 25 * (m : ℤ) ∧
        ¬ (5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ c := by
      rcases sign_for_lift (z := z) hy with h | h
      · exact lift_five hxyz h
      · apply lift_five (x := x) (y := y) (z := -z)
        · simpa using hxyz
        · simpa [sub_eq_add_neg] using h
    obtain ⟨x, y, z, hn, hx, hz⟩ := hh
    refine ⟨x, y, z, ?_, hx, hz⟩
    rw [hm]
    push_cast
    nlinarith [hn]
  · obtain ⟨a, b, c, habc⟩ := three_squares_three_mod_eight L (5 * s) (by omega)
    have hi : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 5 * (s : ℤ) := by
      exact_mod_cast habc
    apply arrange_mod_five hi
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hd : (5 : ℤ) ∣ (s : ℤ) := by
      refine ⟨x ^ 2 + y ^ 2 + z ^ 2, ?_⟩
      rw [hx, hy, hz] at hi
      nlinarith [hi]
    apply hs5
    exact_mod_cast hd

end H3Conversion


/-! A prime-power quaternion with a nonzero unipotent reduction modulo five. -/

namespace H3Construction

lemma quaternion_data
    (L : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)
    (P : ℕ) (hP : 10 < P) (hodd : P % 2 = 1) (hfive : ¬ 5 ∣ P) :
    ∃ b c d : ℤ, ((P : ℤ) - 20) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (P : ℤ) ^ 2 ∧
      (5 : ℤ) ∣ b ∧ ¬ (5 : ℤ) ∣ c := by
  let N := 10 * (P - 10)
  have hN : N % 4 = 2 := by dsimp [N]; omega
  have hgood : ∀ a b : ℕ, N ≠ 4 ^ a * (8 * b + 7) := by
    intro a b he
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at he
      omega
    | succ a =>
      rw [pow_succ, Nat.mul_right_comm] at he
      omega
  obtain ⟨u, v, w, huv⟩ := L N hgood
  have he : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 =
      5 * (2 * ((P : ℤ) - 10)) := by
    have hi : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (w : ℤ) ^ 2 = (N : ℤ) := by
      exact_mod_cast huv
    rw [hi]
    dsimp [N]
    rw [Nat.cast_sub (by omega)]
    norm_num
    ring
  have hfivez : ¬ (5 : ℤ) ∣ (P : ℤ) := by
    intro h
    exact hfive (by exact_mod_cast h)
  have hprim : ¬ ((5 : ℤ) ∣ (u : ℤ) ∧ (5 : ℤ) ∣ (v : ℤ) ∧ (5 : ℤ) ∣ (w : ℤ)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    apply hfivez
    rw [ha, hb, hc] at he
    have hlin : 5 * (a ^ 2 + b ^ 2 + c ^ 2) = 2 * (P : ℤ) - 20 := by
      nlinarith [he]
    have hh : (P : ℤ) % 5 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hh
  obtain ⟨a, b, c, habc, ha, hc⟩ := H3Conversion.arrange_mod_five he hprim
  refine ⟨2 * c, 2 * a, 2 * b, ?_, dvd_mul_of_dvd_right hc 2, ?_⟩
  · nlinarith [habc]
  · intro h
    have hmod : (a : ℤ) % 5 = 0 := by
      have hh : (2 * a) % 5 = 0 := Int.emod_eq_zero_of_dvd h
      omega
    exact ha (Int.dvd_of_emod_eq_zero hmod)

end H3Construction


/-! Prime-power square scaling to a sum of three powerful integers.
The three-square theorem is reused from the merged reduction
Erdos1107.erdos_1107.variants.two.R2.H2.R1, under Apache-2.0.
-/

open OMA.R_Erdos1107_erdos_1107_variants_two_R2

namespace H3Construction

lemma representation
    (L : ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n)
    (s p : ℕ) (hs : Squarefree s) (hs8 : s % 8 = 7)
    (hpodd : p % 2 = 1) (hp : p.Prime) :
    ∃ k a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧
      a + b + c = (p ^ k) ^ 2 * s := by
  by_cases hp5 : p = 5
  · subst p
    obtain ⟨x, y, z, hxyz, _, hz⟩ := H3Conversion.primitiveInitial L hs hs8
    have hn : (5 * x) ^ 2 + (5 * y) ^ 2 + (5 * z) ^ 2 = 5 * ((25 * s : ℕ) : ℤ) := by
      push_cast
      nlinarith [hxyz]
    have h25z : (25 : ℤ) ∣ 5 * z := by
      obtain ⟨a, rfl⟩ := hz
      exact ⟨a, by ring⟩
    obtain ⟨a, b, c, habc⟩ := H3Conversion.natural_form hn h25z
    refine ⟨1, a ^ 2, b ^ 2, 125 * c ^ 2, full_sq a, full_sq b,
      by simpa using full_cube_mul_sq 5 c, ?_⟩
    simpa using habc
  · have hple : 3 ≤ p := by have hh := hp.two_le; omega
    have hp3 : 10 < p ^ 3 := by
      have hh := Nat.pow_le_pow_left hple 3
      norm_num at hh
      omega
    have hodd3 : p ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hpodd]
    have hpnot5 : ¬ 5 ∣ p := by
      intro h
      exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp h).symm
    have hp3not5 : ¬ 5 ∣ p ^ 3 := by
      intro h
      exact hpnot5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
    have hp3not5z : ¬ (5 : ℤ) ∣ ((p ^ 3 : ℕ) : ℤ) := by
      intro h
      exact hp3not5 (by exact_mod_cast h)
    obtain ⟨b, c, d, hq, hb, hc⟩ := quaternion_data L (p ^ 3) hp3 hodd3 hp3not5
    obtain ⟨x, y, z, hn, hx, hz⟩ := H3Conversion.primitiveInitial L hs hs8
    let v : ℤ × ℤ × ℤ := (x, y, z)
    let F := PowerfulRotation.step ((p ^ 3 : ℕ) : ℤ) b c d
    let a : ℤ := -4 * (((p ^ 3 : ℕ) : ℤ) ^ 19) * c
    have hxa : ¬ (5 : ℤ) ∣ a * x := by
      letI : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hpz : (((p ^ 3 : ℕ) : ℤ) : ZMod 5) ≠ 0 := by
        intro h
        exact hp3not5z ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h)
      push_cast at hpz
      have hcz : (c : ZMod 5) ≠ 0 := by
        intro h
        exact hc ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h)
      have hxz : (x : ZMod 5) ≠ 0 := by
        intro h
        exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h)
      intro h
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * x) 5).mpr h
      have hnz : ((a * x : ℤ) : ZMod 5) ≠ 0 := by
        dsimp [a]
        push_cast
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ hpz)) hcz) hxz
      exact hnz hzero
    obtain ⟨j, hj, hdiv⟩ := H3Adjustment.adjust F
      (fun w : ℤ × ℤ × ℤ => w.1) (fun w => w.2.2) a
      (PowerfulRotation.step_x_congruence _ b c d hp3not5z)
      (PowerfulRotation.step_z_congruence _ b c d hp3not5z hb) v hz hxa
    have hnorm := H3Adjustment.iterate_norm F PowerfulRotation.norm
      (((p ^ 3 : ℕ) : ℤ) ^ 40)
      (PowerfulRotation.norm_step _ b c d hq) v j
    have hv : PowerfulRotation.norm v = 5 * (s : ℤ) := hn
    rw [hv] at hnorm
    have hpow : ((((p ^ 3 : ℕ) : ℤ) ^ 40) ^ j) = ((p : ℤ) ^ (60 * j)) ^ 2 := by
      push_cast
      simp only [← pow_mul]
      congr 1
      omega
    rw [hpow] at hnorm
    let w := F^[j] v
    have hw : w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 =
        5 * (((p ^ (60 * j)) ^ 2 * s : ℕ) : ℤ) := by
      dsimp [w, PowerfulRotation.norm] at hnorm ⊢
      push_cast
      nlinarith [hnorm]
    obtain ⟨A, B, C, hABC⟩ := H3Conversion.natural_form hw hdiv
    exact ⟨60 * j, A ^ 2, B ^ 2, 125 * C ^ 2, full_sq A, full_sq B,
      by simpa using full_cube_mul_sq 5 C, hABC⟩

end H3Construction

theorem OMA.solution : OMA.R_Erdos1107_erdos_1107_variants_two_R2_H2_R2.H3 := by
  exact H3Construction.representation OMA1107R2H1Legendre.legendre_three_squares
