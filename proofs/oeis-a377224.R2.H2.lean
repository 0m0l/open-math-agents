import OMAReductions.R_oeis_a377224_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/oeis-a377224.R1.H1.lean (via LTS Wiki)
-- oeis-a377224.R1.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

-- Step oeis-a377224.R1.H1: hypothesis H1 of reduction oeis-a377224.R1
-- Credit: @JamesSlash. Legendre's three-square theorem (Ankeny's proof via Dirichlet and Minkowski)
-- is reused unchanged from the merged proof proofs/OeisA241898.conjecture_2.lean by @amurthy04
-- (PR 1166), namespace renamed; only the final wrapper (m = 2 mod 4 gives m mod 8 in {2, 6}) is new.
-- Reused here for oeis-a377224.R2.H2 (with proofs/oeis-a377224.R2.H1.lean); quaternion mod-5 rotation proof by @lettucrisp.

open MeasureTheory

namespace OMAReuse1effd05eOMA377224Legendre


/-- `k` is a sum of three squares. -/
def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k

/-- `n` is a sum of four squares, none of which is `7 ^ 2`. -/
def Good (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, a ≠ 7 ∧ b ≠ 7 ∧ c ≠ 7 ∧ d ≠ 7 ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → S3 m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → S3 k := by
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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : S3 m := by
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : S3 m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb


end OMAReuse1effd05eOMA377224Legendre

namespace OMA_A377224_Nonsquarefree

private lemma exists_three_sq_of_mod_four (k : ℕ) (hk : k % 4 = 1 ∨ k % 4 = 2) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (k : ℤ) := by
  obtain ⟨x, y, z, h⟩ := OMAReuse1effd05eOMA377224Legendre.three_squares_of_squarefree
    OMAReuse1effd05eOMA377224Legendre.three_squares_squarefree k (by omega)
  exact ⟨x, y, z, by exact_mod_cast h⟩

private def qRow (a b c d : ℤ) : Fin 3 → ℤ × ℤ × ℤ
  | 0 => (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c))
  | 1 => (2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b))
  | 2 => (2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2)

private def qRot (a b c d x y z : ℤ) : ℤ × ℤ × ℤ :=
  let r0 := qRow a b c d 0
  let r1 := qRow a b c d 1
  let r2 := qRow a b c d 2
  (r0.1 * x + r0.2.1 * y + r0.2.2 * z,
   r1.1 * x + r1.2.1 * y + r1.2.2 * z,
   r2.1 * x + r2.2.1 * y + r2.2.2 * z)

private lemma qRot_sq_sum (a b c d x y z : ℤ) :
    let R := qRot a b c d x y z
    R.1 ^ 2 + R.2.1 ^ 2 + R.2.2 ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  dsimp [qRot, qRow]
  ring

private lemma qRot_coord_dvd_five (a b c d x y z : ℤ) (i : Fin 3)
    (hdiv : let r := qRow a b c d i; (5 : ℤ) ∣ r.1 * x + r.2.1 * y + r.2.2 * z) :
    ∃ k u v : ℤ, 25 * k ^ 2 + u ^ 2 + v ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hsq := qRot_sq_sum a b c d x y z
  rcases hdiv with ⟨k, hk⟩
  fin_cases i
  · refine ⟨k, (qRot a b c d x y z).2.1, (qRot a b c d x y z).2.2, ?_⟩
    have hk' : (qRot a b c d x y z).1 = 5 * k := hk
    rw [← hsq, hk']
    ring
  · refine ⟨k, (qRot a b c d x y z).1, (qRot a b c d x y z).2.2, ?_⟩
    have hk' : (qRot a b c d x y z).2.1 = 5 * k := hk
    rw [← hsq, hk']
    ring
  · refine ⟨k, (qRot a b c d x y z).1, (qRot a b c d x y z).2.1, ?_⟩
    have hk' : (qRot a b c d x y z).2.2 = 5 * k := hk
    rw [← hsq, hk']
    ring

private def Good5 (a b c d : ℤ) : Prop :=
  ∃ (i : Fin 3) (e₁ e₂ e₃ : ℤ),
    (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧ (e₃ = 1 ∨ e₃ = -1) ∧
    let r := qRow a b c d i
    (e₁ * r.1 + e₂ * r.2.1 + e₃ * r.2.2) % 5 = 0

private def sgnInt (t : Bool) : ℤ := if t then 1 else -1

private def good5Row (a b c d : Fin 5) (i : Fin 3) (e₁ e₂ e₃ : Bool) : Bool :=
  let r := qRow a.val b.val c.val d.val i
  decide ((sgnInt e₁ * r.1 + sgnInt e₂ * r.2.1 + sgnInt e₃ * r.2.2) % 5 = 0)

private def good5Bool (a b c d : Fin 5) : Bool :=
  List.any [0, 1, 2] fun i =>
    List.any [true, false] fun e₁ =>
      List.any [true, false] fun e₂ =>
        List.any [true, false] fun e₃ =>
          good5Row a b c d i e₁ e₂ e₃

private lemma good5Bool_spec : ∀ a b c d : Fin 5,
    let s := (a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2) % 5
    ((s = 2 ∧ (d.val = 2 ∨ d.val = 3)) ∨
     (s = 3 ∧ (d.val = 1 ∨ d.val = 4)) ∨
     (s = 1 ∧ (d.val = 1 ∨ d.val = 4) ∧ ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0)) ∨
     (s = 4 ∧ (d.val = 2 ∨ d.val = 3) ∧ ¬(a.val = 0 ∧ b.val = 0 ∧ c.val = 0))) →
    good5Bool a b c d = true := by
  decide +kernel

private lemma good5_of_bool (A B C D : ℤ)
    (hb : good5Bool
      ⟨(A % 5).toNat, by omega⟩
      ⟨(B % 5).toNat, by omega⟩
      ⟨(C % 5).toNat, by omega⟩
      ⟨(D % 5).toNat, by omega⟩ = true) :
    Good5 A B C D := by
  set a : Fin 5 := ⟨(A % 5).toNat, by omega⟩
  set b : Fin 5 := ⟨(B % 5).toNat, by omega⟩
  set c : Fin 5 := ⟨(C % 5).toNat, by omega⟩
  set d : Fin 5 := ⟨(D % 5).toNat, by omega⟩
  have haM : (a.val : ℤ) = A % 5 := by dsimp [a]; omega
  have hbM : (b.val : ℤ) = B % 5 := by dsimp [b]; omega
  have hcM : (c.val : ℤ) = C % 5 := by dsimp [c]; omega
  have hdM : (d.val : ℤ) = D % 5 := by dsimp [d]; omega
  have haZ : ((a.val : ℤ) : ZMod 5) = (A : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  have hbZ : ((b.val : ℤ) : ZMod 5) = (B : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  have hcZ : ((c.val : ℤ) : ZMod 5) = (C : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  have hdZ : ((d.val : ℤ) : ZMod 5) = (D : ZMod 5) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
    omega
  simp only [good5Bool, List.any_eq_true, good5Row, decide_eq_true_eq] at hb
  rcases hb with ⟨i, -, e₁, -, e₂, -, e₃, -, hzero⟩
  have hs1 : sgnInt e₁ = 1 ∨ sgnInt e₁ = -1 := by cases e₁ <;> simp [sgnInt]
  have hs2 : sgnInt e₂ = 1 ∨ sgnInt e₂ = -1 := by cases e₂ <;> simp [sgnInt]
  have hs3 : sgnInt e₃ = 1 ∨ sgnInt e₃ = -1 := by cases e₃ <;> simp [sgnInt]
  refine ⟨i, sgnInt e₁, sgnInt e₂, sgnInt e₃, hs1, hs2, hs3, ?_⟩
  rw [← Int.dvd_iff_emod_eq_zero]
  change ((5 : ℕ) : ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hzeroZ : (((sgnInt e₁ * (qRow a.val b.val c.val d.val i).1 +
      sgnInt e₂ * (qRow a.val b.val c.val d.val i).2.1 +
      sgnInt e₃ * (qRow a.val b.val c.val d.val i).2.2 : ℤ)) : ZMod 5) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (5 : ℤ) ∣ _
    rw [Int.dvd_iff_emod_eq_zero]
    exact hzero
  rw [← hzeroZ]
  push_cast at haZ hbZ hcZ hdZ
  fin_cases i <;>
  · simp only [qRow]
    push_cast
    simp only [haZ, hbZ, hcZ, hdZ]

private lemma good5_of_cond (A B C D : ℤ) (p : ℕ) (hsum : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = (p : ℤ))
    (hcond :
      (p % 5 = 2 ∧ (D % 5 = 2 ∨ D % 5 = 3)) ∨
      (p % 5 = 3 ∧ (D % 5 = 1 ∨ D % 5 = 4)) ∨
      (p % 5 = 1 ∧ (D % 5 = 1 ∨ D % 5 = 4) ∧ ¬(A % 5 = 0 ∧ B % 5 = 0 ∧ C % 5 = 0)) ∨
      (p % 5 = 4 ∧ (D % 5 = 2 ∨ D % 5 = 3) ∧ ¬(A % 5 = 0 ∧ B % 5 = 0 ∧ C % 5 = 0))) :
    Good5 A B C D := by
  apply good5_of_bool
  apply good5Bool_spec
  set a : Fin 5 := ⟨(A % 5).toNat, by omega⟩
  set b : Fin 5 := ⟨(B % 5).toNat, by omega⟩
  set c : Fin 5 := ⟨(C % 5).toNat, by omega⟩
  set d : Fin 5 := ⟨(D % 5).toNat, by omega⟩
  have ha : (a.val : ℤ) = A % 5 := by dsimp [a]; omega
  have hb : (b.val : ℤ) = B % 5 := by dsimp [b]; omega
  have hc : (c.val : ℤ) = C % 5 := by dsimp [c]; omega
  have hd : (d.val : ℤ) = D % 5 := by dsimp [d]; omega
  have hs : (a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2) % 5 = p % 5 := by
    have hZ : (((a.val ^ 2 + b.val ^ 2 + c.val ^ 2 + d.val ^ 2 : ℕ) : ℤ) % 5) =
        ((A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) % 5) := by
      push_cast
      rw [ha, hb, hc, hd]
      simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]
    rw [hsum] at hZ
    omega
  rw [hs]
  rcases hcond with ⟨hp, hd'⟩ | ⟨hp, hd'⟩ | ⟨hp, hd', hnz⟩ | ⟨hp, hd', hnz⟩
  · left; omega
  · right; left; omega
  · right; right; left
    refine ⟨by omega, by omega, fun ⟨h1, h2, h3⟩ => hnz ⟨by omega, by omega, by omega⟩⟩
  · right; right; right
    refine ⟨by omega, by omega, fun ⟨h1, h2, h3⟩ => hnz ⟨by omega, by omega, by omega⟩⟩

private lemma good5_of_four_sq_sum (p d : ℕ) (hd_lt : d ^ 2 < p)
    (h4 : (p - d ^ 2) % 4 = 1 ∨ (p - d ^ 2) % 4 = 2)
    (hcond :
      (p % 5 = 2 ∧ (d % 5 = 2 ∨ d % 5 = 3)) ∨
      (p % 5 = 3 ∧ (d % 5 = 1 ∨ d % 5 = 4)) ∨
      (p % 5 = 1 ∧ (d % 5 = 1 ∨ d % 5 = 4) ∧ (p - d ^ 2) % 25 ≠ 0) ∨
      (p % 5 = 4 ∧ (d % 5 = 2 ∨ d % 5 = 3) ∧ (p - d ^ 2) % 25 ≠ 0)) :
    ∃ a b c d' : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d' ^ 2 = (p : ℤ) ∧ Good5 a b c d' := by
  obtain ⟨a, b, c, habc⟩ := exists_three_sq_of_mod_four (p - d ^ 2) h4
  have hcast : ((p - d ^ 2 : ℕ) : ℤ) = (p : ℤ) - (d : ℤ) ^ 2 := by
    rw [Nat.cast_sub hd_lt.le]
    push_cast
    ring
  have hsum : a ^ 2 + b ^ 2 + c ^ 2 + (d : ℤ) ^ 2 = (p : ℤ) := by
    rw [habc, hcast]
    ring
  have hnz : (p - d ^ 2) % 25 ≠ 0 → ¬(a % 5 = 0 ∧ b % 5 = 0 ∧ c % 5 = 0) := by
    intro h25 ⟨ha0, hb0, hc0⟩
    have hq : ∃ a' b' c' : ℤ, a = 5 * a' ∧ b = 5 * b' ∧ c = 5 * c' :=
      ⟨a / 5, b / 5, c / 5, by omega, by omega, by omega⟩
    rcases hq with ⟨a', b', c', rfl, rfl, rfl⟩
    have hdvd : (5 * a') ^ 2 + (5 * b') ^ 2 + (5 * c') ^ 2 =
        25 * (a' ^ 2 + b' ^ 2 + c' ^ 2) := by ring
    rw [habc] at hdvd
    omega
  refine ⟨a, b, c, (d : ℤ), hsum, good5_of_cond a b c (d : ℤ) p hsum ?_⟩
  rcases hcond with ⟨hp, hd'⟩ | ⟨hp, hd'⟩ | ⟨hp, hd', h25⟩ | ⟨hp, hd', h25⟩
  · left; exact ⟨hp, by omega⟩
  · right; left; exact ⟨hp, by omega⟩
  · right; right; left; exact ⟨hp, by omega, hnz h25⟩
  · right; right; right; exact ⟨hp, by omega, hnz h25⟩

private lemma prime_mod_five {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) :
    p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
  have hnd : ¬ 5 ∣ p := fun h => by
    rcases (Nat.dvd_prime hp).mp h with h1 | h1
    · omega
    · exact hp5 h1.symm
  have hmod : p % 5 ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  omega

private lemma exists_good_four_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) ∧ Good5 a b c d := by
  by_cases h3 : p = 3
  · subst h3
    refine ⟨1, 1, 1, 0, by norm_num, 0, 1, 1, 1, ?_⟩
    norm_num [qRow]
  by_cases h7 : p = 7
  · subst h7
    refine ⟨2, 1, 1, 1, by norm_num, 0, 1, 1, -1, ?_⟩
    norm_num [qRow]
  by_cases h13 : p = 13
  · subst h13
    refine ⟨2, 2, 2, 1, by norm_num, 0, 1, 1, -1, ?_⟩
    norm_num [qRow]
  by_cases h29 : p = 29
  · subst h29
    refine ⟨4, 3, 2, 0, by norm_num, 0, 1, -1, 1, ?_⟩
    norm_num [qRow]
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hp5m : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := prime_mod_five hp hp5
  rcases hp5m with h5 | h5 | h5 | h5 <;> rcases hp4 with h4 | h4
  · -- p % 5 = 1, p % 4 = 1
    have h21 : ¬ Nat.Prime 21 := by norm_num
    have hp_ne1 : p ≠ 1 := hp.ne_one
    have hp_ne21 : p ≠ 21 := fun h => h21 (h ▸ hp)
    have hge : 41 ≤ p := by omega
    by_cases h25 : (p - 16) % 25 ≠ 0
    · exact good5_of_four_sq_sum p 4 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, h25⟩)))
    · exact good5_of_four_sq_sum p 6 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, by omega⟩)))
  · -- p % 5 = 1, p % 4 = 3
    by_cases h25 : (p - 1) % 25 ≠ 0
    · have hge : 11 ≤ p := by omega
      exact good5_of_four_sq_sum p 1 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, h25⟩)))
    · have h51 : ¬ Nat.Prime 51 := by norm_num
      have hp_ne51 : p ≠ 51 := fun h => h51 (h ▸ hp)
      have hge : 151 ≤ p := by omega
      exact good5_of_four_sq_sum p 9 (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨h5, by decide, by omega⟩)))
  · -- p % 5 = 2, p % 4 = 1
    have hge : 17 ≤ p := by omega
    exact good5_of_four_sq_sum p 2 (by omega) (by omega) (Or.inl ⟨h5, by decide⟩)
  · -- p % 5 = 2, p % 4 = 3
    have hge : 27 ≤ p := by omega
    exact good5_of_four_sq_sum p 3 (by omega) (by omega) (Or.inl ⟨h5, by decide⟩)
  · -- p % 5 = 3, p % 4 = 1
    have hge : 33 ≤ p := by omega
    exact good5_of_four_sq_sum p 4 (by omega) (by omega) (Or.inr (Or.inl ⟨h5, by decide⟩))
  · -- p % 5 = 3, p % 4 = 3
    have hge : 23 ≤ p := by omega
    exact good5_of_four_sq_sum p 1 (by omega) (by omega) (Or.inr (Or.inl ⟨h5, by decide⟩))
  · -- p % 5 = 4, p % 4 = 1
    have h9 : ¬ Nat.Prime 9 := by norm_num
    have hp_ne9 : p ≠ 9 := fun h => h9 (h ▸ hp)
    by_cases h25 : (p - 4) % 25 ≠ 0
    · have hge : 29 ≤ p := by omega
      exact good5_of_four_sq_sum p 2 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, h25⟩)))
    · have hge : 129 ≤ p := by omega
      exact good5_of_four_sq_sum p 8 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, by omega⟩)))
  · -- p % 5 = 4, p % 4 = 3
    by_cases h25 : (p - 9) % 25 ≠ 0
    · have hge : 19 ≤ p := by omega
      exact good5_of_four_sq_sum p 3 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, h25⟩)))
    · have hge : 59 ≤ p := by omega
      exact good5_of_four_sq_sum p 7 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨h5, by decide, by omega⟩)))

private lemma sq_mod_five_cases {x y z : ℤ}
    (hx : x % 5 ≠ 0) (hy : y % 5 ≠ 0) (hz : z % 5 ≠ 0) :
    ((x ^ 2 + y ^ 2 + z ^ 2) % 5 = 2 →
      (x % 5 = 2 ∨ (-x) % 5 = 2) ∧ (y % 5 = 2 ∨ (-y) % 5 = 2) ∧ (z % 5 = 2 ∨ (-z) % 5 = 2)) ∧
    ((x ^ 2 + y ^ 2 + z ^ 2) % 5 = 3 →
      (x % 5 = 1 ∨ (-x) % 5 = 1) ∧ (y % 5 = 1 ∨ (-y) % 5 = 1) ∧ (z % 5 = 1 ∨ (-z) % 5 = 1)) := by
  have sq_mod (t : ℤ) : t ^ 2 % 5 = (t % 5) ^ 2 % 5 := by
    rw [sq, sq, Int.mul_emod]
  have sq14 (t : ℤ) (ht : t % 5 ≠ 0) : t ^ 2 % 5 = 1 ∨ t ^ 2 % 5 = 4 := by
    have hm : t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases hm with h | h | h | h <;> rw [sq_mod t, h] <;> norm_num
  have hsum : (x ^ 2 + y ^ 2 + z ^ 2) % 5 = (x ^ 2 % 5 + y ^ 2 % 5 + z ^ 2 % 5) % 5 := by
    simp only [Int.add_emod, Int.emod_emod]
  have f4 (t : ℤ) (h : t ^ 2 % 5 = 4) : t % 5 = 2 ∨ (-t) % 5 = 2 := by
    have hm : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases hm with h' | h' | h' | h' | h'
    · rw [sq_mod t, h'] at h; norm_num at h
    · rw [sq_mod t, h'] at h; norm_num at h
    · left; exact h'
    · right; omega
    · rw [sq_mod t, h'] at h; norm_num at h
  have f1 (t : ℤ) (h : t ^ 2 % 5 = 1) : t % 5 = 1 ∨ (-t) % 5 = 1 := by
    have hm : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
    rcases hm with h' | h' | h' | h' | h'
    · rw [sq_mod t, h'] at h; norm_num at h
    · left; exact h'
    · rw [sq_mod t, h'] at h; norm_num at h
    · rw [sq_mod t, h'] at h; norm_num at h
    · right; omega
  have hx14 := sq14 x hx
  have hy14 := sq14 y hy
  have hz14 := sq14 z hz
  constructor
  · intro h2
    exact ⟨f4 x (by omega), f4 y (by omega), f4 z (by omega)⟩
  · intro h3
    exact ⟨f1 x (by omega), f1 y (by omega), f1 z (by omega)⟩

private lemma pick_signed_mod5 (t r e : ℤ) (htr : t % 5 = r ∨ (-t) % 5 = r)
    (_hr : r = 1 ∨ r = 2) (he : e = 1 ∨ e = -1) :
    ∃ t' : ℤ, t' ^ 2 = t ^ 2 ∧ (t' : ZMod 5) = (e : ZMod 5) * (r : ZMod 5) := by
  rcases he with rfl | rfl
  · rcases htr with h | h
    · refine ⟨t, rfl, ?_⟩
      have heq : ((1 : ℤ) : ZMod 5) * (r : ZMod 5) = (r : ZMod 5) := by simp
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega
    · refine ⟨-t, by ring, ?_⟩
      have heq : ((1 : ℤ) : ZMod 5) * (r : ZMod 5) = (r : ZMod 5) := by simp
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega
  · rcases htr with h | h
    · refine ⟨-t, by ring, ?_⟩
      have heq : ((-1 : ℤ) : ZMod 5) * (r : ZMod 5) = ((-r : ℤ) : ZMod 5) := by
        push_cast; ring
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega
    · refine ⟨t, rfl, ?_⟩
      have heq : ((-1 : ℤ) : ZMod 5) * (r : ZMod 5) = ((-r : ℤ) : ZMod 5) := by
        push_cast; ring
      rw [heq, ZMod.intCast_eq_intCast_iff_dvd_sub, Int.dvd_iff_emod_eq_zero]
      omega

theorem nonsquarefree_rep (n : ℕ) (hnsf : ¬ Squarefree (20 * n + 2)) :
    ∃ k y z : ℤ, 25 * k ^ 2 + y ^ 2 + z ^ 2 = 20 * (n : ℤ) + 2 := by
  rw [Squarefree] at hnsf
  push Not at hnsf
  obtain ⟨x, hxsq, hxnu⟩ := hnsf
  have hx0 : x ≠ 0 := by
    intro h0
    subst h0
    simp at hxsq
  have hx1 : x ≠ 1 := by
    rwa [Nat.isUnit_iff] at hxnu
  set p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx1
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hp2dvd : p ^ 2 ∣ 20 * n + 2 := by
    rw [sq]
    exact dvd_trans (mul_dvd_mul hpx hpx) hxsq
  rcases hp2dvd with ⟨m₀, hm0_eq⟩
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hm0_eq
    omega
  have hp5 : p ≠ 5 := by
    intro h5
    rw [h5] at hm0_eq
    omega
  have hm0_4 : m₀ % 4 = 1 ∨ m₀ % 4 = 2 := by
    have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hp2_mod4 : p ^ 2 % 4 = 1 := by
      have hq : ∃ q : ℕ, p = 2 * q + 1 := ⟨p / 2, by omega⟩
      rcases hq with ⟨q, hq⟩
      have hcalc : p ^ 2 = 4 * (q ^ 2 + q) + 1 := by
        rw [hq]
        ring
      omega
    have hm0_eq4 : (20 * n + 2) % 4 = (p ^ 2 % 4 * (m₀ % 4)) % 4 := by
      rw [hm0_eq, Nat.mul_mod]
    rw [hp2_mod4] at hm0_eq4
    omega
  obtain ⟨x₀, y₀, z₀, hxyz⟩ := exists_three_sq_of_mod_four m₀ hm0_4
  have hprod : (p : ℤ) ^ 2 * (m₀ : ℤ) = 20 * (n : ℤ) + 2 := by
    exact_mod_cast hm0_eq.symm
  by_cases hx5 : x₀ % 5 = 0
  · have hq : ∃ k : ℤ, x₀ = 5 * k := ⟨x₀ / 5, by omega⟩
    rcases hq with ⟨k, rfl⟩
    refine ⟨(p : ℤ) * k, (p : ℤ) * y₀, (p : ℤ) * z₀, ?_⟩
    rw [← hprod, ← hxyz]
    ring
  by_cases hy5 : y₀ % 5 = 0
  · have hq : ∃ k : ℤ, y₀ = 5 * k := ⟨y₀ / 5, by omega⟩
    rcases hq with ⟨k, rfl⟩
    refine ⟨(p : ℤ) * k, (p : ℤ) * x₀, (p : ℤ) * z₀, ?_⟩
    rw [← hprod, ← hxyz]
    ring
  by_cases hz5 : z₀ % 5 = 0
  · have hq : ∃ k : ℤ, z₀ = 5 * k := ⟨z₀ / 5, by omega⟩
    rcases hq with ⟨k, rfl⟩
    refine ⟨(p : ℤ) * k, (p : ℤ) * x₀, (p : ℤ) * y₀, ?_⟩
    rw [← hprod, ← hxyz]
    ring
  have hm0_mod5 : m₀ % 5 = 2 ∨ m₀ % 5 = 3 := by
    have hp5m : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := prime_mod_five hp hp5
    have hsq : p ^ 2 % 5 = (p % 5 * (p % 5)) % 5 := by rw [sq, Nat.mul_mod]
    have hp2_mod5 : p ^ 2 % 5 = 1 ∨ p ^ 2 % 5 = 4 := by
      rcases hp5m with h5 | h5 | h5 | h5 <;> rw [hsq, h5] <;> norm_num
    have hmul5 : (20 * n + 2) % 5 = (p ^ 2 % 5 * (m₀ % 5)) % 5 := by
      rw [hm0_eq, Nat.mul_mod]
    rcases hp2_mod5 with hp2m | hp2m <;> rw [hp2m] at hmul5 <;> omega
  have hsq5 := sq_mod_five_cases hx5 hy5 hz5
  have hr_exists : ∃ r : ℤ, (r = 1 ∨ r = 2) ∧
      (x₀ % 5 = r ∨ (-x₀) % 5 = r) ∧ (y₀ % 5 = r ∨ (-y₀) % 5 = r) ∧ (z₀ % 5 = r ∨ (-z₀) % 5 = r) := by
    rcases hm0_mod5 with hm2 | hm3
    · refine ⟨2, Or.inr rfl, hsq5.1 ?_⟩
      omega
    · refine ⟨1, Or.inl rfl, hsq5.2 ?_⟩
      omega
  obtain ⟨r, hr, hxr, hyr, hzr⟩ := hr_exists
  obtain ⟨a, b, c, d, habcd, i, e₁, e₂, e₃, he₁, he₂, he₃, hgood⟩ :=
    exists_good_four_sq p hp hp2 hp5
  obtain ⟨x₁, hx₁sq, hx₁mod⟩ := pick_signed_mod5 x₀ r e₁ hxr hr he₁
  obtain ⟨y₁, hy₁sq, hy₁mod⟩ := pick_signed_mod5 y₀ r e₂ hyr hr he₂
  obtain ⟨z₁, hz₁sq, hz₁mod⟩ := pick_signed_mod5 z₀ r e₃ hzr hr he₃
  have hgoodZ : (((e₁ * (qRow a b c d i).1 + e₂ * (qRow a b c d i).2.1 +
      e₃ * (qRow a b c d i).2.2 : ℤ)) : ZMod 5) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (5 : ℤ) ∣ _
    rw [Int.dvd_iff_emod_eq_zero]
    exact hgood
  have hdvd5 : (5 : ℤ) ∣
      (qRow a b c d i).1 * x₁ + (qRow a b c d i).2.1 * y₁ + (qRow a b c d i).2.2 * z₁ := by
    change ((5 : ℕ) : ℤ) ∣
      (qRow a b c d i).1 * x₁ + (qRow a b c d i).2.1 * y₁ + (qRow a b c d i).2.2 * z₁
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx₁mod, hy₁mod, hz₁mod]
    have hfac : ((qRow a b c d i).1 : ZMod 5) * ((e₁ : ZMod 5) * (r : ZMod 5)) +
        ((qRow a b c d i).2.1 : ZMod 5) * ((e₂ : ZMod 5) * (r : ZMod 5)) +
        ((qRow a b c d i).2.2 : ZMod 5) * ((e₃ : ZMod 5) * (r : ZMod 5)) =
        (r : ZMod 5) * (((e₁ * (qRow a b c d i).1 + e₂ * (qRow a b c d i).2.1 +
          e₃ * (qRow a b c d i).2.2 : ℤ)) : ZMod 5) := by
      push_cast
      ring
    rw [hfac, hgoodZ, mul_zero]
  obtain ⟨k, u, v, hkuv⟩ := qRot_coord_dvd_five a b c d x₁ y₁ z₁ i hdvd5
  refine ⟨k, u, v, ?_⟩
  rw [hkuv, habcd, hx₁sq, hy₁sq, hz₁sq, hxyz, hprod]

end OMA_A377224_Nonsquarefree

theorem OMA.solution : OMA.R_oeis_a377224_R2.H2 := by
  intro n _ hnsf _ _ _ _ _
  exact OMA_A377224_Nonsquarefree.nonsquarefree_rep n hnsf
