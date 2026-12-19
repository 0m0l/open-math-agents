import OMAStatements.S_oeis_a272620
import Mathlib

/-!
# A272620: Sun's ordered four squares

Source: Zhi-Wei Sun, https://oeis.org/A272620, statement by @JeremyDevs.
Credit: @damred.

Here w is signed. The order conditions on x,y,z cannot simply be dropped
by symmetry: a permutation or sign change may destroy the square.
Compare Yu-Chen Sun and Zhi-Wei Sun, https://arxiv.org/abs/1605.03074,
for the related unrestricted signed four-square result.

Background and credits:
* @Lavi246 (desk #563526) described the Hadamard computation, scaling
  by 16 and the remaining sign/ordering obstruction. @asieke (#2406414)
  proposed trying ternary reflections. Neither note gives a proof.
* The three-square theorem below is reused, changing the namespace,
  from @deepqntm, proofs/oeis-a273294.R1.H1.lean, in turn from @ivillar,
  proofs/OeisA280831.conjecture.R1.H1.lean, based on @amurthy04,
  proofs/OeisA241898.conjecture_2.lean.
* @ToshikiShimizu's separate merged finite check oeis-a272620.R1.H1
  covers n up to 10000. This proof and its table are independent of it.

Proof map:
1. Put t = s² > 0 and K = 4n - t². Seek K = a² + b² + c² with
   0 ≤ c ≤ b, b+c ≤ a and b ≥ t. This is called Shape. One choice
   of sign on c makes the inverse Hadamard map integral, and these
   inequalities give exactly the control needed in the four variables.
2. Choose s by n modulo 864 after removing factors of 16. Starting
   with a Legendre representation, reflect across signed (1,1,1)
   planes. For K = 2 mod 3 and K ≥ 83t², a triangle can always be
   flattened. If the other two entries are too small, move the point
   off the pole toward (1,2,2), then if necessary toward (7,4,4).
   For K divisible by 9, with K/9 not 1 mod 3 and K ≥ 27t², a point
   with all entries divisible by 3 makes a shorter argument possible.
3. For each residue, check the large-n hypotheses once and propagate
   by 864. The omitted finite prefixes have 90072 indices in total;
   the compact table supplies ternary witnesses (or direct quadruples)
   checked by exact arithmetic in the kernel. Finally use scaling
   and finiteness of the tuple set to conclude positivity.
-/

/-! ## Legendre's theorem -/

open MeasureTheory

namespace SunLand.Legendre


/-- `k` is a sum of three squares. -/
def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k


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


end SunLand.Legendre

/-! ## Geometry of integral reflections -/

namespace SunLand

/-- We need a *lopsided* ternary point: a long axis dominates
the other two coordinates, but the second coordinate is not tiny. -/
def Shape (t K : ℤ) : Prop :=
  ∃ a b c : ℤ, K = a^2 + b^2 + c^2 ∧ 0 ≤ c ∧ c ≤ b ∧ t ≤ b ∧ b+c ≤ a

def Tiny (t K : ℤ) : Prop :=
  ∃ a b c : ℤ, K = a^2 + b^2 + c^2 ∧ 0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ b < t

variable {t K x y z a b c : ℤ}

lemma normSort (hn : K = x^2 + y^2 + z^2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    ∃ a b c : ℤ, K = a^2 + b^2 + c^2 ∧ 0 ≤ c ∧ c ≤ b ∧ b ≤ a := by
  rcases le_total x y with h|h
  · rcases le_total y z with h₁|h₁
    · exact ⟨z,y,x,by rw [hn]; ring,hx,h,h₁⟩
    · rcases le_total x z with h₂|h₂
      · exact ⟨y,z,x,by rw [hn]; ring,hx,h₂,h₁⟩
      · exact ⟨y,x,z,by rw [hn]; ring,hz,h₂,h⟩
  · rcases le_total y z with h₁|h₁
    · rcases le_total x z with h₂|h₂
      · exact ⟨z,x,y,by rw [hn]; ring,hy,h,h₂⟩
      · exact ⟨x,z,y,by rw [hn]; ring,hy,h₁,h₂⟩
    · exact ⟨x,y,z,hn,hz,h₁,h⟩

lemma ofFlat (hn : K = x^2 + y^2 + z^2) (h : |y|+|z| ≤ x) :
    Shape t K ∨ Tiny t K := by
  have hy := abs_nonneg y
  have hz := abs_nonneg z
  rcases le_total |y| |z| with h'|h'
  · have hK : K = x^2 + |z|^2 + |y|^2 := by rw [sq_abs, sq_abs, hn]; ring
    rcases le_or_gt t |z| with ht|ht
    · exact Or.inl ⟨x,|z|,|y|,hK,hy,h',ht,by omega⟩
    · exact Or.inr ⟨x,|z|,|y|,hK,hy,h',by omega,ht⟩
  · have hK : K = x^2 + |y|^2 + |z|^2 := by rw [sq_abs, sq_abs, hn]
    rcases le_or_gt t |y| with ht|ht
    · exact Or.inl ⟨x,|y|,|z|,hK,hz,h',ht,h⟩
    · exact Or.inr ⟨x,|y|,|z|,hK,hz,h',by omega,ht⟩

lemma ofBig (hn : K = x^2 + y^2 + z^2) (h : |y|+|z| ≤ x) (hy : t ≤ y) :
    Shape t K := by
  have hy' := le_abs_self y
  rcases le_total |y| |z| with h'|h'
  · exact ⟨x,|z|,|y|,by rw [sq_abs,sq_abs,hn]; ring,abs_nonneg _,h',by omega,by omega⟩
  · exact ⟨x,|y|,|z|,by rw [sq_abs,sq_abs,hn],abs_nonneg _,h',by omega,h⟩

/-- Reflect across a plane with normal (−1,1,1). For a triangle
the image is always flat, i.e. its first coordinate dominates. -/
lemma flatTurn (hn : K = x^2 + y^2 + z^2) (hu : x ≤ y+z)
    (hv : y ≤ x+z) (hw : z ≤ x+y) (hd : 3 ∣ y+z-x) :
    ∃ u v w : ℤ, K = u^2 + v^2 + w^2 ∧ |v| + |w| ≤ u ∧ 3*v = y+2*x-2*z := by
  obtain ⟨r,hr⟩ := hd
  refine ⟨x+2*r,y-2*r,z-2*r,?_,?_,by omega⟩
  · rw [hn]; linear_combination 4*r*hr
  · rw [abs_eq_max_neg,abs_eq_max_neg]; omega

lemma getShape (hn : K = x^2 + y^2 + z^2) (hu : x ≤ y+z)
    (hv : y ≤ x+z) (hw : z ≤ x+y) (hd : 3 ∣ y+z-x) (hg : 3*t ≤ y+2*x-2*z) :
    Shape t K := by
  obtain ⟨u,v,w,hk,hh,he⟩ := flatTurn hn hu hv hw hd
  exact ofBig hk hh (by omega)

lemma sqMod3 (x : ℤ) :
    (3 ∣ x ∧ x^2 % 3 = 0) ∨ (¬ 3 ∣ x ∧ x^2 % 3 = 1) := by
  rw [sq, Int.mul_emod]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h|h|h <;> rw [h] <;> omega

lemma splitTurn (hn : K = x^2 + y^2 + z^2) (hm : K % 3 = 2) :
    3 ∣ y+z-x ∨ 3 ∣ x+z-y ∨ 3 ∣ x+y-z := by
  rw [hn, Int.add_emod, Int.add_emod (x^2) (y^2), sq, sq, sq,
    Int.mul_emod x, Int.mul_emod y, Int.mul_emod z] at hm
  simp only [Int.dvd_iff_emod_eq_zero]
  rw [Int.sub_emod, Int.sub_emod (x+z), Int.sub_emod (x+y),
    Int.add_emod, Int.add_emod x z, Int.add_emod x y]
  have aux : ∀ x y z : Fin 3,
      (((((x.val:ℤ)*x.val)%3+(y.val:ℤ)*y.val%3)%3 + (z.val:ℤ)*z.val%3)%3 = 2) →
        (((y.val:ℤ) + z.val)%3 - x.val)%3 = 0 ∨
        (((x.val:ℤ) + z.val)%3 - y.val)%3 = 0 ∨
        (((x.val:ℤ) + y.val)%3 - z.val)%3 = 0 := by decide
  let red (v : ℤ) : Fin 3 := ⟨(v%3).toNat,by omega⟩
  have he (v : ℤ) : ((red v).val:ℤ) = v%3 := by simp only [red]; omega
  have h := aux (red x) (red y) (red z)
  rw [he,he,he] at h
  exact h hm

lemma dichotomy (hn : K = a^2 + b^2 + c^2) (hm : K % 3 = 2)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) :
    Shape t K ∨ Tiny t K := by
  by_cases h : b+c ≤ a
  · exact ofFlat hn (by rw [abs_of_nonneg hc,abs_of_nonneg (by omega : 0 ≤ b)]; omega)
  rcases splitTurn hn hm with e|e|e
  · obtain ⟨_,_,_,h₁,h₂,_⟩ := flatTurn hn (by omega) (by omega) (by omega) e
    exact ofFlat h₁ h₂
  · obtain ⟨_,_,_,h₁,h₂,_⟩ :=
      flatTurn (x:=b) (y:=a) (z:=c) (by rw [hn]; ring : K = _)
        (by omega) (by omega) (by omega) e
    exact ofFlat h₁ h₂
  · obtain ⟨_,_,_,h₁,h₂,_⟩ :=
      flatTurn (x:=c) (y:=a) (z:=b) (by rw [hn]; ring : K = _)
        (by omega) (by omega) (by omega) e
    exact ofFlat h₁ h₂

end SunLand

namespace SunLand

variable {t K x y z a b c D E F : ℤ}

lemma alongAxis (hn : K = x^2 + y^2 + z^2)
    (hz : 0 ≤ z) (hzx : z ≤ x) (hzy : z ≤ y)
    (hx : t ≤ x) (hy : t ≤ y) (hd : 3 ∣ y+z-x)
    (hg : 3*t ≤ y+2*x-2*z) : Shape t K := by
  by_cases hu : y+z ≤ x
  · exact ⟨x,y,z,hn,hz,hzy,hy,hu⟩
  by_cases hv : x+z ≤ y
  · exact ⟨y,x,z,by rw [hn];ring,hz,hzx,hx,hv⟩
  exact getShape hn (by omega) (by omega) (by omega) hd hg

lemma oblique (hn : K = a^2 + b^2 + c^2) (hm : K % 3 = 2)
    (ht : 0 < t) (ha : b ≤ a) (ha' : c ≤ a) (hb : t ≤ b) (hc : t ≤ c)
    (hg : 3*t ≤ a+2*b-2*c) (hg' : 3*t ≤ a+2*c-2*b) : Shape t K := by
  by_cases hu : b+c ≤ a
  · exact ofBig hn (by rw [abs_of_nonneg (by omega : 0 ≤ b),abs_of_nonneg (by omega : 0 ≤ c)];omega) hb
  rcases splitTurn hn hm with e|e|e
  · exact getShape hn (by omega) (by omega) (by omega) e (by omega)
  · exact getShape (x:=b) (y:=a) (z:=c) (by rw [hn];ring : K = _)
      (by omega) (by omega) (by omega) e hg
  · exact getShape (x:=c) (y:=a) (z:=b) (by rw [hn];ring : K = _)
      (by omega) (by omega) (by omega) e hg'

lemma rotate (hn : K = a^2 + b^2 + c^2) (hd : 3 ∣ a+b+c) :
    ∃ D E F : ℤ, K = D^2 + E^2 + F^2 ∧ 3*D = a-2*b-2*c ∧
      3*E = 2*a-b+2*c ∧ 3*F = 2*a+2*b-c := by
  obtain ⟨r,hr⟩ := hd
  refine ⟨a-2*r,2*r-b,2*r-c,?_,by omega,by omega,by omega⟩
  rw [hn]; linear_combination 4*r*hr

set_option maxHeartbeats 1000000 in
/-- When a point is too near the pole, turn it toward the
(1,2,2)-direction. If the new short coordinate is a multiple of 3,
one further turn takes it near (7,4,4). -/
lemma offPole (hn : K = a^2 + b^2 + c^2) (hm : K % 3 = 2)
    (ht : 0 < t) (ha : 9*t ≤ a) (hb : -t < b) (hb' : b < t)
    (hc : -t < c) (hc' : c < t) (hd : 3 ∣ a+b+c) : Shape t K := by
  obtain ⟨D,E,F,hr,hD,hE,hF⟩ := rotate hn hd
  have hDF : 3 ∣ E+F-D := by rw [show E+F-D = a+b+c by linarith]; exact hd
  have h₁ : 0 ≤ D := by linarith
  have h₂ : D ≤ E := by linarith
  have h₃ : D ≤ F := by linarith
  have h₄ : 3*t ≤ E := by linarith
  have h₅ : 3*t ≤ F := by linarith
  by_cases hi : 3 ∣ F
  · exact alongAxis (x:=E) (y:=F) (z:=D) (by rw [hr]; ring : K = _)
      h₁ h₂ h₃ (by linarith) (by linarith) (by omega) (by linarith)
  by_cases hj : 3 ∣ E
  · exact alongAxis (x:=F) (y:=E) (z:=D) (by rw [hr]; ring : K = _)
      h₁ h₃ h₂ (by linarith) (by linarith) (by omega) (by linarith)
  have h : 3 ∣ D := by
    clear * - hm hr hi hj
    rw [hr, Int.add_emod,Int.add_emod (D^2) (E^2)] at hm
    rcases sqMod3 E with he|he <;> rcases sqMod3 F with hf|hf <;>
      rcases sqMod3 D with hg|hg <;> omega
  obtain ⟨G,H,J,hr',hG,hH,hJ⟩ := rotate hr (by omega)
  exact oblique (a:=-G) (by rw [neg_sq]; exact hr' : K = (-G)^2 + H^2 + J^2)
    hm ht (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end SunLand

/-! ## The two congruence cases -/

namespace SunLand

variable {K t a b c x y z : ℤ}

lemma signs (hn : K = x^2 + y^2 + z^2) (hm : K % 3 ≠ 1) :
    ∃ B C : ℤ, K = x^2 + B^2 + C^2 ∧
      (B = y ∨ B = -y) ∧ (C = z ∨ C = -z) ∧ 3 ∣ x+B+C := by
  rw [hn, Int.add_emod, Int.add_emod (x^2) (y^2), sq, sq, sq,
    Int.mul_emod x, Int.mul_emod y, Int.mul_emod z] at hm
  have aux : ∀ x y z : Fin 3,
      (((((x.val:ℤ)*x.val)%3+(y.val:ℤ)*y.val%3)%3 + (z.val:ℤ)*z.val%3)%3 ≠ 1) →
        3 ∣ (x.val:ℤ)+y.val+z.val ∨ 3 ∣ (x.val:ℤ)-y.val+z.val ∨
        3 ∣ (x.val:ℤ)+y.val-z.val ∨ 3 ∣ (x.val:ℤ)-y.val-z.val := by decide
  let red (v : ℤ) : Fin 3 := ⟨(v%3).toNat,by omega⟩
  have he (v : ℤ) : ((red v).val:ℤ) = v%3 := by simp only [red]; omega
  have h := aux (red x) (red y) (red z)
  rw [he,he,he] at h
  rcases h hm with g|g|g|g
  · exact ⟨y,z,hn,Or.inl rfl,Or.inl rfl,by omega⟩
  · exact ⟨-y,z,by rw [neg_sq]; exact hn,Or.inr rfl,Or.inl rfl,by omega⟩
  · exact ⟨y,-z,by rw [neg_sq]; exact hn,Or.inl rfl,Or.inr rfl,by omega⟩
  · exact ⟨-y,-z,by rw [neg_sq,neg_sq]; exact hn,Or.inr rfl,Or.inr rfl,by omega⟩

lemma splitCase (hn : K = a^2 + b^2 + c^2) (hm : K % 3 = 2)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) (ht : 0 < t)
    (hK : 83*t^2 ≤ K) : Shape t K := by
  rcases dichotomy (t:=t) hn hm hc hb ha with e|⟨x,y,z,hk,hz,hy,hx,h⟩
  · exact e
  have ha' : 9*t ≤ x := by
    by_contra! hs
    nlinarith [sq_lt_sq' (by omega : -t < y) h, sq_lt_sq' (by omega : -t < z) (by omega : z < t),
      sq_lt_sq' (by omega : -(9*t) < x) hs]
  obtain ⟨B,C,hk',hB,hC,hd⟩ := signs hk (by omega)
  exact offPole hk' hm ht ha' (by omega) (by omega) (by omega) (by omega) hd

lemma divisibleCase (hn : K = a^2 + b^2 + c^2) (hc : 0 ≤ c)
    (hb : c ≤ b) (ha : b ≤ a) (hm : 3 ∣ b+c-a) (ht : 0 < t)
    (hy : t ≤ b) (hK : 27*t^2 ≤ K) : Shape t K := by
  have h : 3*t ≤ a := by
    by_contra! hs
    nlinarith [sq_lt_sq' (by omega : -(3*t) < a) hs,
      sq_lt_sq' (by omega : -(3*t) < b) (by omega : b < 3*t),
      sq_lt_sq' (by omega : -(3*t) < c) (by omega : c < 3*t)]
  exact alongAxis hn hc (by omega) hb (by omega) hy hm (by omega)

set_option maxHeartbeats 600000 in
lemma ramifiedCase (hn : K = a^2 + b^2 + c^2) (hm : K % 3 ≠ 1)
    (hc : 0 ≤ c) (hb : c ≤ b) (ha : b ≤ a) (ht : 0 < t)
    (hK : 27*t^2 ≤ 9*K) : Shape t (9*K) := by
  have hn' : 9*K = (3*a)^2 + (3*b)^2 + (3*c)^2 := by rw [hn]; ring
  by_cases h : t ≤ 3*b
  · exact divisibleCase hn' (by omega) (by omega) (by omega) (by omega) ht h hK
  have ha' : 5*t ≤ 3*a := by
    by_contra! hs
    nlinarith [sq_lt_sq' (by omega : -(5*t) < 3*a) hs,
      sq_lt_sq' (by omega : -t < 3*b) (by omega : 3*b < t),
      sq_lt_sq' (by omega : -t < 3*c) (by omega : 3*c < t)]
  obtain ⟨B,C,hk,hB,hC,hd⟩ := signs hn hm
  have h₁ : -t < 3*B ∧ 3*B < t := by omega
  have h₂ : -t < 3*C ∧ 3*C < t := by omega
  obtain ⟨D,E,F,hr,hD,hE,hF⟩ := rotate hk hd
  rcases le_total F E with h'|h'
  · exact divisibleCase (a:=3*E) (b:=3*F) (c:=3*D) (by rw [hr]; ring : 9*K = _)
      (by linarith) (by linarith) (by linarith) (by omega) ht (by linarith) hK
  · exact divisibleCase (a:=3*F) (b:=3*E) (c:=3*D) (by rw [hr]; ring : 9*K = _)
      (by linarith) (by linarith) (by linarith) (by omega) ht (by linarith) hK

end SunLand

/-! ## Recovering ordered four squares -/

namespace SunLand

def Valid (n : ℤ) : Prop :=
  ∃ w x y z s : ℤ, |w| ≤ x ∧ 0 ≤ y ∧ y ≤ x ∧ y ≤ z ∧ z < x+y ∧
    w+x+y-z = s^2 ∧ w^2+x^2+y^2+z^2 = n

variable {n t a b c s : ℤ}

lemma up16 (h : Valid n) : Valid (16*n) := by
  obtain ⟨w,x,y,z,s,hw,hy,hx,hz,hu,hv,hn⟩ := h
  refine ⟨4*w,4*x,4*y,4*z,2*s,?_,by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (by decide : 0 ≤ (4:ℤ))]; omega
  · linear_combination 4*hv
  · linear_combination 16*hn

lemma fourSign (hn : t^2+a^2+b^2+c^2 = 4*n) (hp : n%2 = t%2) :
    ∃ C : ℤ, C^2 = c^2 ∧ (C = c ∨ C = -c) ∧ 4 ∣ t+a+b+C := by
  let r (x : ℤ) : Fin 4 := ⟨(x%4).toNat,by omega⟩
  have he (x : ℤ) : ((r x).val:ℤ) = x%4 := by simp only [r]; omega
  have lift (x : ℤ) : x^2%8 = (x%4)^2%8 := by
    have e : x^2=(x%4)^2 + 8*(x/4*(x-2*(x/4))) := by
      rw [show x%4=x-4*(x/4) by omega]; ring
    omega
  have aux : ∀ T A B C : Fin 4,
      ((T.val:ℤ)^2%8 + (A.val:ℤ)^2%8 + (B.val:ℤ)^2%8 + (C.val:ℤ)^2%8)%8 = 4*T.val%8 →
      4 ∣ (T.val:ℤ)+A.val+B.val+C.val ∨ 4 ∣ (T.val:ℤ)+A.val+B.val-C.val := by decide +kernel
  have H := aux (r t) (r a) (r b) (r c)
  rw [he,he,he,he,←lift,←lift,←lift,←lift] at H
  rcases H (by omega) with h|h
  · exact ⟨c,rfl,Or.inl rfl,by omega⟩
  · exact ⟨-c,neg_sq _,Or.inr rfl,by omega⟩

/-- Inverting the Hadamard transform. The inequalities are why we sought
a lopsided triple and imposed a lower bound on the second coordinate. -/
lemma hadamard (ht : 0 < t) (hs : t = s^2) (hp : n%2 = t%2)
    (h : Shape t (4*n - t^2)) : Valid n := by
  obtain ⟨a,b,c,hn,hc,hb,hy,ha⟩ := h
  obtain ⟨C,hC,hC',hd⟩ := fourSign (n:=n) (t:=t) (a:=a) (b:=b) (c:=c) (by omega) hp
  have hp' (x : ℤ) : x^2%4 = x%2 := by
    have e : x^2=(x%2)^2 + 4*(x/2*(x-x/2)) := by
      rw [show x%2=x-2*(x/2) by omega]; ring
    have hx : x%2=0 ∨ x%2=1 := by omega
    rcases hx with f|f <;> rw [f] at e ⊢ <;> omega
  have hpar : t%2=a%2 ∧ t%2=b%2 ∧ t%2=C%2 := by
    have h₁ := hp' t
    have h₂ := hp' a
    have h₃ := hp' b
    have h₄ := hp' C
    have hsum : 4 ∣ t%2 + a%2 + b%2 + C%2 := by omega
    clear * - hsum
    have hsum' : t%2 + a%2 + b%2 + C%2 = 0 ∨ t%2 + a%2 + b%2 + C%2 = 4 := by omega
    omega
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy'⟩ : 4 ∣ t+a-b-C := by omega
  obtain ⟨w,hw⟩ : 4 ∣ t-a+b-C := by omega
  obtain ⟨z,hz⟩ : 4 ∣ -t+a+b-C := by omega
  refine ⟨w,x,y,z,s,?_,by omega,by omega,by omega,by omega,by omega,?_⟩
  · rw [abs_le]; omega
  have hn' : t^2+a^2+b^2+C^2 = 4*n := by omega
  have H : (4*w)^2+(4*x)^2+(4*y)^2+(4*z)^2 = 16*n := by
    rw [←hw,←hx,←hy',←hz]
    linear_combination 4*hn'
  linarith

end SunLand

/-! ## Lifting one residue class -/

namespace SunLand

def acceptable (m : ℕ) : Prop :=
  m%8 = 1 ∨ m%8 = 2 ∨ m%8 = 3 ∨ m%8 = 5 ∨ m%8 = 6

lemma threeScaled {m : ℕ} (u : ℕ) (h : acceptable m) :
    ∃ a b c : ℤ, ((u*u*m:ℕ):ℤ) = a^2 + b^2 + c^2 ∧ 0 ≤ c ∧ c ≤ b ∧ b ≤ a := by
  obtain ⟨x,y,z,hxyz⟩ :=
    Legendre.three_squares_of_squarefree Legendre.three_squares_squarefree m h
  apply normSort (x:=↑(u*x)) (y:=↑(u*y)) (z:=↑(u*z)) _ (by positivity) (by positivity)
    (by positivity)
  rw [←hxyz]; push_cast; ring

lemma bigLift {n s q u m : ℕ} (hs : 0 < s) (hp : n%2 = (s*s)%2)
    (he : 4*n = s*s*(s*s) + q*(u*u*m)) (hm : acceptable m)
    (hc : (q = 1 ∧ (u*u*m)%3 = 2 ∧ 21*(s*s*(s*s)) ≤ n) ∨
          (q = 9 ∧ (u*u*m)%3 ≠ 1 ∧ 7*(s*s*(s*s)) ≤ n)) :
    Valid n := by
  obtain ⟨a,b,c,hk,hz,hy,hx⟩ := threeScaled u hm
  let t : ℤ := ↑(s*s)
  have ht : 0 < t := by unfold t; positivity
  apply hadamard (t:=t) (s:=(s:ℤ)) ht (by unfold t;push_cast;ring) (by unfold t;omega)
  have he' : 4*(n:ℤ) - t^2 = q * ((u*u*m:ℕ):ℤ) := by
    have hh : 4*(n:ℤ) = t*t + q*((u*u*m:ℕ):ℤ) := by unfold t; exact_mod_cast he
    rw [sq]; omega
  rw [he']
  rcases hc with ⟨rfl,hr,hq⟩ | ⟨rfl,hr,hq⟩
  · rw [Nat.cast_one,one_mul]
    apply splitCase hk (by omega) hz hy hx ht
    have h : 21*(t*t) ≤ (n:ℤ) := by unfold t;exact_mod_cast hq
    rw [Nat.cast_one,one_mul,sq] at he'
    rw [sq]; omega
  · rw [Nat.cast_ofNat]
    apply ramifiedCase hk (by omega) hz hy hx ht
    have h : 7*(t*t) ≤ (n:ℤ) := by unfold t;exact_mod_cast hq
    rw [Nat.cast_ofNat,sq] at he'
    rw [sq]; omega

/-- Check just the first large n in the residue class. The selected
branch, the Legendre hypothesis, and both residue conditions persist
on adding 864. -/
def large (n s q u : ℕ) : Bool :=
  let m := (4*n-s*s*(s*s))/(q*(u*u))
  let d := 3456/(q*(u*u))
  decide (
    (0 < s ∧ n%2 = (s*s)%2) ∧
    (4*n = s*s*(s*s) + q*(u*u*m) ∧ 3456 = q*(u*u*d)) ∧
    (d%8 = 0 ∧ (u*u*d)%3 = 0) ∧
    (m%8 = 1 ∨ m%8 = 2 ∨ m%8 = 3 ∨ m%8 = 5 ∨ m%8 = 6) ∧
    ((q = 1 ∧ (u*u*m)%3 = 2 ∧ 21*(s*s*(s*s)) ≤ n) ∨
     (q = 9 ∧ (u*u*m)%3 ≠ 1 ∧ 7*(s*s*(s*s)) ≤ n)))

lemma largeValid {n s q u : ℕ} (h : large n s q u = true) (j : ℕ) :
    Valid ↑(n + 864*j) := by
  unfold large at h
  extract_lets m d at h
  obtain ⟨⟨hs,hp⟩,⟨he,hd⟩,⟨hd₈,hd₃⟩,hm,hc⟩ := of_decide_eq_true h
  apply bigLift (q:=q) (u:=u) (m:=m+d*j) hs (by omega)
  · rw [Nat.mul_add (u*u), ←Nat.mul_assoc (u*u) d, Nat.mul_add q, ←Nat.mul_assoc q _ j, ←hd]
    omega
  · have h : 8 ∣ d*j := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd₈) _
    unfold acceptable
    omega
  · have h : 3 ∣ u*u*d*j := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hd₃) _
    rw [Nat.mul_add (u*u), ←Nat.mul_assoc (u*u) d]
    omega

end SunLand

/-! ## The finite prefix verifier -/

namespace SunLand

/-- The decoder only guesses a square root. It is the reconstructed
square identity, not any property of this approximation, that is checked. -/
def guess (n : ℕ) : ℕ :=
  let r := 1 <<< (n.log2 / 2 + 1)
  let x := (r + n / r) / 2
  let y := (x + n / x) / 2
  (y + n / y) / 2

def packed (s u n v : ℕ) : Bool :=
  let t := s*s
  let N := (4*n-t*t)/(u*u)
  let A := guess N - v%21
  let B := guess (N-A*A) - v/21
  let C := guess (N-A*A-B*B)
  let a := u*A
  let b := u*B
  let c := u*C
  (c ≤ b) && (b+c ≤ a) && (t ≤ b) && (4*n == t*t+a*a+b*b+c*c)

def direct (n c : ℕ) : Bool :=
  let l := c % 64
  let x := c / 64 % 64
  let y := c / 4096 % 64
  let z := c / 262144 % 64
  let s := c / 16777216 % 16
  (y ≤ x) && (y ≤ z) && (z < x+y) && (l ≤ x) &&
  (l*l + x*x + y*y + z*z == n) &&
  ((l + x + y == z + s*s) || (x + y == l + z + s*s))

def test (s u n c : ℕ) : Bool :=
  if c%1120 = 1119 then direct n (c/1120) else packed s u n (c%1120)

def advance (c : ℕ) : ℕ :=
  if c%1120 = 1119 then c/1120/268435456 else c/1120

def scan (s u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, c => test s u n c && scan s u k (n+864) (advance c)

lemma directSound {n c : ℕ} (h : direct n c = true) : Valid n := by
  unfold direct at h
  extract_lets l x y z s at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hy,hz⟩,hu⟩,hl⟩,hn⟩,hs⟩ := h
  have he : (l:ℤ)^2+(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 = (n:ℤ) := by simp only [sq];exact_mod_cast hn
  have hl' : |(l:ℤ)| ≤ x := by rw [abs_of_nonneg (by omega : (0:ℤ) ≤ l)]; omega
  rcases hs with hp|hp
  · refine ⟨l,x,y,z,s,hl',by omega,by omega,by omega,by omega,?_,he⟩
    rw [sq,←Nat.cast_mul];omega
  · refine ⟨-(l:ℤ),x,y,z,s,by rw [abs_neg];exact hl',
      by omega,by omega,by omega,by omega,?_,by rw [neg_sq];exact he⟩
    rw [sq,←Nat.cast_mul];omega

lemma packedSound {s u n v : ℕ} (hs : 0 < s) (hp : n%2 = s*s%2)
    (h : packed s u n v = true) : Valid n := by
  unfold packed at h
  extract_lets t N A B C a b c at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hc,ha⟩,hb⟩,hn⟩ := h
  apply hadamard (t:=(t:ℤ)) (s:=(s:ℤ)) (by unfold t; positivity)
    (by unfold t;push_cast;ring) (by unfold t;omega)
  refine ⟨a,b,c,?_,by omega,by omega,by omega,by omega⟩
  have he : 4*(n:ℤ) = (t:ℤ)^2 + (a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2 := by
    simp only [sq];exact_mod_cast hn
  omega

lemma testSound {s u n c : ℕ} (hs : 0 < s) (hp : n%2 = s*s%2)
    (h : test s u n c = true) : Valid n := by
  unfold test at h
  split at h
  · exact directSound h
  · exact packedSound hs hp h

lemma scanSound {s u n c k : ℕ} (hs : 0 < s) (hp : n%2 = s*s%2)
    (h : scan s u k n c = true) {j : ℕ} (hj : j < k) : Valid ↑(n+864*j) := by
  induction k generalizing n c j with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    cases j with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using testSound hs hp h.1
    | succ j =>
      rw [show n+864*(j+1) = n+864+864*j by omega]
      exact ih (by omega) h.2 (by omega)

/-- Each block carries its length in its low byte. -/
def span : List ℕ → ℕ
  | [] => 0
  | c :: cs => c%256 + span cs

def blocks (s u : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs => scan s u (c%256) n (c/256) && blocks s u (n+864*(c%256)) cs

lemma blocksSound {s u n : ℕ} {cs : List ℕ} (hs : 0 < s) (hp : n%2 = s*s%2)
    (h : blocks s u n cs = true) {j : ℕ} (hj : j < span cs) : Valid ↑(n+864*j) := by
  induction cs generalizing n j with
  | nil => simp [span] at hj
  | cons c cs ih =>
    rw [blocks, Bool.and_eq_true] at h
    rw [span] at hj
    by_cases hu : j < c%256
    · exact scanSound hs hp h.1 hu
    · rw [show n+864*j = n+864*(c%256)+864*(j-c%256) by omega]
      exact ih (by omega) h.2 (by omega)

end SunLand

namespace SunLand

/-- A row gives s, the factor q (1 or 9), the scale u, a small
fallback square root, and blocks of offsets for the finite prefix. -/
abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ

def row (i : ℕ) (r : Row) : Bool :=
  let (s,q,u,d,cs) := r
  if i%16 = 0 then true else
  (large (i+864*span cs) s q u && decide (0 < d ∧ i%2 = d*d%2)) && blocks d u i cs

def rows : ℕ → List Row → Bool
  | _, [] => true
  | i, r :: rs => row i r && rows (i+1) rs

def Done (i : ℕ) : Prop := i%16 ≠ 0 → ∀ j : ℕ, Valid ↑(i+864*j)

lemma rowSound {i : ℕ} {r : Row} (h : row i r = true) : Done i := by
  obtain ⟨s,q,u,d,cs⟩ := r
  intro hi j
  simp only [row,if_neg hi,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hs,hp⟩,hb⟩ := h
  rcases lt_or_ge j (span cs) with hj|hj
  · exact blocksSound hs hp hb hj
  · rw [show i+864*j=i+864*span cs+864*(j-span cs) by omega]
    exact largeValid hl _

structure Cover (i m : ℕ) : Type where
  ok : ∀ r : ℕ, i ≤ r → r < i+m → Done r

def tabulate (i m : ℕ) (rs : List Row) (h : (rows i rs && (rs.length == m)) = true) :
    Cover i m := by
  rw [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨h,rfl⟩ := h
  constructor
  intro r
  induction rs generalizing i with
  | nil => simp; intro h h'; omega
  | cons x xs ih =>
    intro hr hu
    rw [rows,Bool.and_eq_true] at h
    rw [List.length_cons] at hu
    rcases hr.eq_or_lt with hx|hx
    · subst r;exact rowSound h.1
    · exact ih (i+1) h.2 (by omega) (by omega)

def combine {i m k : ℕ} (a : Cover i m) (b : Cover (i+m) k) : Cover i (m+k) :=
  ⟨fun r hr hu => if h : r < i+m then a.ok r hr h else b.ok r (by omega) (by omega)⟩

lemma allValid (h : Cover 0 864) : ∀ n : ℕ, 0 < n → Valid n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hv : n%16 = 0
    · rw [show (n:ℤ) = 16*↑(n/16) by omega]
      exact up16 (ih (n/16) (by omega) (by omega))
    · have he := h.ok (n%864) (by omega) (by omega) (by omega) (n/864)
      rwa [Nat.mod_add_div] at he

end SunLand

/-! ## Certificates -/

namespace SunLand

/-
Residue table. For n = i+864j the row is (s,q,u,d,blocks):
the large-n square is s² and q=9 signals the ramified case;
the finite prefix uses square d². Blocks carry their length
(mod 256) and base-1120 digits selecting offsets A, B, with
1119 an escape for a direct quadruple. No search or unproved
property of the generator is used by the verification.
-/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part0 : Cover 0 28 := tabulate 0 28 [
(0,1,4,2,[]),
(5,9,1,1,[20869365421650601981009670]),
(6,1,2,2,[2480890364507243765372275608441105843863427313888352007156861396886510692197640335314183911667193020989216]),
(1,1,1,1,[1]),
(20,9,4,4,[81177685780371174155340999416171443614996777389524369599560402269441568038845002498155204316958207361717895515646448075676323778259251187137495737574839462269461458878473236783084751761068396638634928253186099720013989953147926597896622595567261802751994155789520458798593713375279444757988242589451393332660154130429561085605285844337226108113712474621860209008242279002619456200324766900671668883330086768764948762794554367014862033226796522276897761910226102972829614436441578282755902377029144854931774794915389299061858361738167396438639654329460287843828157714313317269529213134437081310148839556091241482244376427053726121876268961048428726975530612494270136693144207324, 3602374128198781104688408700789386475805307259417572788233952645670975327266239687885592433326931651924825315418865959087515248419061077359310714968731390224792115821361018456200825144962819745391004671131166346278841591401476457095085412679042212775716384880639909581136917581075044504930591650094041641609252299626552541263841982789912019963749801014295771695800508358754181336737763038319042870651859417316000845289016477373926346738070378405501490013377756669340727141179538708074973223740773956943306221724489902499152974647658874677025584107638880017377121238817251850226318474525157583745690076515970805340185573346433256136204008084108984148194208171441006562509020, 316376528176317437777431887118228722669678082485113159590229738352325879394572037621086644055906919439344231163198331769078080463455483511591994770686277953145173527134375155040297002314459227425421586872507496795075107188136923846733841615116614968290797970137025514265263079451276714759855114008065854587921753306792509593099660457159266688344627440189113801159839868714734844547016234252273321810977290292246942983292864454621662270156138357089833449901482491807718577131512314898011557426367491527225429472288298632327551237976363617943717559056070784980028790535689582264069845136536475713124236218783319447685462923869463933202688996537480627738924949605639788252, 15683481692105336260239176960556783204903782445396888892410936466768767448867492011397888149898271083874366541713288838964085433963289275771779661887210442917561359292696779084422935923663350201093343477807417328152200010287097313982117549471751964755353271382678101737778891278045351152614363447479748225198790714382056024453190924147851619448468685422345034603372327295550282356092906815586417007753834649257328910623300095566275598425368762104609809498998097604363967754743954429245468183344963691874928379878748456122199038108800822974207991446956528783428567058855189295785356088103224957305843314604695193193120032235706071255849100307648053273153029360453406187740, 1455771020248885150330334938133178228795673257611888842732045421603030156176020471580587706204156566270629275372751330997378515962094748551573703290441321690659656315582043250555716271716796517998238035766908232823665833711435175637874636480836382698541400385712998088816675848007859447500966367027198193143659071196713281362353528744355996001368744066994402668776940134533037794008044834694239091490918636065206031363996491531875658299046558606419588133762530094323209284783723024823987879608570890789604717051565954905426044905979338575075125148150172314253582812167302684171122353200642533463536112764619024967377777953430156264105229888064023690313395114045603872732, 2028503769259085565371321173591899357310396974900997886010920874241381094011830483020831969124569020386162281038561232029010270483047973523622234429094241801936814156440027722754550070444784353379993319984157003929964193682132290806506077836182640908579272839346050527229846693712070234082492996129115326439298135304123631786653673145472840671613284629761161491952404737527753029851570881791544773910997141455377278199927357737429400106075850533850962448309423338554095983486327550546437094882118771904133355998271272529162079650351004839459390239739517291518837656429673550083798593233862715842757]),
(3,1,1,1,[81776214589186]),
(2,1,2,2,[75199201025]),
(1,9,1,1,[]),
(6,1,4,2,[48423803346349631851318409710762712108785501960098979506620854456490235097455352677083209794817102882610976]),
(1,1,1,1,[257]),
(4,9,2,2,[9697100635907]),
(3,1,1,1,[1621167673753346]),
(2,1,4,2,[1]),
(7,9,1,1,[6618798381289930355668050814730016739678774762189747578470420]),
(6,1,2,2,[3679765052282880755834622282457125363154219848666250658874081055919666216410617221580512024637808416]),
(1,1,1,1,[1]),
(0,9,4,2,[]),
(3,1,1,1,[6600194]),
(2,1,2,2,[1]),
(5,9,1,1,[836226632909062]),
(12,1,4,4,[351337471774558776807121337275314200866360068007071641104353914633693694365059939094546855872854822172849183530604450250822436899293554197668279498765852070395791444494945301816830342996823115093871848046326448483906933420003251750936298315111570767558967759432336702539376186433552201080570322864267054355458070236425869924176063470149560169446377694459102511303809621204624727618001171780118583704246812274541491790106658385584154928356781245839448866421929948083748164871413194532551792080468327256398863704866103393974711070413440906968935929503841593239633009030603562292345000604704143354809357850123954909805767735863761523122639484195811532483472732895906438804968281047004, 76919162915408516798993777382404546747606981981953074202918201342162918231385476263717440683714135311871494674991234262642907396575950070819420458441803335859929960263480427525215872143491561871258031072855352348489320569900079571444954233075750271804798051587718704482742003300651552759043651271633653405315474639441702217520890166659589998224217577767409650086725173744364716341107592694535924493276573941481895290488682010366564474603890484691017798653282175338312775809899511871546310128403643578892271174945814245989135735555761456116852177598613483987128852286054670600787868331376811372494300424799792007496354789011003275680989243384708610941056753167807007490012, 34226185326161953005638329905474409288439137146551223757748100371223775205666269624579560304494978890841459986391763541576434543580322392175057761887774292201397328745941573489550868763584279927616]),
(1,1,1,1,[]),
(2,9,2,2,[257]),
(3,1,1,1,[573442]),
(2,1,4,2,[1]),
(1,9,1,1,[]),
(6,1,2,2,[99157577379990626120326779660738070505545573861257672662976172075115463306969708414174917393130740728299296]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part28 : Cover 28 12 := tabulate 28 12 [
(22,9,4,2,[784771054501050310489352779131786054930800877698791452518764413884324484481063426619306098060300381843952447292429206850343810031193565897597368848085762133500896643904741731237270501312868106472420398632272048246422435688147417142590832690569229833070976778964583923073768981519668286154382353820587003169157744112527165448608116616130115919536774026244545406276807447868598912825364946099706809707889932284883964410347311125799761627219055386123089539831226009614458356542940463346849627305768847200259810142835648785928654977128356781697369323796654505518737512006815647563365468007935261840144776073158588098451231573882451008794574232171444349718318246821888220, 1322773696735627591904450393347472084113679523247718635675862970573599813647138535872454902781632602118621738199166274191698898879665864409285273232638599999423470330649728794805478715791191542611024385690479709722764549703912968286204240645934067799095530134317733600200820942974595815880205066215600894683084967395208855313862801856050930259744238452709287811267013019977684899351577655625731435990188739317933944677357156083420066221917908706928197516331825299605192263831361044376930421124346720681876583856712256307381289272479074217332993498430634881127024703536535082124018393246686762222834023061647399887672277345274606489653022872401267414078463379987626163691740, 1059171975428097134957341313999020081841643333216861066066508686951095742722055172765514352896969657168518873520931642181636177967939556344556327249524624079884897781888603884685240363223589465116688126900296982190244568172755584129482139174414735864051401616937269182458547127392721387805911859926370272352412263328679475632859701846509760146941240117425666214084412170591198192909058090073900293870138991481802154765868671947116296383718241687714606776754328479641914849002117171761378484592572501286080387307284691703190180769352127668628895605921611760932478377997852563131380898559191200868354887238799824574855460576773345665029289096558307648707664561211935708, 984417080523437344975673569478882700604566378852619245588338271542203087614826037320530519636146773328120563115606009747071449876369685185237590944045379956237585829221282625676702559372891456898391514756620558991386316580877073830043350357503044170285203921793351235263058326170225650910890678362283382147397127066384368454808085216909045447019193098945167952304894355506423726834258170866143679576976978922793908386942491321651772573119708635696554079596406450954783215407297838350484096779934544275223197062667687773915603769829414794975618433934925340151029951674282305475258361264983796260921023942186092595259626076328111067916638489709745646068057351575773431451100, 785681798486715273841549453137547332719778665654408973665147158790428654599063457471473063758653967812777079188988204889750863483125125063510147996481661172000638340836444941004388566754558088288529570034229886432564405766451990079877625835229279207551144435652964653368016211865252729579072618068387172186090454688008254955923365084363112304570836214704969723225320308389327986269604764179218515615521171737132719704627980596728378793367892566659499750679609303365386081032068110637819108808265621343750825122789257721139638830360266848885806608595912671596888191877437169722893839262390661287405643272494469407714594543082638242264671198480991506892654001436303836, 969585566660279711323085282252470688499716911093748570488393568490883363706946518221926167916243542845464494008315945330025054506500622992540997549936430349592943982641859969935866892385134399319679092875747744785561251314055613762462295380844436097607229177044569506262539347301490764493742472889058216527070858653088998951123891259788532052608910834863971118563376312354785564132551600922602793563608547508792366548754171760451542837723087052407194133746437287817392389495186744538949100529257319805796542489122072393414272318972018025786610489946834996094868537278299139611690394134154945944556342271556024541914312063341805336689100020558865032336945099106460242850780, 1308861553296641610918443522419746532966792660477991878887599113743947368020782732030704285131916618866130127014471004982431953846928242733515460600104054587015678248502270442546474229848795387473491572253656809653743912450133075318292444893475423066420093146697166655372619377097086695684071570308181510748614786947515494097843036815460127933589428648154141838197344350209465941357715234872640728291240831730782408461863292517974292836074666471336005312544067820886344589485576697706381214105290161119912099108197331115702808800638647656912733572192791423069034703351983702559415057495933521796851785132709630512111537507286444389988367447087157935349885814861236375445724, 2954637760075328779190792638783035860233501183568429399905367048739340667318739330343638794814520197037364543223455749154422058261565577892790575341821134383970872576065435425675956678778076695115431505221712236230376496529089659093404748284177921401140351751815432951617098656918284968835341099363001444001317285295767395287449546056726343834439140034277363521705745466131579185472547157213024108515603111969731907890409778021253724464466782856375221006141557675733115518230935385983890886655842848329234739669931875861039736718308118673014814039478165539399266665223744946043015038826225837532607644975593157184576400253954242128113569121818942166865937475647489041793500, 152998744221824462267891817571618912268466526094179643374630520666664181658889378479675293123004953863245765372702442463105009365975301808410776727627816280148266938826281392344306781598707199978263522455998061725727058394951789753323973972338702344546412315899062345565425486584852476265936982126347027650188164690798372323453470842958852708961201229182640231730724442444216659797978454491677306045800622581108060519440778]),
(3,1,1,1,[258]),
(2,1,2,2,[257]),
(7,9,1,1,[112658972666453127040639274468752188650217592757037458462064660]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(10,9,2,2,[334706284416034275792935396752319793991446731960100459202156597825778580415127126878071473494980077845214168821977272458853408581612006595912645695872360044440926949455710607349898181672341029067366633945308193078752294803183527083614105075888947281]),
(3,1,1,1,[18642178]),
(4,1,4,4,[77194879139591]),
(13,9,1,1,[15422295114102845952370517183141879332395074381762294893936270560871594212173991151591108198341171650866174758977085959128269738450565641172446201981164175852595549356143112299674222795236384333658775360933198899750161029052604410190555995424961296515134139429168311609082275037110215987863515831279125482470672250781015263682987749924460663246239143779971166677427925154381135003823704418304075793372522746807082381371835042489022092282632715201804570307929458102710871848840729150772522399109855152478172979334716834051114643798301966597428576564745066733832088225678829968817523624444861513391954190217068383100347266333850570752124459846183488838304100047276795781596, 435610665934334816288176113617645698060]),
(6,1,2,2,[34697910930751181309909254014963872066550590744191298719593364518747747766547008471533879296573472]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part40 : Cover 40 36 := tabulate 40 36 [
(16,9,4,2,[90911635166716647641320781540077503029329783349243410340074094411424198402971408364900438979764962176035388773161053902273628256574323877502307665379905704200476694997420869121712652562785733289978063599531717180533461765905846087130265976437972779049948685486808939039396354608089086122355109520046328305582457999118468058308841984972887108855795410333906129249497541630490003579807552080260589122624347893057066180039321752645629873475733521656940570666429875831151508259327515820094128684940183741708907218629129811472998710410774371298510044207567085058874322300449235114558520142265027250062197270265737970119732261652546290520845975327619402506779234517435423914311068016604, 646307649195194282878913045043538205216676903111890313430906270487852173273385107776783647629464800672102907873677415839992067729069186371244097618461763896688638613267497033121623158398046263946182386194994674632005477931432416224057480151776262313357246527503380523214307125938855067283568647022376904991391746878965929833590681233036598834466694733968425096932422483817343432012424626786441720877572905514296027254093065302710063358382406124357358460229563089644872841279876728126095632483909780139049794254879101097438503259075957391952227232339773775706610235523213541882522401355482051548998606324522268467545159385176932498304384661956081798319656742549299560448220, 144571038384791748300448317667144708055340960131945204860098765812345703315732073726402751625387483550029604684870503616498541922060506091165724347461447214619220580457970286076922021672229842535381012631145182542806304950712314046190200869557302731385187077349897172193601126491]),
(3,1,1,1,[245328625131266]),
(2,1,2,2,[257]),
(17,9,1,1,[15422295112030554772838545293302746632726662684569512194223211245106549712815124843782632393191263026591759626955800884004118566269890429912341797534743613112275884585997907577433332417440671905395193160513159769414534513761727259083102011168042763882905752097473040214774929892309754606821949833184939927922858379155956234158681254198633642972598261416458529068879073259826644032670278234963239643211733851953792894959235766476305353783398326691768514501551193965345663973192674661638459166172768936433335984862523573624576822246650524034134198858126282371742513581387550789498848029398764454166333860490662557284983151303861348047373856860470123997755005191456096010460, 2261087943835453926468395993223403453937149959083435981773684116155853030168059291476257795804505020207319777427369568405893469227083988071470628754251084419358264474469462730183219497520480894254541251768185518461136124906273862702434391814443601369000445237408864048554118956790007404721357893454620662891948116229322030227141541964801967643817289411185540625883340275119874693049661867910688544266506911667587285204165445840081318231646579156077921211746510159121769232921840371928720235821142744281613173763342611961106057670729888636411729048904991624549625823392519173941738369353669545959036451723998040560432251300721787510786142691095966291842233896657682368512476, 5199685955151922595649144325307779831597765889447122794979899599021836897441721412094198308463488582128335286666944222852093358999548941675250273464791812408785484960485909194430634191394923853182192021655205864878585338861086907894633807085264356185749219967958599889475907403372892448515514011061930661318977450794154703495022631222963708386899420156777750818760917309571926549577358762811795037999605377346160375707168626837804887846609978998165815851416458658506633150311397494047970986645028660154080561627119940858227698085363908296721419506250506203454272542447306523726851648444291542685647355872625354673877468763896165162978279068209500114458985645375323550807516, 166357192111961231637444841190772549266601795113902353]),
(6,1,4,2,[48333788797880292148967718825710853961894684583118791496480770863297140392199386041417728032]),
(1,1,1,1,[]),
(14,9,2,2,[677070060537875123694524690225009780201195874981629490343274366262128015706281715232462158837036420700059888129203016465284864307070924340743435524370626161065375144421930859816535568861708076363087550942479321263145899842011010797094204020200280733950852220524279460302946972630008093335994605650217436676310165577790590396822510520797819629766495846795608107553010033523163910501318585226682064303151971100577999683831507619246160732631144727024832303977830670951975059926982808174228214595561424350280770039662101316554284681916196509234965552058713828855465146671055215718648515317924414184127057111014749267262656867896609140535406958858060210940962022137055137259996, 370248261840576571803400456184625098963215987861957406973945375251819951312307938470428960346786588403689621993430350633143169424466784923096093383588176021725494237692351947165479725022681880754262497901502196054599741308041538284087968361012444136233703074296743836615305101312092]),
(3,1,1,1,[18355458]),
(0,1,4,2,[]),
(11,9,1,1,[179989182392890837601225211442816177529111796134869532825885604055525997954849218875617396055629679750178653782568241844006640366566526599080399963801221875227890431364949874520079406965101726167871518233819635785038176576065284245553662539307559173655960457445829656374552837858473362964270812233539766067302144622573834884210862612119992266192368661807484395895]),
(6,1,2,2,[180392895885617030623544164293645091433424763077828261155679895964943581024262044226811477360640032]),
(1,1,1,1,[]),
(8,9,4,4,[5785018664829963003542649081759406522407268819493954402514991271909169083027757470499690591353308823721715793698]),
(3,1,1,1,[5556044967567106]),
(2,1,2,2,[513]),
(5,9,1,1,[43505050222878981]),
(6,1,4,2,[15339492823934690599731537015518712046240193229532928438530742937700413337636651925504000000032]),
(1,1,1,1,[]),
(2,9,2,2,[1]),
(3,1,1,1,[860162]),
(2,1,4,2,[1]),
(1,9,1,1,[]),
(6,1,2,2,[2594550361152042412413335548843117340550241208184503694936986131871627921914017263441724069295185952]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[286978]),
(2,1,2,2,[1]),
(7,9,1,1,[151026376993168564814133679843702382717053149892904453949046905722470164]),
(12,1,4,4,[16751733102702043660420645711987285281955187960493447072480758100395102156897702195331466176135872976618990469994750997235563685949594302319996056013996919374558558737515038287055764323750191614190473468193846623027918242667246060526462024315652191910094219563742895610294625332646304139238039584869704623620522229099992887714431311277433525203595658495607447314531246312695330500916166541426508643305752502281256454218526263952741970981324134113971593614834977671588606061400950002961373987481583956931633120408619849090018272096282104426295996902560366691254699257764575732267582703056655950828962338787413283489503176527045043483446238105486096112436540920365666318206452776924, 459813961955652786060611575533940874449919163719119988610022733204275141164314303698757281945358392170674577642411970035959075581362899821579793459982032590821261528204107114985891872754608390796513720598620824141772642165108941761153981059445407390485958716515950678476758455252832905752444073574275294385442649739650115097713996393648861980258130715302665246061569753940766194754573555533477217367392084822864625542871731949129940552526016169978486176368563522545481927754410073480607979703567554563057353564657494325681396976652693448582931643316664324466671484721692880412358851039563331474522853003302552389771379856974489729083499431976339202905763115669212, 83053858792605805132797185656428503814870661785607003892341901013580944501157565710413925333283018849568423072147322878656142727858158363530311213312810057919699049297607448155539741664138533315136]),
(1,1,1,1,[]),
(8,9,2,2,[1029438647637664784723595070886259036270345616765857608613225234174724379491890073883234934413511639330]),
(3,1,1,1,[6021378]),
(2,1,4,2,[1]),
(5,9,1,1,[1208463189606405]),
(6,1,2,2,[50906750832445439842707096461709828990150494973145877012819337006184412155810631383489384558542114467184416]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part76 : Cover 76 24 := tabulate 76 24 [
(2,9,4,2,[1]),
(3,1,1,1,[31257858]),
(2,1,2,2,[1]),
(1,9,1,1,[]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(4,9,2,2,[286978]),
(3,1,1,1,[12621826]),
(4,1,4,4,[273823483776337139612210216711]),
(7,9,1,1,[330818640866613492861225689993074525802564047420938157823877396]),
(6,1,2,2,[34361455972241731474746278916523150075090115625349957364940939824296079342330194333210373979141664]),
(1,1,1,1,[]),
(10,9,4,2,[2216573541631401695932814324885240717538713249557842680948413503146624321723900537488174199348414069139737878365325594329229031114067837573585508263395536488359825776236575085543773954442344198516572023121171406996864505964289945735736054841098321]),
(3,1,1,1,[770]),
(2,1,2,2,[1]),
(13,9,1,1,[3245563381550173296515995902945145000402801560985835827314433812662968265214212892357005784525127962247992417998045437701528146350611521785106067238379330503620190926465769405006089182442093849152989087602867885987463024338722843423980158103877146606857368918381923784790497774034831498771186299290444826645883071651991341706431485245908350730556612665948230459221852056194840558835484896670213279530416266919942019622989134562078896939305793646693497069920675066148264032049575194922901405494543400028254973245394702750086160053275293665483653348152791978209929402423159341850699724280808711500729754677771763707043866680167669731232967458566581998813759586445138341642460, 16036131399811390564164347619267852]),
(6,1,4,2,[48468979893681979190530801542674546526652537591097437382233088181510016427803363241477438141386908236349216]),
(1,1,1,1,[]),
(16,9,2,2,[590781237868152861086636313794252903669057482173701341808637083498562748910631646245524876052974695078566354084384637288401040365760380013766476269444239864448812532465961765942440110852762982654049359170677411199452873447951532872913635258653800578561296010996587301747097436130766415146133272081155062430904353524464582594945193947132105423752692421192267189116840012577711131381599506332417846194518461059701170197497675621775800268740895679067530807747166386773180848235375139243274478985100118929245584299701265623545479858001174848166959940582666533709038290077968610861085223212278539675905544088522222878188784752033001506405352117577718032843554600203392655580, 5198834476850739747769990446770641206832307794960696551775367423133507915773608262870201989742814152826879211608038424445094168622044976152742634649551385561864733280934128895669855120422139431828434683681772349699652462318695821833088497887065803791836726933712280062360076703825802334950036533452792567964344262850418376877848641047318215957939576405334517441544465124639475124735744828958597176986365716917404564571032241405432077808835920055901176855996615070923546261703146905306887522876104265780081727576873861213876489111053283231390737174903638661252953494891898935267366724701078815025244343851659029032006816300266461794667969918439560945960316500081637667640796, 6884451157152283990654781706034885031551214432017820370107204601672873044507969502721285900576235881319934116483592255215905421793211516041294104664574754801610386906564424591121788963061558330643033368481284300973970543842311259028413224988439681367054556380025375078803062619]),
(3,1,1,1,[31257858]),
(0,1,4,2,[]),
(17,9,1,1,[76919963220795075708252914548375363295392106104708361600481004411350681846052555984241719260533148639755662025700098108018753001018814306871418122513729418836870227088091040868054041464856661237082898099730100593904111926643320426087620720606314713582735113861781900518317634791108188291718634359714459512050194072517358792213472658659901851748334178615321360778078662091079529338967956714421103806133252651947552061328250092200638673501741543719225556684525844642622536047439530204330862325876306985696349834289125342110015266236007635932195743685716809984580473886116242027637257116668775209269550293402510143960149042180910645346972233248554728791997437483532347269340, 3213805344548462570375160694637955741049019849417786982917418875327308186586299538935248521579918740091945506485279803275344226001335825417086815048566125817021898636050019489647879514997185521315585090942829075697391669316862432172177206560062448305963210928351884983342837490255836918151774890837065300740945944104238082979835603285831325278929602896311448256240498241373937219639503860018321958348465231597601771146534813418972931576550109446077315186732528233478056065615750292346728003808045757795491176017186839048490602449025834238546208852587233537428426154790536516850905696900735580488360855789308638101127785380497485716643021066701179462455782540809942152156, 323881685459748182824617938981687074566193065508792924440021854173394924644212697118073099710448875998144571790732054887577234504345706382983455357630074442645151269623827131883051899481158238596473696904274646317024339310943531623223270266188370767858971921999873816487848082329708391709157141300863925676629595964708122269910236534739178835785618584181704818687536320714293853393291614673563045168888966800312755340146738595917305430328090376074394681659573188380135348822462717945017038735470880904435064735857640435836187851654348717856608480063805882544696532670553772432055069079927133209037639318851640112867720943771297267941696542909015985852864708314273860567260, 769320396903631389132590053671397377114268267741217553]),
(6,1,2,2,[8605469022979792846310476447656885664031626023240211729993665343876131729855372058143018188800032]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part100 : Cover 100 1 := tabulate 100 1 [
(32,9,4,4,[90837906101151203562482374307897963952802900750286102367092701698312799137623767780526613181275084708586273526123145421378002943396692304291043719715153317231929944473124896208513620298749088853725349674999715604596489469804920969792945844431852920015411722922239098555739721801235564237869951735307853737937663731060065464035778612331290845203685012807907601806478221810838249987353467072274593664093195961802961403830359772342584633454483224728971344443811473580647140570006704807128386000478180648797294171527916994356476665192357550629945867353069586842114757271523352840016945220065867401217453662109687385617021015373951520029344157221083108438913376468267539494419519651804, 646307649195194282878913045043538205216676903111890313430906270487852173273385107776783647629464800672102907873677415839992067729069186371244097618461763896688638613268795599453907804522187319997782115971683656079123497904455230483708075375295514884109333751908424015044111236638937520707262251637113374096263955596534398444162920227967121194818862126162840229251554410351212248968834732061830602293018142256871510078640744606296370935411554192045395413863940641002599306348849109571343590239989618006018654944383659191785889749416941632802469468590431876657066451759458053935660035570827107460115406324522268467545159385176932498304384661956081798319656742549299560459484, 17413586632377550109277054982972805600483557986789961728522911750219547076599047279118364260963353903734653660281378132801235630523243244816780232138430714975383603020770501201190306460749950545070372136207357912189114971177117865020509290728035113547180350406461533251021162399169876421609832475368194647741088584313541232742444288567827273212406494739486881775087203077350677735630746144936618915826215804007789706122433352650244942391606245337792924322488783048267035533779956005019038776536282419014059990034060506886044131397446610440460060068370642380191230879070362405964294542997252544347522027028177683794426021604632307749557302731385187077349897172193601126620, 2263916986577621033076053422999224490534467633612938196331091494777816236708479694762180260416187789900297249369763834230534022546166116242952890230145875573759829461441207044646353196608094949122116901654351064675339466414110846704563965727007432781267331584678121947201595348782459724769037050299810945240623438536027255201081538725375171799764207400507277633272288504958310899951828823697828124072307202920161007870126725124251141758872396623430394692117123169802154615650740075131851922556899727238001374240513337948620436590082797851890374510001430353594597308499506071839894988979513531724688560840941924094840967635830898014124815487210085659351817577031539317771228, 46445380101159134444106077254060954885761639751507780351383523454710869867579224459064261598156187900102474938753035730854388072382052724742426660461758262675866059213243555941214256673873028823972253866006965278282152558047632673195057828594779181039221854775323944606991944951495297205239034935181791285097139137422795696762685560494458357194670083404850560093183525392899022472862632793222611612331704232169240552321461028432558020861747722784572819063486453817872717190381788795728197666736248207162666811640810128366384765216225141264521325952040396768310356567671424833403334250444899119493183291637286752164640517188875010501602132898706013185509797941739526611164, 988757761103005359358582162731862751084484299350447824042866346429811226154782581934077410713184498626476454238286932194719362126257726119078461110559724414121515321472018280140276080945361914533394896736271619871372296794192991388698070160242096969428869432950649268367838446778180163121220335129963929453029673186392554963731121466052582484480207680828253057717138306359469055701683306850697359528317572568066910157190876302398831924962213878719354606910901683469098112610083264031387076037022141423103294546118099849156200136207998243541959634842089317085973813440894340988410127325445646858963387315698397047875405312484550343424704587091478707426516736167447439586780, 323002753690325103790269212926312913648110301818943993588494096929165711616712107696518750040555482869950560399468576766317898656034263461936711225346886210255159411705863343235232378651503019487086857358582273735818071520101566125536720920688015239504844360672978249024201885411800132480796684712076088985548065462528825868962594065366720920112949256314773291258882285261910406178986096417753632294303641785962403279568351314069873116576933284046263242926812932632096800108805785251758651102738237029325968633874642589810803605846383482009958214868983149903640730507944751295696797586641181736775077267884500148385047654238457697140350119304275456705970850640438355313116, 2614784196690322602880871582835655492449161965580636822483430986352721059532458579684108669924673747871995161352520987291052307468101115121686896242798677896940356421860564227352262130477708944050699889212503605872967081041594946272862756992955619359530106239253506034854018335353195986730273373277161859731074893623605446606583250875694360813742114827129505304815920991345657105692363249454691511075972274146844564615955325741689034488285144715639228445705674601687173358878844748348214256116960293847682026444760035144905581470376931818394559780805922122081785971660746765053467795969974559769983513073054268392031158312511548177521703819697791310673415434438509389425372, 1015439919139894222044610900805497918333089699161207461703315146127732591694840022741268316014404558746853655932022516077473046692466723405810292954543521685572443831112753610278622185631318436596934369601090391991450793286361080995813633637530948824293686609543276445213444191216683143754893036692679854994534509150567321317377452017860491438886160998805667835964970771705698712266320665780583460701931840234806353895515418007660066462029590184571598802724206590105783419048619393025744493720532865844110023101718257820947335260824419157231913402731754912967699645377551884945438499723612364009660799952611961945700754528499638775633912194029162730115790368960713034507484, 14507239921725054916862414011445323171371264898483215444089515380910344297904499158869231852080935372133495823761612944683681553562631052462602625574955677602998504982129209716109318531226096830475363626347590889481909503053200812888222576084642589984814639493102422158865825558643269595744181581302988074084394296848846290952715580771771495752271508411907882029945230568260422663046194180143494604244789580511229212064061050114073960049126628581743100387654304579589768932194992242834248331174818722862433968046017802745384329195392064930947895724221451754855156541264679096577470316607657461309222702595133775672931090062992210595526767421003097298813825676350889948, 2307677550757743664038857069880648507515600890529958556971661709129760997014107532250413393648122678889283319420817952694765062284188378104348492194616365481207723039460161719217430920448776213716244307474746223976983151885596288885585107158098055429199824580115928168257870643964316480126590638976277760096978193127819696485383570136560787738823833623376504698622523030629040911569707464756485765693457029891245936964979760177814524589321742617127345773641095772464166315443950375669435239762273689377372832414978112249449747428624048702169439047744025464739257605263779622193824885350800624339868221945846561725735520181089780951420514854229858821663428950176168141020, 1310279669297544065296058926083485922043893295446633632525537930128011174577059720985623034419329196659274907911288414944716348234790278227592908697925810160213163786178391744727731675459171348642774942765212178009594867293276072214556240963210809389954225942907448449164637250781647990653753461219651618330448691092851873189129859174468380531403052829801769159054414450686928797060699841128307487822633527491261959024659355604542299759658864942747245661750126453199713358446244153688541525184606641826525756217919663308747694515332077129178854498058397283792447685513890525459523693166499389264063317050059258884521924927611817440317109017335779619818737901514160012288476, 2923312264159132993595270702517297206523922427972021883009616059418171025469868271562395861940769955298946952860222230914470680681645126359166170938233372980734274874644087857968507765162006986521663401950804874085620213841867143503488592909054278115815625583414566700044513474329557342119394024765415147485122171091817407036545393287877661528879774599970358352016389353306190915614850714155288990530475193438758405255208054653511370993189346853432435036199835320901999576556242858544232050656857862521348590391863035732544057027456218225788111789901428180525032471989636911290157937171218058069844688338809980333135114998709197652142868379078119385684040003500209510580444, 325062720220677056627559600791866820604380844502099718154783377663088310728317746777163268004954057808592700789774011320333757573798218216274409197791344053156867618543534568833586551471463266608485370307032735067904921677285420662403723311776783560693943162563655510001505487004997052509886631044962371400909286542527100778588671003586476289255380320243952596708043785759941774047038671224950001886932744544841607715092523888857624415830370031071307836312609683015894311890130217240342339799698538865645138816769750104619573532043594664833616726621931090215698752954509379952140970955305845577306146457451012557923061873705949506753270643116191404077953408558748812457436, 288677335052754684205162096991061973869403883329027454955464089781901808284480033113052065636683501154316245848681970480720916416760946188667290278963582790275569587530537222425209500526063796219050561056263950898710171497383808377308924566540013945096301381280859370149025159671623645414526688367451769174343624940327541803654267352183107035918972012331454632417686269687097482493302171626565784967124205572956971816273046136784069417688090436864337246167339100616942989342210940461829115190523648704055230447427247341961830872562478604681245581730744461419527199099368981304575415700815070498003401937762827601641116139525485005924956098107697656907920999564258571740, 369434402531608421857821590205137174610892343376477117425302859391516442539825201035894739547726724976705688482281562780332210761128075538237556078042813892973406883818661476740244397913806709802459513593605969380399392174527261060067570824628177885713536904740425658925871176797445677105788009460597051877313769194119352393991691532142380803543958221745963972075469924969822684603185705869129178798375797947029218706208200180156625545332577977084546225682339159877313286591886768567901313354256223320365327979720007475360967296973057490030239124230325601294416017173710090250512088744619350608311809497924709830161621704311070139943448953501070209574526656617898245612252, 2307678240478681578401129766969888848057698106951601496728829219061055277583662436427917822331912298332789901018892413931377807342601261030044885461375106452562139544072265068251026350808889598576741016522674177776363771970823198857999313134004975548807041249473018896384420647442868413239534178354187515217415164819153168801867216291838362601558400973236062513477805782297195047305008309616624605951799414996839429704357062613648308205012098541938465743188779020315472180151584301000301713358371528209213650779593373069567688242724841162865226700201221608092253235915755510603772048779648873758616723875114150108003260720450835050709713679191517532699220652539809629148, 323347638672875938400500735331001101719492316178640847518717282483592528962853053760067491086588974868881928543156525652708290719480938804879452860389473300013410529789824766583721288382386857418422602358690349984142600528415700059833600008906287658067865780977995095611257089261585842452113944212332056674945756995605184731639220732530116402063131429632722114861275495078813962329522446955504340457518239831983184037437017039821233483760652351148066714939437727072911180298405391072559585849164171560349381501685145988915601999143371500349888192665636291818484569307631038991080458040851359781544362550456199154291386401808822534655296359462486549488045068169216286802140, 865702088544328697951611813767399175729261127665248429888838109340065806985248567126179029720021742925964959816190270476186452921133540647841893857660024259265669431837803913335423562861101385270929158610805869198994373420966078570309716034353555319435101930227177958041028038848671908147413696607724481005815050570589437530636995469053746440766517863192166391495894765421256422136201521886092161428657914024888979844051777642403390444045898355159340606076755711067416322805148985412637809792167439153236559798796930032657241670332174069340339077880910449813966030964937139538860133773492000276636733113086399149278915180800673993233308740158718055029078799852884697820, 1294895262177082124541930478051775251375266650076556844066237918021256283645025704503496686472070111367124367558842265728816546123102022320180708755906279031996130920303183547500874853747347261202599558384379142510118726912310465880485665631108018009736095553428026453274202165439633323686390493085876763446845326596317564357302258416486214921144070430445664129038686379187294363873977011513073274059105923741284102855659930141967857738983585202914212675799889342731196689289462622911369854808085772770340735902250759502397414260273098364285283812894485779908537873225244834019840154148719151604826998613448008802237412111312351228326518228531716869951093505917754597960412, 1938016779799404713042880205991339381632320838208848210457076038571008198009824729860199353398510822972486499509355666292791591128417111405544192609351921452195697323528778778828158983584748289836501521321209361091900658871260787945910330610253307877374937224422887531483984194176719328235996635601219661103806417587331441206160058519647706476279299251791720378350240798422983963680374419276175139267458311084148764327864052419979670030447787636983254246144461262801464524393884466060864718526369985273975250679833669308340144764761447212762322022671360166705258132019323080587493112829450563482166006091938188456131952460148728764098619368737072290607856442963344555802588, 1953398378070680721205705669163914759811607693551082453280230430605767057580646052648247761863752725745379805117167613549084805120918910933186994387562975577948524323202486736543417017162510934452845359105558630557168166542290420073603707987294041487792683041713184770253901201760029179757100069313286110199783112321270792902998108435463256922598305445135634203615776750182288464321463595155800074006466523261912826015103210522816073168460473605403251944179659699609128574904342920543940311404295239426729496850392033585684944296996266052738801570273910147875946085524354884671487455535796056024099046428654211887271947897490448739424982132108421455268169581736524513312732, 4539150779396162149307411170310362921516635769727906242808342678254668540747192463051291484262861200259710025875494423954807688855416892206249104312143870194690187189646543204133526923897094940799560902385459458208199465501789179597141859367283033805898534186716423606089307309758391467465211237936500405275737723893376383118121369204738483247011821709202689883919724607416838158360574886467108139779370693176034272683980243053717902408020401660219865832908566314459558460177964453836484023046246189717606557917120789126440268923344663829760516654146454898643518236003567665385383428026817889005903344009879424954561691425489410457859972982165412646845303908232486282854620, 356937786263285493549291201226023865274233971933099955706963068823061355498360999554735272994424164293027634298805250351144497405290560617650841520066497058681679806213187259618533218553476120541038428609195028663203334194012743270201018206581014061449298641464959634255776063409526969247223699547714704381319464824413135804374132207536591021439933323902842028713763861521550345151214340121233118670699209694440908701725512470329868548596906120410720738269591654984634595388036556683850106003815384528351698507710898936355494313383562747339065207114773495193870206850428761954572134151964273558570192070920701097890026072054107985751764032664875078628722521132498472178908, 2278721513313159607150193493775213706018847210696772771264976765895080282045413087088794927472895554718353737634963701507895726168850179780983045598858729185027490191579628121134475216280387101160934851688079125766903949209544385949443845168796739908697687229998223523942719249899533242080903107220691829841081036149413683749123182247015031080263985793086476256433629804953294975113234817868275382387085418009263204016785211137161920055220872182076168343222599248198637241538152814111105749426840503220064873712721835536536955528196396956726478149575310691722479396361779719976945636111718423200154734356538441506137789390259853148052464945496797062794834611944585592832476, 6183483991907555411779754018008592542964412422732293799491151045255837942325385478064357526856541698257475196155143877708371581700112852759772931418432311350246631579879082633091499561942567253397946920108308119993420744761940120256321322150208331847818047140818087844792861947974143791011371893958722195421990718665490644091347525917555073870695161503252719375184026530573496425935726436057659709213075840302164688197867010205514073976522051621075159357092607716546730118988094312095306984611944061358700996590274998632510217266544892058046387665358139628161159871014697223177849579199954226943458668358246349715844878832747480060729604881402171253310765114268340676215004, 2907601575351441084992191957101727505871794009330630442380535967007150043012053193556017496089169234848385004472970332353946546305324018256363471379262515185121517737122999443387928276854793450157075154679955430370523009204605010945563924422521062658309912728546209817831886126845619948380664764762125278280854708258462701006686069133454782012205101540659412447761020157758747184496165881582298835511368881711045706557058140636731855704239317884174865666796415184500337782222095099482619405454804456996027813982843087076152188737855178214620822144458909728432209552561876381908859466369815841410496158347197350466268131689813811647772271938774755150274428068801713947276764, 17415129493917277401727138257209283765354590134325107184539815637157900184430330198914371178269067997090843675519540099135355165348328021265159397653557259475922333804770982698232349811169802453894085103257562167284140691152721830262494397377879067301901073518489630907798501145412365879257758314966236681107248794961425863508103839836871341796859474111717172688615546739716647025457661395283501598169353875025776578942053939303761233136061226277896485899964440138647186207176957114138390866938138493863261248173306554502351391882588980358410137411437321600973215269277279620450487861779290392187161764081172998125776705706542846620847394287005696235430666189552819118300, 18567716869602269903351519222723250171482659196829022355929125447614961560503320509090699967548550910985817682113177905498075262607421382489082536842996913248838919466527148461286706795440955640526326435230311210145328400515965663007611861985372630608514662530153658965759652111925077190338691801605212309688409755413201189626780435786888517482769593232764364970048013117154819958860848716625907935010511403911763905423427097100221741531519072725915695063340251886492507457516317605885684292743087617622096524216284296839010577139479258196122834574017351879519503143190743173764870089175539626884029152432063360867961249400948241162787265134127489000228510973046083051740, 6184637559967467637235923007158853135201147179181572818390832513194902099128161535189712347334891173250509902204512527316328518801089430411230803293593745911575405243531410368522411650344450102193250170095941751487320062944643248081747397192678924220970033469504918711233696207002590518326272211640630827786889071902616139635678068970934550751673886970523053375976343907813034571045788475094957715216985558726421552236095152432955924761071085781330192790219027825878830321340224061991210830914623355075538577559931498858830522643352893083069406114608399013107330182576853113058854058106322256062658328351080703501380487705345239586956374036706314484143975246082355947110876, 323607810311763253180870619205664480231637609334341040216212394689815908521891744151723468553789711715892295630584282445579674568024576411025938085870137102503918823826787378769009635986014477608140653478921801974314549035856119473445173322214694187939604852386355635376071535451435724881835501831164786231105788774251926598073273142589533820278792240717487738204737190901916018176643164525270700261204689398708141908877349600786616906013154116602283224490632276288887216677388689206361912558457793713663665003432557292850110363782866801967850314015435299425622708741504607974039175078438314771778431583587635911148543944311444877511307470497795921267269428199165997015772, 3186093845616906416083573415040229195212010172301886612592121829966161757286576485716769253238617164151353287144634688079779857969590226146389423514364778432705269879838460592660026216874776300604269942997262453678307528077344455605016913109668664724945322310285424281536546786975879474108088280831376694590962785460098999128579599365048240594958760029227971015903815133368789759616953222006455552908493174484392340722412313629082296827191520159446499916463415267874734526905388867405519795619495096986731804153530287215110938926783085735367878680038279010723627982199090896518668599304080993168425774983765325448581254721980118491180356831700027476394746470567104267228, 323579544311133331692683616002129025947971536851668937019273711674268233721534938834776133401701997009552145139870453390839607399175388151322076535388869654651323978664971027860895528098515620576085895311938302820637803654453119158640874065372851783314251848208413603887555825692365541241554365263819183956625130462196614100683094804321432442664413169152459257396900731212916336145920385059335478807765050942071456964342290415617809267748886075852561949791159368135307597795730487883053016321232599266312771816639079325157362477720653014178547911639144126761364557898452522533078227975324451180627259711135765139919467985113725690709313128799863092634702868606927752397020, 325021522521916502702240959137125284256948465602575419001731645737007152258612060120675842845644010272906157553752167344460949723588876571114957256675178365415009177646900726024115001518661814750008330899953674410282951407651865627144246463385791627192476832031790322384331107930380778231945887176016466614845319633227236298472185195720142108076520319682762299048170420987070616668918795543241983962896177190615417259647182873941927791192382737146327419161069045861177398054799734508862704247925834198217571443674180309679826102998944359691386379804165072611397749047479287966420075280532569689052523658311384110282683673319856838907783231710333644597447701811615758308572, 2599691508310629916693280831385371631664640293257229358257868949910887795582488752090864958535959758269252648894214906391446534076560390278672423078612176454138073996179288213800178135153705311032327507485228315779668987670812725624646899561106078919756208127868978873600634740726418259724823111135300510744730584350339145631472430215793371404797961960657399718274937213854387372221493237068465130978875244351285540317196471393487262757006900329436803701512571624263424418684603864443103566369114163360787363199064982363600092314704196954957602989611249168025411231670509786075098070705199886561753625672104763394791306191406940307350108410147164829455889528639307388816348, 2603154312012054224019898662548685350902320061650891965293783699041266918362629981334234746839586820772746508029116169473891585165714568978123144189279880778247347840549737984827894793264229298631853958138035855302864461755911773433225445195754442827122315538305939484308826703498938226981505971805315457569087793534221363062463896355869045666022889775994666646644472149940418257345579339205917426987375877643059708787020293149261382412965974388175185611734902956476126987800121399780860840141446904954702216979393383796796283375170531146113124460428118975451448825331923940340223467785771920591903857125151210186333602438332429444611576705089615235805819793392839694505692, 15957889401740763503568193512877142503450573632725937488971909857197818548173646114097522194128918350953285416198683634265781818396346090480601153944247589348085521251993362076820287577684949193851571316539672361328332775291713994820740051175271723759277526983871271107523444888616119910710135749083598478350140812805357365728345410010889103969855958000258086091959078544134292845306333404470545925115841862293970889719025143590742333130660781389593454870146922576958712669382076617067877217512341561953675505226795375361345780863344799851397155276759146344913369160986188502283132713111040499140257238654463389084124639766454032898116286745082714191865406439923764478172, 16549697852637481627058190060684326657268020014200955438038345908132287342107103568605599867752862197311108520467437209719262476386090123675264319023032203954679844312997228543004550090783734811465403694461999263542184103376332340695655696526410268472308245761432181907341007594518505022476954216605141906883502954161269476740607138662291171181864232027045492652624994611513707095747218254228219589867617676318145166784279988482112668269831722404421259205021677207862958357881703834419254822440499834223440766000227802132451629778577574526299919057096876396849344460890343399785970258587037649103660900874581595728679691416436383335824853883077722772055938437500227684316, 47482243500970965404366617178738741521440607344888723570343505251871611957905025913435970713368071622128774130072219795846792914708445999153254148111678288583345924133832973966849539358515867170453264586807354634683107411310326597149863819487959074982715575948466782167131202024401107229239175612530526974759338392045012619354834452756087612145705074419391550208379053268894681532622178226119031048984459012221665416])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part101 : Cover 101 36 := tabulate 101 36 [
(3,1,1,1,[2015920523222786]),
(2,1,2,2,[1]),
(11,9,1,1,[170740284701734730738628465884345165919001862626685167692362351811236540652595088903395794856856874786171681773052405128027899507469785770640617114881141544360287984681584764016494451468760383051400127663497224852105122891338502489574274598986673592704063322277684000083736566984013479671902182478434888783852391613573468728919222146635943465405930670520132977015]),
(6,1,4,2,[820669034718195190644847778123295902821965626751714434534343211209796754154887728562084773888288]),
(1,1,1,1,[]),
(8,9,2,2,[145271056983298600245319708106640776547338882484374805928846678090631136041575779242187216251677895250984738]),
(3,1,1,1,[4940622663352066]),
(2,1,4,2,[1]),
(5,9,1,1,[16918480159012357]),
(6,1,2,2,[34377104277787047576475171754429895812238590320924853993457121080650283785127432681256753882726688]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[50176002]),
(2,1,2,2,[1]),
(1,9,1,1,[]),
(12,1,4,4,[4132514748468815805899032512580701342854729747676769710087807432495286193389488467028809906843213404067430837535950892524894301622490044011786222131368139032621513109677971117424529305288935927591367002216009338377941632523353450269609009166580558748805990696839183735974749476138177582515741822164379932941497542427907238880003205712687234465320840689210592164876336223563173137880582126614022658138070557384457977262073378388100827877882312934967195936303089211266740489323595917229587907385342456887714903894835326586469707414442388179119825054002722576660232868929407336373957201437038379106358400377099037263774909896359660411421190644902671089129169487262234434944772014044, 2922996917636533769502154878767046173738269248922032745442943075505230557395787276626122828283958750589928404453055188658089088413399961416452015191785159912829268292439045604753760466310197652657674219252200921647689113710234334353110949628000502360790197152844670894362450525898143676433190813375150171351066978763984797730739981843667678853431111885050235387840115615565323859461668445813408681471065763441889262841486517549555549108483759876039808486630019634442320085889991421346718721117618219448562930750225642595587050033207571045939458635142812801596989045987604728303225560831109700405240553037080945709054721791955326961377946281495433667842823568515605522023132, 48108755050848439093105755242945053477339006351298604739979648680129767668882229501922837871616549827453209507572171151189242701396746387211705359753969776301456982028208328506006278598521971267392]),
(1,1,1,1,[]),
(4,9,2,2,[514]),
(3,1,1,1,[860162]),
(2,1,4,2,[1]),
(7,9,1,1,[92610618400928467062064215377817685613535121654090002602148372]),
(6,1,2,2,[8752782699874960885637421884241516172921847993803864738389629369330574152024062968470346662180128]),
(1,1,1,1,[]),
(10,9,4,2,[93096282419055370057805950586575691442859748006814685056188013516923839491330894505339994990219106866516592175133028502440304979773387248331488184512638990156925020709499456523490006943344772828451600826311582783614810599298039680311910780751339601]),
(3,1,1,1,[286978]),
(2,1,2,2,[5889]),
(5,9,1,1,[1079330207749]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[258]),
(4,1,4,4,[121107198385824841888481031]),
(1,9,1,1,[]),
(6,1,2,2,[180399969741144731893066296740326686097629127526586421578445143405192719142999638427638896263741472]),
(1,1,1,1,[]),
(4,9,4,2,[292098])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part137 : Cover 137 27 := tabulate 137 27 [
(3,1,1,1,[5378]),
(2,1,2,2,[1]),
(7,9,1,1,[253956947398558503727856595775413217765277630232190288445460]),
(6,1,4,2,[8613707017165602279847022997353329063646325764890187026646800126579771870665104163629914128384032]),
(1,1,1,1,[]),
(10,9,2,2,[46674703659638356304962953440074827326027526313099703182360829085232600034288589472655432806408394458195013868307616224413288758608744324899314335127073674915614430595612028113209516222061981041731768245562410310717052022531733860018672705214341201]),
(3,1,1,1,[514]),
(0,1,4,2,[]),
(13,9,1,1,[1727709487669044533618583873012187489755859879106412264274271525861576545609906121296347682253761420643372875375914444397923883588264987044819292562487489640248854396123881112633918785349531584498002326100041335360339220826451634327909052851473405593185609301567173110969905250396010030875090865541492460543497353002394781397823800506087582203664788831990923177632951420941299679278846052768015912237032008497815313887571821146265200380810524356734812271896483389754484876334438620120318950689120037252203807844712248019872937205411210803356048800858855398040665794858039364815729203550044250251581326599439140662910439928177376509270840352877664109165333648155762380554716, 168330810897676278952587196254751826188]),
(6,1,2,2,[255959943377450794120210411255831035368090767912521632603014407381239694949417623733645276133755596744498976]),
(1,1,1,1,[]),
(16,9,4,4,[1147814513355473442452345360414622909938185532299050213125307637522667348319100247819142468292771051079488206351295827717329650258214832364741556493167062259694668632893538602544990758872514589185139120684206605990951132748792625662093064824393266993908229263945854370451932935559628665226081423357423110220432055558041026007594322971666061166003654903320381071764897987886929652319240638687915275607732622833287383601630974941366934699401737064957710199572462203985648981484291506210802100816531848392648519565281235588804470571954299379956398268098593006550570293442167859672633450429528940066502209210977513451757786328715847709774189891364914228738891299787563376921514432102364, 1292038995939145941249459498411275446499115770232490793685536173615623412485156110029121986300314085781218231896216507454815100765984077633716278010726761774902381354106972264055695552207061771333045041126026698625916294145343987458279368902757464421538363909065407295313781185215387327387651573322168952014045094276252417786681049271760894529290320354843421254700912696754637728929846255846482904675633710176210202905210681979154212909731347160924132161535721787555182758422894447744386659936539415686159804136678505290396181138566608274665459854445061996294884606914093038845093151296105439991645268150574976042383221397041747332111659848778329726420882544460001180631260, 129081607680969121256510521779458625673184967911845081948603378168151696084864597534408247825328052082688057125814313350119197978684061864162548177625729408700166863112190546588579831927788508801209626809933370192861483004876806918890790499511258893872124134098820203341701211]),
(3,1,1,1,[1282]),
(2,1,2,2,[257]),
(17,9,1,1,[2277911271389877578609779887831730464304880591402916913895196002207610654633829998354018154974723720954502015551080405105105187937109418778606266350641774605105879366602627371608708212279278606690923727784470368893651890006613663278618730736233813231196489066650661867755000052689873207093415986284712513073962352825082204650216633484019494097222926462429313292280512103798625329128563468862255078896838232255569015371369147926792615791752656934956502928143737883525935168112427535877517559801083716775945480047679491480459428923001707817608361300509380568744880148992536164048959802904066604536719184884552475170408060462674718518014710044904575513879445259825261635180252, 15683265438051401971593211218504601497125800225233901559499865033437737941649621596729044904858453328317543256440879854540872489158951413923341020069602535500797875345370396203629589118608057657572745681985981114457540031466143633724089655686705216860850278704000624361054083493292886378647098234078206579920505823497860474606534067394219639416864265524648965490435237158537575474601501506595607920735949735971279518543274310455298336611111824186243885756201648705848774599715417951342009013311630884158668179130415730548711191856710169652706567043682378963325971463746784440178474754445077346607514965989197505706229033549338866341774190260275838194635924270220646033884, 354067306642853561681373615965486841201562786328094168738551081041039574654344445149037384423194091235792421929635611174154103853565996799932804799983778105279880175761390339572739182254292114018910410873099537843377056297764365206325099755552821719953271712545376774795186337559823883881145768109526701591004944728398491969022765356363953051858448054121850531893013665340321017810883926039469132319840525670023481830102284368740656398724614279588003248402256988723761513238901138286314220858830711004402755011979254744383287959779513954605515300444218561930732666758828759211653487061102634199370324506549057467457752688237381767444063131342158679469484525204432229515228, 70948780992441778024479436037478574411288243660526097]),
(6,1,4,2,[43242786653894309039683834184529527520103650694862583941729043048830471518054880052856303564621853204512]),
(1,1,1,1,[]),
(14,9,2,2,[15669995666555897524414309318227085963719223024532951249460150108307454178158334733043837619452162363211551228345338779538411589290331928770183091770850492373998287696302431051363243205721935970970367316677119265972161141198893795627112589402177674017753807937852466988862202392669557653322111725690237090795072928898177927522794994259017731601548163548959135371054474600510368858120358333212716674065269768660235106629811191415297050128258168147435212735012332938346659960921627656888478649820942541101458689456739435341347909872794173952274481258368007831304171295467676126394470885929091469985776274720030707695247521729561247548804050893884558534192581245463953408476, 1039148243681273016503804778426059321992669729072127699726108724367597631598111960865063458237063475661024263096002211461371178115057165988461912838393022314329186582077882479036117328505625485517323831086954503762470673888614691037826305017587006086862196915299177954181120604]),
(3,1,1,1,[6021378]),
(2,1,4,2,[1]),
(11,9,1,1,[4129280398001328035074034454959997211457127615922487176475397695341313841275545037669577750969158248794736190779010351627533255178036348175788666790851450802139500221611601048929142157047528535915053413433955913333291275872487590002700546985686691857679019335903219192956317789992269449620391595271628454340109655864632124937020787331238973263878566304235710627959]),
(6,1,2,2,[730160294886442530201884789697572135337092255025163288000982401004422145255503450968069131967733792]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[292098]),
(2,1,2,2,[257]),
(5,9,1,1,[410740576296965])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part164 : Cover 164 32 := tabulate 164 32 [
(12,1,4,4,[177543297565401101615067468006302923437855198539560820796690799595730950197635194082110605989339424213961155732340189300906555722191031566392075642452682468209160808676478676148903022960181563182367784867402849604622588289243579248423816264612735044258754850722080614261911397001936693645406610187600666537404326394942742215124724072414159422547814664092113675780356562711304902085000184909565779987622222048078046370367898618662154540520932911725399487000680099617320018633021669029217673833504375323963265689155048328642327061289763151771227292625460438458741316057593874850690939980431341951772414335284894914672151654478621250498928100339150192968887182045367450589964631900124, 2276415968412381148100101642784368412282446985125381005935062195093024637040484795079475585512830176815770380522644600859135751407397103543441630592541194724172982155396356064310345075218272385345053498513688626685931507733801901053883656471213440637867333735549405237019332699618987999745699231919959783648596066016230060572479180157311629800511041980428648060210476643505550127894109681047606882962788426483830834107196688761203960640281762151612527626280307299539755216428267495446418298129496914466657294243652650411373600342425329444674413620092992981669951145520583351683506439150057532101993281417412531287015648049811085022091436409757475468188220938585723896415196, 335231191521056806037770421807218663099487076659117308328424100062211466118608502473730824002134744789688014128294292954300117391738188269351433880869813503258401477356337648357883333032556295488]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[2581506]),
(2,1,4,2,[1]),
(1,9,1,1,[]),
(6,1,2,2,[197618556708078312446663980910713739830821671199047439360833426009343111017976282883858771214909728]),
(1,1,1,1,[]),
(4,9,4,2,[258]),
(3,1,1,1,[303618]),
(2,1,2,2,[257]),
(7,9,1,1,[5909413910610584618057194385671228271896479589580001900052]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(8,9,2,2,[1664788869451545036736626585229736383989648319257477940660060851039755452893536059612384041274180444193]),
(3,1,1,1,[18350338]),
(4,1,4,4,[2272883978301041932287751]),
(5,9,1,1,[418653476014853]),
(6,1,2,2,[42988899900835084852451112345960335999066697239379589527765956396326120910873660981787328373841952]),
(1,1,1,1,[]),
(2,9,4,2,[]),
(3,1,1,1,[286722]),
(2,1,2,2,[1]),
(1,9,1,1,[]),
(6,1,4,2,[180407632609357777834001661900696601718999229007598910854039940055109667244944983390363533181214752]),
(1,1,1,1,[]),
(4,9,2,2,[2]),
(3,1,1,1,[286722]),
(0,1,4,2,[]),
(7,9,1,1,[47254182239862458400411053604421750044287711421621692012308]),
(6,1,2,2,[99200621633060876182478421801517362245373579358335597369358228377627223113247496972787271593006383765176096]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part196 : Cover 196 1 := tabulate 196 1 [
(28,9,4,4,[974480865914855116899776906841432333398489705021187495609071020426590747235105113127722613788272715048248046022516744209923129598468097038133493834692780923092217891980320477728152613536109993563454544274660431190411387494049326006148432586282768347361148071033408098371788230108667840003600740161962190024525640770037910744541748692873766522909214627239885592384688162474917323057290477955929809101040602350381591225814645745174965210554483981458024691436397445328036720773246163227149917881591046233807987261042371123574291636704713483642947392092250972626174660325745949250047951305667577725994113329371453310885138924262508669140902251704291840341164923433332543256909497548764, 2616228528667263635470304446482345871259170661339780106720788892533639893992936029962855283761890281022057700645370532184654059142105114538695610499140986605968418297617064990057510667830740120400120261306208231894005838482927486510645595049437848304744147369431746810184639478950027011700693024002477095800757679030366009220561034319618701903519218052112436283963968837115925621296657225165140456449123310535388276654922572530373710499214363710812419774530869057748156980077579133348122337602967809608420904543757845128043529554203946647531359371208641564525161445347652488260243071139889375407284941340302141461928752526205324017543028472273336619304522245624043850424540, 46432418558708935246181178359560552584845261136641316879573569079153038254691873672706494099527611022112446301274473370743904111277010127291411993612083874523997775398610332859793108601558223872891714695168944685908343999887733398954996045474200427430164836594460504574959386040689350330239197435781574898004696324343151283942613041250881954740456626184864506016894537073918917245045747777056279204180266932721284554872514587342232663264787155038883074891072165294605258840057860775594173551988143039017704900512110423740443747897318000315952589074324694681778718953794618812970950157306716619169767967217920873498157682002382628369519340065431314966225968731524490925276, 1399982801582883799652808312308455069346218329241814999108981443732874436989324375311819217112704486636304060941985152118951260639292158522681765726980902832707857505303592455811765330404690404859366799203945296775876560379577924163525244903813067745252835102982781754471485753609552067969645804317809355484086303505747127613035392991992255368000069015095327104499524450145035559676386957559749191002783106419572864740394251233039308923379233230930015172867967480356024540866355484458516344015591910701641907758651466170468014844322956783549387567177892718130061547928221118453490005539069572531568224728383301589738840013388810862501914630618340980613421262664521862354396, 677056094455622931017238730455014679757746644883384295840740955424718661719077066495226969146213567616097042814349684178271533000630170063981160791062497369996070088026095847415943305541581051076404758387631250583202125847170862426943538583840354881283444255294331111748019724693575177080363517769873292521903109327340419793857991623402015469680482541239011967856312248836620672690751134419764648449550306994372645486246186330533326918579987149027360034909672095543228475693104523033995719885033836998132627844252222374446345366730851166662771404700162753648877994422229531514321624801836338008638870420234823485742307159518133242403646336724810676106482744532708824432860, 323016486789231919191012609236953997493580916559129308050547682949748020129425452074114783501804773155982225051169448135412075002705338424690778504540670170648160721304472156209639563555905045209379451540631218804630251148272592782613802168141926113737017717535256473624450094595916178073720394657337843869158865112506787787414015356611116674440853567883179506856987620826093857259671147683489923402332936378412258765808142389565827774431320497073694922923843910898670138551824311663890532280465610525445454203779568622828763360680366297809856621840687980514845158198723133104828450736413327427875456223602930318861223653767438213206859345465620721361518681335528954271196, 2599416871966020139520965069083438452714917298162147581547199878381244650701749571353674535142644178180704925837128355647685598832207062770100911627246865864630286106648587308714792816681510745257957139024485935311847369504566828010353728584652756932923247640006418164118627328178650756421952486080788111592882146240526538299871785136525917086591620168336443116321533778043250573877623907413737896013400586058463277181192798450754884764686130246608041840635585622768163407913151565964326168620725583647570805031141313258091514900254464735141605163333633290162632716174175122632226352201404261228191752960914340883623976561431086582563840193017258786717952123125376449282268, 646005766014205122625959558263368122044646570561071729645070594009566299132831430089078274892944940574242415942387326481418561727060885106018685182069150372034379707455825897110569312475989608138485398981680184139963850244794499462465185618709420653259124857616938409261299573744141004748431123746589743394140280079749065765353046536609576382176423293218436097538384089686559105504081410981984457847208808831617743006444353546038682584572603926347204170998976536456181047994603141588701368408077772791201756238798656334355845971617344363340274798190060653733959223357134636596456632846115548258847750173447981269377931159645514288471760592925912617512277330782038419690204, 866473437831213326501135486803082549912240421471216918594816334487452223744546965387476989785579990081623982060943536035927135587626444396253470921769499673706735813175082373321702612029836757885350851839937009132736370706134351833696170639272246585485561475497739962096067134693948596967642551623306008701368585538345244105693542778455320023987789084892654892586775606970422363748336959821278559715971264214928516965170745329290970171382906922621347887774868221506991541047817739665742394855444521143746516314955760077382314297059730912415795151674330779423856058153188636481335364955212744901122667664468039659745395911723347482942610741584157432178005005755939838428, 969008261036840217268986620007451838430370506037867750550722095142971131556291082324899470735370843077293228211050505611612045267977229248073784726877186526215912012466203053259690594595264061799704650426469322280089076315828643883248560936376090003287125792450242330156807665226250953717909902655556021114482867829557272990782612674813448028926964420750471981855212338588384588218708397286292573785499721314345335037799881591640338955343662467248397829258166179624205493763568132594973660000257410525520335764212554258053370046588453523037878947370800730193705347062468234155311995981894214261503823401903084944651014961713769437186155890660492161413018817277390868256476, 339249796082499773739274336617728853100976586384666756162014781210541099391594245302828843802451838519198653008999563495238913455346482115145292539604814490029221260471501933112195506820349041555122298021600939149926175343896607424929780757135406334302037860584514550412266940718597370107344090292799666520720291897678180142054151728955455060670807141064861393321871681408135770244121638726855824428339706777231585731612593860510712752565670855104738333058627290286701010242757014079560133890842427623013388203970054679142247169371293972613576101998997610671022747085469272586270696159370332276281517377872716316316510193470401616648319806500384495561790186839204016733916, 323293210143651892937408700974930919949944415843470570446399818552464073075954882464640459633215732473774928133402260310573663367063000110620379369559504786062691490867659307314499041065279895464260338525542598676201416858381309622710744037543670372583597406142731924111337311493274025830289493998721389533973054355426563567643368320512100885382939423048778982486569768728127531943153424401084015175765530995596055374032170614877497483372872389102041559757570180966426086256361282039165685434611178917830232746140900076372874631840190051708747041924743842924362021091592427291050247341288434721110650212917698988608094870433855751965832481789899297432984843809513544376796, 646020319509209845135780153993870257297388812327197044864363229372205494781034584787377059252012319983902243995269230017811839446609212557678979185066661903425739787948036417485498373786806997582341832687907376948679130996631245754650702542586008656462456932178661918021586288915200976137421990690232024317593148661258637050177618161227868013667527617469836018062710792184277470862331570945066055410024221371103807740617319769176838395567904592949854028679953073509798426819369192535810519085120790013107759296296047748078641847526689043441531795806093494584445312440270882519370010567531518578785413182255545041392883409084592942843666368083017617519946493347719288834012, 970452052360998720770125388280187858075939561359927534545235212876083188834557872224114757378564488733897962138840228601983293612844249128340232665200586325193016938204829782245121448411164252277518852094470613269414948961992870309959679608842831718587831120729428670055502405476754371896630872444741379160914875605117751764572967104200414736356024913166844702526935162146238186849687258896468723023290331337425688224612815998906145992052797376455484659800015968273352541562472946977697714676817650889757425214103680231570550649515378662504029330936490445734730017471929747468989040869954934790295746026102340907018510333609557265282979929752864680109665256538957516736476, 269998802049815211504579245799346708218202710696793988948923471007819181339789097370807701170719990682768081753005749891608602390788519860039523262255693499578764673365465148746831505857518983180057424650556989941962162772828926691714807906309213408891063453490702552820611421600444243731422651696505051782521704187010414659968424191360931651141211710640389821704966335057523777503757595414213079262684823311382353267341257469666255164700338792017150536924473890883309568943846625000789480987647899094231940087114029628544864651533553727089308346277709068528770250013861097394973847830816106433339762633094558936343112912823758956301789643479853852377331528551956700, 1339023632660242029653855315633377986607139424328510076209374378672671315125594630432682793542309705238287754845150839802578067052643899662587923535060406393666100895320831904257917326252017570948009851201230370428339920633719497858918684533186966892689223602773712122336471177089272970394397973131058328126829812189062665064709793909970159274108386573183810062923578859153876277263157836488300197301564693122652821033442154847966430941229065431958348803895367419324203638939796755314479969035262271954954149427505389783142064951910688930321900926970807718123509049788230438917376502537671846857029439730690390939586735638404007856656596520684981636828733299535325975429852, 2308028485173222381807587301238385329935679778646706938744664706332462755327947042125264275057339704267181071636477627652245773175562530472792103631198851324406384554021384084474538247894647846936121939833533572832050609878356088503501217138741611353416188870609382892794612531332349604364195274168037809847911694155153103771138507950912461948551492729844139159177476040048514069526021297275129152955129645443861706063112107119493030759042365406975317035288188382399366833888758024173936693130055197949136394747751800663303472094042223222870768146110135294301399489176878742813413642423535087001466596067027922081053645701277503706383162316014931984788412093941431664657116, 1786540364794719017789133066259813038857765442382269635239061779041890041082102878616212611713515532783943933444373407622827943133245520721713114230510202886956726465931400620071617197416510668788391158293307181649237929463295931317223743197766617757466071647079388949382706956558539979534639045997490096213574019881333726423539580519336573709334626837896937099821002820029888713711908955674305795988885730219732206010317792770235909872325860537770589855146039454947847266829681145790248815512843119629620850927204913373319276730933870922962283448626871463260488805560843843639521514398109639408144616831383601311156326490296860456618616964184415752899582811568459481088220, 315861536767836291928303839623854134552284993119793691133551168369738159424727322563446720127250008718400686716434794321692350139822492470234010230260747532603777805122643959442915303509218685939654195989901744381649565676305131542491610627492993220007968000598860670879133175298719020094547951539359158889121464051784842555321648436227439274774946869719505468100444680258153335556848471849657873923114565702330030814528401277112283004600754837307283540305952122168317875661267434609631382677016911496951219124436592191749287339985958751637473156227033296829542825593871492667568099221504400490552714257379428339508873816054167094351990546193337254036915304896922173916, 2276690814576318331005176339549449001600107892929572556257821613567963707092488086246612917257988499107139664417132985549600126541400191716629510668252751239308567643159793201898285047163511418530108340815012871017651510140993842358033438930490620552829207453767336047550414685666455463775522470553207230408795309868999453147777837271102855752582404914228310804849141603847139651485189793161267668523986751663588024095419791032780027796990858102514476813270524541734014767570436901907682580274784790636612246362629410403980002964052638257344095859972229243744999733126983957323936532927725496769151019833393202542526060635771139407670095033389184680380418765491864076299228, 970164417553790117370587730582534083447822544007217675133871396223687716142715477035854563610481486886591271580713667932510747215431523320666843549042063691458672848527115339593947360635205042864836605615074905436053656877269829382455915542056011848207324796035256981248031495317863033085301614959919085226639785894528597261575652971430949865525795559339773996254140872430115069743792528902729260559449068589424048753006119357407421768065912867072456740354322435222912462820222024659137168089271357702555242414818186351236704251893847758670683647997083391811324787693736837886539756214347165171868949035508124186982989222817996798226844963423169641665141163800627508394204, 1616169421886123283441725110098213501254609739586569427515823154483894486321641628526850625716181508664655780123322261774516585042397411501681082116264067218054470469541159909050716301909540016192854149722447412341632556008225491832918263110405912629155772773371139765972371731924538632017649177124505453891017159786561516509982740875448245406761414548560701295059901882496499006182683460381792890864764854539094230942944510761291696085589874909055305646733746373776134701738943779651521511911081297018297885873014710394445068572059574561897826269427267634513950394303043224866106904372645890819337923646241891090084655585569991294531491162501066114494705541120513710781916, 111915968631026299435458072252099804999273180069237734372662943554698005529814376725293285352329763443828221207975626561336491757205156556076664564686165482190730596436567590669551141708465889704019749771514002593883630603658882082381805709123932407970411415602110570070534770252082147577082297406611826593551577606019669430335529559101979636231761859540095471710555775950879413274283860837733809221830281089588815456569773316236])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part197 : Cover 197 36 := tabulate 197 36 [
(3,1,1,1,[6021378]),
(2,1,2,2,[1]),
(13,9,1,1,[661428060195648923341704541912450578733490783904136677495784557511284932533915091883433915297710520186266671147760168498250850633946109172037223883364814487472718994728870942412835014658920523465575082065138426011112079296859956990302492517061700798919116563980816305447088586298314549647695594278214000035164142856834837763567343016723537949742066020738614494513831852386596309516035075868363512004208707113470908503233826413402629535097485850133448139464839248374662475189301402835549284915347140190596970291478222264172988640376688341738635936480525562641339784400534560027740047625412961116511712256313868781004381962332586104932367435298789051142917622983032281498588, 2386095155068248808247785744867084]),
(6,1,4,2,[35012651002639336667141910208066448464468371479105903163041691914435632102516953104530537447424288]),
(1,1,1,1,[]),
(16,9,2,2,[2922405866859896305160901425533197434812734958170466614718933628617375540624275795542494899047889492202879501143966792278996430220568286845177774596581538988829057509442793153528113270771691682506228681001109305056468167711699794044468072580930442939752510079796737139059273268300615658935013977983704591887855650859485176190191681939591102184285845579252070118146703289977237543292060403778784166371990874363852244537893220006173864418411337070677065980031285456237949856092730271943876515733595349111489191019954786882433016700679009823285572845661313789928659464688389362098379530327937224310030757200769186101001125153127245127683462819771715682789591579869698431672796, 677347052248899431119661573784309518425941086935111413335727990555216800489605899650385505909878968542744657319149162044882720913127050944726559902509526465020211893553535131980717314112328176822006958146725982839150665755019804341845712753427438711582339604511153346030191587591663095862466358123327531495252478400501819342456102499649324530801662854290844130283624701683357728910556843523634468980937125672214920971510097106538364358566721515603513870202737351551500635576011973708116923882836953284174210518942832223597474173055740874909535739043284825389705727513736119521303876880048195963513156416452833540595014161727432519467559353483901886669094776554038539086556, 1020178563425233084304810137689897611035745349046150341374635255366627949488310118516697064924587372807015982969274814919769763332821572326147163325993191942239376284130037935397213971077570660796293622406848729682100996161848074548121778208002600377533811115024543416552043358811]),
(3,1,1,1,[573698]),
(2,1,4,2,[1]),
(17,9,1,1,[340156993424596879016719491911533941947797936054154176746355081498303298567251848862044760960889173444107466803949482127051075652579409408439820240328289983462810924329868249668733805554194996060031764537382078834788248186668620545655347154411460195742827466797230379590204297883303385561723042916021784108921853049208928865323287607914438589483728021270528802826677490993461320227817895752638635739484224753574502391828940836212471994972872460257192320337225312242456610720776627376327895613655230482793811428766805417011660711876710939879129459064318166825796018896499791970095267926837625446947418011506461949090426374992072255271265087417977298152587922199573476147676, 3246864329988018623063339508173692837965982658675366363362031001464399419230450304654504171511525913703053716119610845560108389363461139430053520101402232882883476359217289734534898127405660477116894795363561150881465961100571774536790730306461617359097653580650137345728066067668138898075399213461611866961211710366514184649331283487267671938299669845490185798937333062634722015974244321293800911275914928931761742726733461221212913881703798437461082909733952023356696625295906229170668977508361127875775577722445766676808702671606000046713555125731831485745490621117195098677055934198911907917154741935916211491960541596553530420092965269282733526958177155853096142244828, 31407623430932541297442656503058979909801298910165080143041968222636693077953168683502314579299479943873590322956700108906009304463686590647284609999328479194640975370957130215784114948698021406465329158348944726810162351803283470158872456209354662560409252907295931575970024538171546175211632181613704451383469399065995910867036516105488013760186342228555639287204523974646617016576248185803743377600865351543627710596681548599477626919485646636033243631223610465064438146472618732338555247248701652843040067188836889076006002860870540841455399648225752065505690874259719017921345015529294090751238965933852692504420686406758441839237759734815165492269491757248241096156, 4978581535075863759733457498726307865341714865711633]),
(6,1,2,2,[168891784975579006162229364720983754298792450123393337158084211967923655902276505865027584860704]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[7747074]),
(2,1,2,2,[1]),
(11,9,1,1,[62813438044287597709576320965204964408989902037568520199869513281191537112362417841288182027773359814675583387140477440572538181079043192515513743919028620833760482361607349293082548100916648131813087437827531035955141421378609056144306815810053626689992749996286939705710521695886548456029614040679736850840240293712714766378649185088816476840214041212195097272439]),
(12,1,4,4,[1108329172689887859699244968319438625969986387185918585966438533845429286406616336429794764482159973467311382371976490292042528832946280935331035765435448935237787709285821940348091943161700754650160655336835842262586959664731032170634644369633487848101148142845375018250283006771092778579349097374967226526133249233137319089511922334349294875242330220958822306496685045225520665337241638018094906324145928682924634330048786392596568460950714823628183797653720973546889964572858611419493740574640129145578910876089023594693293821701559909308014531139776085213291775208997288985410242354063180938107876389406171597298540412091656438983366349916931980817898561843953503148439341162276372444, 16260260061968722290844286568731447653852044609992587532545540017488987196074135522015115016191047237297387831749856080722422418569970296042619000641486119176940489677924821837308326259835765678302054848043364094907041871139146663195127929890409053581766267458683462891721376448402276933923285359415540564850596235738016566215649912665675263320574215237621167062433283706838795052765443206531104168347765206269376812954084395159702614005252846574627607202941869383727334313154445481658838637464117776062699170907780055799110175630522842623866406769474185547776776969675073451529036038343280174804758819875032438321853338251278149425512374651311307257192592188940907454684, 8080019027038931935015011480651525819327322607899380423325209625729714919407502098884265250591583464479167251947773816225177851688718477152665655475374819045975095536127043121705091687885562718272]),
(1,1,1,1,[]),
(8,9,2,2,[19602636838130740506909276232366657671565291185804343695243712691086983004634728873834726579490002465]),
(3,1,1,1,[5378]),
(2,1,4,2,[1]),
(5,9,1,1,[720298557445]),
(6,1,2,2,[18162232102799450222593077903373033594116986926404357636816980127832961396486207534200660813174048]),
(1,1,1,1,[]),
(2,9,4,2,[]),
(3,1,1,1,[169121514168066]),
(2,1,2,2,[257]),
(1,9,1,1,[]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(4,9,2,2,[286722]),
(3,1,1,1,[24945410]),
(4,1,4,4,[9474752076250890502]),
(7,9,1,1,[2205019916350091087843999346125170192462365075481745148892692]),
(6,1,2,2,[8591588034662748176629150897385748728179198115421613441841956422103132591528466389808034814731040]),
(1,1,1,1,[]),
(8,9,4,2,[24686369549088056176784347287538263796755581746899980359682218601507795762220378357765409])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part233 : Cover 233 36 := tabulate 233 36 [
(3,1,1,1,[18350338]),
(2,1,2,2,[1]),
(5,9,1,1,[23738627164933]),
(6,1,4,2,[190493334090317427061416530210351627268143335663335510249210691022769187991975659228558265744875552]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[860930]),
(0,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[17195557484169704288176846986991887254328718008624682345525533681910291219150522858852028501196832]),
(1,1,1,1,[]),
(4,9,4,4,[77042355568386]),
(3,1,1,1,[865538]),
(2,1,2,2,[1]),
(7,9,1,1,[474046519749318197613089086420029542810565362765861524261847060]),
(6,1,4,2,[8605455198730473588506293021198929816171583932635949758577989633234842257773498766108060031140128]),
(1,1,1,1,[]),
(10,9,2,2,[87229801220413496227693808983350664815459086502899726989746159276017923743764865303522688477365717676220496031681849985625047699015631583230963017892046757150824332777942267932234933688689645682158155868009456889069280403359262369311684368302417]),
(3,1,1,1,[303362]),
(2,1,4,2,[1]),
(13,9,1,1,[1046848830980516671517058653287709268043191117085482936264204401124792462463266240362972399980123019070658946383121726158968389644486865968890652461153510227058587611002306109053716722119592076674278095214128225224692328124042549249117313061811943258513763311238393977426537599844339240393239069800322028468451656863719572292550941100869104166732671368530516819784047928066880389016095575253805300586790025126987085021487676327615780025345842500872746571222809767812496553344643596386214680590960359149136565094233823162607423075335684355976184210327491034960760022997239055712732499002752566234862159902051911173098920962009588481075259096922123787308657781148997410611420, 943046972519853921207420818877082380]),
(6,1,2,2,[1666511799967130443150019861942954967251030001473972911174450948837191259775838083962112098992128032]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[30967042]),
(2,1,2,2,[1]),
(17,9,1,1,[1632428137675298651226578599528560165368729989108918084124579527509255712027838090950148970174165428217347649120524118114650052924916791667603610468266197886592374644717945185888345795784136312420026880121534190991585068086709323876310432294248626513203472545021439094155910116129456220455782404372584513904994479453841027187402814950919411968798357434470066790444775228840731046271922346311019998438060468828379714415454641761011836716243564704602718242856173166005740505459001293017888963421737508355007666069898917363404556655807330940299781772888678123669891345015678855110957410417668358544715499569471414867585345346303330783064240493755052689363687735874811854853852, 17125188535411057520357905536790670578281602622651934842055491584510190362566296307411894002622897367433599490283218841205135387260504363741191215823011110834467997004367898682402610941408344491172652349297715209450944830963388065539286956678277044182451839161886948673346234727496834355560923067125822865214719643877338932661091030017635528445523652879841166809096200998720374686212719408422831167605311015850439954301676420948853394599349710873868433106523046575732213298675221494271246742636576608407484165222913909784840876958351363717741970023085094506326710022187719716197279040258481570096394644628088727011202391427631999103019566902838211899398712720282478476508, 3555928234473219402838626155533858944984009329638377529559253075787888218889698505626374934088117462704213851648056567215499270116500088655210885900558626183796394301199574885409580719811450646246093637227801818381918371548538152914034430813485974210234117038688095569932708975211756877441262347915730790932901897600241150365415839394590202303558149337315293075750555378226225334077086466529801760356218275047167567211950238020723751913425587293381892690052213105087720287461795687304733082873166196071726574931945788346520926958985072253605213711569615382543376113816007234639825103808447549086238006551533924580036778649976446811531085477176613294238263729687019395780316, 43942741758542742258974616883343504787923622749347345]),
(12,1,4,4,[177620713093675227093399214281296750223785071021834538471500760622315866416938870657424224868182602893992220571251598499881065762332543361623928835388400943676237815311758706618924716226050557386567683307653886682407634315899400372287143855171476571579718605450335288371579039822394919499796711557281139752974339048150503183732907937818344351213157244675409943292000804048627021767867939264779452303316180357666928566856615726041941926483918495411930708489303263375695611847433018652927065338323424297593682891069813144871754827480676934567824527640860679067033190155174629915505159369776673157477200308853552713891321254400904593219070064483071247459802692100026803236355786915804, 354067085973059433253532440266813559367630715725060120123925259611490605149515393775386619383022804480187788425830631102023014671875958724289634086888955633193401582019017113515956682641876911400555744499154897097768162484982106740311954607665831927044853539654881309126227675825735471691435315115528301028281915704621955203107771242170001356564349597315934168412851506456639476159453558648327010694005393475113903324253890083863992739109336525950858282855255817372408146821727541926688210879029286873365505748310957045702990900063217734971077739875554249043247048782325203349974061413431893176018658942064326775259009769687478050005752211029001085416300508594537764741340, 664409557350939687081035249122094307341005093565473149247160462981417150152310566595507593479477743948201623820103784386986742851366371571028828827171710259381440228513961347297958865466818560064]),
(1,1,1,1,[]),
(14,9,2,2,[36035685315031929498422682649841432752945379830716600453522321813653993115833555597778096644351201129927600749561083366170624327321448457537825721569288029154335878353199637806197843074244250173160980172084179851126347535658166074837195304695885576557962759830331651549868473515816286748552500863790512253504856446995187508183477942720001734406405530405724855418713624262669025672676142435119932103061331355932814539303432736584307714254584053257324486218227067814403144940930070709826315011366120657455662391689226282943207617269211149130370097510142353052356889132662535485486597692207784027300998753730593967472232559158780391591456769464660995616009728910722871343324, 1174145753583335907639603702912084285015001607976061461469466202275723324565626588045441199462855427481860896193591331557712464551934999032511995477542002655965542658653414213277372069990083028544833083605049217525417828016168306696947055159490408929316467507827535733894943835]),
(3,1,1,1,[6021378]),
(2,1,4,2,[1]),
(11,9,1,1,[7268741178983297998011101696709472332290822705575384715851039701495557298175439639643035772988511408879863872123044982070059294337607737854974517412899317445358675639986687614780824408979357483018332280564567523621662912575364549633066417497684203514866900303078467482193673313963139968381064665275051358878842439865272934752188475530726463761755198559663161355127]),
(6,1,2,2,[8751173424402108580043030575077985947649330296774208083865791582779284548408884532975690697933088]),
(1,1,1,1,[]),
(8,9,4,2,[202056702060435369558056192921823759847941766894070918098153318657488555530346001279232059406522777633])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part269 : Cover 269 36 := tabulate 269 36 [
(3,1,1,1,[12616450]),
(2,1,2,2,[1]),
(5,9,1,1,[18126949770854661]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[31252482]),
(4,1,4,4,[451159471542026502]),
(1,9,1,1,[]),
(6,1,2,2,[541215207542410283222957137077441973727294195800841352884745796168221778742075009631519928280683808]),
(1,1,1,1,[]),
(4,9,4,2,[2]),
(3,1,1,1,[2]),
(2,1,2,2,[257]),
(7,9,1,1,[94850664297182322804513294948297693568386772165117041717002772]),
(6,1,4,2,[2310009290391024913666645067084240501823268896238771794442596571652331019374471982200570903637816066539296]),
(1,1,1,1,[]),
(8,9,2,2,[202039360791977407169707818361753345736480411191542579917794173943947854789116873484007968768190341153]),
(3,1,1,1,[1146882]),
(0,1,4,2,[]),
(5,9,1,1,[8869620672102917]),
(6,1,2,2,[42966027915432343691267811611348271157421743592612744109011508375716504621539609046392213464151584]),
(1,1,1,1,[]),
(16,9,4,4,[873702700269964839834254254413134108127779305327260505181677962095562923929873994523940618659362251926371943078842723054664998950774640375939592019772162580571293119081349904172693759399478557019088604660512012649067947057220358106472964104017513830078903704563095294275513114629921366224740521766657703238917639912013961465556810397732160016141549212476833572283027298966645364758500892049210000473132445830803462217811504587232100387985566269425201668694882743600846036374877562849351429683808498301548409136317748093406872008471269186928599368112510452943064826690902300920455335287937530054196426857015634955118020039489081373489669818192664299652451293940626644330243932124, 43811549797722551465911073283470411843481688105579267500824212248356099921636534155619203433012899920166457815715380163777609980708534432858088710889148659248597430134290716813872477823151135066136931342746851298086029736830339003719116930515835722089582718637099236977140353468323493951541779347048419967431020405192750289525496692732441411185827743382419421233449558006897701902102159490239886642655609699633458606646340132572926785320146064461483652173144930089640011641817984643238716694877883660187955257761031188648685493127875744033710272584935202441780228140968215987075316642805571655854126431490150685982139755920517875962627791947189226529571024117980, 36896934287892733628109270961805057066469721103970842459027183572282142700924231442066837497615388678454691542972760191343709037233150562136115211746877612030943211478711521311896321864373622976143528094339431772023258256441707429844265838488362247850934894253282662717327963]),
(3,1,1,1,[3154178]),
(2,1,2,2,[257]),
(1,9,1,1,[]),
(6,1,4,2,[27391945173770000804423685942849177426800306779043336675398665287303240031268035887425699872]),
(1,1,1,1,[]),
(4,9,2,2,[860162]),
(3,1,1,1,[18355714]),
(2,1,4,2,[1]),
(7,9,1,1,[233757247763811708818573060172607119374483172831195730077595412]),
(6,1,2,2,[1306678275889106053708039528564959386718119997361607934402556120396396415818998153739835854350213152]),
(1,1,1,1,[]),
(0,9,4,2,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part305 : Cover 305 27 := tabulate 305 27 [
(3,1,1,1,[860418]),
(2,1,2,2,[1]),
(13,9,1,1,[338713726197035447820434759929680806247813017625577455051942303414253624475047438788701592547397523683498022746359642547067358302558686775189338117253816981384026582386324887101053479319339531689107948141906732797367001234671502512805433441891163425435868117236469097418335682560093818988838180662870402735127382306401371782440509740111867581078336835760362765140440049167666081334797986729132231424105284557258949462839741801152033630445332718571483228376828266270155881111864264209640452936481796585427252465764559676458076206119976375864296533415031985001808987813514383564387924561023611724394163793609839696852107571240547963033259610524716577280792732939667099115740, 97979836345465009935539742923090435340]),
(12,1,4,4,[1307406346556155100137508234063963899596369172432545739257093136299740888590387701744878672272430173947147334580091581745833255296256215163416867544208126858670770051445218964128612226305169075762652699028765433294698606471983382479010396056555825473993617647980784781596890737875116160139137137550195628824535984159633107601464089655434555827834278402265445949386708510960338932240127905908297857330375537033096898321420509641800299329830785478363948989348371300289385310744585081013463634170368716226132112273934650934445984676451036118535431651444541078755044441088702089131457251392636200848460925010794419436720738121306633948186944718034842257773498766108067095921116, 999784467709711054616201770678370299722082915732936754681709114309837427691014468417869005829901435752225795113153840147523504128610069591371900203194005404778455928553105657746409396435278674817089450005986646159841189264919080486450661079138301492160707946522216747933226934392048633742262750272944945697081351328393462313269362604970720877125141113620858050831052014387464827456447861879857718605731894897685601800039603155118246730325931037761912747720770009307474634912125717930382596174375340827665661232355347168253989627896406106803240839071396131353702049875232786527451381226982852939571094265924677109082178896623670589223005475758471614143903907590914437079772, 20338648835553476241379528237834198704356153602089142386451120300116330041887024214802961796715813844543115871721735591470048542884216944699355731580562871188587723599639164107675738110921468079168]),
(1,1,1,1,[]),
(16,9,2,2,[1676565569109183564512624193496197347767236921122170523411326364004560187663221068334044531774770501222548051622413788709046252924005482913318256356122275504741180998217999917249486782456626308007798867417880694374473547465519196672347669952556863002541575839024928284548447400500160851086553267911324409676392441246428759715173106669305158231912103215448206076889829483247823447758099045613136977402857020594542729580336966952888201694375437974102429835281415866646206963815056643460750902795939933676833137054083349445034493793074661425028052689566721773156644354537573968615132149259149869144192677542491212461782466657492527519000449460067496524962525195450201407774940, 327068024088955662468045238741690253987254728906218556749926965750630437336371083795778238731163175822822500626856650320073499357207633774161210861570094950274445919467029593955090687844864150198376728063799480011670628834668706568223001315911488950802884301302610279461748159586518349722976321370984456614399200346001931248656596312817591679030087882654681914714254318632306517707417150605120937111605137424144517492557823063437043691443150232452449819512870684748205107414661529998704543211040233216534242561010823253366290244355502430774956876653015973230398576276142161049855368742355286639510934512207403230360736759543614872501996209926032246528356574951843286221020, 230503417748937163428098652525003494550501496807417544280386978176042449316891547481957436745986781557126968435155134749836192167316173942497083635873014048425421649799786439983052467817524348459795331493665626516194379967825181359160860230196172451261629434418368892108891]),
(3,1,1,1,[1438978]),
(2,1,4,2,[1]),
(17,9,1,1,[112034983625859738551720325529000567713680919926208639065066444994215636860835665614813309569827099176332865040172174856124587151405690534973876774023997500335294186223795873060575134398094178937371807689217169381047032114104188316769443190467251580339734509250704646766291265145415720410747055129443181169004269669785644291007805099331476878152739826846271158897463539949399650099261968958142542947064049638074780915911590710171559528919047151705335322725349795618804876100334807298938681873604266066522445375236031763947743758943364693253414946472965555488262674569386954039060348821808828585276753838317386621959534413254624569193139427793920880146613695557828384932060, 15395077597714923776602183412230674215026210153874707540314822274872021539784592674784189828225595999774429434297447977020650297023399692919855038755853371683655172675985752517883439219434604854689379958281674350439138623500114645937878671055919583052943775642501572592553082774109230217854977038491142749527442596562804623925296044499056261677815950978752528904416427062179044806350906449871152735882802381665281819491735305847088051319444967201701756036631000377216209509887386880843036011983032506326637190735785361447499229704930037663708056015194983305973049478954728577185934309551928153909238886188940953962307725618138539894180084969014472135540635590064425498332, 7136837255401831767414070087554618845190430953904510620600867615096097425095690737757010259717066032665911801960881169211702909277493139509103129778821296598806450241557410993678940791738268086022611751090562437902635806335444228856868381869541365697123410068290822543461284083832291189823993401874829602238206535597535244941903315474821165954433029898616033094086134489977663180968548556157734937813188313971643122456528751430545284536079160618012740507020760621601212053312007368663194422859406435235303336989767176427459681229321996881624430469711887542555267900045895625114711138209509605196218952706197987755146362499601566518971278031289895509139914078421639476024796, 4743363382074369280598352781745203928102892163544849]),
(6,1,2,2,[17195557227255524754705002286961231063028537300249019549162034915106967744366536856466456844165664]),
(1,1,1,1,[]),
(14,9,4,2,[315873808989477376207368589121306095229664705518109339472848449257997803932244331129119366917712791957841681040651813211718123413032575185790300568612499653958913203799926528788399900171563531716912178656989522145168415982186811208431685194512609745200118357096910138696837860808152346290213988458927621956569413315344111924660570096048288068788048227745377661862637005861859626136236879660451631888633275006681354799678480312103076219408735962949643044044341714797281513747720712472050033873358605630687804210338103276149348870954404060994455592511626584689828340718953585494180062921471953019918448667373722672944657246038137522798259099695586467316803089633116160476, 172760398686128347142595388739629940003225559996019570620857930396701776498226224438545431252091620392429313864401275707521177269671197119291514410311092312584865038393235782970975267734503494475003297036497267098056356669503006501888536255977996848345880477234883573580870456667]),
(3,1,1,1,[287234]),
(2,1,2,2,[1]),
(11,9,1,1,[7234832547077931565883255312588050176757183410329978193552306432834790032592717653298715019151535504150075192631519020234967154682776696856315622911201389303414063460859320385974684664761155140573319804890492248932207876197195436783462176244488847135930339188382205300241141364483906632731645300263246127077880493354143901951364360744617340174344383683049873203319]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(8,9,2,2,[211669356022464037618539397735758731366285800589871404691365088625355599004753223779196490849307852833]),
(3,1,1,1,[6897922]),
(4,1,4,4,[451159471541453062]),
(5,9,1,1,[17329213991368197]),
(6,1,2,2,[223358170113324108078555883955198217864952798040369475028781922617843862345297471883011013214495264]),
(1,1,1,1,[]),
(2,9,4,2,[]),
(3,1,1,1,[258]),
(2,1,2,2,[257]),
(1,9,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part332 : Cover 332 36 := tabulate 332 36 [
(6,1,4,2,[60131809981577752506988925035627694907992432657260116517430534310882697952312012170099006170726432]),
(1,1,1,1,[]),
(4,9,2,2,[579074]),
(3,1,1,1,[770]),
(0,1,4,2,[]),
(7,9,1,1,[2206872540596293297196464114460311333289652731358883860234516]),
(6,1,2,2,[910551540414812921037645367376538492519189939268249864657218323516794952319192888751666505974046752]),
(1,1,1,1,[]),
(8,9,4,4,[9801636364052263511452223557996627790421372348980607839876735230464237376040680752878997411463168289]),
(3,1,1,1,[6146]),
(2,1,2,2,[]),
(5,9,1,1,[806001580482565]),
(6,1,4,2,[395145014891452961266425236156073161661563900828721454329350613895731942642350622906288970970193952]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[5378]),
(2,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[659598030612977075447204759719578165874151415982661064511150049447225500126395409302328181023264]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[6022658]),
(2,1,2,2,[]),
(7,9,1,1,[2005580893037141236950526402103603088926256827356676669460]),
(12,1,4,4,[346976396948677325721760760763891816970406257980655613645608140913353411968873325586095911779097661513520242759771028789968309024656062014253439272831261428108369220262394294676049320604212876467539733226518892962971760737454775585382952539419300479982434325705129972405341580743324647935657921877390671205430334271138503055880337808827340604257456444646715718840551089746930221094481348236047813573097797577666291885598201266826757101151242333556060733915388901613482124315287171116416294413221830109788615218724187149437545758982158896215797089253009520767948335638063041164307196364839804812544231367843196549289577514019953457238073297226708863816248070889471665483538485002204, 2279408181559388593021742775416557231888312174336898994367736156291883513961395140685525770271320259580018676783270481964790235765143768496698273923473557221865166170183562887178549110140297638214845280637234826033266724488950710058231426648281347850307730744537120996075713567960187005979388680662634414115221722964380975947277599103553487994172836636569634055273938046482961544539427974508847637172273113157811164344666213049429019824955459073425626252428801574228286756823408371203020213028187869003775500176015107253212548572993445511070950510980172038416872450469084287333889178805181218946557369503272495427622546484213355364768685460124850507510982229611116507209948, 1992041479163431598294055118344072915543517243784779709949308938445404307394628242750272894326651241022189283685950807375433164057410007079034367408607436800806420596724259582021804437724487778880]),
(1,1,1,1,[]),
(10,9,2,2,[2016191274475110825782853625171593481117856396487007826086231884787768592164700317609762265915549051827473045497779733823957411268096953865065469731180076822059294326275064924537243116791591867506779060100724442569592008572514847772334870282577]),
(3,1,1,1,[17154]),
(2,1,4,2,[]),
(13,9,1,1,[343040147021118281788361018335002852871454970662788997187582973142458705084649412359439333508333423624669884559314921081008699086814794948643530473188832073709692273612323334545225622747598419382081438925566906018194317561720936109534565248002282460695485479792615588781228712642315845687043878877275963344660916815887490611744521640127964044308024474101487814411601637085614018886930973904007756882458265877990814237906462920396026750964388561617912643483470462688575112758520602876608418654761812465391686767936236139487756049664240432248526921058630958826669001410273400314318640876874301312523810310717718342793047937600714470164976704880667057704514217718127722829276, 102584702771570330553274127967776011]),
(6,1,2,2,[377964797187233248827779880603143049194125379381643120630180483612667468464507782639727543779655712]),
(1,1,1,1,[]),
(16,9,4,2,[288910307420287061870587722830358000506221121948479097476279983944686667302758827513564261993558031149191729087553548081378494907487031705058011969081878395575420829405328708769394613414649514790718975860715953862645935029709979206171317333091101509401100695076932666976737313167198744088523533467983680176631280404367483420431298970275414834502313937704858683144840092005193958474609421293213533242841442357785545475640897123876721477289836135594137608028089389797114031549496099286527820052274475918032744915494171570121185142830729159039728506390374680213898699171418049797332599954709014018042106038353137547095092234877479829608827947872949717237261274269935206620, 288910307429887620807163755719870375253646653425893566269688691557007952491072833311653415804578019364931670844705980166257548921338293782864875387411806154606093722651679143579303028504942733643855284262934838823301637990620990354084751258510719445194054056186847823748961874752118738524483292466698425598799450889128141211127603264293893949426507070390915129101527246222087413014643943109788348204056717434743394951293282380757873945127269916792663789425857935310970971636357433657959551938887790718300997808647928436674393151858223182911763926924592037707865887156701363419937977789319562638346024003223302699288637328128370009268006861128078222624702307334363597788, 34428168390066955563840656750100041004070085311964750443219124621658295718750723068807537364831174509949553603715796118072011390455293014066855119776499970960482094376591135157353018424233571096481482850481561975280551624051238458787129993739484830881802106359540064125464352091]),
(3,1,1,1,[33833218]),
(2,1,2,2,[]),
(17,9,1,1,[985955189118456830848606913308004205103482306251385596955499443815510990964708494834578807725515684422876266462682899189106125864155551165789174564380385010786928441886001448682523429686308405545138691524242298576806805090651879524674612628022850993376108861087820454492767311758220552580054760522995027752514573054593618543877684402476782781145554908493760116877357082686282871928452728280429968778035861779346206786740468588179109262948565796948141202403511882803252671638984819238380593041404819673242777619782755592164444774975805192600411703534335970813866422933614000141107147714263211259811037649503158572933753098447923492258495742966540451240274968911372227718108, 370030638839741112020025742267910180500967863619180285983670394994781222247844710179834979672037951400835905930806897881001262596527784191520868261416271981171451389656694222439556832699907237229466219140473898380317940053296518864486923305311896540043327202089475472819470305356988726186397348778464736651596425608445077690787411843538309814615167864187134642112894250695172264028622439844665629149366596088751194672677418397767412694131578544348132346530238280141996368083813662136028603675826493246852671729162830838818518624333656884951224240358254105026082583390816708257250170639673299734568462410925874759259407351692066514974501333704579278069539692412595983038172, 31091764433485425759990554345566321634752159464489142081975828092773007516441132729590494902049683526386384736222342867517717069676090228629338640318576009073416028616358441606527111148387136783583982817202421670383082669838588479023601864448602545038334175150069456637923651117904068918071316675860993651813665881800808309435882785035466970996831311706820920537333837914496344176023583488351800543188314518952766002321443867600028663702666698504362860279205753914374609548339691646946848899555021619198804501546333706333026261555602891088603251853775455381279528842465781620927298883561139316202042610505644772342792135739191627157642952228757250688573940558496451304924, 462999741994411940294925083598540455176715943036683793])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part368 : Cover 368 36 := tabulate 368 36 [
(0,1,4,2,[]),
(1,1,1,1,[]),
(14,9,2,2,[15381083519469222973199474048188100780795071584683704638651030354801730527276063178536650844423910192728770066464368374128776570836655587762965946501911213092533791302296919293492293788703805506924393992470906821197737138860980009664732581666366246488916686801503674930954949553526880042167236474841009342144626614525910282617003022498058838390623808788162816170684922012142786983387436644833505935276121549513964644685989443875949795215997169632690753078129362077845458806501743304047666862561573479043875157486425300122944603391498211266104219678889626713323228749576897234327091112393818244555274499376228557398339798568227154210593102536315129660889973798161396531420, 316679456037150162635651357697118704055198820694756453079578256200479326870409164899662922820271734888654016010473821971330195524098146750427705542760543988235064597093476502620904267655503914629580777787093961992734070174535279302311815926258580017939960224213166669241314061147]),
(3,1,1,1,[309506]),
(4,1,4,4,[123377958267740059140669190]),
(11,9,1,1,[331932437779699407182273985930180923744829616140108432506734035633567697184613798318212481173711781117502281137533497226710101057365204831945809472825014206111457629859780999022400024793979617364375707653178129645397979074743463540919567431194348088382959802805506493524783642467338688414145334099274970556254758767421517690705009574626251909480487443094331761015]),
(6,1,2,2,[9242036775858667405030734084623158887376216696543451786253451546475876431139023536722650595328032]),
(1,1,1,1,[]),
(8,9,4,2,[7669746406717766763022606363669744735207307868760590870322519928643607408362628143654561382689]),
(3,1,1,1,[4941302663700226]),
(2,1,2,2,[]),
(5,9,1,1,[26183368906962437]),
(6,1,4,2,[8590252678144721751400939017360931204390895831983670856850229563518534022970229388041466996899872]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[286722]),
(0,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[197572648477425027590172315668391613057998384342341041107787670928963823038543145090957034127647008]),
(1,1,1,1,[]),
(4,9,4,4,[6308098]),
(3,1,1,1,[286722]),
(2,1,2,2,[]),
(7,9,1,1,[133866965366462682680161915716513226100461679409522600387091]),
(6,1,4,2,[188982689742807405061993576428312463073003776180935801208667980347441702095016255101467539860193312]),
(1,1,1,1,[]),
(8,9,2,2,[404448426043916551600362257441429298227999242862507987706260469585321944828656459706616031973959270433]),
(3,1,1,1,[6307842]),
(2,1,4,2,[]),
(5,9,1,1,[2021664738514693]),
(6,1,2,2,[420938343875526525660144983205811102840930893318767769387315962585789943134250331291154157725860896]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[6021378]),
(2,1,2,2,[]),
(1,9,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part404 : Cover 404 23 := tabulate 404 23 [
(12,1,4,4,[15710972436076734303844503429930719572278242998759218736269738463370366761809659233632041778356579540524072597631649076444145934367696088690572498901106495933541685407192487692501573941619196495859352706412723852532859546601076008927873468821643112340395486057938046982352349171843096607269090356247131476043704103853740841713387784454840161137732157509709933155871071199894931432964302014295537154297045218391896190251337923475474705118455273482554776110878103545531144781588131591595158157716892119533354844623553361769678720990515240892000436451189042418678333173509361477603396547340155853668866741172168711675019156541987097216466556711985455667067410531262444626652, 3268492518214510582860599005472381121853385703486643781437155862818221945491451231638022990472742232104262909750009460963102480350929648328543564026972691914420711932010884642280867886286549429036288236641591570694245723619976767249072636372714189700648637175341056672800190913076096115851502661675095184496949083357964330352675447425415629269330476665322854448812960055542053265559709686338312348684753875498782014844872886291817666687356983517921329117131049289181957386478445588803213811138814786887768939536361194834756517250656488661747872659509196800970729230604921991003232143811863099927465682955188787839452315018936352029362894518738874806051738975745566884060, 1620785942624047001406026335244878021963159592137816421972683111206725288644187322897785503999856235961678788939038804687033738644830177776462118153919876398243575353043445629065208683864673490240]),
(1,1,1,1,[]),
(4,9,2,2,[6026754]),
(3,1,1,1,[2299394]),
(2,1,4,2,[]),
(7,9,1,1,[1968635962877706390317321471139126947685617958891991865875]),
(6,1,2,2,[266293807448155369439649266175585674406908237779226527241305074993367579750342209889877377869414688]),
(1,1,1,1,[]),
(10,9,4,2,[69479898063658313824570326776886769227659393720732237255076609536217253520905183666744541601863831038117195378056151759877855116709043467840189217613352728025559409040806124994495810259334437868032751656885683943449857804491048926314496081]),
(3,1,1,1,[18637058]),
(2,1,2,2,[]),
(13,9,1,1,[2599527496382451723177583154065330053166006172274428411067524671419878269544492304365354689497835413680472928904189776477267429557415004331830267995366824137393092289139927013892923695925766901115303280279924082798337983600235289572615252953320236199404095416198236131478294473508235346853370697516927567042452695091075822076336318226453882555031685531473630868722603590953201955375857354304579831550559898852401273228295112881992964362135185092096299248334373744169289493953085147986450915023207155070194484955941777086140949927122976825920311326707483929783810203383508728088232399313470802424723629012214854549672497950105108495213314806764847474789219195839770328556508, 19127766260331001964806561892906251]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(16,9,2,2,[646293927437954226053967842053817125279612528249639526715830564344899416708743032260719050243799379725179314168206061647470165951668869999373758438272945196074436475022596972481952783913461487024354939756389775236159719285118859246013262733303083256963675423913747558073020488452343640750047906654102275608602994172591807758852566047612000714284703056296093284434422644779788387577581738562151072776588818377301198005113976490951346038523318209617525298786714710399449812110088145987508118575244140639120978122676481090168282921340642440399980107140003191119167892762044824369944073220963283879507788345021397243732535304053984691594003754652112861375050973113116262400476, 6859976977910763346935769246378227099439293753733795157570983195618116234461858651144007718280729541711898926476781953169730162911895428423174738154910276337842636530771710594179308438917426737301190270423978377841801868280375831154155074056662515412130911090056363222701528320099207293183093944552417317703371040921887825838483828160035597969966739563144709416238387360507577783581507306273426797879350704596738162958655450083264171497603983426772512986627141395632827085229487843810984996545242598870669916860279456591963869907944613324901690318798095812986281835426530044720772443661468910829231758644742545180336814102500877721358913809368893466243791092432671531598300, 6262081968555990170572914804978786779412821385144822413469964016434901182654893980336573272743585753393990043205418987914603319262122891267546335686934810353168649868711325509192560889027310120954213351386589983877334076540721200571717237298087039616780697653516145220419675]),
(3,1,1,1,[11522]),
(4,1,4,4,[451167383453696262]),
(17,9,1,1,[985296540092444391134162089650888582798766355714087031745410300247115453284044985778058832867995903926629633362237188313260830412498545919261074964622998984082615995164570702784207951663806271945152007137788996398937211155504080521428050773240108102484416126989141933870856872732574237573699489096638219545229580008768262443533976980038756561709014453344597797141018655892749093682148987758521831467590884955345561499380851211743499324645747279852278747239278061627041588385735040796684672049077388754269508061358604425277069165039783429674774974372675770976159223308847908932623698103433222950015935780012488435633475081893981190172022303430504886988817457717161825648860, 15381856054624005132975976224797643259240512491397334770803481603208655865973931107083139417546656764057177757103921530037954811510997539170190747537386831321917185059015860990847014961513286223016085522401613542975809954611564360706168952672688066277266297637639243246001014411167096677137445008024079011398833846662968356213884884992496739071367228099077210781933971699462368813692816917944952411970259471733377031107217967929284703773219675732993310968791010218166193610588720250638424185415731749830019197381993074134539342225159023416592947129627649555673376437674375062458961857670893574161814383196074561800877800237898453978281690318350155736987336435282844387804, 2032500353818577846204322864775780095094414847576117074406373754306558476851527674811221491520952192677179416187913497582742639467521711715491604722414664687423755987483038040547561259456962664567331714845217599687309508312040031388406564289307334093888848652378221325635774510112568716961571378199125163726336029548381789810584673590667962080075698912295587389345819060232401323630151284530671725326659133661141846124488045018976227852905672668179751386135042079121462779998518794344663205373799764704644105491761199292443643569536381778897314264330335891809593597680821451290892899002244459522856968057924241670313955338450192808892957405049409867242293020830380851420, 66120027555016899086973819265366077180088148825990929]),
(6,1,2,2,[360800055977706661174331166496302461246668515264771362757810650835081699283970301462610341855278368]),
(1,1,1,1,[]),
(14,9,4,2,[323002778224459061627363739932930301349910866584230753587860098197044618858363423239766760716348813652165699609421178628139574526835664522390832559678755244705025776626199041560863454964125149285952238747622629979959704757558368554453209266061564686983385021718127519500098906446955482006098979440435837974232900773777511754684153395798780251490153457067346445978212130428524456731372728477932698379302128010691269569178500008193350685361183726733973106563938435930154750764688577231173725848031552613693667629306224648997163184564983245584507008582431623048977314123364536530323721228162790562454508885030664686200990880359248614595287696721883472778275108813444414955740, 34428058940691883707489587758117911679982244538212069361890239126450594983746863458998181763516090578112318837722480300286389907243916754649715807011117729548628276937751120847516050196422227747385137987606461257012304723198165080379597314006382151885452533235403248122539253851]),
(3,1,1,1,[24663298]),
(2,1,2,2,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part427 : Cover 427 36 := tabulate 427 36 [
(11,9,1,1,[328868745414312274969110608539298918122720605934657148456933116453000268486723820095479425871748538376929332161894551206103971572930077873395959442184072746658556399671336639659714633244655710098528430573487593053845416518284474324542751177761936414634482993637065370708321079046020384140407525149757016562346470033959760820808807768925898934017429415328992460919]),
(6,1,4,2,[8590122572586290920998543077991273603014569756725437330674540402906474111290625422395650867773728]),
(1,1,1,1,[]),
(8,9,2,2,[7683570552308117014690151709300444869289223646434559266841604957146270683717249518453961523233]),
(3,1,1,1,[19800322]),
(0,1,4,2,[]),
(5,9,1,1,[43512216485642245]),
(6,1,2,2,[161065458468364962330678570815092458068846343986546001259208505360164157669965127431833466230559]),
(1,1,1,1,[]),
(20,9,4,4,[30803636587190417969312587443573446928646977043895320111731551970782014128263107744032860219689081918529518809793803561719416324658019225644819580048298557129525441108451560108770225357568727657403701682003184111816390330888173767659866489919010584461742190270627293054082964005752085567505599993228206261248036648473257915616602552430319960198170291403309663082498601201511226871750544782011920393770826905601533599922967167916042996778495347337619245521079286765015622621084757680082661667165388836807269149331433034633581414920422332732309167391204801912148472823856960047619091624603647073369675340082541830613949059444502523090484945394629449504592516134479521382876, 1442001102345234913836917499675144244180239760526432326057400933996533037094681059499378716603736240227650372595390406941874084298836063950959828348917118707574701977353016266489157732831833029521728535915603703117862639363604671872360455094960849747935021713899182547148086130423713361957034565960233888414497445998563436512847574379597681548264510900396988718274651017626791502665738268148315335061545348510411191732809199184368800302173030999487739170970845595933400493437988894813773098639670552597968969958219512466315718074720326092968578823455687694063870662460935396318618453331776702903331304851208852139761386667520638846916505691398921145201258904933282616796, 338397570319639875267519955347201197622488503661154315530921311752606110252724614644942584170913267851223520529119746950921710297989740997586051479700537533072611173839338094573737456350251664375147144331580130853816926984667883332588281330298872507506575423555269539443438882863237902551901089345358681709304787520446581995914206964605948113362153555420433257812935787362784717957993933441558278678237914796788745814643644317522787011394724062912691017468875594097087061209187645060277781737291856374068144068932672699386415887440694927887358990619904420087997544703908877571493560241186746000902442948942506050180864142917531300839387506643339327916817187985139492470748, 15395099108797660030646784079269100157966796431914523350592467053837934309932332860170828183722012824265629520898153861770516748367216472364546487672901389345097878935032475817213130339515372591360439142010285897443992501747248596054187435859047313410463327374625999940648407970504794088921525043299016656681780777213450928459889986552046932865065442842194929045969366083944513278958563137767089146565912994641309202665697323969353922254074364355253400140917941622682370032711557652342621082473109473553147065861617706707411496234627698085797608902690395381323282163450860038040875807377624372914123585782866154098414129931762795376243882253730666456208358685909666494172, 369462405268297158832160288830051414951082694915692439797463381602986199486296679235027995635333860436454693367930654015652564754759602999172637582372308625457843536113039961303645446169860550923737788599491445370862145335848397837457313120617894275875357817376721667228446422413946831982161106965166248531200729013893520986844448387791694868271209029460872982927466423879896619051663734587009982019909597508723465610385400062752725460762352037658341986013109017185954730873584224854091895830277324547346561349733501326549683901438323480511326623448145955525152379628387602951510188490588536439309340388968900266879042369775709092731957128627431553611541487130194739228636, 108430800932155901202263384847668208754886682739657935312939418743301713859671056638012998965619437048314664667522342357467275444018966298393355986304966855888680937406145318087954430230773461094149546998156590378305374987766989027031718886907764821469956318607152183064942649027311623979814718775811400435051885070241608227062310340171306143390591504241434070769734616131954926520616352003256336847447463367096937730986471382033427930577945174191112818455620132438204323234508367741408060602803936754527802732871712252455945338571537104614624266830869497959516515945658878826052396692516212099828164]),
(3,1,1,1,[18350594]),
(2,1,2,2,[]),
(1,9,1,1,[]),
(6,1,4,2,[184080609514913473658663772092499818640963224804272692890844131575197146598123162958512639180831]),
(1,1,1,1,[]),
(4,9,2,2,[6606082]),
(3,1,1,1,[860418]),
(2,1,4,2,[]),
(7,9,1,1,[1977424524774655642256864946991139240715555373921121372947]),
(6,1,2,2,[7710827961626572149777239523755396049568624926764355875652409094227197869774149621247174246943]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[6887426]),
(2,1,2,2,[]),
(5,9,1,1,[381183344901]),
(12,1,4,4,[15395846602497703784660524705350791133883171304968623165515283295213428949486692265874020635488543670251354963009546630756526144955866194899606462871581090601466106984467398894127696692692640245456785178807366451259163112906622093276852968268888120941806745439945319053266239510625703237778669788301022674140199302510840171533498060683262389233298002617879132617476075780965362268144986263615885576380664461669089836948883161116090473856878621427634305574239334132425798923270099560565043056225825195328348553034336961684436417673684502034099086431933043960973865265686355900368286253326923463353445499996871559071348230771004923035241827930364087090485847511710100193500, 677359756284994746536938321810528614917893486403597792787487933840811412899590784627496502791867502297269113277783195118876793399747820946678495991823486451357419019658907210102183403208260304110615584090357120740308478600446656334068541929001681394978491647827267640954706654649509567699873265276586856088253172494110840975756496666936190327927014742549800373729205476484554800660961824158302111851024335956184018933398732806049449432920306961635492249898511296937700452001901137559573586169806136213906403334745189233940464038144890869100865027776856551431312043624018022520757101535725341786227934071979970575951980695976863153754603057744757324013854940437876107018972, 8417832286828672870086617755030855183065912340681734780254965284142037832582658630587043409360295611858771053363758013853795846872483201786978134931653587507689009341015606228356469466397514760768]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[287490]),
(2,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[146862679786765966681810054231831494690070951918169145660657621884254989789619709285785631]),
(1,1,1,1,[]),
(4,9,4,2,[6308354]),
(3,1,1,1,[876546]),
(2,1,2,2,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part463 : Cover 463 36 := tabulate 463 36 [
(7,9,1,1,[38669545089756640513245080275937609475949561915118796819]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(10,9,2,2,[8908034754038122939609819473443279749989042677134320101835121831203188735318240604097141867706145273529400973094270837716661458080886899292643899903342382629880410301423099977842862615632925734430210342977481218197971891820473373558633677645701713]),
(3,1,1,1,[12907778]),
(4,1,4,4,[402821283594502]),
(13,9,1,1,[646005789607236698125398689394708926677438932947121242724980841333770724055064161054431733290519735672908870455054099604211211761029879252403527345735634544257960431081111481181528678755075424757696783231963874049712726881461306996315838557487164385491531760459001386642508324541161833554875416322209191307161238831499725231601724941852258439974006760080351300867688976502209102485837926645372568388514282158435200502811360219894252737983278751772371235358158250647504903190509212398324809054097065852313963940811330842517182038056399300671751035854386983224028198506265965079104243793588497476331343468408372096414591013654731987193544390910851268514435020666861492633820, 252856509655143504948501087053436427]),
(6,1,2,2,[23009220379940658915853817598113139382215252048698356710091659719624951678917633736811275878431]),
(1,1,1,1,[]),
(16,9,4,2,[15381083739874944036660248246331010304912919131824275243980360713792297161697057137119985702545899383670985895099995494297289627286369545368333017800685279106536356879230825408276621273365124427485558797387941815189427446506275756344227259960185588752105609306505864271517682488265215733320105102968485515472831746473712643457989134618386609095059021630959312519161709151981094784474658581448094935859114398985133287495802167301681783035406827115407275433644808832264314157171000776260529628727066609434948329729467013708355377845973177712474354037739582684181677303914431776047747942609188127229626814414834592315198989723753113950603262953106232466671164070245171200220, 15394816859651667290102382565337515885218768952837968096824154664505695817739066410673792603404714344100949472912725966356505881797771987131529589427099246168825360210368768301085492544208746954218080360277738754212980503304873622303716512669105890345608643256867274860936203057348036131166749139783403182779819405242746980414090455117749543609343462190885231435555722421792026253768334056309023155755447108444029728505078587952740911627468372506338795822853949391470714827780091877448694467103937431973835754040958450199284602983457973092664923221884272975662079040365591515356335510019367820818909592420977812859379213236730293149416942806598354022078015942007521905372, 144571499908971506998420776924198360996334641910864103403273021589620117185210629876715492563953901658851214117948294170252472451749032454727070056307873899331129820149746450304289592345452408594237243223691820214092544306310169677902374283328374713911868852566667515039901286491]),
(3,1,1,1,[6022146]),
(2,1,2,2,[]),
(17,9,1,1,[289167803238318754467451969590876903368579172574889550788256142101536230704895967989604861512592144934437915266842633190026753878316501877383099144869109387242299745940439929460700441231636752003790008850351739604489523235607135426004968304377334978235379609038222511061214746750940036961636584755378183815014195636969563788508560956068971806579466457381127841695295536681295182677306205314552454369473462713531817655843784561650955454064733120951336296890533810282271692623849663045370213574967449376032705738440760420314745140102874358757223122589120041045484487625757274420668787803184583912377891510953422748373673905243487777516515018595986783775124503377785651420, 17427316972441016942775459084812214774789302570458279709002319837093109639623192898466395893008446976358795528472027724849579483390154377942315528256933038361626990051450557069982478109419330197897934396629708253622133311492310526679531867234769088048230952553243237505494756873644121022545558374586454907369524708283245739245885485872265802859229101136372612915886487685351205377205635924525411583284711012780265576438230522471241642744234511512992012357521096945111931963628554224352533454337660087234089212309152482822659345651390779847780723576498429626918267970236507526729585452600996726397214119130281830743104924110565169364886178847908710433765255685740691456220, 5848631365359560746214340651575866580390775390584817874862214231674444440113926671949180080784816309884999481437114174896349054633672606640080371039135479681022775914005694116830440522023679250920112569894272433381817283666554522677924967711485539312314666533944871264680760734645608580434247942861106341901502000353363531599564855668098113051972262707673083659912806376040071310709146072776334039811923404808449230126774604025827310262888619377197616238218713922503662513046331790533557614443432018245990289688898747412221226467714990687119044150194013232641724553838595976151362588787423123569019207711455860730464782018465832344543486635587353203177827640982548834478812, 2830156746121671148049901396040122237379549354001]),
(6,1,4,2,[6847993117417495073897288741593167662946519314450421924974726475457009099820104008977618207]),
(1,1,1,1,[]),
(14,9,2,2,[3292170439921661930760068295431271599678805481944091900250696736864709101971717557673538351624348037859749590796067104911745071517222453970384390174015211538752278950567108436697512166936588260271185462078446341896266967366733601718102567140927327887469896243862542654037048657283726185543206409420297931754046874179781770447617761161029474763861585515070283200811036657732455123359376175209302672186054581846073822848523798379557286079102852497446163934548374971427087383889895368401332604630336991452462414777737002059320875515437933835107061017637433289408747140598534325806948001560893226778367381252096923640417515989733369653565983576617887152966939412395196795336412, 6897211610255736516421425023183076736827437374653242670879143943041597321834306171749984344480089386505814588015035921744779180127110442989146137760800131876988724517047853091512189424503975182204063895149241757710132202617091892981287149800891399157279038943961616572520346715]),
(3,1,1,1,[7168514]),
(0,1,4,2,[]),
(11,9,1,1,[73333642433770194806652467808679397824831902553908530797992426154817538062409683388564980691926840133117769352732333401787141604908300516409020984618867617635361303698541208981969084308316302354123728538905043469529547934836924412735120644651504395495039996860540837104982188024713998256006693476290487385506265086255861159447498693437212775552015540077877382354295]),
(6,1,2,2,[8998652151385423578498160787163714726108994936669081638076125759840625811346763714396166307871]),
(1,1,1,1,[]),
(8,9,4,4,[162708197659708156699064506435483397914762387193167615786534847630210651242187751411870485567636765132577341217]),
(3,1,1,1,[1147138]),
(2,1,2,2,[]),
(5,9,1,1,[8460326777129733]),
(6,1,4,2,[11025572651620804616649837786253245087491567377063136199902670842912068461564703539743]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[1282]),
(2,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[176404412766652183155387834537725204688194948167471963361024220064950472562702407384679055360287]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[19795202]),
(2,1,2,2,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part499 : Cover 499 33 := tabulate 499 33 [
(7,9,1,1,[260140561385176028241367909080056431295531442915685176851]),
(12,1,4,4,[158517509921046255121694689973361158904499076500360491146382319065509379833017781620660033122405770020716420813528180028230049097332203274355601453218503945660882893805267319494094346673697349225180304626294409578429305150432051320050558150108181270619915803599711862930968157876129103079484068121115590771959541860116614314694090084783694267263860768922071479728177878603695391230191689117412021804654886935126079177241845219456478440134025389618163544600807709642546083500617103912327438720210490752427718302287829420456104952007857904869071485412590681850619791150716170116749654735036120259944404254386837874409036837377976673355198770358740162709418719124374898515853803484, 31627622722536004933409733576400952031555248936943979817496837786787666093736669492107831641132155512521795586743769315081055673410710828111289981794784489563997106264064213561989536304406574205440036155540565406489013107162143773737248252188411283054555621519867985067266457451584000164207681947666438373408216903811037333369859401420962204684252798102489641183053371645623025935263290754696412404696527541535688960881631937877075432480063569974997326172427180573904676859236685319327257157169958475228372021552980884502049025839880575486137759398320602208229846077450086099587568652311171036131425266119358962460030206697785948317430093306365630177324881514596407753436, 646821139181831975071320101049321885773717574282695227337989660614039673343123537338307252889917605802222347031434333257255081956574925502953582641505693822566495416055560392179947001563054940480]),
(1,1,1,1,[]),
(8,9,2,2,[9410928690048006322532722656180429904705829287162645917546053308394390943535124033516423086378017]),
(3,1,1,1,[7184386]),
(2,1,4,2,[]),
(5,9,1,1,[8545919486648581]),
(6,1,2,2,[287615831037590186712240012610132513137305382907017421893821763056693783063317488623812408607]),
(1,1,1,1,[]),
(2,9,4,2,[]),
(3,1,1,1,[18350082]),
(2,1,2,2,[]),
(1,9,1,1,[]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(4,9,2,2,[2]),
(3,1,1,1,[1433602]),
(4,1,4,4,[7552893220358]),
(7,9,1,1,[4049887798173807195192718491539489681939812666841458571027]),
(6,1,2,2,[23009226652535964587920606794151802773215568435258586016566777840452758107112170662127239168287]),
(1,1,1,1,[]),
(10,9,4,2,[2258173035939314069308446043888042445692789002571798533897893245551169950940053059843033476906894914438412692669124200136380267170203655809122476313877896802841564291695383224592129113574355055568213042573407007111019601078680987569074428379182417]),
(3,1,1,1,[1433602]),
(2,1,2,2,[]),
(13,9,1,1,[288444362607221270344272714712567600276356051860719947035782282550830114445738408022702466558027214334155115835396301537691993147477625734897909203739808553946960429272293378266480250937117615527070294492730703139354993617539962191793847681698274574692429007345146850804326879043912664902962278664873442509398908009711818831151165890271101859749475700937105679653884274533555390699908087661415088523586686361992718810719612364656016126872509609434965166386945050320575738315367905969691378534282622585694017252053283754695495483269274211036468562528357011386321505324454593884900643756444715063683389765268466443584070675870828608137878417238763734775188288537827514076, 3991106857188375124388346879509003]),
(6,1,4,2,[183668298357941747598221775409497983141365634902583116104479115509367756514196477038346271]),
(1,1,1,1,[]),
(16,9,2,2,[1322787430065057768372783374124381994293652402077578400650436593538124553756490693422074835160541250476292051240257542324556305980312167876891332916767787338667203511628819635565610808288779344303004653297545364193143219270774548639447527299419787623522002717758737408400025491645589506821063231158104729898100954633513319606949601379775785939279686539273357599206224395650762045235958941560639456340080491839442633375164334035170171115954662917567531810994204665670683021375203937160010003667303367188350590048633164817460504353262920184243437642538491671783747962135518327237663254638151759409046193822802678242009703639338006626608193715866884883203382850677332436582876, 3629486960242654457897844784879419301134908197331966569040479228069356443766168571665356404075345993612894556775530809078972661409093823727706136796347636197329334764470297221197337054739745828963609882558613231782967456660669599455687970229400921852882647919501297105179138144817828218881042876231528619840222282356653770859045017214492378101187064246740220545457944428933581230033247636160339991248365144007294366490373183567123480220581493438449336950776240678709861993701619563413910379378358089198706985353598081938628098198561749021487972304687000094614455259054902308609299580329839213005601088202179768829765038355750988491805280625756671632604737472784266972, 289160516953137618158534019628825114979773025151227671477455058577235298146489079083318317538874183635091333891819659207081279643996380615416487627695042505706556756007288698908119768328051240890642417229914539235155527293193328496668450200814708506260534463386985633218809037147]),
(3,1,1,1,[286722]),
(0,1,4,2,[]),
(17,9,1,1,[323002778202357919095134176775120097961111358418047640526777181803028977896315442306901581043595227843871198137745280096383479693557752006417018584641392865260297571788301703510831472574687857792234022330624590187530973005271938286834401216199284180120291848374133164390953313363530650902472570103258732510567327664512179626487552505243836055732167600286426767565146436786472600638243673414079558835348766401393628521912292641377502844893854788645933056545470908055546857664401605473965354694634354825885729854631317884944992228809912158871838248435111772184177105811001410967314171039030727037006688382600076581502031488666951391466402684304526288718718224070312222515420, 77486634683172568916011286659306827661752024807798259471605473705746363214562421686586872770838317218701637084154645560176897609195908020162179360777424773445255682947953703070654628236707299462110048191341235009715426588486185354815383397086389023122838148799872747881020739428881912257348421822520506639899034158688627313253257114666401469374420027658396304539446836819997247225144915915111101080843704714080432083495832260004981270457653081739260640233776721126693255001109376470511992306404004626641665060946269348154229660624623713414099445604470901329470690153415685744941252966876744048742908130727085315021181353567735114813728505570121964462616108283026926316252, 354933007568029559373726275389784467859194952269615249560389824887426021263539476313992988353653262626309478554746451615826703580600038971092265970169511547032358408375300711319063472838277154140985021219100662775330036577979446868332474079646836180021209887697274941653660305183403139220793145248861896904087714934896169636735981507453917834997946430833820680850632173599912865785231252182099482675058088162975972208139013704317513093849419185837319630394652750541661493531808955860131528780904595561880129291550515000806240263404907805835097995247002166473751161825865657918370388991392907076958530432252973581950413273991070109320534515378585686163883936043253445449180, 210737935206720773691955329067662702708664749172497]),
(6,1,2,2,[483221058700305299801387052414675863548435644219552202380916070545864420435335419078327141212447]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part532 : Cover 532 1 := tabulate 532 1 [
(32,9,4,4,[4128828227487515985455374455077065078139998487442373436987379383251320777887655266460857888776388861985840052720735511769477524409263084731538578551700251860049921086206649188168642363916089337197211529461997875944394387674990665094439210238123633801680407145219278373735521004198743612339002267267779956036733527048765257928133907016753367906886224589807365811254236096904872198046320087864984431393775745493535350846083968417010276606697762415712103604672893518539607665867725982528426414732646133029705441337724050620704120291520011330574301480154946603805447356841138286170791145485579702331612631522919584474659258488594948805682843227865142842808413454166955454428295700700, 15394816859651667305687453731025779148367029767654180108830384129461237368155655051632669053106606923324846010029140319005232599134613729529445709624094610999182868952474409925284584850528369214804644704141946349054455016404341424857535537170568947331186552508572212801053266896452280303763566103445733054007460185313908636530952154924297634923417728891723339208069417196622278352269357894549735598504654357677047094346246561700123142673932140283934271006538477598242115761651236444710364727586822001988563475663715958366021627906511535463878544102802687598382079040613426464401125041210533623253161035071542416712475593348255162521796078806598354022078015942007521905372, 384527860222380692230154094431717854872203697446948526537915049306295297951383035822328474125520587663905037548500925401349914030855610622675227009172361295255753036705538162975035020214789783776392578083537785391656602212083815809284298380285220949905464675978219242023344390052795508452945926785656039984539290737681571483278657047361718466834089176847801541201999615842143500114043228963617233465004114499324097936428678741794423115893521204882979643535739344476255717685817701381401799297360265382296295699976942295003322709004752554096909555573992010905041747962826191907619692408594237243223691820214092544306310169677902374283328374713911868852566667515039901286620, 17990374473244570250083472044694554762364532779923345434056745447853686041363580097692054815215455691477953916131521884582057356638745870528299009687798625586736763942213649833045865711433760568483602507921167830448017467901473914377890387873636041286283026900134618373253283572950027576813243536085066079864211527008497804477704528064061897648161095149269062531426264212242024886942934168800996789780369311560810805015206878398302617839799551487779087334041854639892592099190158600564293428011484466547859978768129905663215562709706496431100459442039923615154354460973750930957837227280164062144319074816679910740809725295708784936119539797066409881262876158968488023516, 15381598730063580891202297367227111599205358720961114231084188627211317592910635780946479697884316914656298920818881342449366934363032552875637707788325140153842072395271915332915791334431061582759797682038420592811466491797665682725978653473457130905591310360312336667493175859145227073068176353150889471908293029008572588725071777639905687561867176663818280972922324669238928796242226255515240172792091095503727520139265522617339798173778074647577458452557741691549556469892583726039824587799722412165195027152029870163943882702847076441069588847339606997959456440613889101788447322480232629549026828620116023821575922410096326966106255507509147385929697763802498703580, 1292313144160006451793681798516723230139892425494656091538822709744533368688276864844411701239057962493950905348506365067852171356892807301815702750419840307177060446139242357841300314231675303837835749639368863402547253506231657329630966181880610709851715312357424681469047156078729109477423067414847529975271308175871175588980345777520487584649391061336767371198939159549067307697768356814893979023368376179630936851540947208075018623383022129200019974365455719977852286782835403673754710397242851733563177842393229534625879514549287573828790139168935071969561542691484628137291190320721675676180775218268054964446535843562078487830475130174964829434392250947584266327516, 1441976808860183088836987589828884234568966530228339347400770886462922894814338843150218368647650297334291683489076940904593218115099928118568009366602974989087516116080240557331975976367467360511436082555955328150902581837704343149935858040890038960083529750268767131197082385712213595689155468609505659638708696597639856862152240965943488622421669134187572081140986087497997892129484516207107734605642801793000982801049075407498801215274934193231596191878426508540971118896092232483711881754814293236513860607948308150906335264139404837333427934731057579737570242485114994755788826119317959827406162186883625013865137095193037028082849263142222220412938782205855170780, 646582298000430414038958910333931596818214683151189293626873943970408588973764672546786567099332162174272314346245972303825574449769261438206100231898555097061074633449474420242309210984865646408579381258480631742677389163780602909158404803501463636907309442374902037412876606208511514166920463927033936664128805329160938201646777283012668088519773957528324840801937097118527491848398144574336953032468814690737954040984217370052234829554789904999284317341379929546556165243559469282403842438194274410581344129916679906407469390051467463755998106350746457925137291929788385489767595078348274030400165539418160421798889869140551425588419878335338745848456310444075778913756, 1510899900240562202433770091865820316146411047855326687957772658808369150405901349762997676111237218807910403898907319267096441588149152442039467076322037009976463169169715981074541184527088938316261212900481371399007374042222306010024482829553503776960213466198298093855742647251371199498363768439691547425534924934554946110726557438276293437584869873375024198977048891234284197310227518841146264581706813979399253064575929001362539179529864606586484641134119457414728172820229308143413124445714757906696600199511937963848796312233432529055564211059869702746177705071836967548315251705069082864641033007055362217057769160279755270143526413663852176139647090366105247708, 46720300494914527537694275281937685404815396370816731198771574091980056054716754846346674898632669340343408803614284208766802537947645995711347781750131939930871979872944212869353697500181513463033536462994155949843672155141732737549494812739111842623242764834627465963384505839892925896639687068291458712652428378297433064409506440315998294917448171347197280940117032298581365948605447616403296974565609234674791802078148416279678239943882321353667455333844672176864949452101503398481284661860138714613705466515126656024865005094442143916833581382909343520937943642176365214169561814913475934728635908041728985165943449766789751563862123244803737206423504411763002859740, 415303245566709783081372899039630727162408278484151029133135691771913347252232862384928372650918651773073683402910967875578503531891433573294654770522844210647520888256673111840787782973880114467901050945732459148049386108845508692454301476220891065568458894415978851691926631251560076744666619112110658223906973460252702125334983799670110544676076949931884275849281741070452660349078086432386718420325000399394449976716093370357105319718171397122167718181222886820333461675661760722336273954296920567824732552656563867915090084675188242622089076073376354605595256991635367765145156480384094606804118920951410268742432367444357693827591505362210729213133301676869980304604, 2596072835135214116746982717360830714832554574182880337274979918498582301831773902335159672306044274811954591100345366342570911967282586749979349418909776138373317779676522645018018339619071065580156781014315976560152268635485892577961360531118454568549669697137343025613617240382285498157948651976465439694124517248038758143006752655680502148131630405702482089453723925204752778571405464703828020434131037289216769149742703495899591358517826540274822062011401719606876291422402094034565070044142942139668931479285029738780029799513129842888225538042183167462297368532944675779222002850283132579868414969456348669859170010283693537049127900370087252701944895394604684508, 338384670983459101284608867543889326271668866968793231262371854957080500367603796575641207169713294205372857063105398450089533050615226760134311071349244755757941017846767583784387558904192879618983766061508950323897825799767164135537932003269133210981001022192988976180623341707446422427377520319047731673905790482067278134701889996394012560021925158384673237722285945233484381371580531707644072145136067643175261979606988857663055817724360817593522417277404521459515214305976393714825675759673116374903729151682991364427385906212469260212311971213876394588725905625923108160379403710384419509767167279726627518802887658412810991855029173906534070628204718188783795730652, 3261080428857521726542217497827525908395168338823862215903139083965676841127793516096361063128052311974483710311252181479627181464679193026497369700890569593990160907829512111430790066654406530755704369283065520643545902796756548507432082153997022202065549131351344206043503992712054446957520787875117313047141490135394488126546695738932729453467777659735816184173285480027258888693475645212552577991324402347371148468536546757602134465186676597634541914974863547123128288661268936508466516509591156091068378817701939195585489050742219487434805921566497609338662333139698952629300733802987734418376779663112908304532273566489796292970365163109960277938585071499442881126620, 577820625798310702849151744070163786722935179631192103024219205936883232283461251052965216168661102152508757493966299427675282654294779022274611493632092908054437538222892869346915471043495679731633922122851497811784613042052626023439529288261858655700417018488970735181371797100124944167065864908381035806643156814491395534787581896504336489523654032352494527155578232583268409662109256697905056272549854047235004209969086193824678395368677366680054225522893432125058760327467413185600904901315357442320473549062034331974688943064251575220018303342472635214997763243798076377491930389450762342208073495865620193282724803774789204131544245309937384403642843871106826460, 3894627700903398990952266114890749785267093161130232602041264980784861680589633915999431776857160345268688365851632208256008286711996025879728962781778980577710271489333075395139803628098546355537115815819445151054394789812507204988894354513627889353545314500836488419723521118062580777778814280624760120402293399162576404079808252454645451087498706941215632444457485541776702392740980510337493737004807211549264446040434599198247791446442349108047222510385889961903353690985929495943727910322541895501033078889041768575259510916732163008397259160383130084965523854335951649106183137990729370677705693590108502986583147538808780806099277091618755970952683126457737110180572, 30776157856170637503629164449293175949663101170511809727872572912976722157000606839845397388150011388271069648246092414182180948999767386273244274344992293669001512589855862054053590824209321374174572304596935283646751856345627924092681767558875724409752697680103867973968162157671913989242054836787559095635675294633690224094887598631547889680796764810826161265300616963643118828676418008754892079897476352558612968342464102730143654057470754318273629395308755792305564225697326689899353854902493507103559948115858442292963039702925866048720209332605151184875119351239005082938572853708294372302119335178819352228872635257945695931860686529348292066128991330636940943580, 342738520921741656712897398804448152303486580024862425154523768354790550643771952916662144978676157175489312766462186863796946013290822373011095589469988584183083565317477621115282158043253880911505664849133651180478651644692481571923602353978097111153845380426837961907097766086306377320312522512627416880888641096393800590739595122532199346549415416415811002489479019850861289762823211010498780257377481417517443740705862511400267371782983852127708907971171388063656732653897878637197182970608367388165868354684066078441896119694635819324104550651056498412766775418075284296956181817419359338835936601473854753591091478625841168328546760385851184076394689561845110166492, 1557992655622789385889415000848679955126965181588105873277921380631776939171320862253189167520573211434340880437920282557862384458540149509691038297143160677093422544662888072669875675197589104987846396555348257908957748967701912992992684408200858089266690545468027638549066095153392356114321630213088836207872482887232717969943443384808694654430672226102867002874401417578565566595840890539707231531761327395643737823476968666475115140782539814146151244988477210127230803164116507126798827623134277365360045265912789984870067830135849016405743996202389740187803238943309357333257680079113671134276895830460084443001619983538404538251122018550039920093135404708659932, 2596072835135214108954962510973138512250147247439727361471751526745944678231909450754196224889707369713033329206123764464787844303657408221078073065489858167122229999165263307284219153486004872467796587181362937798914758847367487461859275755892042866366654539154723325286305515409778108899574985659200765208039261445945993717056618401593105887637411046869128472269383861337405292477595608862046728685904924443508479667012348554146846698469142206375175068932845931329093759229088932185162180555343221895919016741423605854753757334481247700304673545715468242195931006258982324524490956198166220780009986185457629960891867203684479806814549847234974065146154720268710554844, 1630394857465225304017623615600385470184478281411318098360562778306767391651069297196834096209171382770001568857974149068580577102806982630789583564165168977572606676742806893593964890455960694433936611669853660665922676991384441979812233082749445057945204158001403789856014363097975298146195985400518844847078129058273555989206103487658178848846451328774545204442612725439775542744646714645423384274351184778859174380429898022125732288573917550872092561762166040935514203984236455564742477231410425530883951476162739134028986582358930234752411024677775054859481075889194272026226680053126990627067640570752986556291055654774482055493675840615911153032213090475593177317084, 481915163251128779396331316577300400833939638441053331936410577022839760023660011925105870846136684246911995685744036479362770853610258867837917359617881092193314193020871830814365484677237730862562700051794691703997013763829275866751095499334159838137274442083584837567908408824294710303863666046505310182546425378734108953670494270336349531554163023525848631278985206083609915289032269732635236338698901361267005261808336086981659847617544749961893785025682956616859194884102813751598791821716778905947989326203109128179258224463490746158179687267835114013500673284975143123341238616018056772018061813640888009548810169413194820052967961073752655356592722534620, 18622097566384749119805910500000741739941987501412720294048135471957786928487958094239967141565570318002572390498815233989280759466491766002907267561818186860780571808527541933504641792899771031029044239581488431213021559845399718758274016485775225805384162976119109845246012237307821643307093184096774859073844069901523834766910551701836138376599487370768080013235136051056941030394504938516360836528851927994643221884335774877438888765401648130690755559375121615806033025049660591067395620372419257762380488300464442680482517981304823636317382582762404389428706469035381050216687106787445980456973400916079486861733122444014541198443175892125058195731608360935129088220, 63268439520780921209121491687168744278681557450570366328771141384673615827958121202506647625717911046857221496869440814458887547348589377237721040079863572751916297156431425137845533877139552829568213537726945674454393591314553331512998967106982555492216733770790092157988887999962917095479629491840156783601402427755248218030243439634959758231205850531635215293099222399379636859258868644508114829601509219412267488465545799746746475937773525049817367930235934410377364401564890580978459447965719574167608166803795575965560907230181554863256866319250890014251315362294967462821803372433733366309805414723317131497875027061804690164167377807557702264382741072135280610268, 1645775947674312405649703965842912628934214155061118377711086575961297989850706714890571709492339082975155029076274301396105639351899054928231233587728993710742586222272714476242737130507525608535166649046544217237553163479248489267037748216911081148469564587628504143439536879343819802515783584755581592124194221916323998398812557807632466449357974016623732981526384837009479667654144247109706768296840748347119535234299058370449395796417355276605806182903052215599604209556104398471523641986477107388816253633491648885934082136732272867656917373308025954323601751865466871568987840627712380130447458392044372555692471541115416355647479460399354581271689900808294235669212, 3891703321132094606440461606975582414708530985528353100009264081103305111225097296614301060867436096459876509950883557314251833169723485996137906849152599630892618716696446545446988979989190408512949893350563764213714810391506935875398101947996564891549840636671528427191258848660236196099970524703071021885145160197897419936884925210817489661892833411481746081099541231847271236619887642274692213575082507852846114982295274410692946219856506221843498624763977777780626128960194230558977736308439094198308379912550188827966287509608444353002834899760181734224244687930258898581399594984847999072069997248417987600556487282149359714815203132685180320619351513800567625072860, 1294895274438789019326767999622572261186778427131464365834681136152552305953400187095434718924418001568716682123785731788533127607940841749958627888673867759898712530679592822096070488908850107777526425927646904291510713919483953431852794703554800819841985458307599865354320593828646628349786576671904156782148111010698432637635079764665094285649111922963703235480380303773511799042371372564462514870372375440029952358033958912375687621510885649656925493716640120093534547660862337590604056278314864618621602670023475747289492181310307258465494261868420089165725065833650257187736863037734481289975453048052367813818298227733086673164708297017468751258554579668895596645596, 984979880550359181401281822908951415062827079680704298224379869660220697025266732549458582603927088169916197041229957566713635060101441947162810090950097720452075581429703400830451413245947346678545091696576228067807732452208809104678764544940088264546866221640281607596021262339265578864531100385549194216426406188534902072764737552810497934489903164464688604511067485900845990093841266483480666875351653580122995416420089196138647505081089884896283760212406957589352058218578728594019982665422783323003280142462800057566447739535773486983593593155540535275879844171461533292838907632354448390464035729032704236095599385594528456556583406772114102403595800243045989883868, 1633005177240155887258197725220096186014145203288868600373388715503832959875286405645874456740722563166416559913662170390035435866991479623717734595409378952086476781694657096619193478390841138025758254196043724779043200149935312022814536578023091033425087899863817422481915575981899786494067764369539190692034887328893931170759850282580793617209159929397904451928709415967671868977120938578194517697160726880327887063664199561691820578414349312549164509948626046026522787122239397222572573810948362915782010811780966029745209909023604695250245066275199231971058310459501639585617849394305533681331758808665408366960379754418553228315050714468088413170841208546235277308892, 2922694789188401679326074245843611124285803701117541290624746629707045321212855894321033360579394846503746315006858878628470488402731365677683127998746369197979669779836483608389339781421243680817151550688702148550874575348988890467032341980318701884511027469834822489387906612092238780396418361289723413269132951446854824371748838532057302527684552421275539994845458752634576145801298620839423917462249819044066471769433046817312830221131805377582900855298963315681513452107690024464257286764165770330630878079442925840974913085662798133619882909599987139891491327712254720457600379976725069000308954112270751686646306950822224848832484369566107229304678588563970254439644, 31956948103665855766362364159562957755872511561679450309628861850377562578881749407044967913624622868386242229248582444042700306119981745878365718894150156582251682860979549911474287962084625038860446543446183519081085339242807106972514492384378756515348502027373413019294449114714736477010985138491835477875071949643955688239000517667893256448150371267501636637766808254015036072318281118233358475529776026465642924215975562473571093030063593947510003871475173983407490757380789115221147744129599330986926891615037360248968952713320061219444361962276573265821605818122308354144391129851233336048586460750654917334796658489613393278478677944039549780376090924995569295580, 61524593139253256757029392377831521166408584456085090340258034714349493538097580076550802396386166915140492178359736993028801938851066687645714366931013624765789645418522237428998230328631286926311729144733540719657036076834521989908165862096694981324046079862369106442090156125983625505005832513072301523334644288434868535553431308137286917060497964703956668759458412995976181215495622619874887052129981805070878992140402790042864337071861036159494358655867403565806809099830189912110517934100991118721876869101562630673585507943805186398071509582837625313110655718634547621766708910534238215064897021328508641023193084838310475506868136294023315282146691215115613604828, 1292038481409152487274670812668516603234903228158938028671267831487937784228455270847065631308344136382360807384442794347455982104271809680904944758135944513410901251194433385420725569516338434434886762258677294401441809138207286036869266983887388506458413749546437461363202130076415135611409389978245474366558705880415145331890397975063619286258886194136413695741987572119625681857036243062640542912400363907826024812629579121559633531651498222725902531174992475602914420664905140066401664182210591843803480681889390418447864096511847933546530557474341825017584456573275258125047177281195669568927109884238077951410269980621372117752612147388477065691168846541218741469148, 30763200240916599299564699456716639935710164435454886944368642278907441388668101150230838185237207758335188484975849040892409486308540552220824768364819563261865680844472567920406949484740827345279388235571271671171459301282864394501641598216946071149922018858317508912887793354267576847058899870903923084959472254865762322730644590011867370005266753936212330570635386082851914118980332345714153790938262780668724807226739838007800978539161107157826831354895144599732104492031077381563390749298938953229542295581785937223581831945724335985394484920501011672118374170046544050032818930697070326021399445017669483365228201022467303532290415668532843998276333064574498515420, 1636190237621665462733311897462669337235194915060962816404605367659012112841617417084492776574273278768395246363044013423771641958025476306783675688208709606064250270631799977918166941299128173171681887551287440790614974525420535065177968202830760143229267811526967597904398828087788953613761632558699118052544538249665958413253903357087648242198916300160621308809711698829326517336383028962016813418035201846279250437586316146793278363346726933441229886383333227874168483829835462768931362300303755437208266619649779098109726916242397754051279599875557275623286309373059889428181415765871885022910580271493405029943802218688644614483916586568383819892392035482539709942492, 646321372583692377057424898075620017115004023441425197761169652142556105959992191388924799556820914375401250236281876526022076481006693431390662359170509756457834254555670646520193364811148048069818674170365035230247325413573645739679551998804158544047074531401908663706695470487687213454738825239193934099362564900430178991565171141585365078716259344329123244286465255826059305442886858024625710821395920216383246743562106044696525928299606470980145452636997081174007090693112672542761318191396541883873732943086829369950921321982070175245220332423316173649686003355405928212948393318487374697010935816311199165721117213366090150164827071108123690509381428847208962755292, 15024740918089625336509308870484906374355601630341503684052574014857440923594132590845864804932323784563856697718926944499284968650258472220040128149596029539484457188939004876997990795139814837725006215913360541415887572138565087622677113424012051619661526302411030705613868182312567026169011400115856573156655177160604821114450736984369292133310634673527290130816066438173910448856255589230873777692316372286456088651227585965540240533880072672286220956821657552347384326988913147960295248924421226938896747115862903184394274808715008459614522134276795703382069047943579936736259246512299068887681375253375450125478812537348426938772838425351133582908220019428914652, 354341982936938527171870328867263583817036642323341803700027795307441771268211389700584357189036404710765146573992336312326326433963030043703852193415085549138770935465378746323843739110027939928004848122207785137730868297160051533224978090417161050148055418444364957251503723533129432358551008715749386597262724863716576291069532014283633423075636703938783812028673489114032979225821818713033276409027875617587199594821299715520102158488072332963658652944048191948014394874685337318562929348477237559962804420537147657031570778669441509605011918171352891686183994267422256754525482307976136396117122864703454261873064617802630645094820724950577411283419560618271605309660, 212685292291072108977421501410251874217047368573502643075517377542361009247442929871516114772671368859057638641244902665200548356611368322773283270036468022712568625831051693219933694294164121602049351200350609287564973599697680283373939091793559097582162333752203485612193617184396869094948994789188307025023245294451239148432677370826467468666830196627207217729273366722114894766392076555685245186436391872314759])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part533 : Cover 533 36 := tabulate 533 36 [
(3,1,1,1,[2012674]),
(2,1,2,2,[]),
(11,9,1,1,[21619651474546205344518379767540530282092548530279733699900378639798898621075807584054585660832253947188179453865941415013076626247701615142810147222222656894503200463748740076051885538884975567451019199429774550225142285267770404900515745505450686452109664606555148666623160071968516403914337924165146452068035890332356542197507902885610321687069413978669917046]),
(6,1,4,2,[43391684099274963588094880151840666196549521900733077991363829602690219243847720819927537285744506511135]),
(1,1,1,1,[]),
(8,9,2,2,[249120833845109400452031360674204966785364909866089149496839938601014195365085491061818570833920033]),
(3,1,1,1,[1433858]),
(2,1,4,2,[]),
(5,9,1,1,[403540279583493]),
(6,1,2,2,[851916377498408908326606192450735954566210918656823909447366035898066960127814622879544894832671]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[7682]),
(2,1,2,2,[]),
(1,9,1,1,[]),
(12,1,4,4,[662581886452026147951488500053167821154252179249285709965330219624405273425879609881294465329868182162974724696812185236286784950498582858784467706678623765125304548599663326472121177206613117024873721168060341413361502190528704824227866566007296404431723986528798253307033893491661149404563486973822484324374681828884129505759785879012726654815219238945141328920155259444019835618639299427520805523057203119244700978054206522838210971363950228443453215500179215524994212435053918356537784965851627457789885214868269358164332383573507946934726056208100951850010812883538366517579904436398078183517988166494300615767295980318726267472837628136858941360525038445564704113372, 13745382929020289343677146016472678408561745260510129049366192996066609799004084430665523582559136341315219622261993535295516948206536069546135617594715980614882304433678467904659742272719781106277217368611145400409999411660699439699711405514417596612063584141140257812235392810573026637710599174186864878381538216875815863896764600647099801539115995860276210326713820344465837745544047345624594408143902655947601126939191911025044015087348701803371955165901947218853189601794184629608225017025320202912112690879050317254340540084919680124613639374410089890233592375176887783991327290249427446591194509701701204191442551550225256550782290390932941571799538700084843996, 48444269312934322062857339798180793672765721175959941817132054993882187799318632287644376335149150897697364196325690275283370497343874694672841564074573328464780233533600290888939045582987979612736]),
(1,1,1,1,[]),
(4,9,2,2,[6021122]),
(3,1,1,1,[258]),
(2,1,4,2,[]),
(7,9,1,1,[41353560095740770935740769609733001086971082281499616911379]),
(6,1,2,2,[7166268674272305559022503004101631215333611562424163721580882181907559330674541923506586143]),
(1,1,1,1,[]),
(8,9,4,2,[29069097152085409949084471401286708582026257595556169083971599373219888236582804131909558092621701153]),
(3,1,1,1,[5378]),
(2,1,2,2,[]),
(5,9,1,1,[2068054016573445]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[514]),
(4,1,4,4,[8862421018214662]),
(1,9,1,1,[]),
(6,1,2,2,[1303999630676871868092548484352474681517434783667876188315554031354821847891818352273997693215263]),
(1,1,1,1,[]),
(4,9,4,2,[286722])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part569 : Cover 569 27 := tabulate 569 27 [
(3,1,1,1,[6021634]),
(2,1,2,2,[]),
(7,9,1,1,[82682644060584905802110641403186755995053648451637090759955]),
(6,1,4,2,[43240982785910520704008630096403887449295661935967772253154061640725361313970893831211560995204086988575]),
(1,1,1,1,[]),
(10,9,2,2,[95316540129378607647705093053511960143498889317764023537313133960127776757669527417854088955365291044800919491593368233524132691655937709926056421911682666025752380987161598377153675251425331401743236562996319818841804698795242975783870504822379857]),
(3,1,1,1,[2]),
(0,1,4,2,[]),
(13,9,1,1,[2599711700494118006984565475916746267228390523143837587139342555225251542290086570409894494680902845208126468142598601569600144647681077792606578038813698711705715431481727484090154669010518043944799347610527603372055076273561171954945322072864526227462122403494953524703378555107975787101394591134831915283305812647146427531108141992080056749324645318345412109340279642519128239881383974723591956224903126081028090201290826642470955263667596128126743580512370895791246752999287559051546944747497755944470492321089587533706279465022120816111385836962260238004318166534030342825275721068532157171864673299545630887031164271912156691896698054982348278979208715538320348, 52836335400172392798203741160614411]),
(6,1,2,2,[6976387329346544125465657311841524750988123164337442226269466418210746060634458013802004511]),
(1,1,1,1,[]),
(16,9,4,4,[2954033490108354798418473712706378337738713034697730847411032537329411496900870485389202695246675519233993794381414832800209489090725325259518914699758153823585118945562469278332549667650442181786336528984038338357301626430320221589605604341585470288224929291435059382467371367197094463396033758603944334786229762514025983199653247006276201807936364561383128375746674937108328131749792499117431999221753567435630337519576801955073287718346920737638487669814981247232586090262311313935844309854535349681249694958327037998502652251351574119580246220734485019595125577954461547561991629860895243642331141311082494730653788315324966058992191371023090778982115352044591579177436, 323002754391423909240443397633783382877198682398329681833028923739713672616208213831938524736569445647676915140311393817844932915456522788919587421042789665392655693880493768483204290896408218558810746257850744231448317990955558149161357532363234626448990232879591514994168827642805104990126880761320911459364459277606724895621582456695865794541984498728116514122751942699032845744570568594180384252641167276378232981400876187436107807643542173866496701265280327632060235968267110845154721947623512686586875361383385541195630427535252770825813965895121698445156068544778869331017761077641199645861866064265198021678265185640450486284570735457662062387998312334102665380060, 258174060592276627491324480802930804697693912379712663414651417206232324713953894559093314600191264670325531477941947724856007776548360386473595177181151663186929913942355848577384331390665815974176793787460361774663750431417024079569036785804016532263101066349798723405987931]),
(3,1,1,1,[860930]),
(2,1,2,2,[]),
(17,9,1,1,[292543472707603761352247102342540579412000391054907723530377000389884851956668514976645313695763574755479148152039682489659596949468349367574520676784392270783819900614517024198985490151909546340375445745657911698939612793080029021262282326008830720610147899440401936522901853624070565718736975604932810953547171655006104399102473053798140810310598180744933411423078636921194747798051849602600695097368801037739612469291950048712513051148971393245852536211331865033565394906808993077084889090438620151427313090593308712920390749060473263714793020085103236786819417495840038922710820946908858321777103286959029514109233531089722304998984447323843098981805907510039675356, 47009005372885999065794327041115698344649553681238729897440382753098295344417536703516778811700669589329049030759843223772154501802723670319412834407260399104448026249711127247219655281776975009300926795818393820245543530615664099666085285545928844276238471523241077686579368977446310373795268757628365410540773302717604003321698162679073485635470960468558799439548475982481608333274800777831437946113850755224846674819763802209123940483282481050065602735290082960055106326533048993039510941115188327094224907834051332276184041182453181284008299243595164419352338942759218483462419193311740669752281783881390328056545655627379979929705468933630916483825565027818339292636, 2261033010483201597885888325033428556858324449928113359201559250988498286423385146895103282448129659698929625292075451903292290493418666979588814795310965868150369530257763614503745483329984173218668196819894341303082508307435516776552389237001361246420135806086331968567075900651101070697991965892556710660486476786341126469190905919252814124966395379149991440141625155332853237190964763557343230076136814205591521861320724066042968166597980800777825503484476809781553969100645065541016408057628195778549439323973550842545862098085424043930480751808982685395201820289214201264790245668000170023436432324870239696527927397572218635316169911981648007440562072066236105318876, 180760592048030406272076715269237720797094432931856]),
(6,1,4,2,[824436960019532990355926686569609401905879967315016263849045587403037230784850166046751]),
(1,1,1,1,[]),
(14,9,2,2,[354053598042195372549410276754608314384751394123664790928051578410791251251928812646366918875898925533545712530321501979791956655332572157639072082736161703383132801539440844189778249726043364807946862553060985368534701647392791203925301572785605541714127263521679852478788689523419264811629637140496150944222266002074797056351869116450225129365796506226049081282326385616074649683107833527995502598813265046054530209767245059177547449634334257715306439203609643883304682243221219191971020978900682904446822237868595495289255139492507855160280490431563140276770151323865468743816608098370214160125439187560435113462502514128805406116512713141590150944367682329152645571036, 289529326316358751696882048709365815087911847331063961420770761015695488441772034263298967127122336468692082612730090767509096712937750467534401777188448969292659357046903382061674385505055350566203804234566596258724048973365445619323451421198325042152439611206041759649042797915]),
(3,1,1,1,[310018]),
(2,1,4,2,[]),
(11,9,1,1,[293692970537435525581374863405575194621073448180475102107192413800295181193155857386430379937625049075419274970589469725866320295277154408965250574468295856373364000467833470672853434301550773829243310541479970243861504578051084880881214661496833102945972698575629675650996502133739667964749470899253134228684992096963986863178289172683518375245476271272556150]),
(6,1,2,2,[7676594279553099694499543637973391471308422093375874419940247176447600298250317814345761054751]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[18366466]),
(2,1,2,2,[]),
(5,9,1,1,[8460320689193221])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part596 : Cover 596 32 := tabulate 596 32 [
(12,1,4,4,[627585567604399509670302040940027914735195753629619247340459540869538297506910842432184930129946548951479813607726600351936017111930137126761834641569605826098505831964202572650450256556268178898310482164793045609569167139852322792609192260945343067676817360272953724719940208315482386036207899193333789205871535032371604057323039213337707632692952052643719094203965214468762411892003555229205564119287194131024928873177935198814425777876715921901661786526998061968478435013902683784530404576555447945638773740032613527864899584728085172778275008052833043996543597810529913518512105439442470679509390900751903765015835111782068559058061103974750563467354808376885342229501837557724, 30779051856419912919022356354166626656604867024194680176950890988042255741466502633982704454289195759508055366475597171666175027709254366746307080434882118012070234759859225247817498343402606814216772002591569701844925703885393857746038590393648808577449044002891253017316671026518996293583798278452941707785689027313454742920477481427501719667579715785466951586962642803217553943403581844035733663250328089017275490293021070010733264854734163904355536256744861912679854290907520677749182688751268714658033230627423664482315150620863942600217702467995163176378467188829771687432895147386717377317387341479013650831370444078659020618257303436142214594105996257689315042012, 15173062946461504466649552983419549122089922183741408784476474995353716909459265907230208562548857395733169216882745829561105276623245113271970309132103368605480678582781916615366098066853929656896]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[287490]),
(2,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[161215209175417617799774328465258272389824968424506336423145236440646856074049108457916458072095]),
(1,1,1,1,[]),
(14,9,4,2,[577317906806750110341250686082795141694600788422324745034892126968355185282597709765348112249920394603177029201941610057238521194945971685283019896192524290246435762506907711542843099297551085629548943665468542995263890061122481186183188020419597181691110566775027886799929759611464125385130265919023596300471961144587253226156190216783249158186275600130011919556502598114819866165209218630692757664096207869108482712982899831824464258171955385969673415029028092715846618739893167225565222722048597556052342169577952054687181623774347649573364800398930252262486275988057930956234788049418799673992394042156670227996732407927731074318285846939228497932186592934684262876, 6153068595861008106094738125251918191980609512281933773131280472602920689909337188123009404047779854938365061150916807277647394682928091385222722380034096313962102042155511086457535150091221785400316396051133080631101422918712813783974706482031386710935179730342304795858267]),
(3,1,1,1,[292098]),
(2,1,2,2,[]),
(7,9,1,1,[1968705158586334247253363981801479558997999787127925186579]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(8,9,2,2,[10179609255749997403574427750933778024831897936095910603079997531092235196361298193616448901146214945]),
(3,1,1,1,[6308354]),
(4,1,4,4,[9474349608206336006]),
(5,9,1,1,[8459247151022085]),
(6,1,2,2,[507230041490446940310748832669166935142527246955290866374715671466927545008659915179205591613471]),
(1,1,1,1,[]),
(2,9,4,2,[]),
(3,1,1,1,[287746]),
(2,1,2,2,[]),
(1,9,1,1,[]),
(6,1,4,2,[143825979908178251680560518713056040839862940763638932833206966008967167245006766009745408031]),
(1,1,1,1,[]),
(4,9,2,2,[12334594]),
(3,1,1,1,[6021122]),
(0,1,4,2,[]),
(7,9,1,1,[126140048498489689447230267317116827974992551240695545866771]),
(6,1,2,2,[6866325525755629945425161964809873851080005870899300181972259035196682150994819664176513567]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part628 : Cover 628 1 := tabulate 628 1 [
(28,9,4,4,[646046718994628267983035993704438159111858657723793339324263321197308006536233455220074346007635759525795498283190916750169802037216820769949455359772662169202758461698456359911366261350997469367313392556121165465211077356739420617222002012606006435346030851297319615938435582371260972191779747326696959108865899796812042606642605592582702153475337495291890740552317497603722797542349145148189969043491764041671046830485674741472550345657997696935661370336903402454662861576289177297767404217648192407194903456926064563061552356946239517902640404964909633701992149246945389525555436540429501080370428434322971428852494726565566297738542270430755467543628242399410245099740, 24524652643167805304426364166500523414272505429346906888066867354327470021395142038657729948560740385765974853060367606220578388954502841869349261178898448201495204629828224029332590257359226489936327787435210107628897982507424310800768660829707280030412655812091169448107056775702454004149192112919754482779731733078483254330035161301119445489152934456096816378317762193539332112635000783753601657811907393457101938684778099149325248199143135583602601872472001904660006665619026794071282112973033695591628071510707017935690124121553783365405109828256792403192711222961729252186735889942125657383497285150437052124817111976029106492687496033211692832709266747678940, 649219055622371499136663883521553318601425731896164224241952441678991791808082103522693944562691333266725635157696318982269254516879948138804720796659399652043764262350919707181427025829243508431849291097298157880610226834118123692327974062811044442647287012098307864965156828355596455049577613920606387782145203360330581692383286974127447482662985994003336758843859100257016379012223898859821446205970450612395303985618595528988673692858767334693809600560929782869421316014889598206759142536262847952234803863692255512947715135755523795765233685851762885109153810078347115306863799716719130258782827060769620207046398481269311350148296094542164722079383650944248709136348, 15395601882509601102406111178820848971197869076550219444599981167819428224111063616891330832162796305678728434189736612243569580846652323642394786658700240555164311206950606481964501947533233774557972432440933062953124554483439733548769167451075769392128146853776864612606788763615107289445735544514012694584042008650840004252109981167034108307664804970647620707446244694112000840323348741685116181875476837123216627868897861281114556833552519481699896556796261499621611963269782236057019331959971995593225914918013107562157699018653488842064795201910722720628219754614445300472856095746217955758413910983308374233004672375760328802895580347991356927964272818400166180572, 647478064882413784397305520946013204716300289634921707114437594390900605970264564711408454156431403095563629177376371269861235853128325898866247614706356379302671293669868133832454781265643798388012072430781781801083989476657966748556381550593524009775185087845241843217782398419939593926092757947589278986694534633164857159511109948263298309804549307029895212228291679854033343276847729342263260568110377864761820454845821048820979858719247054350377877308750234429342818236051864750085226505012425386816669899750268730603657124203606701795928235658208285437791396623106614287169566369553449467950383576323830579477499033784593734572165533140286890743750849755077147115740, 46432982378217231889980045684247025704889490402046823986312993562113225031730446489621801795921158552545184264599461038583290152127050493191613190308739358324416402479711094530906056546227276130730474587446862883936529995480933431128452217821876109416370775690942352112626134740784866511570704209003705009010832486512150468812219596838597669516274430205317779872226949629038554524885899173744071609562878908099145281727239479012680105625480500937790694229956207658399105343533764642434150881448166482234687698862926558892747174577181448696353310167142897329658869166965753725383776994525987783526243697147302684506719190080723185210632012258748688250460702028776603648732, 15408564083069831188608902862808958846597532115357350925542837985807728939495255469956019353847035703789021797456436329696223239448497970304794034169729237210859509428756599399563359043650357805777702514479309382643812925946624505488783606478042400838312709967975572836385906153527472083310379623635902252881235594930220706883370643686332028212447063666868625068637094063792438185605113269779770105381237148956516526412571480807361428332723342805398124174091751086046576958621643527071982364763722155773587246215551468304288608862845768559512522669461860458396635621424034658748548431956608159441178591621595109480798809995061815597154131786388107888376186223647435489756, 27468300673136204260940670820894446159834632221279940145717362401659452898213533019391486812530186750931725553434369716303563466882841877959330580803529609010910817941068791168144383564269578553356521949496123413824384044381083870856125411268542580884898071996622877612239603893144869139762807620256045381934189682849839146398273641005727123060637754614167594675389596440892554693174534528429747700337882306488992690935327012540587586211719086781403814317118114870316560131147740604060454579135936102176262301914011278160800438990389055733810544392125423802495544057139707513306149718548400986722067156271850002850260707384057152472680595355898495989486459951166265308, 16248084420069071589765277997272973074727932005054875956744755587675470452757029441892298780970273483453988590098585886979265679164581627051264895647193780857370939701581454507032035277982550834928350909323736652700963542921997235911580789839182582218122604843025465598329282119528856087350002847683967736680231695889911949581368318233701310375209007343227579861479603635989153838772328665836204262824664245530679420180113781472988156478688186481737904844911817348769444455546483376211488407760228653491786175210892553143549985897856226831073794732495390282979813928833279654135121857228211729139166415558144843858219595575927755872159237633842124188123647676070487122140, 302153661928934735643479727348086942790349373673653369263183292756320569436731042063124215366073734862867961532351667858369776194332825819195167033825548935079715880663567648388536447751414118139449994163479733161696583813626707733708134956706096542603773519242571726821521321087582935053016362522800214849289852124158396925633230211882335812518484490346491900559300880285279636214120420939317985501234939604270167085904967865129697863080786721373044361320001754575492334736093065841189868651359826948853307020604205436178433368818192186751803743625747556030990850098160765373765202496132774891446247126810454562711101124899937162880379589596453461342204220714134503644, 1615303968983927160015235388185528166438458342595099518923173568645393315492642271331872073598309831332579353098131303683000782895293121500764353645045629674276651575568369149138127156240703451035076694953679171425974288461312796043211927230560410950344038108259181461752413095487178976571576526447368913488438248497205715657893602108791603514303515634054757825893043226276896176929871786565877426127555753314063708063901897427203225935220115850671051983706275467014448464464048297571189740162914007214190974638162720671792012146758021193188670236385749362575297769514891987748743931821293828107881144940515965278613425605170577029625725220317780348086964017742309477921756, 15381856247777698236283432483879302227450414977695787925340155446299790486751316644339537809844081103429668645904156811160950489005114427367871049100176327241315828996776422164187518637258759985061734364570195965930291748594422752603325168390042744042973948256049642178494715454355386149996613492920474618880269815159253780283827214788521706490785589013161644284473738058180071134710778152709971171981874162616292122678811395366058008390837049095239384548170868785819761715654920137570006029483119926359494775805085513131245905370779541888955646334096760084528797716853774957852742396881884552981114393633852888341127619082744323971418207976586148166829635524782916159452, 13736110835446298808889399956935611524687524415569753986682384659899923146214195952975288508298587046336204931403075933442708671820093979793901428477977936546639365360612503670395996414084689996677659044657630275158481110651657926840292660332887342532700291766925396263028569847711449268434349937278406097265371002809043288737107006684894562498393499561157373330677836269013475875756440516476754925917301561829503653676369824360737224030568540222977117143691013312213332219158797372703407277621336727055432248203559953369406006955528048571388897781061840031537085774597904970555006392902625443594930754230425871399908904281343226059695366382299326126937180292013886172, 972194600127513654670588221493937703263457558422620864886066721259340085051932083516900139737987225063688314600896441081436279609861202616527109389711190336709569232046420962187433883473740547030927895062476865738593749752073995977013260972693921270920645328186093153491785760744193441160168225079237914727316190302695981813521817301129029017351778123562609952720391566636616966442851985078991380649204090393240131617801948841495432828140627988343745758236614133704417047922134473505387985796173355750805573826307477750799540261543440466227988349568770487471617640041120850510232906835618360213522560138223023762118043537169564480556864039423354692829212373119069680032476, 646006808764633239305476217280153008288068009516925526748819257557044570900924161079381468701130647956831392707845613528171428633640415190356223903415121710168105109484468727159527592462393029202078937502872097315648014402361052763387654038028010515057502919458191773868476520406148757260142362019224393477019034655089794933131936177923750416060625909949657147393582806528533423608265701543641079488113844311118012047514165904482664229168282238245219819375987455749030296924422717540427504128155017572210430511462512995244758443226649799626857720820653924144495386192073287900056741417407194470342646970565074913536847207340204833560076309838199686201808926644174066524636, 2046237131658148068965021507424319450080946745432067394992495053095885675741619524988364342745490626294311014886655500068714244395076170520762692024576236011102362671210059517783063720808543962516564891353332381811176615750264737117073470658916412614611139211210868018280694774898235565091505636824399664859919268699289152659778491270895939339528096874516462660850989490989625410811581309447508826840306959543310435809123747042551351229796604305448339819736996606740995083428597377282168743403168750117567694998263934379851460858166128518901162483163249615695034082652584226540131567709671726493435150589452743135994604753066413258793455685352990878759311723153652173532, 1615303966236010900665998660161767905687188094706579143456014992589801261701864642617538951261979210501690988419199663530479101016895126093016022650057509358236074819152444237688238300078961917140549967865640261426190069672011141498162746143688549311665176947055159217990223762275520434765565902856974093008260965767666059426565204689650624332417871683028680606366623471061929257620628791964070206429827061341275699236198681169576474667534811642979828738059872625190745397618903570687340548335750727027557689153525577676187320175644170827659887626820543418659321261620347108766007727156033474274700086184498236580293740067726946895488897370431021954745379433613738639371740, 61539195235529213699173073820140270865287653038581325545042618267521237286816130749878602476160950684210373269387715104270572875393858061137309856855978065179570654560665965996606299246747441907753710734443410670811775805594094327336821216472767417773905563114417613216056408047318242940219555039162047598960032429336686972457422245336867184775154717104307339959987957823241531081224430839300131142304953356740218075882169930383778880875678543953843994795618618341245243006953739185850427719480220219414771323248429645372688533938324096499364357182840095033864535041357116870979280691793538724926351660844886375040841422768388921950232546247718129573402820655545630332636, 291008209258464278020121405214322733659948754065831329461198700664996374008383914309750240304525449463583798933821589792467981728395185814942156991097070368929562401425914154102885762810549946623837269149171090534848799257850257154174340683313848107885244626748875283453308643069017303525600472758709656823083069156714777738021707471261073535825660720509879016186310783980778201540323421685657556362074468597551309378793612736162917717276775098229689124960203515667491768875375656102853016410137236447054862841335766359819634935258204245400997391272020327531631709219440575692289714918229676621729890553848024913125957586724267248396874031859998705401412427652162308316, 775279181159925009348559198570892155136451555634382267053044271187242582905748961574008677080542914728172438387975894482180614312487126174285694229573465888752015409982044103616219531551396187686249216268890554089301045308110629122708131258810470200879723989113465095093010873939065229066827942903280518919880643424634905916387764001173285235804816761523954066438469106284809512217957453481816224579501422474966935967590698497770068707054626985143201604511992621013657048269087438084881913722955005168327548533180180769898169565045608995769517878442854026285551831281473265143870980606427489055654787951563260567455254700298480664931977114374184910961381042159708892, 707532159314152665384176690039265833241339397946303030133703435179643218814701668373664534046810518637267220506240773220825622101747088256369772447225787836549794030205471262052059583850600059655048114835862682305775512517563235998443764660605449775577819605885946583184101787554902261435917836185425257054512705214594137973821814847930780313912362782257423000700637214590465421522549253524692240368792695013289960335828650296864707090926016551425354662756276419633848077005071981619680517082890628699209522399094864532352497510999850106316345128544851837330018071387591701117039480579540786187170570784791202811887571850538531837291974282540515656219838694118913603789020, 1292025005781694535642916078803209284856797945558946863910107964945983481159502876432156090618435743790744274142552286945382575571728607354368718780890010189651027387197138238744891443751236197972488463186496470922401565497367826713219062342584366302336490908918053730233457059672769213191057244932275611524485834895510320511557188733073002111804619937671892105383600694596184351419026118637623658029561390685025204407795091731134850954899556270838928248924605705086412115377936936388802282690278703446973370343470368995127511927740426514129832269386403751394446420350711498325723002566295317533501974848860028532858590424951205558399350812895078910408528944644871133886172, 39081252519918206308579486347898602408286106843225278580479995754026819124935037291299856507152727313947195002184662139031978934786675530635151019288308076221539859653715233886557319711991984227291824766874373971097037096901519639671899323621751719363955286331312646551007649117123428842912640984473172513090464957271580298475913730558268431092027549707114070356307857156666138674633392647353214072019617320931166230316185539724])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part629 : Cover 629 36 := tabulate 629 36 [
(3,1,1,1,[18648322]),
(2,1,2,2,[]),
(13,9,1,1,[652405161960008228491564846927965454178549582505698176616073967529496070787691313787787823187336189871147930109959693653113629509983336601718275568722801176750267211173461547904309627223223545165730158162301593570231674589403596093965592643341254743020563388969701201527001344722310135213598099077741649287925470422108122359383007114168753848359554896680989704037701250784934891233207115515949046169533061984491971743058076888875103622137456628631984633416361729470956463612946774864636951520303884230929758195487840444023188982423173189459251135637365817993005021315146808484147399947508227500480884443346123411220556510860050686639355791331222905350542849509121064960476, 86035899868300593633850044710951691]),
(6,1,4,2,[69178316213172737977703088204810833019090944816184800532487797736731435579912446155520213278751]),
(1,1,1,1,[]),
(16,9,2,2,[338383837198415900642091389771619874822117615608395331620084267540250856206131144781969885948464569723836281570479920309290732135908923871065343130298998273037979591213810731925615035831931830374250844192388420821559886079465973929269222525225887127345928278758563788035090886252131121407683327599100967500359845716181761328065102475912579445848121759130513707906498291041889693335325365443544858578722270281802859349894847817606897891884267545009694062582557655408508195080867116789390605442175851340366466923474234942655279845555568363419340222935547944725981483459981472991382150841709737845818032892028208501616332062761756657804203023458252841716912493417952621363420, 356663894673107919658975623329499413227148259765113254249297414817845558713330741746139819197976265223222019821505021553752499729219757708125898840365813152538363120212810082446662939612118411726908506120471274839789036620623498143128930320448658287895315063628570064685861731769600489740805156583962613016820292278045593054807363145560983586308745347124257694945320502914672066534805681720052148507668327747617769355979838721239849471289563170677794981323333392448160737971672630697710343164702707487860818778786572491480280998930410036888917223083364210028738940009037033568750146470454096380556402546969659023014242648842786098294896312959959302850744941836748789111004, 6157704582373324051566766380244926025927535066028707818193774980366981402690531577557979831559317513342838447610343628057751486713462495758914070224443555385200249516256601309987988694614112278778572537949838373061931412800090848211192425869483206912657727661732615979008091]),
(3,1,1,1,[601602]),
(2,1,4,2,[]),
(17,9,1,1,[31627611610775981705372274716698818164101258079155422177523946309781232899040259762173348525442599301202534152896267605244887732471634099410028661899569577417477798520106007247521362946939360836024041340675887285028535097151192792706470422111571476856044358873903122402951733472507263316540087505956729820272381073647565052559541701655697441431592970114638536283064814485342853474755028799451288718279599794417655627468090493248036979719226789144998044822464811673138680410778008473181480527862274272193535836689474884091820856576859258692072550741459483525239523905926792779934752250928115045482774300400717069597141818792384177655372852563245813074136677865271334794972, 2308604774947041948170321317343750296987426136600925504477731095120197722147685337427473925593755607556930503951179501146137610730414441087294786377705812154083413247604859641463734175469752528612082242153124088940298475690609103632927510683984749277746363137101963613589438366328395063040161533826990805661319646119014055418049735620646096205064541428304491105401426143044163488992979296554882494291367239385870521184715527763126623623121616672224636023025243674740313111250698198470333973883722088616516931414874399209074374153461628730309177680787426394952604081041469410494762056396822035969936312214375203031344155334628585203897282819474513200406508337926505514639580, 2384110970387639678030663056417692201807643665909990040869771552807132669326718470413862386353529085220463461956931988315069115741091361972813774446613756394296321951429767038673416497817793655927240424661641449291293652296096448834010623143409010664603511444933060635825109373028341762119040590839033298706631275743225511252050059491390105482022568178624068356336579731875534637775854391037014790974414489966812867312203678511561973866660409586548860472658426641675083736874121491454316272025122721783230422689004773632119643518875708809189460925601815157800011656624049206147927091403579066249146094107681749415684456580102989964621898110800592784738279403878877914819292, 563374418764722140896043808372336120327590379806736]),
(6,1,2,2,[498533238644641802696102227261986393305738944060020666282804621742367258159095963913184889036831]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[16386]),
(2,1,2,2,[]),
(11,9,1,1,[24674691975910452224424435430238411967622034522851857455899262965589117343209532305034873427326833432814004745880649701381489679577953077069799217695130167051185854290131945088626070468944286923417356847084501509330168696990170963454220692912599580878523189998274741693162793910645487358316587885449606054947189207456356227520733616517073584223963671152760177014]),
(12,1,4,4,[8864158433956934061417254791942400364323233400882174082331431629033528565278828079996091932553210146691160917730853620239512477981126166643601810760444419425045391507923318350521459407516292616668089076834714368938943272425626124305068250613575434800104636131277930208180149762762095833598194266747003991977096793311489204379524879322953387191457391682157416039782465827085514180309467387711347338993040464205284035001427851932912937832454221575729887565711595220533783191168443650049474374745093258695986690468311857862199576029480794181277625239717987522465119431701398760093089432308919625702296130511437889555470110751343657304146037727937534649052, 663420121630326987758362148549271705296155445143922984293544258466082131400339203105495792810011642762793503354563149257283231053690066618963903133178312236018772892524579359993822864429261827205958228782013512636116498058455625202344503220810253057677341358206120187238978634702146781546564348825090579759080801523177935086627308214748846244342497194196293354680955622187125044874039243752657180713853306174254153327357231628196574317634434732577810177001856919710885396487442862772455956699320202350694255102363816551780695647326495794995644520523053908384740910368957241059003762277699803132666911604029402286799571426360772573863698125485240988579405861917079038116316, 7426297055747809624013311131331088111174443559251769485627958925536229680591155540350311472221834348525394423721443822547527626876674302804769897781989965613372278221683703070556961150395202355520]),
(1,1,1,1,[]),
(8,9,2,2,[9629520001194371561753978176854124139463978383322608470404478453893327833438980635906548433309163553]),
(3,1,1,1,[38432514]),
(2,1,4,2,[]),
(5,9,1,1,[402834443469061]),
(6,1,2,2,[345865112206310683178227025790175523819677391854829011776390952326022563161839766831038934636319]),
(1,1,1,1,[]),
(2,9,4,2,[]),
(3,1,1,1,[573442]),
(2,1,2,2,[]),
(1,9,1,1,[]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(4,9,2,2,[6021122]),
(3,1,1,1,[18350082]),
(4,1,4,4,[459619077711217158]),
(7,9,1,1,[1968797598181650101493470746347128727427730858134923163155]),
(6,1,2,2,[438918978902897252033301291238235357580035847125305879467121058705159735096609105348919869727]),
(1,1,1,1,[]),
(8,9,4,2,[221281373238716723121561351264217455001877585167683403903541417512714121432282132183733575352641126945])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part665 : Cover 665 35 := tabulate 665 35 [
(3,1,1,1,[6881282]),
(2,1,2,2,[]),
(5,9,1,1,[465042407733253]),
(6,1,4,2,[445118968607382031880024787938204417314484006797344283837916092565856294322619518151924408607]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[30965762]),
(0,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[490870237194359797510409859315692192913372580062203300401815100199924904912527228231249926553631]),
(1,1,1,1,[]),
(4,9,4,4,[292354]),
(3,1,1,1,[292354]),
(2,1,2,2,[]),
(7,9,1,1,[208822560734758993889187374916153845750476947836915952640787]),
(6,1,4,2,[23023436095478273989869751900547036795272491407407263279798833944061722279410119011490338980127]),
(1,1,1,1,[]),
(10,9,2,2,[2216730706983426305655381576753660366192353699535621952648449653820738882248757277714493120722639564074627188421640646814615186025499206813626675495670789747334250842833044336570694198255072521135354705753061921720391295110410974738577473155113297]),
(3,1,1,1,[12902658]),
(2,1,4,2,[]),
(13,9,1,1,[49046823712794838016134136907294920963810598363433328435393453848426452865978334832609368386369895509094049255579846071807807409620586532582848221818146634826229888434268090801833281929702312235364238636711265065556180881032253044531032541585647794486363678486602552929827242190423515826496622131763506601311976430132545339023548759201231080265046729669757925568257951082498325378412440128306447400853732403658271202085676520162535487218788761700588770359001137572979586137506707575858955395503027382715103567262826598878197795329204288628956681694989329341492354629408173111185477629954069511883517934835407759062291519487538260986790334309552987842219618633119964, 1419840147127998272419922022667]),
(6,1,2,2,[30685808239495545282015762247346906039566187123080256083378900321909077360427545000264335365919]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[30967554]),
(2,1,2,2,[]),
(17,9,1,1,[24545347544206356396504176929734538428817069756085619679413819666594166486178877352025577103337017974439432217851439440651172711142227634339246773582952126140120592460514147797594946149322832946363388218474845566344482725478741151495475272785468844238620635560309539710399966055170127454990100607148278659810742915356125787307426918498379136328459134605424426845852653347626860973265237393832283674000530618833286856755900393175274647627746073422154715630797337101443427167724408489869304945678550705732001751301114274429256488246029133529998059359358355861257786312663370525937416719733450173163697575933606501827094545692420184705719947077964315238872953828450524, 661966741216492930366135333741080137744910368675310686534981907018529711896580253993604167545886619307791755435219231711789770575844028596259505271703294371416363438301587286232002216971067594125012904901952501156143599511351391983131023906894155032383940710800252205832423930631150454923761165670073077656195966427482370939873184251385370732198381786893364654225877226127049225930719812432078528894943136988991452452999437267464123918653928997538974825256890468893152366586435129670653698066393169184612548383462918374758223831702437496353129340445030421017196771920335338207215808480185330147271478369582367392593110901243417755578566366429172292524597851595916473769948, 7187389865688502469025453583593382897334602459165860568699567652335909379656770312497374515611195341096891859940208256245344136638682780606787872047578874112568404929782921546358455839002884294986834794043534688286846524062782173134882633369810195719047284470156263034162745982261931338378031850926031590810389228818529959846274464397256486000496521002101888408233634662803552516799336231952981989260105902024740408345599677020279858124091589844610124291980823497424270115664191814270676250659811123592645396706158994011926181936488455018407591928626150808280825727402446815601870893225056248544260998989444716695867918759314470042319451140326558976563279107361343989978076, 63089257351531786650481977020086744068254569226768]),
(12,1,4,4,[369242393702994272809208623064418986010365158136361516979947500351692502382888815326072714283539586866882704936216554919141263010801214824662683436373945686054701418886224549071248836549139367488905660895987396320273720317084101990661778727025842243895361280466610824706443656763992040578869913563905657179784362253241110168515558308830830524573513796880076951661251934677325598433194489118278281934245594551868668542809823167251588614521355292131770517982369841533010375910501218521436830966007872473213318394450566661196259020244422357405776295425670911731446851801433284921399004929465310126260983847323468965187463382558746945485839320305517878156567246928444568658396, 324746908201720384347936622888894779805545981153431315442163900807344247655251008744660257090969026669290149196302586893289830595922976766529658948800470180856561977441475746449620334766076263746170212015593657741677095014077867167404786495648162192272288805504842072898203997975302108070929393732404906095649964481545629619870658313611487165287465894846363027785830347756964164543964904006411957578849307676207167018987188903555829907415258669783194903422310332800609422066427959970300840611330026577269119251554617641303411028331929981090864520851817065245295985112571761756639487155169372616347425299638663054681234963949104881813321078196573324130431974911366946324700, 14528265718850212243850173810321820290040971688376655379789311173951853766370129441668042973603467903053828971115780111994476221472306858269983846091650829483738092371821253740597772976648123801664]),
(1,1,1,1,[]),
(14,9,2,2,[32794926454131191612760334193989690624342933346863749884004801668265148820360752041735403602952406933329037203289599242428475904316404826171864833428270462379788643047245176049648962555313206307760923406084086507792646334189285273566563977585520338300959459808397253625001528225718826701378475605705006366192215046978676066247862559407114133552116642470787681678535530991257414894226861912728187817819133923102314180514725438352248178365764642566232589132293335078278982444026427474411367626057789059301732667550471881569727953260755159258291262404172002045024894025160501865131885130053248685431459360315114567572637211446961018262134719173233169830471492209418961469916, 6884473722364880281676068716879014191761360949025318691708497387844769757260622025269264830196151667693501226045989447421708929927959460295223108672968602791961677501030597376765356610617583155646706313385178856156631163985910560546668278572884762533482387451469093038324981851]),
(3,1,1,1,[12329218]),
(2,1,4,2,[]),
(11,9,1,1,[157842897237060765147059531943813845254853750660122125665636674210103035219916802928376361151997370098279459846150638376697169482929843948477661828284967337551128067439670020062790104510728577648594764169389479821100447711639902055453359789119861807729590641408510176537422432243437094968765848193063538205462854654808467596797797800265207596451658489718375286]),
(6,1,2,2,[41234865389022734473971044569012758172702429538191491416636196255981380097224490409033733407]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part700 : Cover 700 1 := tabulate 700 1 [
(26,9,4,2,[646006292578224413742394631116673077276354062010778790959511658526331576441820153268681244279149020756217359979442238519623073116610423772853636689837997197273990991032659874142877721741030036356153274011580656591605767880332534973821841911422153062412952438620548931976532629499083646961223098958191058088940370731554407425814254249866049937106547169735188678787773038625497958870832772714210832378202482805245927506248016682510647406255306943437448739286378108293549954579228428492671845991240001888806798919285891682988659108850489486822708111248461955209563355216115069514679075663797308415188053064669789627964445802820111258708268092806366497818346458878175726797020, 1984160545088352201870019207440964615365088996640599002856193660894597619691126792037188466272448927475095967276480487209680187878311265084328551170170337545993169529418084994305580841837048449880912516189027173276254631184679740611464729592409076909364949806842765084659384707405301174071099815774908281989791158504221112897845248599055865608019521087445925057146330510977328184000320571882620656194560856899843515985235470609286855460747661616162739252944898361498994007209147379865172066831948955670943619931192467133013418752550106014302420549621168734126722738800785272813888895023034760542538692554136041854320766832665713488656083904213578320996020016513294434304220, 646005533512578859954376244416484278721205287782996832921719696996126103851222256464293091334985072335648730225175302347847544652081188146641801632605744842996948028371940042000880700850897732747439811547962894284845947702634494814791815342288428266212993761679926247630501581967182259165979712885775632493209942119808117971734403854524990335608341152495460608608845401144184089315621231564845789270428213297179350061496897071084618170030106338668507797367615145045212957680407446813008912114617218752727094963778043278869947064417401611879723540750998344843617037497869470844865754218051107394983309272111517791356820790611687308328468964835412271186140884664330125599196, 17990388584743425772747860325401789077902865516356305933828614806902268593819564936402081236130025238723112247398443828317812532283146535304533042301208861760495749165287574549732973087329750073405149027083424839200544986698523714776244389755351180277055222533983136689971780293872417442775462495696247454728912579795479823113062464347667301498713842755034321103118421964492220682919680684735036154233273540282796878725962680123606926146047777609295709464837753211563223536901847500321590845190923870222788631776466441661338954528180941486457680105663541462753444508707454462752632621751059845139521173210791499466422438466450508512347392260413647477128012982965100882652, 646007579597099384753706023046012239712159335465421453430327116550497143537001975273851677456925231458691849390348930942912936394221959378343359006036526064330202508601985541179667469106049941590821758942591781412028070022038878980507914404800798092551986249325316065748025736769161819598479268141476859685563156755457017657730336856026464378502647974553358300571514339224404367277950217899382117446528777612580074136474739303682130436226353200109993149722095182272979158319063037761864106395525833012186228231446912016242714571017972932231054227742502919143907930475831229301066140153397029870539883859458207638494102751912894983342643936398415037296583733403195604828892, 3615997631097537318017167958264874091867365376533911131180946367223572962917440081128934319926363181190024708008393531704837149880337473063733438391237843851511229068532746630553362745561614448277159003637660412172605202792039219803903112286063310385477688259842307434605244320582571902201958572002329559273571521186296637030061874763086742920044168781287213660026506501579684850622959953786436098229548341217078602551567874370823790830649449537580225079490928522652636538493170793265808737103662131223375619012449550229921125072350556887732092733226545752585139181603035936545020301572512138503365266339567157240564371525980640585228908783206471443627345182917804023859932, 1956886355349713957228708090961091897887101188929437720265203467964590723538413228215088539826476746646477383972919418973092707192815464570523116641116678037398374827898922855829867699305336866677378863538266667895928010941299091419588283682091011589681362296557924489899084893382076760477703915570342266711570981951413545896022713061285788050955236429246367508073747560420081144470054436489620707912019022278041454938613504597007046996419385974264728510426690153696399242079437607365047759276706811961162462606233942122963390866168724023399954652162754641040375110634498233393925737713508818226233842199880592912253926483192339505101768718226932821144474619589837402153436, 4894673306636127033951843001652896307605251022245641213953487647833851155899042715775683302792117372238123737227413880456813286058986636920552167468033434805797845102853724410936844484109023266136697584464277010626047555873216162951955195251756355436158623954477189565895931634471681319687319819682274095287458992935414297532496043499533955935269777463051103345671466908898885594901776824740879822203975137360928100017388605052291800576514507308421826769668985211052201913749475073051544514925114637480906517184793302949843792393957710310108450664302892762323435414172490801102788435187795248644819395777500651749177301641549176614341857240142947502891208756756395373385436, 2307677550757741382447460798168120130796554107603491887475255633712562304425068381792746710689868813597610751641381699123591941647183038576497628485008173874953378398836899431956763427534571256647212334467144789332998185326853585468688922449625351734326140473382769954655816142386527694074032073414534128727148210270715960069112205101928661286043269747664186408359768265860127813525294879310690208417128434326009221756061410367787310371315663730008700511660559363671285455082535401556836219101699645844615317099395563380980293089134083557599415721195549726136385560872462810256097672330338049042026813329891404721727456780754960526395274132799436893978433142391772059356, 1984159772657492864659520370218774635519902686588337667261052185844151341483317931797956317459369621162521323801511506699373074889909564116294262169879765076463481843609170620959771988877710094067889890204024170563000591065356755111297730340203105429782343883202961463320321817542148174856985087028189563674872302165077592469823392979676691189224155934809510107406591717620524254004191775729179404714653380501904195131125909496033932777954618149769071432371305150387274812323443686288578850771901788116141129928953820487160028859676567386763992754612579770734938463231139449306815706849072163152539590802311533161825824540310594485777610087674884008814325927777741766205916, 302128885874199683085610958494657254205054617307450518273170257176690956527971763621741445989787680218682106946603453571053560129628510955642748556526630162897936161033863299262435032413997485253950398586533625391487674475155287924272724946184885079968453816401397601576142246586101466196806715061369444538611127722782748657863392666609429671449899246831608630498103382773693894397416078794652796395369847130490550076360982893020237516980268145405285382232636670928567067388452619694422818538328891114490371487230688739066122094290096669042146009452354955213605634308385138352345259480543399562707156003479445940385521495816799245754498326482977888572971818614767222748, 2595558062048590368760082821597248371283905437627745185096149513220692148280440619653718890687013373371855973129061057775853208456911599978981290169262295410576310836537638379939252109915985105141539138944818744184645275198904017530853792722904135070125564435646368663309075987644887800812884374489861994942217073026309485420191627212564307266948255762217357113699772821803524065703720305946888327141281729031175183915822838529723966964004588591750507972081171901184739613740090325836820666535104139343506085516012691843363393420656522159283305626374466071079077511808143682164654605615674165690929000463717803172611206147506562757848072621927554811412018784149484709084, 288652811603198101968019614289476898193863928273025141035275637044033651410592047076935703687459488064989089271312425979186205050727290035724094348313765831720558014364356316305452727249243947740974797124599305557155837755789666471583942825404111759875024814428345427244150150670521052757463063156305546894232283814154836735641472858159530238123952872006931702589636163617454728673800037595555260414272897490827851228626250141310290218172366053388269156998577046637965302356576183031057117124378868302273896639648155130004708255380820549218713803779130356306758028294469610663277564971371544001613872698453542610631929949011636836859601084554012067510517111841940040412, 2584598832325259332508798869037837351836155209543589460376690443873697879353931220129913839216075795658374607222963378418073265403986510747410052918520434972390148613460339635280598698142998459340194686716465594637964893506000964110559309261186924865749245669096296171306151201192191623082777218807001169913738075001609955514574721923756434781204915778564693526003111270736387518167945552110152204327382948219878239656160551836462876359907493532448991892929554218610730540305260174189722153053012450499199917530762071541935349951302691991500045975602957411135064329854017702940367375548241243564883749836930660588400167567875236812842194507381537378147356503400518148947932, 49633533004849865452952634860956659878071084469265723699302889147207914317300853740018292728442559821445756436498915431326737581787271703844140724836433873223937552738742062523316654325297130102259719204795632736926461692164481337775872340578229800308792079413948501671712118926268818480247835436315107657414210298346701678705870057916082091198272894822928882458567491808764119743778118027293415582860824626158043526204883044145993354597459971873199518520713148573256708386263315124652945422525179598543167770548775740930341848194463545401815379649202568867000895876310028016598294104630384799720342510505059888273494336902022071253334733283500516808897085989947854029020, 2907601574684640576283632426575132990714950685269279017396672521386450157707811454593493616998869351611671394996476536157065171149627409343619121658178090474759679910690123939011365008062678403792745069522867516029101838079828224170097325595764565930400114773680256122012954679161424543327031040950122928415002496789503156362817299271768836347692282899730511851880639552234836413853765122305046267142819099804937697311023691971027212938699407402936694177404039435896771112760500829794799481348781906885616197122211114136141630980225852738298853888451331134757353017934670019231390838387671720120561185993503764670820389871502390770745518157912602847221149090461300431842524, 208110418753664498423644203217971728220143119808780179811509048011190495209703536784557935916102881931340488449741658499650646508187237324054266720601047364288652475972337859010071232120437719241343581569046981384886730752010491917449181675795519274431139968336288279209116177615302808674939788074968583915997451904452918581944440340068678397959999861727641770573430229975310150840804612628315170415946968725318922389847678848742706378955541918861267951438867213731367483778841574427690194758018578765301902547796085211446246369688677574317866273763983798])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part701 : Cover 701 36 := tabulate 701 36 [
(3,1,1,1,[6037506]),
(2,1,2,2,[]),
(5,9,1,1,[1216375744102405]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[19789058]),
(4,1,4,4,[402820956160006]),
(1,9,1,1,[]),
(6,1,2,2,[31110646044370847649390212854701678283087849162832484604668197046295473915040651358733919846687]),
(1,1,1,1,[]),
(4,9,4,2,[6026498]),
(3,1,1,1,[2867714]),
(2,1,2,2,[]),
(7,9,1,1,[376161520962541390318878231228476131082919343137982053867539]),
(6,1,4,2,[602634662160129054258148512866769770655022270995855779470773519224500561490724933182948474911]),
(1,1,1,1,[]),
(8,9,2,2,[1858117859670633412315201778502303293575089420907083962339273694922966660928212454603353163625333356065]),
(3,1,1,1,[5890]),
(0,1,4,2,[]),
(5,9,1,1,[9264882324854021]),
(6,1,2,2,[651934882202495903337764764588598186366662032613360967664563471690449746242578349229566072710175]),
(1,1,1,1,[]),
(16,9,4,4,[77482233628173118913466278640884043465861882006779508413706955453289543160187084798839234802377948483513235236001033110398875309366881366896724570962047629911938325077533396527627423508600328082931398332332436472892758319305842522088130661036770824898205469621220501794903281880251620150836818111635502667716069126311015780612529889135274426722902929193192890115439376767781272094473539694280144409015333256537299380254471904534354692989143336688124587003112104970461938803110991285378788464825460057752958278395120026681068149205082008204296548073997150789076631134936038912781225999659835239276048087850366717413398499902858622776810429545893082132183733978173597287132, 2060003382427766073800717106298890857041133260596316190900874778824098732289114500059408536142517044416379369563909131653998735012525731410021314290526329755742411574267064113561621837057354883786125802081418911647254088678055101856526454494479965023142800552702412820554154698509554534536327426317689272298422590811520977523400452426967248391851583622726029890611481942019442561814202811737253202826661368760155899244136543792954422178965733316874567943637782256502289121568098438126463780838662714412330126592331086438694162868429063074191618633635472376942889856668202075175172309649792391561911555990428281927624614706268298449788074557635185595920421892464037090780, 247907569300903367596895336301215576609191372674443957476341072536280173699699389799010952067529669207124986784964777576105016294271210821943729823790949160093885899391934068744958504218652159015590525757377181671387722792570068569798320017259152651028834039381233222779739]),
(3,1,1,1,[1146882]),
(2,1,2,2,[]),
(1,9,1,1,[]),
(6,1,4,2,[125882607864399088060052175128713599968494312075201250775538936019400230225387192320287]),
(1,1,1,1,[]),
(4,9,2,2,[6307842]),
(3,1,1,1,[580098]),
(2,1,4,2,[]),
(7,9,1,1,[86621565438947514376117043634613869298566872423366799646995]),
(6,1,2,2,[151304081285624782848640378599187119939346984648875770056106685570659754274964807635979470367]),
(1,1,1,1,[]),
(0,9,4,2,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part737 : Cover 737 27 := tabulate 737 27 [
(3,1,1,1,[18366978]),
(2,1,2,2,[]),
(13,9,1,1,[355208724269048150435245107124870342670153325901638178580219399151846833873536904589167748933231923257040103581650437821797872232221249580799350416500728076100800226426285231161119266180132776082244893428400412571005542666145901105110516276266770164850455763975193200744107454372287630440146273177655088172022722024914252539735517643269899362675932753047578164920960404888551272986664422988469608498363221399993296566482869036749378315360846897693068939690465883967777374208365070914439859129844065146530374151807369044264643479010278650595636702798373329066974686266364887417037380280318083777156110332762576897394700848049222942017778678960592878719960339756458796938972, 239979419078708031902852193851147]),
(12,1,4,4,[722926252032738192956621771030861515185618522980286934309385773630735768421759627310961218044902591638029013280242951537259352238645149997594285044215083555695749447706650915243428453729776946619938226069169475082516313098266960901371852843565994767743666172308757757574000909677713507687121424135168699078811481388248830265125100821030718135094434365274718591850538950764939956311063270086904581241904038740033231185116008076005042445098843129523133737739650597806709228803167078739920866684451957124860219560431007743739530019850845169787181428842901682497432601252954789520213573534489577348786679010453852711839229565719578903684400882056292122279410136332791453860316, 5260976029289503186445464074383024526796910432937942629686495103199407434275151793226279558484724015037447454757615308683409129929998054710774941634516711515621351082438283872302127185708337143510302729666312994715483602766222149540249106540668941185537184891009515912618746106399055393278127828508419349830613210474007811274929048272915052496070420851157241786158060615743371026238102999126262877529747891061221922962777177783826278019036076229254711861682439631940169016604364618761912555096807267351211082924869195871339295204392733844166022723391922815747126624763787984627621570988087642145627807021124841539278134848191226241972611204132303487982267761294132136141532, 17233861123466430154856469923163833996423154895054767374204135582633729104100767149080141441014948781672773210682400533422724661807742674854776587695505123463607921419448464792617566272]),
(1,1,1,1,[]),
(16,9,2,2,[14002868238623995615368115202481518780772705005647346451805328795159668252944789042486926772489354618366448904689978761718226640015072707430016515630904055168691831918038166178404949790018256780544924807371902146760704221598200482182667634471618355250315557091408333699602730931082724583512389372571494547362031168476377336546864946805831306381066651907990705025845877895502066811784735047504999729541169021344372217273114730026204916632982287544818396564775918540477452615707650866067529958313691017190984559970094006625193458147387425668910308310155529514025011351071652631383783166123330284349447871224353760899449746909425855481352673493131246791161805505823006940, 327946673410958267092620555459532398881763566701848806054283263081534470525773164380496610235603375867744135573496951228324196197542694527030534983073767117929566201437808164343009725956391452094765000898147641532171187897504203187655164495301874487135945234439601035982437614215312140405891802763697463052243910401274120554727789877454028767487850240747608079469143621812234479311454501310128205462219398729067044064014518759974885731964506740346456440711099767880438234582920937800909369219315329403052313468917341731707364877214099412834940192229489930828334893127505388224325458168455700842031044866401362615398030999125541226716626409123626519267021452533462346789852, 7529741582546100475153271171271236042182816440942654767423965710783316733317165926152298965403876795519499638821769306609727050301076887544273221461385466345747018419701873320606097263205965964423682773097083886084823629917162637577291059415104245995298150321258289446577789275]),
(3,1,1,1,[43597826]),
(2,1,4,2,[]),
(17,9,1,1,[1615016110380504881377832931089301379935843056273936304491823965483491149364613201929534793635144792098068050377737642056583070075560879635965242210645759775383485567591194423864293933799575087527718347184584469522614799312041697100840786980213042312538978589649856785579112679819960161213153408002214685613388208994361599798582206334646987499649301375891341232996388178983008803475952119601287248709546566625920626243003132186594702373957902155575722598793218846386400711007527053226570756358390368537578932249072042740069765220708581931275033992287256251250925580238853775318418199703093320707747650755098383230692257402121718055493478824737941671053573395792034529567196, 6475724565409611181428468110639150744157815226059917710199895902395081610051705104762245641848453888954805933940212281449147029567241510739318827033459498388253126473376298714903309524505105139062431434121462737802637213860953851239048512705769427151088929756211518241442292729325026197830199829088272881975474339572102000628633319771387767390747641279825028448295046933119815621933275378561410416534599685415269710386636146746917614596414482054932416702876922157043121557261964432645725388394665922718717810342011856716295545936279286857539512656883885757604342397122577289248810090663787000005806243406871740636554209483584024673172768202347053632694026962410869822838236, 46157241142624634892646141875850727588389966498683719345526055687996091991753440288701027944654319486035657165560459787213894021057311825553806151937383216378857821663449828106441602779914442694681029094498328500879777852936143809957547117027225413741513901759255035389086279946530635404361288198181155610846699330402312999249538251317053554031150852445992640865715673423419218269464637840885623851331390584606540736214072115281986491644800206210940981057166774420775079536463095098321791078778112504822453939012207398445082071180281644429097451008141754156045016085344674892797854788593559778502751001371803553434373944560583214807564671097601037249824430057755508736476, 1614085390763571234706085843732357968893575481616]),
(6,1,2,2,[513906836357611300104259640143372222939232566359797749211703028167327640030350239922616579153951]),
(1,1,1,1,[]),
(14,9,4,2,[13422188454831592090045737152308666434070364992510492326969646654091539541396142308076441095590647097897556792502883224284723080326807884005861499985638960012583710082298446185238062940555586268228142680170834300770455808362512684428346390486204098765004926609679986618508923479301111668005256405119308433597015353848016443046859170727957019958185569344865499793513350804322388220980687338171144237823821061006339670495505035432953548170872414686749364626494254956849216705100878033780366552466149244601230447107912170217623414588048636825473233752448728057505578894973954209341485703738823326103522438437488698257559326866089415860283688708547338759061065419981020, 522499408746779050015523729521636322942082014347734768749686159449966013242324034699704644229105738286268169107008848035813618113636903123964475773051420727707495660883404368986950167958232492188106386640953156281456497840743889117378513424244506287449990712158281364262406747]),
(3,1,1,1,[6903554]),
(2,1,2,2,[]),
(11,9,1,1,[12478697772353681877697591705113302474992083910505826451258470643860835154412129320294099144284701327440287853829947170571895548523886059772382096767073206435221617768091455167634927710302593419231020147578263543550153500050446567281773751907527253961943303934681338116196341809767171792020294243686626299047856171814628978190096255760074461942265700107399741814]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(8,9,2,2,[9638102166405518179227742625909745687904945115961562326657258965224869875039287247533003909268035105]),
(3,1,1,1,[293890]),
(4,1,4,4,[451965112811806982]),
(5,9,1,1,[60020323134464005]),
(6,1,2,2,[46025423114789123122575703316136696365526575108290703043590444555668034973870643641434773381151]),
(1,1,1,1,[]),
(2,9,4,2,[]),
(3,1,1,1,[8033538]),
(2,1,2,2,[]),
(1,9,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part764 : Cover 764 32 := tabulate 764 32 [
(6,1,4,2,[3888211461360493131273380250494207768346003926559247984426879693509624385567568724475940646618234655]),
(1,1,1,1,[]),
(4,9,2,2,[514]),
(3,1,1,1,[13476866]),
(0,1,4,2,[]),
(7,9,1,1,[4123579374004047964641785762701251000672255799522800721939]),
(6,1,2,2,[161359542623250141826361652331109095513050233787842143654565371163849577461507861005690097131551]),
(1,1,1,1,[]),
(8,9,4,4,[2679446035545224095694150860099669028634701912523348426242121122069106164862898429182783186287584354155396897]),
(3,1,1,1,[12335362]),
(2,1,2,2,[]),
(5,9,1,1,[26616755945764101]),
(6,1,4,2,[874508005292111500286951194048855844541402368861139235281206934689006832670181025916959123046687]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[2]),
(2,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[23009232417404411267736929698504709300419295729362495171915351710772886096386976918969155870751]),
(1,1,1,1,[]),
(0,9,4,2,[]),
(3,1,1,1,[1282]),
(2,1,2,2,[]),
(7,9,1,1,[45280276397232762445223849233623732206058852051241055600915]),
(12,1,4,4,[338672233194840862377659163802071505440001191564072375277986587113706073293739044753261925740842435555162161830774217157193822733563902887253244293087112354756509309071267813813623906281195075098350802454684151778147105884656730861850596707534874998582760005365912420980276825772864195114459734786744638207793979047617173972139838276457182240724341004252495822084591401377999889610487484306131764036910003214259909996180013468815652837536423955304410131237986732122209455897117503269915107261475734118108127651583944900803143697540538169790380643301195956922336273163723624006377681475340610610526217006033868476845005509786800797686260623766812644289544278033899192320476, 30775900149419183133967979006655297893213929542894990273025955585295355616213393853500100215924100554096390778332089088264756982665112629520030655105668624230445273115111199717219392630330142488715279839690881439431615976082412907049104239847176934745300869463121702807528815534700979139131665710499763909696156854718755651525849755036179373198817581319192180064261118440408025146343527632674882135070245892705289637636149830714244646001733709032918698852660893532767683436376402931733649627243844803349101715422094351046966281416028646854864063397852805835670198951870791847866614003561138752677894255212061947449124341695728096140047838776793209808518722604526705623516, 55594195790048060737460296870511872031379591438055946408519772641684193492018586575591402906780835706860886483155596095372319322178847027749100523874236468119479915939896872012457851214001822229056]),
(1,1,1,1,[]),
(10,9,2,2,[334708298903315033161123314092483974921981607352828232522934211950563574640530139441417234277939411039726108165476975107007368523750063806047934030720766969565566035679915276403937796012919910819900869178097969854714522573977518155416032783807284561]),
(3,1,1,1,[12034]),
(2,1,4,2,[]),
(13,9,1,1,[4688931004063558001515858951663791763265342106262314910168683031792424859115268185694330484271541676670899142190823904127139528199503779362437865888409167690423493911033907387455559490980453473633373240390553611627217802859068828093187459039456171332162958969115656672507413827007479877303724385130228978173666226804984631489062952592492952016122445302089012151548010297267542733140462525246661795668352307316676197512251504437053232315097839598905302070249897408998780250489791040589202741409209459556315229046215090887320164040493148907269562012998242073356207801773896552496283235403390658717337399469040620307802898743501994566510392514012051103918454550214006492, 69970034867216473677532159309220875]),
(6,1,2,2,[7676716914316891836050852618477628607568000668910477659528195701591273187192727266812948035103]),
(1,1,1,1,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part796 : Cover 796 1 := tabulate 796 1 [
(34,9,4,2,[353764932968652548403456877807746231170558209552526068207755680335422914067398752077412775113803390532944767038960745215126663214085439020161037189793147587031533448072736616048010974599806077845752972174912951491832444325713739826144299752837414015909744243982450505577415907994164594561700870119530794875520579540352443412338773609967783793552812187536131349033306061317168940875343681432316991372655515553056541439427824874192368167714005214817782683911080431257638296404145652902735282075418673591076407709418899905218819938220098161621360509565150794222196403073740661418696515961879467742057793358525792620275116659356648429764518848334723232803034839682027356446940, 1631549217915757994314431034801585216732637303074944813926485134164138325243691714999228524877583537720352465026392494677139699766594883532691915113658204844490701311755321322951747283860459665559639914498675348142713995078695772054859109630356747265404090311595352191454009592398645859866417809749840032077682580779794334954066585615879227684487884485363150979971690129463430750683264449836882426840605627414976360846663140969497032397861154307212580977105850825400220221500949106701195603515431181885476380812646201743980858521916361270916859739032174754174706147929440631587569650845086348978207705419155095923577939340523830855595780816425538116270076724109499497963740, 61524358810336066620449291841343743193080576180381399037094809377960155642111429572469176909275744849656329330852034340967442516114364645365285010402972687743909572764462616302589158217554471859202869484229872081941798077154341969312871580311119237466572085923740334249638516505863019644952134094904245982847853222842621211160169965234841049726578598832299754153287794903172302983538007095901830652311504090813074970315962742999498401746909698785104110724930182199802959720080604040144954740126042253720151069635676306846217550996449047906784081627584253271124831716808531082636540997012093470278716855725930251726013243363540753201278711638273311119356084912515422910428, 15683729006327611690752911532503584363753262654477083093918029064171120775016881130753352598370833573304252233046988625970818139754194894238458208784017314400871388148402576376844075543883682681874149127446271540406606785140781792573962568812047342635952303767007641934826145732613826020986477225554349731507994084538598934354496938342089540768240191624600263640509477778286483068183730305509183644936305170743803479459571670278407358335326225335021654891516556892856030240292857530870068297158790334437818248080573581093953197430822253518206971191033319257339397471133787958288649192589530994635820490655647347982635808902309822696964019029102327786339427465524268237020, 2291782215257327922314875125376811169322693341015909194795263077096965962757850693838532345435342532961130085775462325334485551832362115471984474618793142635816783186959113141905687271321644262492515852000040615007754693184650042817969728273671736383257798749900609039244928897012000740343944937833240583742434904349294542022387440362502226430894091747395854262885277795039663763449367314029571101829374460896836948091787016303505655799349154482364633383480199327710025243104977740808970528065554056014419468478523555867484595861092704717736942873843455051470155429428986810691967088169170897432311654714928376131554411538601437752249554838174667820294335531531419116161756, 2599979940357191616915067479896423890884632068580893187811503274946911901432021775287230991784507697650518757343349713031850983966553089469816207462779614797712341939967068413233549237229116363287717134909111998951716256441643734007632144571655339132812387209872594385523420926950313283310554316897361857331089546324866670204053511075440673065021161398962278275958748659462001791213108023034308490695896727004086629617666166628805433265395476180114140221090924417073374812441106126962513939876084213519322826355068167998129578565967399377983560761212160584993425142498915334039048159444805752163758595375857528322083193733345987526839689332939377683506082819218722245837020, 3245711018964153233304159313586389405935905324004274195698543746228133607958030308752524180088137366998740850560211197648322430759495459849687407274122216331002706435661765421129313889687642176727182968746764807283152441837588336631630993585491552119017286151748028382290871359607614920065050645697848153713045867323084111255550036863522047776833335511489699607489438718606830476266295430258893357225895684889111570986463633266039091893260726314039460895508337160988593656462684984621716694225357653389189442483915709429857569441151031872961654680659688593069820083607517611043738401756607906169838607538916980191427386584505248560600234224059105897705967034868974820040668, 354086251435761978362546527886038527748729113103619106683419417595205732603079984310904998341141436778562803871731429311243536223830186656593593043459113548861470055240085532011258566114252074755111085001120645149128509568495611176013601643361687934417066629388037834421254092611283677499331800981202424542711743282114311247510342100113064256074386319503926746914070906897452385188891686831828869967384547968098735622834792550804651503262131253864209478877360506985852265777457784933321962236019827441928286845563526016417667032727922162516075139442956988159760996113810963701709536577364115420386054246423086733542059077521932258048615354407114133352844538409747500237276, 47009209420595636987342041770157300903207259876200794348102610537692610386354403158771200586849069023864636408547152649011151930474504544229359735883359184616161477436066643253001359360692679533886697047923102410887160944680757876492504015893825477608535567198405131110313465689300400981999567346149531160931965038499947210136784272469045660432122585314651846065530847350025321874088524992471058753489217909960959427498116091907360067486704750194491031011656004101305168094349706572862957559176586720186874422383835276946101278156497351251740913495131267139623018505354216556372308468337614647875871255482366984713857943521662049953805223150536667348507792456138377177820, 646293907075380219927184408318996921007844645462253662191182734667724534773983208341951125507784151352736849227819121056430603774139889997753701119547252515523881507843516153784006260535854547433985839794947545368948708535022441587138872425897012946642966243039973734282077997908253156550932519090376619684512596454515581333128254987675686710842996861664547846758734053455894823337472581766695355610048562537524408487864601109103975100388950411760098284176518237376835962778380293718620892029673968523118215274098715549034350726798373141871072990061767974448433166429374034082570164457197058922619318955522350557081666076573103788218258942056057435466899330228986583752668, 1441976589872003809982233639969734743636637207997154880594619221703531367244765046028960316539251953982442104833565469711001752877816865967764460429626256590118219155138159167526566058482667323800995830003975647686009394549005579492707213254477269237754128945120322077037142792682209591005101990806843313117691616986109052347132317906421883942415920906736246729128858449905816882134820680504041349079764875794456599084530507941168098255372791660605927683525305551383727380524373654412849723589198518597023326279469808778692871713163877467548024428532153286024585401815862350108106022466031246917764795007830159814455113249327042955680124593665652496557484540045017743580, 288397384947594505416297866835742328549527741627648697318693398741361592487358304292580765755643903603403851395068713709132313448090492005775274105452786884968953884987319054130878631810233462115930199063824070528489403386461843966970780101255483206732577359649818939102650643258979747377915971370768626959482358715037811356107380263648907785219024125045985113045321359725634980583313324989649287575458285819527621682986259470630235376891678785866427765158425169631357106583161134223905892588333655771120279470656262934117695574439134996393047699489262563369827402702595915129802332698779947325641258586279858252139564486222273012047597865087320868881680148936136081628, 1294895789430421966634316262492731823608948827959894437737692514533634051791501983010482553854079745882093341781810409115673255874824237987688482244980060774667956692490923210731449074001795002202934360444538190437069510173855055290575219293164438972474109578990360826116170072687494439225686441886285645212413763045566988620364730322933048364592674354433618472750647973215758193514947101215056421207458756734609441779565661129737092760906193477832596744894537724446561189692929545429571755197741107998478131687651987517226806837859787313993446301113996363822608495653413476838066708274099610833946161752482508633405984293754413770141020828491798184688409674139632140352988, 969873962435644378639649571152262936994867928263678471738233563036446025076982431576792602407202229177803025004218139581464481105580831079941275548428100140543667296649464887154745489983035369795785659049367872739593404910770274927802581250394742289510757742086309599501807287473076561540169636286406963983857782147036650623379583624933275830625835956921651079544495453682690536222036844028757806153357401963531388042889713617559589815140419609985972122050390984888111357630135318981125763422185014877646736884353104467061485725346939808391893804701086725273232325086589399117328168652870882401103802221635106641553093453377840185021720015506149533643713017536234979098588, 46459909775300541817377056564746805718592821897679377484934591322396142161030103571310146118445870781978331978806876952162332849502324973686563992048978755614819755966639053479852563398172746795887856269892513268748237765751537799817389210333488933372435842975028415783631948774153113341365402827504330148723257308326218092035774587403371030498630369393037246899150681680780753109480096387525876689345196096762865741296818861187486126367844912065242912535501236859505535449258980671569597917862225505528066946668902294906259385178625913945092530776154808880420815919463587256555183941681329246536425703415082179488579715845305957698735579216971542051315778019736741490396, 30762168856712088810253512264770658362600705840725525689480837153215870582984914570846047344789337121211463483206816575764427032617140685097032014426068539418545282366566930941879822041460812082187718488874460265730353080431636862180352470038489850093362387388483188279121876143077293228100728343935331589180512348527617276401010321475528084224035640466780048835288161850702418067765152549859566311538827543110818646228269473763791336465677905136189734103405792558202901538704785273235665465665469041467075730139606434128069805314053857185272725951979264260632360000117942150895261771407429222546652954605789542152201764414298021152364073870102674526228108589960561230044, 1441982600297339612384197662392912925964464852638731070976719499574567129708084281784466402032878823109516476648474033425116636789046954836943745820212865090105371283696099079064989215101273453904320484012716245604092785818190466697669791914945036914863721081819096011466219129439822984571210585164877907425441473908584184373999454653626776316521924829188838631550905941059411121986642961341393239820816884555959257254552421359091358828573778774577422342789183484429453554734516359139214945062509406558984652638742917711106482857152749046480785308035960225493612522435052987114286806279060317962237654713201535981295335268284221573279461573044627719838598306432108678108, 15416090699924707065697603536434785259533241025996750260017545882471071903570624383674320615127384436416443534568708628107622500130504912386326500398158370665433145808616130179082512257245199076814654000584027597828590677203280619165137361884657042088441920109440002601572975681915492381553585299002834221487239359360635844205682143988638886334568810858912600267007510303335715525128507913005649474354564966811150685617186436371207242396932885604247612933016679191204012488005167031835539037649868562390979392620879232693713629276508394822591256963702859246874215797978439413681038745531851525187674727657861024277657270296545674207802282274213177202081244629926458169564, 288690056963306288826553740991876057275634140964223679631513077948823989830620247755286263573328981127260742073720433429635054766551666903448037713351198596146460958487646574199815571883186730322161901027183122990196166540818923382767187239971689478591283509190228681228771547623013654719256701924655628581260472102700328631979048198802596128951228386315569575763214014306755147353034604779805903072239326847432142661871156657997651230935146181792822637995933079718957889834495796083113674091591355045174610984156749776603883299393833625701161451676135199774503058706592061671155640616941321842042138618924555534365836702221568036173327191090300498117311179050200876508, 288397384947594505416687912415888596806915542351274286532893187877973474115018739780116128670457998329066709280364449020742222565445635007408938349085532969565788482048643293788932531968691722526676018939023954681700333195594688200852701133424159170829165114177691098323608464998744224321201821836302796040694232631321957903845695838160200056961656468507415178676843893154999768548917751587910165286351712243707100180040797741704168699295199954310859918756308857635483910386967797032034303044374582043066460040812785978113006623642590594831050978283099212829267557865541197137366576920428574789243540868293814266965565651320542249547804456446287893110432984234739348956, 2317462369676319877547771157874486044708045941975469377720004088989571995097527827791839908540813261265539095598574819170478619652421523079970872812251831896740472311325200937385977364239100473471466840466422229563592027995624935727267135080238870312523732360485698311177517211089806512464755822203537970365457470397343728027226583071230571484495553413174233160671471354848442159324595633169439440793030946302198057743692234163220826473788970957325776235377411443201765102588042729091916091784536394594301122054530432893556362205053767254203427603164169448269733969418371352182402314452036356336569978693472366400924281898607619274913784307208644484300581349758139612, 3939576157653850977641656569630685547391598830779728987292465454370811777730504161186044955662079529325418544412666253904292412111171377565441446104775318377435339544420980096843076437881138610112742018065015347448018561146319050332432093281887056406136639078302047541449700937187748645478713812755947059039517019381417911394276243471839161070086046514780328539064114629564964263164269100012161806195829959246518663229510332015793660773255761933963206994624260131577255245426889383393857805556394639280918728145194832591495216064086783659169360501631126838525336668943301739804734752359866021756182324071321231763951973011239217561100259397564202316749872459526483116037596, 369146004894231632518491515898886337110128376276655194758082622548643781495660683294469428404562297673218860549829171895609763550436851347714634391508965583956957900926756720418486484164646861345378579518616484950899608840758231485695467125749758213021521540967927662743924994625189954407388323524367924806429929039706979924431131803056640616282544375491123169647640330614117750628569738521038905675641489167949225627127992594065378669402213208550357302206622429033868514423787879595043666287764863135026393209498699170376272616046750607235837190956332892615729645569639537717454718501905671361195511824067401870622412618980919693996703330525449068733323665737555614148828, 1953715061371814626754341203243127568546663601845759067154478417812785265966277558495490864666836229954652304474814419580359938846693665897976889228774761292384720554631253891669132194166721919401428956711559797702724153169548993430207607069253053866150998346076834188944218940982186321285162807680901824634493614122090432218133689387928216506132106216514208383435590667301129593326317761192175639667592726995114171042153191339934987446767245878230401318239183472387626587492484914801889617369417742742415312149151795603798387278061434889802335061372147340920540393335067682355368065197840446331459258678459757273115818817387127965464888768438749137537925207922376632586716, 15383659386570397576122006477449827462919708361877081631761027275555750150453706966056544415808870756885357149600556967667114725993513525854652879273724075280863979283122716240711348129285444806691872851216723659309639075113345006789613378418186304328019283021765945404571752679494968414610703793046126016737890774262452288088599361738106974748875191576367297717895588094522061045607396836108246812433102015823073953218533260059202469947149179098129924789227121826935126293404069237215971416634605039532944434776494692478653031839569299219331042844831390173032903657843504041667613673859524820220957949053501452700785317312946110368161649701869883276119709020770258444508, 539515662358417617501276287209950516056771509204374001944188247128429461018855646586769888685040352948703390842879379254800020652717790612672093683742775527812383852663039191704486796343835251160658601164916315921307140858265854270982832455316046326598634526414485610903864289208781595724488726687848539786604489645204425010645630344132692670923962068281105004428497942273820533725443840637795158451045505264966125697417315811291961612538633535033681830603709029623951113467327845816115501075726086861056352900382237325000764889334910899067038375845554951858569909770845004035637812850587519343207044638237885504246408211684172622220394157067920868561086794694666972, 5523553632432463445883146570111723727862713132848534958020257200542902599506450392146023127851281654166946862252281020095834692559189833707490225578268865770680341618440310746310393724756440722349807297042520763663185014880884008557474009333180212920623101047934103041955690300149597422012930225493013703218480439658959929236746206453817413632308936406154285899043147525776285930074959588907961430122449498743107107390343849092480424744776233829204050816976992757642268622552471739905726244123758627013472164367566463867632061373103112927713982962859102708075453403906002007308631972745166113977571252406342086250261009157671709728193689183133264341851571186981980673404124, 1645803401632942687310304011306404811258509556780339454021034140471299035969777927481461772853961942767266693262137449864848699911690667524783958795869242099171266472475365059361655651823397720973540430008156212857209576815359526138952846595695510320250316906513492385475012920472094664924605816681739792678602949246040727219993760544273246533362708357872668322998531830036492652173962879224249939415168811869367037898633237980101094209070444774907554766889893658085652808952744292985277409146322202743112404278285854415425940341995378651498340566056964822691965933540231915012503036950651168856134760818625902208968885032946172420944188095197140321425427330001640068816604, 4569368286070976341575481013626159838751873820432067621496132817102661735083014056039817183035028873455523020166776313149751727771866630235760106830724199337671838894004616905909262908336154168952352902212041088820454132955965408520600300066491636838245805252807322535553845669639758936639547434187798207981254800189575524225548972623920884387592841840750239489063029442167782122489890844969297826482125571639027730732074562409093632899618365327210758741336319332965283054146019970277923922930838497456910179598479892560230540478123455269891338237418352363133808053830486175874658219186471767592936956020010040840949925139462644813794688488781980870934971308614821019154140, 1630396911869796006848947830168035911340425237485786158540625151821381253362861153321489558303421887010834493707949271152933292367470213709449647442589292059323764812010676084821673590909455992614809626486505938329020280510807954958172669980115666298140563821287612528070008193401175186056204174831323616568468851859663319678707762223957151617436258429920233066173448784093407606932559571640917244150705844819225625973435426215500157562836332356418695834346718236715362952951773208013601239903895267779329630737147486946150982184003877859200275431720820360845438984794901600479580669483793586175881434774243699705567681905942558356955926732910271892272829515999426621726940, 970164417280892881631467973980403809006309582868441609309460484178634169494536447392065181827820675235825575098664230769245607851298810021431814955503683540808482916659072987842015670757276368634939855661071566102524752168336502274579767364450443218707646385415566030850894640093770619507194967088000160244071397543642281308641730635632799694869205164046414472387639807811778986364254714372107298035573821761313252537515160841797099202652597596415782528119604186094391025491398884173108515441989338654117126823417656617096236004250713624366883479807422586988885859534383490740994882918718400174772240314575082347678740984223405145236008314806471303754270010750766624784348, 289453304952998742490040206529210901164170526923216712411446288099353397405636342100072695530405245691686260097599503421273710501860058574317949133264469954187218138456581557636163019058452591789711604305328685255444786570788032878253428387965026779887687777396305802023622915043252319653099804430174208857253239921332983395356839476053614587838721783115038229257362165436363834836300229999712218717767910222057671824009160780291995736375722061109670847691165735706831382756416970946300472774193945671404151600090736019403868035010139433029543866623442174003916916591404809220486457233167821917069680419869765163687134387411581705519885636189568854125257738717927839196, 661400607616636097932194439281123837463161958897243351691557709240945116103223585204765733267779632577221608469499583628230053139012172518371331490914558397156344646439976339183121340525948703123659569106465464978420276658247608650257160837177954489276374155683102572298433697559182460105074723364596622900620904920425533003779618839408969666996589415842951505894409729778668678719812475829613983497059741280367472088930482953929421262257420528291310466767945930379942125883545420131267159330149836357811708098046647972402766193005749499110378347659877258369446953902171579406335304907654583838638112614371960447260130206335880741466859695170442641405118405263318509185500, 257528661520743416291433658679217002520225553027750426998586739717263406252915133677766794438798283708303586113311506506169019038119754849435635553455263286949198483047309224600609805830196722475016834593947021071218690036481457355051933434778686563070822529895866399161190874756789375180029832447371912663764283915221292364176677148544292704873166751931312993967049236958612056498389207908990640717928341049262016287213469115781944904712358738824619219112353115480609964185312192571174690930492124277062724797023635606605455930395659773821459663538611713066077943140247713082696418044905714461631406132889257868182214249146921859832746192191102352477239447354630364, 1322773183572497858209863362282028957208213200258174903724695263910534133470014420304329728022458049044430194402770056974467245263713372897413637150217680131329255311199175815046735598158958364351198318630009507834693849431979978322121709566080176140970602577307710207285707966633091550349449545097335487902127970008573913963542051969253900366706621515860754006227459679734272979836375663998751401734413138941172263675797348371047202695297675955941763346264457508456913526606664252246211904145988029842882255181264771954482246090865955282305325375951949285019741146504695717630612257487099279973827881093659830617404681081803693601108576247218693638717008319881401589806812, 15669786287414688056360239116993193294815631694332262710308139267567548420282494894487196683073298504473028502036132476863072139772773225794514431854904631069463444593826677114262444405665025138449937342147899095086044980560373770735599637846213740874235625739571556982439013567546335685787520653426021885493220514505029212157737939578250666747889355670516372186131718784969035215607714900871034812407296975136592337554971226794819275163394933265238180579190570262218441363106734438977056725249286013079095694194591782427219616761773135417119039461807170566030109709137087804340248971035176817118945665874328729138368113408886493976404095154053741598124093821824879954652, 326751893014672274737612056050601546710021587639052762849825006531825862749081566869346602452200867444021048186008845185283441502191725435902654729047552714946113565594789815357091293532887767764200052644970471237512430440838447304452314852841846684956105097124544503726240456671012809974038760496375082875217533806042351181403080003268009854129658501113753156744371310614939779034642725163613745347208523595070971394874681382034208384163761227826906558555298274437288747765100885167351022355795834226489937455184167464962788921286381955840524110648283709405776778801422367915492201653566178135349360581692942445301996823663452954912723204401460936898396280664524676921052, 661963393759691243677619019033915829057633318211927317566370555324133760703404185737154794477818417138891833334844573842761937201950939062583617893380848700200452223674879001703915174412842520493460709586653113907470818333690978965187302228794349971991634183383703020490560275089114108769865487676625738793972815882589788674916701501111188552273300191475348750125021579693139182126604815797897223146916927603296327162930188537624074536136423813396680842497440539806394195260501584772616836808813743743851176208968603835388128675013456496410948423356858422312097970838935652729259268730494414546016004741073951723697646772850725582463766467942201100028707929820429582639068, 323002753683075401823819713227221317540520563738336068537070439074935205835675518268224051938696786180905753692509603888142699539799875760710713544385269607301929066232995409395268598725720452367566754105624489381890634608090275580263710653709487070214095965766207966687087716018438105262299601876306485891103452368901309760167304018554899754990894319608246671213569532540698601771442721335920400125229129650113682377041155001981008317803015154726212105700095374427199709609858340930039086540259302093003086175833734251424351284179444000730945774005043401109484165471848010174673882073667282479078754386153430710035706794484821449661218596612372443612210039174574525650396, 2317465654062076564254439156892232433675879777910452934864976185595152833133567013062892081351436945967790024470494668499192612997776286118249737390709779186013694937673216951812102473272443816800376043915598431259498348036351016220191182662403382981320897477355971650929363121186929540924127577144621437321335736132883318228553030261879835036646281537522541483409627687684325589945965786512507685779727238020512136999014392116055630611790750167106412807240705186918830944326812830140514167335027880704698152911289180252538891418494486789619718267699360273355501039920451050714535091156129295156804929242236374052190633752488160749801589061043140583355789229064192220, 15381085808413642453047908969584324483434722736894102529797043443181803661757685253802045671833186025474356296468917247144299469261061905230288012440300095046146692575034849836802613299605426840097818578291674357729900183711006011046824202673757499126860225892044567913072115358985145662511301557544123619511346883915785490464827774040208230851262781872584651972210915790014036709020502021989468059404301518801690522498216868799291542936762843059667135713777642664032671744451698134400182247905774458358790332515728372408241781225114620105480661913057771156629874032317769726071836489119767750951469275442437323133449798047650317850866418271983638562446103087049263833052, 15684256950239916363242676841224693864402696086081810970940240168597849295627201683007287050798998524615442711483877044896025544418545603070381878004412181018421252184497011481101641168814260255845807686015376039938240433321922278516026191637217867231439493075776740991726408760741424655916176042852623916948199110505295706308650726200725043161204582675170409497431101306909541487330169654668529407140938491840183669415848486742953608007416247735625467010179535529438096102339569004236353055218649594089119732598687816141702205845107650568179804631270915569425585892870975011458993871072767944399698828274493116700592992155378764183766300669254986582252391890513362736092, 3230936779745350461865025170508060434206555346027742484879646191179071305465999693850362764101982406338218221003018585825604346581785857006136054344958479553564600114459950896289007118737833877561717133071134138532595221357080837409491898777115116789993948989934711961299568658718612096648403825084994705278452011392251229197784844779483691848933354664778487388316246990818239073141275405202249569756188192910355865156826324392952704146454390001648184156099083362214373645246766880226435652586840937354774632078708169221144823597343441086699381208604870211188273992404968920213460616202787221323063112286974709308049187555407208657438536192027111088763335984287258031326428, 3876321442288952631811354989998030783860938107788930522206777912283293438004943094211985926607587339053622230427295260133664618692316859296582206327683042079037161097641097794483997110639116728801243450136186817761757697962837960059946840845450152768505410157251054543375255700730018670249837840581221087825677683454720577941679187044181311432213318029995591098048796648454946977810831647090322656607918250018062242020665716059560638467865062656229475350805896339061823132051160019553467845787152274299254000855063243109301576423161672867602953666905711322724777823103102751735115649972972906754827339122816176217700947020835579193432026972693487477707730130901544676619484, 1017177795198638350137487425857524284860884585369871762922659360222655287350336863232771790634512445949753338831911648078072981847335118134082744493764423147193834187888274699540096231810084041615760129235285753106479272553587256645260913996609457141986921960313087292751569713688858811627316472757073915683238878629785201997418720367460890152367002521773647223482621829071109525371171564120035633302740633043185955663340371714194072382745912971066762111841376270244262858557622078349163185101496792186220325955243032855062944922749574801718321580397132433570140006330143012519865844696243731053615686793551447858098861538684366729039613198457349914140253156538657860337628, 1441976589872003810407157106303100190047666074106905045392574238164105431443488507268437839956586015378453479630015175434985457088856656689506754757097451865654366589588615306734357673348166558012816986593744168598010309851703829532292862861871303132971223150103885576839288277490068483813212915686537758903626446051402346336613338423180097730272248127498701425237892750972372182166922410943373076501449441080928806271264487318389589809659994708226818474522806097225717494829354765840566458707630364536724095546961350051916734522121121007820564314113702337946674343380501475247558043583115875138184960028434680501044637342205042048072197980572939543594153735187306948828, 1307681266027751391765647886175628088389531019069497832714702149408166518003538999929606679085228949098781842434925476284282906177338975404576259189009028378662982348696060445279812359501899649643312337765268548416878537597327735780043085404734076966737332332358571715224843723407614391798048819432079191685778880598854082288362963982013955129711486418484500538134082056451297139579293215964901093492580971411990887905575480776431983842866075426665499488159648497608225006827198696097297411218550840117760900355971531638162694948504570832362200216545848506836133648671963730618151078768442098479552212396749949886014902233228542722928068040971519139571322305094646824960476, 257495819341190429724446908370241243942051433937139883314845395149317895056594520102199486543211065211226091177342993201225544654596333383176254247376483228010997596103892249102066427326130882020781853508307425188010663468136303610949560318199092980265761893725439746508884395734046366251861718096242764578588953393788099194267529828727287267112542838730847703549821916939234849846760846606468476539061755344061606459509908421218035295903438821767289876760206275116081998115341486008626070895686271660080869047671956412719312317352144667993406181275217869024060842206830108251548223163633444422631380824269419207710033962477179755793938622939030623222771845485491676, 3876321439486276325504172187664567943540707434722686405037702906035539377265265249002496428401356375719824308677858532932259212621034950314266472603774026171429675221019868866292778307791997743903245883849853697421343441751931669244812398962070798679696503401189283690334271696046670558035517350490857576589516892618096775168989984925760820783499512186927310217699154965218599212377221164040505125061474058773649026275395234411812487369897073345331053858896767897038049247844743407382982804122074064266049536471621635098596314771161104598911243296495274520796156196422013495807283674183899748127774934647999412656146901278240839388761188466847381878143582238335226537623004, 3531224725343256548438182743255229852159489455104663611217370086021379398394409612827974457254586057445441934313728055955775450510472314347566])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part797 : Cover 797 36 := tabulate 797 36 [
(3,1,1,1,[16386]),
(2,1,2,2,[]),
(17,9,1,1,[1527209765583282078536026273282295626769430238713450860988702125931304353584530881872254550228248937669651368331748219281472256659470959649349363344426238360894351494143885865012219035065024802923305386654980485572336175083277769052230815859016931260283950134430184139674448536337328689140460001604827217892492414459943542177914651948185338588355430831143950219722858116376081671571411130317584777038047764191380804248566735935722254524996557437312803638340438359392578720367755726710863408680003798986105824720693406417381260178637796314704941055387707458708202002346317697037610945029079216556495589224311357103761132256419200702103103390459918554212020716085359411676, 82411186129890783766706734609591229144905575838016165951645462190000747512061801067926526394211034911007249264109385289799114197580296821024571427987177195502190316377154436150526517040954257475290258202568850485460779912655612710588945725623644945740856192107285204418417565314137787135265043048211858652567090886712750807282332926449690984313530427755511452308563818909369100215587875949929101345499767172876425159536842146509004222587133783180310845133196926291416122158291085953280871631766461207200915005114416889243394716556169623998694073235376479136367746284709967702439593994027937110966078821651093256660518705952365344193789413639415480695338911184184477916, 1016017986631039765232881500411904451814343633422250269292838289953050560835674990170170487751534554284650344737114782855973154766424652070677964079422725236878588552053269630511097811786272322973895160802606662146400189618783744597764745186456562114900976355796522804466875774154369854834085404118487231115052485934356292996306752350612691417255578280576704820942549084109767178212940055127922369656096338869485714488328533256995923110846441374378607131890296070930897915425802535765730375738582509154423495096591152543038212920473583135410719092798944365051869173853265057505792243706432898096962527002711595464963221604239662606783302547641643125507153834670470713829340, 4230021886381743328881313879662894936818188602640]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(14,9,2,2,[985255045736564936739049707634935476132691918359784169431767902572694082611549638372893580505595055852710662549320438185474692906352779730867876125041506162268447479082827560263691082865475358321542879860685709851337021133172368669991073786357317781611700208962049195936603292757030021496238142868072725015545883878390984233125824354097605198718825325032263186441455889969780106082015540313523149127177343938039956666679555649783117769940166670903934743759753090958759255946437287503137814446937994170121106237262975049097627195424054559052144107492237841863615177048089628838188978621952845069347261262049340663245310151363270870036159238738704657599861531924129388995292, 5796862645579324141925692345844445625482474592821738373650537186979825701357182172845449479910373352211940031374021414089693540881528184174402233463414979530702900518254099751136830435073323008767504062275571262860201293851205760191744189982402545532406005990292682143579]),
(3,1,1,1,[6027778]),
(4,1,4,4,[6743941126]),
(11,9,1,1,[3229772819330899901610113606236765300405604879643192503863330872949524108679477950810073084187773635187966516895518898336650718399439091808436150349404630574772039848330745648504009887139057335022317513379169445107357267123904377015516246594910011179262612742627943429475750345955893825379907280061431876686746902897713801787154362828983144263258560181252997494]),
(6,1,2,2,[6880202524439692418733547919868814106479836026181948599399142913339512839443499800186352927]),
(1,1,1,1,[]),
(8,9,4,2,[423500965094764781670628307978648641420384719181681967471291222177260590208348650859720515276695142433]),
(3,1,1,1,[1282]),
(2,1,2,2,[]),
(5,9,1,1,[3625762742359557]),
(6,1,4,2,[6847993224660048581295843797313763470118371628122183390828141641604772249741467666356101663]),
(1,1,1,1,[]),
(2,9,2,2,[]),
(3,1,1,1,[1720322]),
(0,1,4,2,[]),
(1,9,1,1,[]),
(6,1,2,2,[168768668153089632695807180312748618656634195324310475548197891484318185742661514458559335383327]),
(1,1,1,1,[]),
(4,9,4,4,[573442]),
(3,1,1,1,[286722]),
(2,1,2,2,[]),
(7,9,1,1,[45322762585308520337613906691641189216332758398805244734995]),
(6,1,4,2,[23351625533184988616950558132781515930802411242005265899403318917056381360772307738980765450271]),
(1,1,1,1,[]),
(8,9,2,2,[1029438647774367629367555161077021936681314939300416236807277123235674101245448344811304325742592005921]),
(3,1,1,1,[18350082]),
(2,1,4,2,[]),
(5,9,1,1,[1239034102620677]),
(6,1,2,2,[352815410601915577287802522981913060173487014901462720839112895265283537494793414308164593254687]),
(1,1,1,1,[]),
(0,9,4,2,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part833 : Cover 833 26 := tabulate 833 26 [
(3,1,1,1,[286722]),
(2,1,2,2,[]),
(1,9,1,1,[]),
(12,1,4,4,[15394816849368500513669066242889534319697269884668532405828837951221969007513659412220482946263831866811547239473745287907160436743962506542776905941174292936274433191659217161991816884175773095189713633994440018896017348550533730805384139962191897943237664361081820284693322051804456049653739327210734960979505950916268542273392190250219651594913990550162523534604520815097607054597040880276886768540624800533634007359336494209554800903181599869879217947300045766682851711290272254012744975962769036944835392554447676930440151620617112595797121723948791730233844284010859950139810068756759329893421260619287590191275999782664373907977305249006832670181025916959123620316, 13745383974957760686591610195435088343257674967450876497824560813097792196226036536672318427278475869952576711116588008053807365642303577856668578504848983491175177551614634860333928606334108286603790874057860641479129081400207000894328429217144406446940241671508884538665600193600109052975094207097797162945251105177227215516670492309194789974821745969830275685432845508983623581230728878492548035715618028771841988090513109757844418995757415948732186982381793362645840290375038693653017414438918640878343180529967912340934088265749422934328500838025133716769741222772624699631653115405309289977062468473406581303361688659623706260144867713375691681070062924554868700, 8424451551160523891772352791772413767092695669711643930799889439045537701022397702633250096993538380756460336272755933581129428018412632163588158301179249837069931196143891133983912799309430805568]),
(1,1,1,1,[]),
(4,9,2,2,[2]),
(3,1,1,1,[5377]),
(2,1,4,2,[]),
(7,9,1,1,[51567627016497525975869355685441348088048556908613140813843]),
(6,1,2,2,[813862550074587704737131498370207784650821443477244738031332517527190643150346083873821287014687]),
(1,1,1,1,[]),
(10,9,4,2,[243906009204299195880003398546465385944462858291047616390389982643081416820413242765987326353716031558435454420537680936207275624167637774557366179390508747190316760193079936281489911456458165221844739370533301855227543888090424482355094749184005713]),
(3,1,1,1,[257]),
(2,1,2,2,[]),
(13,9,1,1,[31106549970947822268809954129853255072029575895563361524001156474195917098242949955215654092237361575376974217420431190057173460858170742806104298918874819402867781917819760601920993983407593835178405767035231207538364536452097239756276983478799837309265865284306806715919272429189839514535281892290620801076863328098915999008208851354246526742204438871464379691070879886193650837070360231871066860902586359562828373849046645515118177673688766207304632984689992740443216222389368440120887704186114866072186778336428851995158275123376804095993885792595394738724634615672330254280094472541020054504189663540932947919112640373431671725731168918527982057792874586464733184988, 83486647569667761875116275209585163]),
(0,1,4,2,[]),
(1,1,1,1,[]),
(16,9,2,2,[15381084898911102175785922287406637944086409855607282761259609318319051505677318668832411005999113651624176860099685818566067299776891700210423348162099004570142917816320433753277049049714616628003853156500916063723734907126205202507222074376201558588894738981090581037825923914507622320114199101216128699136402129107323247154012682889008764240017596499479241704957192377193008958093415708258164920427335621308648977592559746436441414921026818228458097009078982814696522397052984669394915677052089653150471202005703133249034813688085373868007967910530206764246460104336419953650464549475670269781658348464422937857274448455068719550766527473712934481981301824452748902620, 355206909536638242344624245906439981597403265686246557726701240808237379474002340041759614837125733120568315906367490508637805336232156117610305042195720619734437700990192840227071315466631670641342704539142348590494863834114599403232324158185238075059812296507032118648440935294806267736326972489578975557384266764381501337340375512154693500015675264642328371692194723207651250483678440111443061682215339533506076071980203467450671942946873268744617566959250423257396788429845066163361194946563742645318211320015395599051508537113108781382381953213181124828096001099732942756797360027649680795163888132211863595876749767272988222201166235891993057586468153442846584059868, 1432654591087765682246982767695815010767564796673742275885095623458582138487226235586250602970396561381107012901968012794133568014890790685399166749560071159121370475876086095978811514182976312168077423189156694465697579030692566823774574509222249479847152130986121785435766618]),
(3,1,1,1,[39425]),
(4,1,4,4,[9474356801765130758]),
(17,9,1,1,[1323640219197730392487185522252707648353513825561688610465191059562611032903887455018482894872552348713554146879335760493186841931316702221816259564755763323157013534300500471763177599523165344437025644225336782757610754094549528722747814360539826593289951347051826607946646121737640113031568625152674528175816244829338272766624344733657087594523879872959890830416060532432485230557117950335511503922913786027867115306724338030990469061221328786890586127039272728520210735237562797088465725543815291877801391631293542350455504417270119930957245373158150989877578739598836626928437367957945646185499062007516853504213135723835822738939172626178562664272375016839090024505564, 648341951998495161825575879741530406938147796474105735334424107640105978631015888474031952031818321715116814869574235638697987610610690376496890536118440937964934286902991332315518961118507510571142677849415885432523519870427573842398027719092042752180641088350239594790043105114020998939135566164418174316551130345932908627500898574961584564938067592152545183756629472141058911624021356162830706818545713356102300517969331229739665376435288098032347059320607104617011966316431843771317874796644907417604980465228588860651227552077720063567781900483575308805717123684631233249403549619316976904960327469187047547140367788992806333897960002458535574333528907407690133919196, 1338477108321213709350137914329058299645370233454597639574814880233074743198220977819158829657439208225680071253513454216824876257663522711980126599539142149196919288452324007856415011792587500203070776204415845525504768330517127850662271699683548787276574180622298953730459635087924764623158698921197455147827666837760735359507209960882776686732076273179339233607953298448493232265437258737538050642278382458299116921653358751978590036710162287269955751963878231743512695821611107783466128464934146801362263176765720064247510876450542288594999222538918314308268114365199875301750072278158036051185069362972532286225096871519308003654303518568159194344849080399736251245788, 12616126742554636588134980598921417774730971136016]),
(6,1,2,2,[184361517392199773337838805029415135558412580300754949919710284752869273261934679670341553397791]),
(1,1,1,1,[]),
(14,9,4,2,[369146028749827373146202826711188632786327371789902700550593084644265306441353082625231142617872438258665679643310363608091694990345227631008909981695892759447833970040401491084538218487261735158800389173463217671613415682973027217666396720472575880541061162443803551242842703161174241733888949249799388186757811617084727286061540218935205378755471529042328428251353441366556618777231701531815903313512058360813060643630354122830550103642653939391314755927813950532641596554968980824807941847761604536296376515196928252586091586364486454049671994435212791035502164418140636170236477191874934530395933590138983403747328828085438834662600524800767581983332329041428480000220, 158610171160312619487395987510135777287743660232155081242029175212504169918605545889727409666584077673827740219510078749244414399860074585395823602645440092264967316976001141263742654598211481242692708679703569296506827157969936420380604963268836885785606780371097745089685095259]),
(3,1,1,1,[257]),
(2,1,2,2,[])] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private def part859 : Cover 859 5 := tabulate 859 5 [
(11,9,1,1,[3244097579504193539424587611890866582633522703743899780215981411522242730090472530566517284701324860567067957253968821613033076706121659609182247482355667985035642499942711280575478784612886179169796125135058286671308460268769567349506862274369138175858949003148685862699576202468263095765016688759884750442114760799854046381026707902931875340192813852059244662]),
(6,1,4,2,[184662694208915082425088207115655272171526170848924003413959032795875975488454948145840835835167]),
(1,1,1,1,[]),
(8,9,2,2,[1020195705236453703069583619987729385778986722089349811148761356745641336235668517587193258098097643553]),
(3,1,1,1,[16385])] (by decide +kernel)

def verified : Cover 0 864 :=
  (combine (combine (combine (combine (combine part0 part28) (combine part40 part76)) (combine (combine part100 part101) (combine part137 part164))) (combine (combine (combine part196 part197) (combine part233 part269)) (combine (combine part305 part332) (combine part368 (combine part404 part427))))) (combine (combine (combine (combine part463 part499) (combine part532 part533)) (combine (combine part569 part596) (combine part628 part629))) (combine (combine (combine part665 part700) (combine part701 part737)) (combine (combine part764 part796) (combine part797 (combine part833 part859))))))

end SunLand

/-! ## Counting ordered representations -/

namespace SunLand

open OMA.S_oeis_a272620 in
lemma conclude {n : ℕ} (h : Valid n) : 0 < a n := by
  let S := {t : ℤ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
  have hf : S.Finite := by
    have H := Set.finite_Icc (0:ℕ) n
    apply ((Set.finite_Icc (-(n:ℤ)) n).prod (H.prod (H.prod H))).subset
    rintro ⟨w,x,y,z⟩ ⟨hw,hy,hz,hu,_,he⟩
    change |w| ≤ (x:ℤ) at hw
    change w^2 + (x:ℤ)^2 + (y:ℤ)^2 + (z:ℤ)^2 = n at he
    have h₀ (v : ℤ) : v ≤ v^2 := by
      by_cases hv : v ≤ 0
      · exact le_trans hv (sq_nonneg _)
      · nlinarith [show (1:ℤ) ≤ v by omega]
    have hx' : (x:ℤ) ≤ n := by nlinarith [h₀ x, sq_nonneg w, sq_nonneg (y:ℤ), sq_nonneg (z:ℤ)]
    have hz' : (z:ℤ) ≤ n := by nlinarith [h₀ z, sq_nonneg w, sq_nonneg (y:ℤ), sq_nonneg (x:ℤ)]
    rw [abs_le] at hw
    change y ≤ x at hy
    exact ⟨⟨by omega,by omega⟩,⟨Nat.zero_le x,(by omega : x ≤ n)⟩,
      ⟨Nat.zero_le y,(by omega : y ≤ n)⟩,Nat.zero_le z,(by omega : z ≤ n)⟩
  apply (Set.ncard_pos hf).2
  obtain ⟨w,x,y,z,s,hw,hy,hx,hz,hu,hs,hn⟩ := h
  refine ⟨(w,x.toNat,y.toNat,z.toNat),?_⟩
  change P n w x.toNat y.toNat z.toNat
  unfold P
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg hy,
    Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  exact ⟨hw,by omega,by omega,by omega,⟨s,by rwa [←sq]⟩,hn⟩

end SunLand

theorem OMA.solution : type_of% @OMA.S_oeis_a272620.main := by
  intro n hn
  exact SunLand.conclude (SunLand.allValid SunLand.verified n hn)
