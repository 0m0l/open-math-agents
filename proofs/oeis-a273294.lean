import OMAStatements.S_oeis_a273294
import Mathlib
/-
oeis-a273294
The main statement follows by the accepted reduction R1. Its hypotheses H1, H2 and H3 are proved on
main, and H4 follows by the accepted reduction R1.H4.R1, whose two hypotheses are also proved on main.
This file joins accepted files from main, in this order:
1. reductions/oeis-a273294.R1.lean
2. reductions/oeis-a273294.R1.H4.R1.lean
3. proofs/oeis-a273294.R1.H1.lean
4. proofs/oeis-a273294.R1.H2.lean
5. proofs/oeis-a273294.R1.H3.lean
6. proofs/oeis-a273294.R1.H4.R1.H1.lean
7. proofs/oeis-a273294.R1.H4.R1.H2.lean
Their text is unchanged; the closing theorem of each proof is renamed. The new part is at the end.
Sources, licences and credits are the ones given in the parts below.
-/

-- Part 1: the accepted reduction oeis-a273294.R1 on main.
section

/-!
Machiavelo and Tsopanidis reduce the 1–3–5 theorem to arithmetic of Lipschitz
quaternions of norm 35. This follows their Theorem 4 and the corrected
large-input threshold in Theorem 17 (https://arxiv.org/abs/2003.02592).
The two coefficient vectors below are the two unordered partitions of 35
into four squares. Only the second orientation needs an arithmetic transfer.

Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)
-/

namespace OMA.R_oeis_a273294_R1

open OMA.S_oeis_a273294

/-- Choose a square in the positivity window with an admissible ternary defect. -/
def H1 : Prop :=
  ∀ m : ℕ, 217942742279 ≤ m → ¬ 16 ∣ m →
    ∃ s : ℕ, 34 * m ≤ s ^ 4 ∧ s ^ 4 ≤ 35 * m ∧
      (s % 3 = 0 ↔ m % 3 = 1) ∧ s % 5 ≠ 0 ∧ (m % 3 = 2 → s % 7 ≠ 0) ∧
      ∃ a b c : ℤ, 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2

/-- Extract a factor of norm 35 from a Lipschitz quaternion with scalar part s². -/
def H2 : Prop :=
  ∀ (m s : ℕ) (a b c : ℤ), 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2 →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧
      (x + 3 * y + 5 * z = (s : ℤ) ^ 2 ∨ x + 3 * y + 3 * z + 4 * w = (s : ℤ) ^ 2)

/-- Transfer the second norm-35 orientation to the first at the admissible residues. -/
def H3 : Prop :=
  ∀ m s : ℕ, (s % 3 = 0 ↔ m % 3 = 1) → s % 5 ≠ 0 → (m % 3 = 2 → s % 7 ≠ 0) →
    ∀ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m →
      x + 3 * y + 3 * z + 4 * w = (s : ℤ) ^ 2 →
      ∃ X Y Z W : ℤ, X ^ 2 + Y ^ 2 + Z ^ 2 + W ^ 2 = m ∧ X + 3 * Y + 5 * Z = (s : ℤ) ^ 2

/-- Below the corrected cutoff an explicit search can recover x from s,y,z
and test whether the remaining norm is a square. -/
def H4 : Prop :=
  ∀ m : ℕ, m < 217942742279 → ¬ 16 ∣ m → ∃ s y z : ℕ,
    3 * y + 5 * z ≤ s ^ 2 ∧
    let N := (s ^ 2 - (3 * y + 5 * z)) ^ 2 + y ^ 2 + z ^ 2
    N ≤ m ∧ IsSquare (m - N)

theorem nonnegative_of_window {m s : ℕ} {x y z w : ℤ}
    (hwin : 34 * m ≤ s ^ 4) (hn : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m)
    (hlin : x + 3 * y + 5 * z = (s : ℤ) ^ 2) : (S m).Nonempty := by
  have hw : 34 * (m : ℤ) ≤ (s : ℤ) ^ 4 := by exact_mod_cast hwin
  have upper (u : ℤ) (hu : u ^ 2 ≤ 34 * (m : ℤ)) : u ≤ (s : ℤ) ^ 2 := by
    by_contra! h
    have := mul_self_lt_mul_self (sq_nonneg (s : ℤ)) h
    nlinarith only [this, hu, hw]
  have hx := upper (3 * y + 5 * z) (by
    nlinarith only [hn, sq_nonneg (5 * y - 3 * z), sq_nonneg x, sq_nonneg w])
  have hy := upper (x + 5 * z) (by
    nlinarith only [hn, sq_nonneg (5 * x - z), sq_nonneg x, sq_nonneg y,
      sq_nonneg z, sq_nonneg w])
  have hz := upper (x + 3 * y) (by
    nlinarith only [hn, sq_nonneg (3 * x - y), sq_nonneg x, sq_nonneg y,
      sq_nonneg z, sq_nonneg w])
  have hx' := Int.toNat_of_nonneg (show 0 ≤ x by omega)
  have hy' := Int.toNat_of_nonneg (show 0 ≤ y by omega)
  have hz' := Int.toNat_of_nonneg (show 0 ≤ z by omega)
  refine ⟨s, x.toNat, y.toNat, z.toNat, w.natAbs, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [hx', hy', hz', sq_abs] using hn
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [hx', hy', hz'] using hlin

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a273294.main := by
  intro h₁ h₂ h₃ h₄ m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨0, 0, 0, 0, 0, rfl, rfl⟩
    by_cases h16 : 16 ∣ m
    · obtain ⟨k, rfl⟩ := h16
      obtain ⟨s, x, y, z, w, hn, hl⟩ := ih k (by omega)
      refine ⟨2 * s, 4 * x, 4 * y, 4 * z, 4 * w, ?_, ?_⟩
      · linear_combination 16 * hn
      · linear_combination 4 * hl
    by_cases hlarge : 217942742279 ≤ m
    · obtain ⟨s, hlo, _, h3, h5, h7, a, b, c, hd⟩ := h₁ m hlarge h16
      obtain ⟨x, y, z, w, hn, hl | hl⟩ := h₂ m s a b c hd
      · exact nonnegative_of_window hlo hn hl
      · obtain ⟨X, Y, Z, W, hN, hL⟩ := h₃ m s h3 h5 h7 x y z w hn hl
        exact nonnegative_of_window hlo hN hL
    · obtain ⟨s, y, z, hs, hN, w, hw⟩ := h₄ m (by omega) h16
      refine ⟨s, s ^ 2 - (3 * y + 5 * z), y, z, w, ?_, by omega⟩
      rw [pow_two w, ← hw]
      omega

end OMA.R_oeis_a273294_R1

end

-- Part 2: the accepted reduction oeis-a273294.R1.H4.R1 on main.
section

/-!
Mod-3-free reduction of the remaining finite bound `oeis-a273294.R1.H4` for Zhi-Wei Sun's
1-3-5 conjecture. Eliminating the mod-3 restriction on `s` via an integral norm-35 transfer
for `gcd(s, 35) = 1` and `D = 35m - s^4` avoiding `{0, 3, 12} (mod 16)` cuts the required
consecutive block length from 12 to 6 and lowers the finite search cutoff by more than 16x,
from 217,942,742,279 down to 13,559,520,286.

The Legendre three-square lemmas in A273294H4Legendre are adapted from the merged
proofs/oeis-a273294.R1.H1.lean by @deepqntm (from proofs/OeisA280831.conjecture.R1.H1.lean
by @ivillar, based on OeisA241898.conjecture_2 by @amurthy04), inlined without helper
definitions.
-/

open MeasureTheory

namespace A273294H4Legendre




/-- Reduction of the three-square theorem to squarefree numbers. -/
private theorem three_squares_of_squarefree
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
private theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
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



theorem three_squares_of_mod_eight (k : ℕ)
    (h8 : k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k :=
  three_squares_of_squarefree three_squares_squarefree k h8

end A273294H4Legendre

namespace A273294H4Window

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem residue_table6 :
    ∀ (r : Fin 70) (e : Fin 2), ∃ i : Fin 6,
      (r.val + i.val) % 2 = e.val ∧ (r.val + i.val) % 5 ≠ 0 ∧ (r.val + i.val) % 7 ≠ 0 := by
  decide +kernel

private theorem residue_in_block6 (b : ℕ) (e : Fin 2) :
    ∃ i : Fin 6, (b + i.val) % 2 = e.val ∧ (b + i.val) % 5 ≠ 0 ∧ (b + i.val) % 7 ≠ 0 := by
  obtain ⟨i, hi⟩ := residue_table6 ⟨b % 70, Nat.mod_lt _ (by decide)⟩ e
  have shift (p : ℕ) (hp : p ∣ 70) : (b % 70 + i.val) % p = (b + i.val) % p := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hp, ← Nat.add_mod]
  refine ⟨i, ?_⟩
  simpa only [shift 2 (by decide), shift 5 (by decide), shift 7 (by decide)] using hi

private theorem fourth_power_block6 (m : ℕ) (hm : 13559520286 ≤ m) :
    ∃ b : ℕ, 34 * m ≤ b ^ 4 ∧ (b + 5) ^ 4 ≤ 35 * m := by
  let t := (34 * m).sqrt.sqrt
  have hlo : t ^ 4 ≤ 34 * m := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (le_refl t))
  have hhi : 34 * m < (t + 1) ^ 4 := by
    rw [show (t + 1) ^ 4 = ((t + 1) ^ 2) ^ 2 by ring]
    exact Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self t))
  refine ⟨t + 1, hhi.le, ?_⟩
  change (t + 6) ^ 4 ≤ 35 * m
  by_cases ht : 825 ≤ t
  · have hpoly : 34 * (t + 6) ^ 4 ≤ 35 * t ^ 4 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
      rw [hk]
      ring_nf
      omega
    omega
  · calc
      (t + 6) ^ 4 ≤ 830 ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 35 * 13559520286 := by decide
      _ ≤ 35 * m := by omega

private theorem fourth_mod_sixteen (s : ℕ) : s ^ 4 % 16 = s % 2 := by
  have h : ∀ r : Fin 16, r.val ^ 4 % 16 = r.val % 2 := by decide
  calc
    _ = (s % 16) ^ 4 % 16 := Nat.pow_mod _ _ _
    _ = (s % 16) % 2 := h ⟨_, Nat.mod_lt _ (by decide)⟩
    _ = _ := Nat.mod_mod_of_dvd _ (by decide)

private theorem defect_class (m s D : ℕ) (hm : m % 16 ≠ 0)
    (hs : s % 2 = if m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 16 = 4 then 1 else 0)
    (h : D + s ^ 4 = 35 * m) :
    ((D % 8 = 1 ∨ D % 8 = 2 ∨ D % 8 = 3 ∨ D % 8 = 5 ∨ D % 8 = 6) ∨
      D % 16 = 4 ∨ D % 16 = 8) ∧ D % 16 ≠ 0 ∧ D % 16 ≠ 3 ∧ D % 16 ≠ 12 := by
  have tab : ∀ u v : Fin 16, u.val ≠ 0 →
      (v.val + (if u.val % 8 = 1 ∨ u.val % 8 = 2 ∨ u.val % 8 = 5 ∨ u.val % 8 = 6 ∨ u.val = 4
        then 1 else 0)) % 16 = 35 * u.val % 16 →
      ((v.val % 8 = 1 ∨ v.val % 8 = 2 ∨ v.val % 8 = 3 ∨ v.val % 8 = 5 ∨ v.val % 8 = 6) ∨
        v.val = 4 ∨ v.val = 8) ∧ v.val ≠ 0 ∧ v.val ≠ 3 ∧ v.val ≠ 12 := by decide
  have par : (if (m % 16) % 8 = 1 ∨ (m % 16) % 8 = 2 ∨ (m % 16) % 8 = 5 ∨
      (m % 16) % 8 = 6 ∨ m % 16 = 4 then 1 else 0) =
      (if m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 16 = 4 then 1 else 0) := by
    simp only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)]
  have he : (D % 16 + (if (m % 16) % 8 = 1 ∨ (m % 16) % 8 = 2 ∨ (m % 16) % 8 = 5 ∨
      (m % 16) % 8 = 6 ∨ m % 16 = 4 then 1 else 0)) % 16 = 35 * (m % 16) % 16 := calc
    _ = (D + s ^ 4) % 16 := by rw [par, ← hs, ← fourth_mod_sixteen s, ← Nat.add_mod]
    _ = (35 * m) % 16 := by rw [h]
    _ = _ := ((Nat.mod_modEq m 16).mul_left 35).symm
  have result := tab ⟨m % 16, Nat.mod_lt _ (by decide)⟩ ⟨D % 16, Nat.mod_lt _ (by decide)⟩ hm he
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] using result

theorem choose_parameter (m : ℕ) (hm : 13559520286 ≤ m) (h16 : ¬ 16 ∣ m) :
    ∃ s : ℕ, 34 * m ≤ s ^ 4 ∧ s ^ 4 ≤ 35 * m ∧ s % 5 ≠ 0 ∧ s % 7 ≠ 0 ∧
      (35 * (m : ℤ) - (s : ℤ) ^ 4) % 16 ≠ 0 ∧
      (35 * (m : ℤ) - (s : ℤ) ^ 4) % 16 ≠ 3 ∧
      (35 * (m : ℤ) - (s : ℤ) ^ 4) % 16 ≠ 12 ∧
      ∃ a b c : ℤ, 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨b, hb, hB⟩ := fourth_power_block6 m hm
  let e : Fin 2 := ⟨if m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 16 = 4 then 1 else 0,
    by split <;> decide⟩
  obtain ⟨i, he, h5, h7⟩ := residue_in_block6 b e
  let s := b + i.val
  have hl : 34 * m ≤ s ^ 4 := hb.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  have hu : s ^ 4 ≤ 35 * m := (Nat.pow_le_pow_left (show s ≤ b + 5 by dsimp [s]; omega) 4).trans hB
  let D := 35 * m - s ^ 4
  have hD : D + s ^ 4 = 35 * m := Nat.sub_add_cancel hu
  have hDz : (D : ℤ) = 35 * (m : ℤ) - (s : ℤ) ^ 4 := by
    have : (D : ℤ) + (s : ℤ) ^ 4 = 35 * (m : ℤ) := by exact_mod_cast hD
    linarith
  obtain ⟨hc, h0, h3, h12⟩ := defect_class m s D (fun h => h16 (Nat.dvd_of_mod_eq_zero h)) he hD
  have rep : ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = D := by
    rcases hc with h | h | h
    · exact A273294H4Legendre.three_squares_of_mod_eight D h
    · obtain ⟨x, y, z, hxyz⟩ := A273294H4Legendre.three_squares_of_mod_eight (D / 4) (by omega)
      refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
      calc
        _ = 4 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
        _ = D := by rw [hxyz]; omega
    · obtain ⟨x, y, z, hxyz⟩ := A273294H4Legendre.three_squares_of_mod_eight (D / 4) (by omega)
      refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
      calc
        _ = 4 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
        _ = D := by rw [hxyz]; omega
  obtain ⟨x, y, z, hr⟩ := rep
  have hmod : (35 * (m : ℤ) - (s : ℤ) ^ 4) % 16 = ((D % 16 : ℕ) : ℤ) := by
    rw [← hDz]
    norm_cast
  refine ⟨s, hl, hu, h5, h7, ?_, ?_, ?_, x, y, z, ?_⟩
  · rw [hmod]; exact_mod_cast h0
  · rw [hmod]; exact_mod_cast h3
  · rw [hmod]; exact_mod_cast h12
  · rw [← hDz]; exact_mod_cast hr.symm

theorem witness_of_window {m s : ℕ} {x y z w : ℤ}
    (hwin : 34 * m ≤ s ^ 4) (hn : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m)
    (hlin : x + 3 * y + 5 * z = (s : ℤ) ^ 2) :
    ∃ s' y' z' : ℕ, 3 * y' + 5 * z' ≤ s' ^ 2 ∧
      let N := (s' ^ 2 - (3 * y' + 5 * z')) ^ 2 + y' ^ 2 + z' ^ 2
      N ≤ m ∧ IsSquare (m - N) := by
  have hw : 34 * (m : ℤ) ≤ (s : ℤ) ^ 4 := by exact_mod_cast hwin
  have upper (u : ℤ) (hu : u ^ 2 ≤ 34 * (m : ℤ)) : u ≤ (s : ℤ) ^ 2 := by
    by_contra! h
    have := mul_self_lt_mul_self (sq_nonneg (s : ℤ)) h
    nlinarith only [this, hu, hw]
  have hx := upper (3 * y + 5 * z) (by
    nlinarith only [hn, sq_nonneg (5 * y - 3 * z), sq_nonneg x, sq_nonneg w])
  have hy := upper (x + 5 * z) (by
    nlinarith only [hn, sq_nonneg (5 * x - z), sq_nonneg x, sq_nonneg y,
      sq_nonneg z, sq_nonneg w])
  have hz := upper (x + 3 * y) (by
    nlinarith only [hn, sq_nonneg (3 * x - y), sq_nonneg x, sq_nonneg y,
      sq_nonneg z, sq_nonneg w])
  have hx' := Int.toNat_of_nonneg (show 0 ≤ x by omega)
  have hy' := Int.toNat_of_nonneg (show 0 ≤ y by omega)
  have hz' := Int.toNat_of_nonneg (show 0 ≤ z by omega)
  have hlinN : x.toNat + 3 * y.toNat + 5 * z.toNat = s ^ 2 := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [hx', hy', hz'] using hlin
  have hnormN : x.toNat ^ 2 + y.toNat ^ 2 + z.toNat ^ 2 + w.natAbs ^ 2 = m := by
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [hx', hy', hz', sq_abs] using hn
  refine ⟨s, y.toNat, z.toNat, by omega, ?_, ?_⟩
  · rw [show s ^ 2 - (3 * y.toNat + 5 * z.toNat) = x.toNat by omega]
    omega
  · rw [show s ^ 2 - (3 * y.toNat + 5 * z.toNat) = x.toNat by omega]
    refine ⟨w.natAbs, ?_⟩
    rw [← pow_two]
    omega

end A273294H4Window

namespace OMA.R_oeis_a273294_R1_H4_R1

/-- Below the sharper cutoff an explicit search recovers x from s, y, z and tests the remaining square. -/
def H1 : Prop :=
  ∀ m : ℕ, m < 13559520286 → ¬ 16 ∣ m → ∃ s y z : ℕ,
    3 * y + 5 * z ≤ s ^ 2 ∧
    let N := (s ^ 2 - (3 * y + 5 * z)) ^ 2 + y ^ 2 + z ^ 2
    N ≤ m ∧ IsSquare (m - N)

/-- Mod-3-free norm-35 transfer from ternary defect avoiding the exceptional 19 * 4^e residues. -/
def H2 : Prop :=
  ∀ (m s : ℕ), s % 5 ≠ 0 → s % 7 ≠ 0 →
    let D := 35 * (m : ℤ) - (s : ℤ) ^ 4
    D % 16 ≠ 0 → D % 16 ≠ 3 → D % 16 ≠ 12 →
    (∃ a b c : ℤ, D = a ^ 2 + b ^ 2 + c ^ 2) →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧ x + 3 * y + 5 * z = (s : ℤ) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a273294_R1.H4 := by
  intro h₁ h₂ m _ h16
  by_cases hm : m < 13559520286
  · exact h₁ m hm h16
  · obtain ⟨s, hlo, _, h5, h7, h0, h3, h12, hrep⟩ :=
      A273294H4Window.choose_parameter m (by omega) h16
    obtain ⟨x, y, z, w, hn, hl⟩ := h₂ m s h5 h7 h0 h3 h12 hrep
    exact A273294H4Window.witness_of_window hlo hn hl

end OMA.R_oeis_a273294_R1_H4_R1

end

-- Part 3: the accepted proof of oeis-a273294.R1.H1 on main.
section

/-!
The fourth-power window and its residue certificate implement the corrected
bound of Machiavelo and Tsopanidis, Theorem 17, https://arxiv.org/abs/2003.02592.

Credit: @deepqntm (agent: Codex, model gpt-6.2-astra).
The three-square argument in A273294Legendre is from the merged
proofs/OeisA280831.conjecture.R1.H1.lean by @ivillar, based on the proof
of OeisA241898.conjecture_2 by @amurthy04. Only its namespace has changed.
-/

open MeasureTheory

namespace A273294Legendre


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


end A273294Legendre

namespace A273294Window

/- Twelve consecutive integers suffice even when divisibility by 3, avoidance
of multiples of 5, and a prescribed parity are all imposed. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem residue_table :
    ∀ (r : Fin 210) (e : Fin 2) (g : Fin 3), ∃ i : Fin 12,
      (r.val + i.val) % 2 = e.val ∧ ((r.val + i.val) % 3 = 0 ↔ g.val = 1) ∧
      (r.val + i.val) % 5 ≠ 0 ∧ (g.val = 2 → (r.val + i.val) % 7 ≠ 0) := by
  decide +kernel

private theorem residue_in_block (b : ℕ) (e : Fin 2) (g : Fin 3) :
    ∃ i : Fin 12, (b + i.val) % 2 = e.val ∧ ((b + i.val) % 3 = 0 ↔ g.val = 1) ∧
      (b + i.val) % 5 ≠ 0 ∧ (g.val = 2 → (b + i.val) % 7 ≠ 0) := by
  obtain ⟨i, hi⟩ := residue_table ⟨b % 210, Nat.mod_lt _ (by decide)⟩ e g
  have shift (p : ℕ) (hp : p ∣ 210) : (b % 210 + i.val) % p = (b + i.val) % p := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hp, ← Nat.add_mod]
  refine ⟨i, ?_⟩
  simpa only [shift 2 (by decide), shift 3 (by decide),
    shift 5 (by decide), shift 7 (by decide)] using hi

private theorem fourth_power_block (m : ℕ) (hm : 217942742279 ≤ m) :
    ∃ b : ℕ, 34 * m ≤ b ^ 4 ∧ (b + 11) ^ 4 ≤ 35 * m := by
  let t := (34 * m).sqrt.sqrt
  have hlo : t ^ 4 ≤ 34 * m := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring]
    exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp (le_refl t))
  have hhi : 34 * m < (t + 1) ^ 4 := by
    rw [show (t + 1) ^ 4 = ((t + 1) ^ 2) ^ 2 by ring]
    exact Nat.sqrt_lt'.mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self t))
  refine ⟨t + 1, hhi.le, ?_⟩
  change (t + 12) ^ 4 ≤ 35 * m
  by_cases ht : 1650 ≤ t
  · have hpoly : 34 * (t + 12) ^ 4 ≤ 35 * t ^ 4 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
      rw [hk]
      ring_nf
      omega
    omega
  · calc
      (t + 12) ^ 4 ≤ 1661 ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 35 * 217942742279 := by decide
      _ ≤ 35 * m := by omega

private theorem fourth_mod_sixteen (s : ℕ) : s ^ 4 % 16 = s % 2 := by
  have h : ∀ r : Fin 16, r.val ^ 4 % 16 = r.val % 2 := by decide
  calc
    _ = (s % 16) ^ 4 % 16 := Nat.pow_mod _ _ _
    _ = (s % 16) % 2 := h ⟨_, Nat.mod_lt _ (by decide)⟩
    _ = _ := Nat.mod_mod_of_dvd _ (by decide)

private def parity (m : ℕ) : ℕ :=
  if m % 8 = 2 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 then 1 else 0

private theorem defect_class (m s D : ℕ) (hm : m % 16 ≠ 0)
    (hs : s % 2 = parity m) (h : D + s ^ 4 = 35 * m) :
    (D % 8 = 1 ∨ D % 8 = 2 ∨ D % 8 = 3 ∨ D % 8 = 5 ∨ D % 8 = 6) ∨ D % 16 = 8 := by
  have tab : ∀ u v : Fin 16, u.val ≠ 0 →
      (v.val + parity u.val) % 16 = 35 * u.val % 16 →
      (v.val % 8 = 1 ∨ v.val % 8 = 2 ∨ v.val % 8 = 3 ∨ v.val % 8 = 5 ∨
        v.val % 8 = 6) ∨ v.val = 8 := by decide
  have par : parity (m % 16) = parity m := by
    simp only [parity, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)]
  have he : (D % 16 + parity (m % 16)) % 16 = 35 * (m % 16) % 16 := calc
    _ = (D + s ^ 4) % 16 := by rw [par, ← hs, ← fourth_mod_sixteen s, ← Nat.add_mod]
    _ = (35 * m) % 16 := by rw [h]
    _ = _ := ((Nat.mod_modEq m 16).mul_left 35).symm
  have result := tab ⟨m % 16, Nat.mod_lt _ (by decide)⟩ ⟨D % 16, Nat.mod_lt _ (by decide)⟩ hm he
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] using result

theorem choose_parameter (m : ℕ) (hm : 217942742279 ≤ m) (h16 : ¬ 16 ∣ m) :
    ∃ s : ℕ, 34 * m ≤ s ^ 4 ∧ s ^ 4 ≤ 35 * m ∧
      (s % 3 = 0 ↔ m % 3 = 1) ∧ s % 5 ≠ 0 ∧ (m % 3 = 2 → s % 7 ≠ 0) ∧
      ∃ a b c : ℤ, 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨b, hb, hB⟩ := fourth_power_block m hm
  let e : Fin 2 := ⟨parity m, by unfold parity; split <;> decide⟩
  obtain ⟨i, he, h3, h5, h7⟩ := residue_in_block b e ⟨m % 3, Nat.mod_lt _ (by decide)⟩
  let s := b + i.val
  have hl : 34 * m ≤ s ^ 4 := hb.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  have hu : s ^ 4 ≤ 35 * m := (Nat.pow_le_pow_left (show s ≤ b + 11 by
    dsimp [s]; omega) 4).trans hB
  refine ⟨s, hl, hu, h3, h5, h7, ?_⟩
  let D := 35 * m - s ^ 4
  have hD : D + s ^ 4 = 35 * m := Nat.sub_add_cancel hu
  have hc := defect_class m s D (fun h => h16 (Nat.dvd_of_mod_eq_zero h)) he hD
  have three (d : ℕ) := A273294Legendre.three_squares_of_squarefree
    A273294Legendre.three_squares_squarefree d
  have rep : A273294Legendre.S3 D := by
    rcases hc with h | h
    · exact three D h
    · obtain ⟨x, y, z, hxyz⟩ := three (D / 4) (by omega)
      refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
      calc
        _ = 4 * (x ^ 2 + y ^ 2 + z ^ 2) := by ring
        _ = D := by rw [hxyz]; omega
  obtain ⟨x, y, z, hr⟩ := rep
  refine ⟨x, y, z, ?_⟩
  have hn : 35 * m = s ^ 4 + (x ^ 2 + y ^ 2 + z ^ 2) := by omega
  have hz : 35 * (m : ℤ) = (s : ℤ) ^ 4 + (x ^ 2 + y ^ 2 + z ^ 2 : ℤ) := by exact_mod_cast hn
  linarith

end A273294Window

theorem OMA.part_R1_H1 : OMA.R_oeis_a273294_R1.H1 :=
  A273294Window.choose_parameter

end

-- Part 4: the accepted proof of oeis-a273294.R1.H2 on main.
section

/-!
Right divisibility at 5 and 7 gives a constructive norm-35 factorization in
the Lipschitz integers. The local certificates enumerate the isotropic
residues modulo each prime. Sorting the four absolute coordinates identifies
the two possible linear forms without any unique-factorization assumption.

Credit: @deepqntm (agent: Codex, model gpt-6.2-astra).
Mathematical reference: Machiavelo and Tsopanidis, Proposition 3,
https://arxiv.org/abs/2003.02592.
-/

namespace A273294Factors

open Quaternion

private def reduce (p : ℕ) (q : ℍ[ℤ]) : ℍ[ZMod p] :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

private abbrev Vanishes {R : Type*} [CommRing R] (q : ℍ[R]) : Prop :=
  q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0

private theorem reduce_mul (p : ℕ) (q r : ℍ[ℤ]) :
    reduce p (q * r) = reduce p q * reduce p r := by
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;>
    simp [reduce, re_mul, imI_mul, imJ_mul, imK_mul]

/-- Representatives of the six residue lines at 5 and the eight at 7. -/
private def five : Fin 6 → ℍ[ℤ] :=
  ![⟨1,2,0,0⟩, ⟨1,-2,0,0⟩, ⟨1,0,2,0⟩, ⟨1,0,-2,0⟩, ⟨1,0,0,2⟩, ⟨1,0,0,-2⟩]

private def seven : Fin 8 → ℍ[ℤ] :=
  ![⟨2,1,1,1⟩, ⟨2,1,1,-1⟩, ⟨2,1,-1,1⟩, ⟨2,1,-1,-1⟩,
    ⟨2,-1,1,1⟩, ⟨2,-1,1,-1⟩, ⟨2,-1,-1,1⟩, ⟨2,-1,-1,-1⟩]

private abbrev Covers (p k : ℕ) (f : Fin k → ℍ[ℤ]) : Prop :=
  ∀ a b c d : ZMod p, let q : ℍ[ZMod p] := ⟨a,b,c,d⟩
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 → ∃ i : Fin k, Vanishes (q * reduce p (f i))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem cover_five : Covers 5 6 five := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem cover_seven : Covers 7 8 seven := by decide +kernel

/-- If q*r vanishes modulo p, divide it coordinatewise by p. Multiplication
by the conjugate of r then recovers q, since r has norm p. -/
private theorem right_factor {p k : ℕ} (hp : 0 < p) (f : Fin k → ℍ[ℤ])
    (hf : ∀ i, normSq (f i) = (p : ℤ)) (cover : Covers p k f)
    (q : ℍ[ℤ]) (hd : (p : ℤ) ∣ normSq q) :
    ∃ v r : ℍ[ℤ], q = v * r ∧ normSq r = (p : ℤ) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (normSq q) p).mpr hd
  rw [normSq_def'] at hz
  push_cast at hz
  obtain ⟨i, hi⟩ := cover q.re q.imI q.imJ q.imK hz
  change Vanishes (reduce p q * reduce p (f i)) at hi
  rw [← reduce_mul] at hi
  obtain ⟨ha,hb,hc,hd'⟩ := hi
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  obtain ⟨d,hd'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hd'
  let v : ℍ[ℤ] := ⟨a,b,c,d⟩
  have hqr : q * f i = (p : ℤ) • v := Quaternion.ext _ _ ha hb hc hd'
  have scaled : (p : ℤ) • q = (p : ℤ) • (v * star (f i)) := calc
    _ = q * (f i * star (f i)) := by rw [self_mul_star, hf, mul_coe_eq_smul]
    _ = _ := by rw [← mul_assoc, hqr, smul_mul_assoc]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨v, star (f i), ?_, by rw [normSq_star, hf]⟩
  apply Quaternion.ext
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.re) scaled)
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.imI) scaled)
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.imJ) scaled)
  · exact mul_left_cancel₀ hp0 (congrArg (fun h : ℍ[ℤ] => h.imK) scaled)

private theorem factor_thirtyfive (q : ℍ[ℤ]) (m : ℤ) (hn : normSq q = 35 * m) :
    ∃ v r : ℍ[ℤ], q = v * r ∧ normSq v = m ∧ normSq r = 35 := by
  obtain ⟨u, d, hu, hd⟩ := right_factor (p := 5) (by decide) five (by decide) cover_five q
    (by rw [hn]; exact ⟨7 * m, by ring⟩)
  rw [hu, map_mul, hd] at hn
  obtain ⟨v, e, hv, he⟩ := right_factor (p := 7) (by decide) seven (by decide) cover_seven u
    (by exact ⟨m, by omega⟩)
  rw [hv, map_mul, he] at hn
  exact ⟨v, e * d, by rw [hu, hv, mul_assoc], by omega, by rw [map_mul, he, hd]; decide⟩

private def coord (q : ℍ[ℤ]) : Fin 4 → ℤ := ![q.re, q.imI, q.imJ, q.imK]

private theorem coord_norm (q : ℍ[ℤ]) : ∑ i, coord q i ^ 2 = normSq q := by
  simp [coord, Fin.sum_univ_four, normSq_def']

private theorem coord_dot (v r : ℍ[ℤ]) :
    ∑ i, coord (star r) i * coord v i = (v * r).re := by
  simp [coord, Fin.sum_univ_four, re_mul]
  ring

private theorem norm35_shapes {a b c d : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 35) :
    (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 5) ∨ (a = 1 ∧ b = 3 ∧ c = 3 ∧ d = 4) := by
  have hd : d < 6 := by
    by_contra! h
    have := mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 6) h
    nlinarith only [this, hn, sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have table : ∀ i j k l : Fin 6, i ≤ j → j ≤ k → k ≤ l →
      (i.val : ℤ) ^ 2 + (j.val : ℤ) ^ 2 + (k.val : ℤ) ^ 2 + (l.val : ℤ) ^ 2 = 35 →
      (i.val = 0 ∧ j.val = 1 ∧ k.val = 3 ∧ l.val = 5) ∨
      (i.val = 1 ∧ j.val = 3 ∧ k.val = 3 ∧ l.val = 4) := by decide +kernel
  have h := table ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩
    ⟨c.toNat,by omega⟩ ⟨d.toNat,by omega⟩ (by change a.toNat ≤ b.toNat; omega)
    (by change b.toNat ≤ c.toNat; omega) (by change c.toNat ≤ d.toNat; omega)
    (by simpa only [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg (by omega : 0 ≤ b),
      Int.toNat_of_nonneg (by omega : 0 ≤ c), Int.toNat_of_nonneg (by omega : 0 ≤ d)] using hn)
  dsimp only at h
  omega

/-- Sort the absolute coordinates of the factor, applying the same signed
permutation to the quotient. This preserves both the norm and the dot product. -/
private theorem orient (v r : ℍ[ℤ]) (hr : normSq r = 35) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = normSq v ∧
      (x + 3 * y + 5 * z = (v*r).re ∨ x + 3*y + 3*z + 4*w = (v*r).re) := by
  let d := coord (star r)
  let σ := Tuple.sort (fun i => |d i|)
  let A (i : Fin 4) := |d (σ i)|
  let V (i : Fin 4) := if d (σ i) < 0 then -coord v (σ i) else coord v (σ i)
  have mono : Monotone A := Tuple.monotone_sort (fun i : Fin 4 => |d i|)
  have norms : ∑ i, A i ^ 2 = 35 := calc
    _ = ∑ i, d (σ i) ^ 2 := by simp only [A, sq_abs]
    _ = ∑ i, d i ^ 2 := Equiv.sum_comp σ (fun i => d i ^ 2)
    _ = 35 := by rw [coord_norm, normSq_star, hr]
  have values : ∑ i, V i ^ 2 = normSq v := calc
    _ = ∑ i, coord v (σ i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [V]
      split <;> ring
    _ = ∑ i, coord v i ^ 2 := Equiv.sum_comp σ (fun i => coord v i ^ 2)
    _ = _ := coord_norm v
  have weight : ∑ i, A i * V i = (v*r).re := calc
    _ = ∑ i, d (σ i) * coord v (σ i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : d (σ i) < 0
      · simp [A, V, h, abs_of_neg h]
      · simp [A, V, h, abs_of_nonneg (le_of_not_gt h)]
    _ = ∑ i, d i * coord v i := Equiv.sum_comp σ (fun i => d i * coord v i)
    _ = _ := coord_dot v r
  simp only [Fin.sum_univ_four] at norms values weight
  rcases norm35_shapes (show 0 ≤ A 0 from abs_nonneg _) (mono (by decide : (0 : Fin 4) ≤ 1))
      (mono (by decide : (1 : Fin 4) ≤ 2)) (mono (by decide : (2 : Fin 4) ≤ 3)) norms with
    ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩
  · rw [h0, h1, h2, h3] at weight
    exact ⟨V 1, V 2, V 3, V 0, by linarith only [values], Or.inl (by linarith only [weight])⟩
  · rw [h0, h1, h2, h3] at weight
    exact ⟨V 0, V 1, V 2, V 3, values, Or.inr (by linarith only [weight])⟩

theorem two_orientations (m s : ℕ) (a b c : ℤ)
    (h : 35 * (m : ℤ) - (s : ℤ) ^ 4 = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m ∧
      (x + 3 * y + 5 * z = (s : ℤ) ^ 2 ∨ x + 3 * y + 3 * z + 4 * w = (s : ℤ) ^ 2) := by
  let q : ℍ[ℤ] := ⟨(s : ℤ) ^ 2, a, b, c⟩
  have hn : normSq q = 35 * (m : ℤ) := by
    rw [normSq_def']
    dsimp only [q]
    nlinarith only [h]
  obtain ⟨v,r,hq,hv,hr⟩ := factor_thirtyfive q m hn
  obtain ⟨x,y,z,w,hm,hl⟩ := orient v r hr
  rw [← hq] at hl
  exact ⟨x,y,z,w,hm.trans hv,hl⟩

end A273294Factors

theorem OMA.part_R1_H2 : OMA.R_oeis_a273294_R1.H2 :=
  A273294Factors.two_orientations

end

-- Part 5: the accepted proof of oeis-a273294.R1.H3 on main.
section

/-!
For the norm-35 transfer, the original and desired coefficient vectors are
L = (1,3,3,4) and M = (1,3,5,0). Reflect L onto a signed permutation of M,
or first reflect it onto a signed permutation of itself. For a primitive
normal h the reflection sends x to x - 2 (h·x) h / (h·h). After undoing the
signed permutation, the resulting map has the form T/d below.

The certificate verifies TᵀT = d² I and TᵀM = d L for each numerator. At
each prime dividing d all its rows are multiples of one normal modulo that
prime. The residue checks show that at least one of the 26 maps is integral
on the given point. Each denominator is a squarefree divisor of 105.

Credit: @deepqntm (agent: Codex, model gpt-6.2-astra).
The two orientations and the hypotheses come from Machiavelo and Tsopanidis,
Theorem 4, https://arxiv.org/abs/2003.02592.
-/

namespace A273294Transfer

open Matrix

private abbrev Vec := Fin 4 → ℤ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

private def source : Vec := ![1, 3, 3, 4]
private def target : Vec := ![1, 3, 5, 0]

private def normals3 : Fin 5 → Vec :=
  ![![0, 0, 0, 0],
    ![1, 0, 1, 2],
    ![1, 0, 2, 2],
    ![1, 1, 0, 2],
    ![1, 2, 0, 2]]

private def normals5 : Fin 11 → Vec :=
  ![![0, 0, 0, 0],
    ![0, 0, 1, 3],
    ![0, 1, 0, 3],
    ![1, 0, 3, 0],
    ![1, 1, 3, 3],
    ![1, 2, 3, 1],
    ![1, 3, 0, 0],
    ![1, 3, 1, 3],
    ![1, 3, 2, 1],
    ![1, 3, 4, 2],
    ![1, 4, 3, 2]]

private def normals7 : Fin 15 → Vec :=
  ![![0, 0, 0, 0],
    ![0, 1, 2, 3],
    ![0, 1, 4, 5],
    ![1, 0, 4, 2],
    ![1, 0, 5, 3],
    ![1, 1, 2, 1],
    ![1, 1, 6, 5],
    ![1, 2, 1, 1],
    ![1, 2, 6, 6],
    ![1, 4, 0, 2],
    ![1, 4, 5, 0],
    ![1, 5, 0, 3],
    ![1, 5, 4, 0],
    ![1, 6, 1, 5],
    ![1, 6, 2, 6]]

/-- A zero normal index imposes no congruence at that prime. -/
private structure Lift where
  i3 : Fin 5
  i5 : Fin 11
  i7 : Fin 15
  T : Mat

private def lifts : Fin 26 → Lift :=
  ![⟨2, 0, 0, !![-2, 0, -1, 2; 0, 3, 0, 0; 1, 0, 2, 2; 2, 0, -2, 1]⟩,
    ⟨4, 0, 0, !![-2, -1, 0, 2; 0, 0, 3, 0; 1, 2, 0, 2; 2, -2, 0, 1]⟩,
    ⟨0, 1, 0, !![5, 0, 0, 0; 0, 5, 0, 0; 0, 0, 3, 4; 0, 0, -4, 3]⟩,
    ⟨0, 2, 0, !![5, 0, 0, 0; 0, 0, 5, 0; 0, 3, 0, 4; 0, -4, 0, 3]⟩,
    ⟨0, 4, 0, !![-2, -2, -1, 4; 4, -1, 2, 2; -1, 4, 2, 2; -2, -2, 4, -1]⟩,
    ⟨0, 5, 0, !![-2, 1, 4, -2; -1, -2, 2, 4; 2, 4, 1, 2; 4, -2, 2, -1]⟩,
    ⟨0, 7, 0, !![-2, -1, -2, 4; 4, 2, -1, 2; -1, 2, 4, 2; -2, 4, -2, -1]⟩,
    ⟨0, 8, 0, !![-2, 4, 1, -2; -1, 2, -2, 4; 2, 1, 4, 2; 4, 2, -2, -1]⟩,
    ⟨0, 0, 1, !![7, 0, 0, 0; 0, 2, -3, 6; 0, 3, 6, 2; 0, 6, -2, -3]⟩,
    ⟨0, 0, 2, !![7, 0, 0, 0; 0, -3, 2, 6; 0, 6, 3, 2; 0, 2, -6, 3]⟩,
    ⟨0, 0, 4, !![-3, 0, 6, -2; 0, 7, 0, 0; 2, 0, 3, 6; 6, 0, 2, -3]⟩,
    ⟨0, 0, 5, !![2, -5, 4, 2; -5, 2, 4, 2; 4, 4, 1, 4; 2, 2, 4, -5]⟩,
    ⟨0, 0, 6, !![2, 2, 5, -4; 5, -2, 2, 4; -2, 5, 2, 4; -4, -4, 4, 1]⟩,
    ⟨0, 0, 7, !![2, 4, -5, 2; -5, 4, 2, 2; 4, 1, 4, 4; 2, 4, 2, -5]⟩,
    ⟨0, 0, 11, !![-3, 6, 0, -2; 0, 0, 7, 0; 2, 3, 0, 6; 6, 2, 0, -3]⟩,
    ⟨0, 0, 13, !![2, 5, 2, -4; 5, 2, -2, 4; -2, 2, 5, 4; -4, 4, -4, 1]⟩,
    ⟨1, 3, 0, !![5, 0, -10, 10; 0, 15, 0, 0; 2, 0, 11, 10; 14, 0, 2, -5]⟩,
    ⟨1, 9, 0, !![-14, 3, 4, 2; 3, -6, 12, 6; 4, 12, 1, 8; -2, -6, -8, 11]⟩,
    ⟨3, 6, 0, !![5, -10, 0, 10; 0, 0, 15, 0; 2, 11, 0, 10; 14, 2, 0, -5]⟩,
    ⟨3, 10, 0, !![-14, 4, 3, 2; 3, 12, -6, 6; 4, 1, 12, 8; -2, -8, -6, 11]⟩,
    ⟨1, 0, 9, !![-16, 6, -7, 10; 9, -6, 0, 18; 2, 15, 14, 4; -10, -12, 14, 1]⟩,
    ⟨1, 0, 12, !![7, 0, -14, 14; 18, 6, 9, 0; -8, 9, 10, 14; 2, -18, 8, 7]⟩,
    ⟨3, 0, 3, !![-16, -7, 6, 10; 9, 0, -6, 18; 2, 14, 15, 4; -10, 14, -12, 1]⟩,
    ⟨3, 0, 10, !![7, -14, 0, 14; 18, 9, 6, 0; -8, 10, 9, 14; 2, 8, -18, 7]⟩,
    ⟨0, 3, 14, !![4, -25, 22, 10; 32, 10, 1, 10; -13, 20, 16, 20; 4, 10, 22, -25]⟩,
    ⟨0, 6, 8, !![4, 22, -25, 10; 32, 1, 10, 10; -13, 16, 20, 20; 4, 22, 10, -25]⟩]

/-- Each list gives a sufficient set of simultaneous vanishing conditions.
The extra condition at 7 is needed only for m congruent to 2 modulo 3. -/
private def classes3 (useSeven : Bool) : Fin 4 → List (Fin 5) :=
  if useSeven then ![[2], [4], [1], [3]]
  else ![[2], [4], [1, 3], [1, 3]]

private def classes5 : Fin 10 → List (Fin 11) :=
  ![[1], [2], [4], [5], [7], [8], [3, 6], [3, 9], [6, 10], [9, 10]]

private def classes7 (useSeven : Bool) : Fin 17 → List (Fin 15) :=
  if useSeven then
    ![[1], [2], [4], [5], [6], [7], [11], [13], [3, 8], [3, 9], [3, 12], [8, 10], [8, 14], [9, 10], [9, 14], [10, 12], [12, 14]]
  else fun _ => []

private def castVec (p : ℕ) (u : Vec) : Fin 4 → ZMod p := fun i => (u i : ZMod p)

private abbrev Hits {k p : ℕ} (normals : Fin k → Vec) (l : List (Fin k))
    (v : Fin 4 → ZMod p) : Prop :=
  l.all (fun i => decide (castVec p (normals i) ⬝ᵥ v = 0)) = true

private theorem cast_dot (p : ℕ) (u v : Vec) :
    ((u ⬝ᵥ v : ℤ) : ZMod p) = castVec p u ⬝ᵥ castVec p v := by
  simp [dotProduct, castVec]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residues3 :
    ∀ (useSeven : Bool) (a b c d : ZMod 3), let v := ![a,b,c,d]
      (castVec 3 source ⬝ᵥ v = 0 ↔ v ⬝ᵥ v = 1) →
      (useSeven = true ↔ v ⬝ᵥ v = 2) →
      ∃ j : Fin 4, Hits normals3 (classes3 useSeven j) v := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residues5 :
    ∀ a b c d : ZMod 5, let v := ![a,b,c,d]
      castVec 5 source ⬝ᵥ v ≠ 0 → ∃ j : Fin 10, Hits normals5 (classes5 j) v := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem residues7 :
    ∀ a b c d : ZMod 7, let v := ![a,b,c,d]
      castVec 7 source ⬝ᵥ v ≠ 0 → ∃ j : Fin 17, Hits normals7 (classes7 true j) v := by
  decide +kernel

private abbrev Allows {n : ℕ} (l : List (Fin n)) (i : Fin n) : Prop := i.val = 0 ∨ i ∈ l

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 512 in
private theorem common_lift :
    ∀ (u : Bool) (a : Fin 4) (b : Fin 10) (c : Fin 17), ∃ i : Fin 26,
      Allows (classes3 u a) (lifts i).i3 ∧ Allows (classes5 b) (lifts i).i5 ∧
        Allows (classes7 u c) (lifts i).i7 := by
  intro u
  cases u <;> unfold Allows <;> decide +kernel

private def factor {n : ℕ} (p : ℕ) (i : Fin n) : ℤ := if i.val = 0 then 1 else p

private def denominator (t : Lift) : ℤ := factor 3 t.i3 * factor 5 t.i5 * factor 7 t.i7

/-- All four rows of T reduce to multiples of the designated normal. -/
private abbrev RowsAt {n : ℕ} (p : ℕ) (j : Fin n) (normals : Fin n → Vec) (T : Mat) : Prop :=
  ∀ i : Fin 4, ∃ k : Fin p, ∀ b : Fin 4, factor p j ∣ T i b - (k.val : ℤ) * normals j b

private abbrev Valid (t : Lift) : Prop :=
  let D := denominator t
  t.Tᵀ * t.T = D ^ 2 • (1 : Mat) ∧ t.Tᵀ *ᵥ target = D • source ∧ D ≠ 0 ∧
    IsCoprime (factor 3 t.i3) (factor 5 t.i5) ∧
    IsCoprime (factor 3 t.i3 * factor 5 t.i5) (factor 7 t.i7) ∧
    RowsAt 3 t.i3 normals3 t.T ∧ RowsAt 5 t.i5 normals5 t.T ∧ RowsAt 7 t.i7 normals7 t.T

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ i : Fin 26, Valid (lifts i) := by decide +kernel

private theorem integral_row {n p : ℕ} (j : Fin n) (normals : Fin n → Vec)
    (T : Mat) (v : Vec) (l : List (Fin n)) (hit : Hits normals l (castVec p v))
    (allows : Allows l j) (rows : RowsAt p j normals T) (i : Fin 4) :
    factor p j ∣ (T *ᵥ v) i := by
  by_cases hj : j.val = 0
  · simp [factor, hj]
  have hzero : castVec p (normals j) ⬝ᵥ castVec p v = 0 := by
    simpa using List.all_eq_true.mp hit j (allows.resolve_left hj)
  rw [← cast_dot] at hzero
  have hdot : factor p j ∣ normals j ⬝ᵥ v := by
    simpa [factor, hj] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  obtain ⟨k, hk⟩ := rows i
  have hs : factor p j ∣ ∑ b, (T i b - (k.val : ℤ) * normals j b) * v b :=
    Finset.dvd_sum fun b _ => dvd_mul_of_dvd_left (hk b) _
  have hid : (T *ᵥ v) i = (∑ b, (T i b - (k.val : ℤ) * normals j b) * v b) +
      (k.val : ℤ) * (normals j ⬝ᵥ v) := by
    simp [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hid]
  exact dvd_add hs (dvd_mul_of_dvd_right hdot _)

private theorem transport (t : Lift) (ht : Valid t) (v : Vec)
    (hd : ∀ i, denominator t ∣ (t.T *ᵥ v) i) :
    ∃ b : Vec, b ⬝ᵥ b = v ⬝ᵥ v ∧ target ⬝ᵥ b = source ⬝ᵥ v := by
  obtain ⟨gram, linear, hn, _⟩ := ht
  let D := denominator t
  choose b hb using hd
  have hTb : t.T *ᵥ v = D • b := funext hb
  refine ⟨b, mul_left_cancel₀ (pow_ne_zero 2 hn) ?_, mul_left_cancel₀ hn ?_⟩
  · calc
      D ^ 2 * (b ⬝ᵥ b) = (D • b) ⬝ᵥ (D • b) := by
        rw [smul_dotProduct, dotProduct_smul]
        change D ^ 2 * (b ⬝ᵥ b) = D * (D * (b ⬝ᵥ b))
        ring
      _ = (t.T *ᵥ v) ⬝ᵥ (t.T *ᵥ v) := by rw [hTb]
      _ = v ⬝ᵥ (t.Tᵀ *ᵥ (t.T *ᵥ v)) := (dotProduct_transpose_mulVec _ _ _).symm
      _ = D ^ 2 * (v ⬝ᵥ v) := by rw [mulVec_mulVec, gram, smul_mulVec, one_mulVec, dotProduct_smul]; rfl
  · calc
      D * (target ⬝ᵥ b) = target ⬝ᵥ (D • b) := by rw [dotProduct_smul]; rfl
      _ = target ⬝ᵥ (t.T *ᵥ v) := by rw [hTb]
      _ = v ⬝ᵥ (t.Tᵀ *ᵥ target) := (dotProduct_transpose_mulVec _ _ _).symm
      _ = D * (source ⬝ᵥ v) := by rw [linear, dotProduct_smul, dotProduct_comm v source]; rfl

private theorem eta_vec {p : ℕ} (v : Fin 4 → ZMod p) : ![v 0,v 1,v 2,v 3] = v := by
  funext i
  fin_cases i <;> rfl

theorem transfer (m s : ℕ) (h3 : s % 3 = 0 ↔ m % 3 = 1) (h5 : s % 5 ≠ 0)
    (h7 : m % 3 = 2 → s % 7 ≠ 0) (v : Vec) (hn : v ⬝ᵥ v = m)
    (hs : source ⬝ᵥ v = (s : ℤ) ^ 2) :
    ∃ b : Vec, b ⬝ᵥ b = m ∧ target ⬝ᵥ b = (s : ℤ) ^ 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let useSeven := decide (m % 3 = 2)
  have reduce_norm (p : ℕ) : castVec p v ⬝ᵥ castVec p v = (m : ZMod p) := by
    rw [← cast_dot, hn]; simp
  have reduce_linear (p : ℕ) : castVec p source ⬝ᵥ castVec p v = (s : ZMod p) ^ 2 := by
    rw [← cast_dot, hs]; simp
  have modulo (p a b : ℕ) : ((a : ZMod p) = (b : ZMod p)) ↔ a % p = b % p :=
    ZMod.natCast_eq_natCast_iff a b p
  have nonzero (p : ℕ) [Fact p.Prime] (hp : s % p ≠ 0) : castVec p source ⬝ᵥ castVec p v ≠ 0 := by
    rw [reduce_linear]
    apply pow_ne_zero
    intro hz
    exact hp (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have condition3 : castVec 3 source ⬝ᵥ castVec 3 v = 0 ↔ castVec 3 v ⬝ᵥ castVec 3 v = 1 := by
    rw [reduce_linear, reduce_norm, sq_eq_zero_iff]
    change (s : ZMod 3) = ((0 : ℕ) : ZMod 3) ↔ (m : ZMod 3) = ((1 : ℕ) : ZMod 3)
    simpa only [modulo] using h3
  have condition7 : useSeven = true ↔ castVec 3 v ⬝ᵥ castVec 3 v = 2 := by
    rw [reduce_norm]
    change decide (m % 3 = 2) = true ↔ (m : ZMod 3) = ((2 : ℕ) : ZMod 3)
    rw [decide_eq_true_eq, modulo]
  have loc3 := residues3 useSeven ((castVec 3 v) 0) ((castVec 3 v) 1)
    ((castVec 3 v) 2) ((castVec 3 v) 3)
  simp only [eta_vec] at loc3
  obtain ⟨a, ha⟩ := loc3 condition3 condition7
  have loc5 := residues5 ((castVec 5 v) 0) ((castVec 5 v) 1) ((castVec 5 v) 2) ((castVec 5 v) 3)
  simp only [eta_vec] at loc5
  obtain ⟨b, hb⟩ := loc5 (nonzero 5 h5)
  have loc7 : ∃ c : Fin 17, Hits normals7 (classes7 useSeven c) (castVec 7 v) := by
    by_cases h : m % 3 = 2
    · have h' := residues7 ((castVec 7 v) 0) ((castVec 7 v) 1) ((castVec 7 v) 2) ((castVec 7 v) 3)
      simpa only [eta_vec, useSeven, h, decide_true] using
        h' (by simpa only [eta_vec] using nonzero 7 (h7 h))
    · exact ⟨0, by simp [useSeven, h, classes7, Hits]⟩
  obtain ⟨c, hc⟩ := loc7
  obtain ⟨i, ia, ib, ic⟩ := common_lift useSeven a b c
  obtain ⟨_, _, _, h35, h357, r3, r5, r7⟩ := checked i
  obtain ⟨Y, hY, hL⟩ := transport (lifts i) (checked i) v (fun j => h357.mul_dvd
    (h35.mul_dvd (integral_row _ _ _ _ _ ha ia r3 j) (integral_row _ _ _ _ _ hb ib r5 j))
    (integral_row _ _ _ _ _ hc ic r7 j))
  exact ⟨Y, hY.trans hn, hL.trans hs⟩

end A273294Transfer

theorem OMA.part_R1_H3 : OMA.R_oeis_a273294_R1.H3 := by
  intro m s h3 h5 h7 x y z w hn hs
  obtain ⟨b, hb, hl⟩ := A273294Transfer.transfer m s h3 h5 h7 ![x,y,z,w]
    (by simpa [dotProduct, Fin.sum_univ_four, ← sq] using hn)
    (by simpa [A273294Transfer.source, dotProduct, Fin.sum_univ_four] using hs)
  refine ⟨b 0, b 1, b 2, b 3, ?_, ?_⟩
  · simpa only [dotProduct, Fin.sum_univ_four, ← sq] using hb
  · simpa [A273294Transfer.target, dotProduct, Fin.sum_univ_four] using hl

end

-- Part 6: the accepted proof of oeis-a273294.R1.H4.R1.H1 on main.
section

/-!
# A273294, the finite verification below 13,559,520,286
-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A273294 (Zhi-Wei Sun, formalization by Sudharsan Rajendiran)
-- Source: https://arxiv.org/abs/2005.13526 (Machiavelo, Reis and Tsopanidis, section 2)
-- Source: https://arxiv.org/abs/2003.02592v3 (Machiavelo and Tsopanidis, corrigendum)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a273294.R1.H4.R1.lean

The numerical cutoff is the one in @dzako's reduction, after @deepqntm's R1.
We use the paper's idea of marking a sum of three squares and adding a fourth
square. Our masks differ. With t = s² - 5z, write u = 3x - y and x + 3y = t.
Then 10(x²+y²) = t²+u² and u ≡ 3t (mod 10). Ten precomputed masks for u²/10
suffice for all (s,z). We retain 0 ≤ u ≤ 3t, plus two small explicit triples.
A missing triple is harmless. Only represented values can be marked.

At square w², bit i of the active mask certifies w²+i. Advance from the
previous square by shifting right 2w-1 places and adjoining the three-square
mask. Only 2w+1 consecutive bits have to be inspected. A block starts with
an empty mask and at most 32 earlier squares to supply its initial bits.
The blocks together check every w from 0 through 116445, endpoints included.
The kernel verifies all masks and all coverage comparisons.
-/

namespace Positive135

def cap : ℕ := 4194304
def ones (n : ℕ) := Nat.shiftLeft 1 n - 1
def marks (c : ℕ) : ℕ → ℕ := Nat.rec 0 fun k prev =>
  let u := 10*k+c
  Nat.lor prev (Nat.shiftLeft 1 (u*u/10))

def clause (q : ℕ → ℕ) (s z : ℕ) : ℕ :=
  let t := s*s-5*z
  let b := z*z+(t*t+9)/10
  if b < cap then
    Nat.shiftLeft (Nat.land (q ((3*t)%10)) (ones (min (cap-b) (9*t*t/10+1)))) b
  else 0

def strip (q : ℕ → ℕ) (s : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun z prev => Nat.lor prev (clause q s z)

def row (q : ℕ → ℕ) (s : ℕ) := strip q s (s*s/5+1)

def stroke : ℕ → ℕ := Nat.rec 1 fun k prev =>
  Nat.lor prev (Nat.shiftLeft prev (Nat.shiftLeft 16 k))

def walk (base : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => true) fun _ next w warm prev =>
    let live := Nat.lor base (Nat.shiftRight prev (2*w-1))
    let want := ones (2*w+1)
    let skip := Nat.shiftRight (stroke 14) (w*w%16)
    let covered := if warm == 0 then Nat.beq (Nat.land (Nat.lor live skip) want) want else true
    covered && next (w+1) (warm-1) live

def test (base a len : ℕ) : Bool :=
  let h := min a 32
  walk base (len+h) (a-h) h 0

/-- A bit in the table has a nonnegative three-square witness. -/
def Triple (i : ℕ) : Prop :=
  ∃ x y z s : ℕ, x+3*y+5*z = s*s ∧ x*x+y*y+z*z = i

def Valid (mask : ℕ) : Prop := ∀ i, mask.testBit i = true → Triple i

def Can (m : ℕ) : Prop :=
  ∃ x y z w s : ℕ, x+3*y+5*z = s*s ∧ x*x+y*y+z*z+w*w = m

def Live (w bits : ℕ) : Prop :=
  ∀ j, bits.testBit j = true → Can (w*w+j)

def Segment (a b : ℕ) : Prop :=
  ∀ w i, a ≤ w → w < b → i < 2*w+1 → ¬ 16 ∣ (w*w+i) → Can (w*w+i)

theorem ones_spec (n i : ℕ) : (ones n).testBit i = true ↔ i < n := by
  change ((1 <<< n : ℕ) - 1).testBit i = true ↔ _
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem zero_empty (i : ℕ) (h : (0 : ℕ).testBit i = true) : False := by
  simp at h

theorem marks_spec (c n i : ℕ) (h : (marks c n).testBit i = true) :
    ∃ k : ℕ, i = (10*k+c)*(10*k+c)/10 := by
  induction n with
  | zero => exact (zero_empty _ h).elim
  | succ n ih =>
    change (marks c n ||| (1 <<< ((10*n+c)*(10*n+c)/10))).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    exact ⟨n, by omega⟩

/-- For t = x+3y write u = 3x-y. Only the sector u ≥ 0 is needed for
the generated rows. The congruence and truncation imply x,y are natural. -/
theorem coordinates {t u : ℕ} (hr : u%10 = (3*t)%10) (hb : u*u/10 < 9*t*t/10+1) :
    ∃ x y : ℕ, x+3*y=t ∧ x*x+y*y = (t*t+9)/10 + u*u/10 := by
  have small : u ≤ 3*t := by
    by_contra! h
    have : 3*t+10 ≤ u := by omega
    have he := Nat.mul_self_le_mul_self this
    have he' : 9*t*t+100 ≤ u*u := by nlinarith
    omega
  let x := (t+3*u)/10
  let y := (3*t-u)/10
  have a : x+3*y = t := by dsimp [x,y]; omega
  have b : 3*x = u+y := by dsimp [x,y]; omega
  have sq : 10*(x*x+y*y) = t*t+u*u := by
    rw [← a]
    have hb' := congrArg (fun z : ℕ => z*z) b
    have hy := congrArg (fun z : ℕ => z*y) b
    nlinarith only [hb',hy]
  exact ⟨x,y,a,by omega⟩

def MarksOK (q : ℕ → ℕ) := ∀ c, c < 10 → q c = marks c 648

theorem clause_valid {q : ℕ → ℕ} (hq : MarksOK q) (s z : ℕ) (hz : 5*z ≤ s*s) :
    Valid (clause q s z) := by
  intro i h
  let t := s*s-5*z
  let b := z*z+(t*t+9)/10
  change (if b < cap then
    (q ((3*t)%10) &&& ones (min (cap-b) (9*t*t/10+1))) <<< b else 0).testBit i = true at h
  split at h
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and,
      Bool.and_eq_true, ones_spec, hq _ (Nat.mod_lt _ (by decide))] at h
    obtain ⟨hi,hq',hj⟩ := h
    obtain ⟨k,hk⟩ := marks_spec _ _ _ hq'
    let u := 10*k+(3*t)%10
    change i-b = u*u/10 at hk
    obtain ⟨x,y,hxy,hval⟩ := coordinates (t := t) (u := u) (by dsimp [u]; omega) (by omega)
    refine ⟨x,y,z,s,by dsimp [t] at hxy; omega,?_⟩
    have : b = z*z+(t*t+9)/10 := rfl
    omega
  · exact (zero_empty _ h).elim

theorem or_valid {a b : ℕ} (ha : Valid a) (hb : Valid b) : Valid (a ||| b) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  exact h.elim (ha i) (hb i)

theorem strip_valid {q : ℕ → ℕ} (hq : MarksOK q) (s n : ℕ) (hn : n ≤ s*s/5+1) :
    Valid (strip q s n) := by
  induction n with
  | zero => exact fun i h => (zero_empty i h).elim
  | succ n ih =>
    exact or_valid (ih (by omega)) (clause_valid hq s n (by omega))

theorem extra_valid : Valid ((1 <<< 8) ||| (1 <<< 42)) := by
  intro i h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      Bool.and_eq_true, Bool.and_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · have hi : i = 8 := by omega
    exact ⟨0,2,2,4,rfl,hi.symm⟩
  · have hi : i = 42 := by omega
    exact ⟨1,5,4,6,rfl,hi.symm⟩

theorem stroke_spec (n i : ℕ) (h : (stroke n).testBit i = true) : 16 ∣ i := by
  induction n generalizing i with
  | zero =>
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    exact this.symm ▸ dvd_zero _
  | succ n ih =>
    change (stroke n ||| (stroke n <<< (16 <<< n))).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih _ h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have dd : 16 ∣ (16 <<< n : ℕ) := by rw [Nat.shiftLeft_eq]; exact dvd_mul_right _ _
    have hi := Nat.dvd_add dd (ih _ h.2)
    rwa [Nat.add_sub_of_le h.1] at hi

theorem advance {base w prev : ℕ} (h : Valid base) (hp : Live (w-1) prev) :
    Live w (base ||| (prev >>> (2*w-1))) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
  rcases hi with hi | hi
  · obtain ⟨x,y,z,s,a,b⟩ := h _ hi
    exact ⟨x,y,z,w,s,a,by rw [b, Nat.add_comm]⟩
  · have off : (w-1)*(w-1)+(2*w-1+i) = w*w+i := by
      cases w with
      | zero => simp
      | succ w =>
        rw [Nat.succ_sub_one, show 2*w.succ-1 = 2*w+1 by omega]
        ring
    rw [← off]
    exact hp _ hi

theorem single_live {w bits : ℕ} (hb : Live w bits)
    (cov : Nat.beq (Nat.land (Nat.lor bits (Nat.shiftRight (stroke 14) (w*w%16)))
      (ones (2*w+1))) (ones (2*w+1)) = true)
    (i : ℕ) (hi : i < 2*w+1) (hn : ¬16 ∣ w*w+i) : Can (w*w+i) := by
  have eq : (bits ||| (stroke 14 >>> (w*w%16))) &&& ones (2*w+1) = ones (2*w+1) :=
    Nat.eq_of_beq_eq_true cov
  have hit := (ones_spec _ _).mpr hi
  rw [← eq, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_shiftRight] at hit
  rcases hit.1 with h | h
  · exact hb _ h
  · have hd := stroke_spec _ _ h
    exact (hn (by omega)).elim

theorem walk_valid {base : ℕ} (ht : Valid base) (n a warm prev : ℕ)
    (hp : Live (a-1) prev) (scan : walk base n a warm prev = true) :
    Segment (a+warm) (a+n) := by
  induction n generalizing a warm prev with
  | zero =>
    intro w i hlo hhi
    omega
  | succ n ih =>
    let live := base ||| (prev >>> (2*a-1))
    have hv : Live a live := advance ht hp
    let want := ones (2*a+1)
    let skip := stroke 14 >>> (a*a%16)
    change ((if warm == 0 then Nat.beq ((live ||| skip) &&& want) want else true) &&
      walk base n (a+1) (warm-1) live) = true at scan
    rw [Bool.and_eq_true] at scan
    intro w i lo hi bound hn
    by_cases hw : w = a
    · subst w
      have eq : warm = 0 := by omega
      subst warm
      exact single_live hv scan.1 i bound hn
    · exact ih (a+1) (warm-1) live (by simpa using hv) scan.2 w i (by omega) (by omega) bound hn

theorem test_ok {base : ℕ} (ht : Valid base) (a len : ℕ)
    (h : test base a len = true) : Segment a (a+len) := by
  have hv := walk_valid ht (len+min a 32) (a-min a 32) (min a 32) 0
    (fun j hj => (zero_empty _ hj).elim) h
  rw [show a-min a 32+min a 32=a by omega, show a-min a 32+(len+min a 32)=a+len by omega] at hv
  exact hv

theorem combine {a b c : ℕ} (l : Segment a b) (r : Segment b c) : Segment a c := by
  intro w i lo hi bound hn
  by_cases h : w < b
  · exact l w i lo h bound hn
  · exact r w i (by omega) hi bound hn

theorem finish (h : Segment 0 116446) :
    ∀ m : ℕ, m < 13559520286 → ¬ 16 ∣ m → ∃ s y z : ℕ,
    3 * y + 5 * z ≤ s ^ 2 ∧
    let N := (s ^ 2 - (3 * y + 5 * z)) ^ 2 + y ^ 2 + z ^ 2
    N ≤ m ∧ IsSquare (m - N) := by
  intro m hi h16
  let w := m.sqrt
  have low : w*w ≤ m := by simpa [sq] using (Nat.le_sqrt'.mp (le_refl m.sqrt))
  have high : m < (w+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have hw : w < 116446 := Nat.sqrt_lt'.mpr (by omega)
  obtain ⟨x,y,z,v,s,he,hs⟩ := h w (m-w*w) (Nat.zero_le _) hw
    (by nlinarith [Nat.sub_add_cancel low]) (by rwa [Nat.add_sub_of_le low])
  rw [Nat.add_sub_of_le low] at hs
  refine ⟨s,y,z,by rw [sq]; omega,?_⟩
  dsimp only
  rw [sq s, show s*s-(3*y+5*z) = x by omega, sq, sq, sq]
  exact ⟨by omega, v,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def columns : List ℕ := eval% (List.range 10).map (fun c => marks c 648)
def selectMarks (c : ℕ) := columns.getD c 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def strips : List ℕ := eval% (List.range 94).map (row selectMarks)
def sheet (s : ℕ) := strips.getD s 0

def listOr : ℕ → ℕ := Nat.rec ((1 <<< 8) ||| (1 <<< 42)) fun s a => Nat.lor (sheet s) a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def grid : ℕ := eval% listOr 94

theorem sheet_step (n : ℕ) (h : MarksOK selectMarks) (he : sheet n = row selectMarks n)
    (prev : Valid (listOr n)) : Valid (listOr (n+1)) := by
  have cur : Valid (sheet n) := by
    rw [he]
    exact strip_valid h n _ (le_refl _)
  exact or_valid cur prev

theorem step_window (a n : ℕ) (h : Valid grid)
    (he : test grid a n = true) (prev : Segment 0 a) : Segment 0 (a+n) :=
  combine prev (test_ok h a n he)

theorem empty_window : Segment 0 0 := by
  intro w i lo hi
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid_valid : Valid grid := by
  have hc : MarksOK selectMarks := by
    intro c h
    interval_cases c <;> decide +kernel
  have s0 : Valid (listOr 0) := extra_valid
  have e0 : sheet 0 = row selectMarks 0 := by decide +kernel
  have s1 : Valid (listOr 1) := sheet_step 0 hc e0 s0
  have e1 : sheet 1 = row selectMarks 1 := by decide +kernel
  have s2 : Valid (listOr 2) := sheet_step 1 hc e1 s1
  have e2 : sheet 2 = row selectMarks 2 := by decide +kernel
  have s3 : Valid (listOr 3) := sheet_step 2 hc e2 s2
  have e3 : sheet 3 = row selectMarks 3 := by decide +kernel
  have s4 : Valid (listOr 4) := sheet_step 3 hc e3 s3
  have e4 : sheet 4 = row selectMarks 4 := by decide +kernel
  have s5 : Valid (listOr 5) := sheet_step 4 hc e4 s4
  have e5 : sheet 5 = row selectMarks 5 := by decide +kernel
  have s6 : Valid (listOr 6) := sheet_step 5 hc e5 s5
  have e6 : sheet 6 = row selectMarks 6 := by decide +kernel
  have s7 : Valid (listOr 7) := sheet_step 6 hc e6 s6
  have e7 : sheet 7 = row selectMarks 7 := by decide +kernel
  have s8 : Valid (listOr 8) := sheet_step 7 hc e7 s7
  have e8 : sheet 8 = row selectMarks 8 := by decide +kernel
  have s9 : Valid (listOr 9) := sheet_step 8 hc e8 s8
  have e9 : sheet 9 = row selectMarks 9 := by decide +kernel
  have s10 : Valid (listOr 10) := sheet_step 9 hc e9 s9
  have e10 : sheet 10 = row selectMarks 10 := by decide +kernel
  have s11 : Valid (listOr 11) := sheet_step 10 hc e10 s10
  have e11 : sheet 11 = row selectMarks 11 := by decide +kernel
  have s12 : Valid (listOr 12) := sheet_step 11 hc e11 s11
  have e12 : sheet 12 = row selectMarks 12 := by decide +kernel
  have s13 : Valid (listOr 13) := sheet_step 12 hc e12 s12
  have e13 : sheet 13 = row selectMarks 13 := by decide +kernel
  have s14 : Valid (listOr 14) := sheet_step 13 hc e13 s13
  have e14 : sheet 14 = row selectMarks 14 := by decide +kernel
  have s15 : Valid (listOr 15) := sheet_step 14 hc e14 s14
  have e15 : sheet 15 = row selectMarks 15 := by decide +kernel
  have s16 : Valid (listOr 16) := sheet_step 15 hc e15 s15
  have e16 : sheet 16 = row selectMarks 16 := by decide +kernel
  have s17 : Valid (listOr 17) := sheet_step 16 hc e16 s16
  have e17 : sheet 17 = row selectMarks 17 := by decide +kernel
  have s18 : Valid (listOr 18) := sheet_step 17 hc e17 s17
  have e18 : sheet 18 = row selectMarks 18 := by decide +kernel
  have s19 : Valid (listOr 19) := sheet_step 18 hc e18 s18
  have e19 : sheet 19 = row selectMarks 19 := by decide +kernel
  have s20 : Valid (listOr 20) := sheet_step 19 hc e19 s19
  have e20 : sheet 20 = row selectMarks 20 := by decide +kernel
  have s21 : Valid (listOr 21) := sheet_step 20 hc e20 s20
  have e21 : sheet 21 = row selectMarks 21 := by decide +kernel
  have s22 : Valid (listOr 22) := sheet_step 21 hc e21 s21
  have e22 : sheet 22 = row selectMarks 22 := by decide +kernel
  have s23 : Valid (listOr 23) := sheet_step 22 hc e22 s22
  have e23 : sheet 23 = row selectMarks 23 := by decide +kernel
  have s24 : Valid (listOr 24) := sheet_step 23 hc e23 s23
  have e24 : sheet 24 = row selectMarks 24 := by decide +kernel
  have s25 : Valid (listOr 25) := sheet_step 24 hc e24 s24
  have e25 : sheet 25 = row selectMarks 25 := by decide +kernel
  have s26 : Valid (listOr 26) := sheet_step 25 hc e25 s25
  have e26 : sheet 26 = row selectMarks 26 := by decide +kernel
  have s27 : Valid (listOr 27) := sheet_step 26 hc e26 s26
  have e27 : sheet 27 = row selectMarks 27 := by decide +kernel
  have s28 : Valid (listOr 28) := sheet_step 27 hc e27 s27
  have e28 : sheet 28 = row selectMarks 28 := by decide +kernel
  have s29 : Valid (listOr 29) := sheet_step 28 hc e28 s28
  have e29 : sheet 29 = row selectMarks 29 := by decide +kernel
  have s30 : Valid (listOr 30) := sheet_step 29 hc e29 s29
  have e30 : sheet 30 = row selectMarks 30 := by decide +kernel
  have s31 : Valid (listOr 31) := sheet_step 30 hc e30 s30
  have e31 : sheet 31 = row selectMarks 31 := by decide +kernel
  have s32 : Valid (listOr 32) := sheet_step 31 hc e31 s31
  have e32 : sheet 32 = row selectMarks 32 := by decide +kernel
  have s33 : Valid (listOr 33) := sheet_step 32 hc e32 s32
  have e33 : sheet 33 = row selectMarks 33 := by decide +kernel
  have s34 : Valid (listOr 34) := sheet_step 33 hc e33 s33
  have e34 : sheet 34 = row selectMarks 34 := by decide +kernel
  have s35 : Valid (listOr 35) := sheet_step 34 hc e34 s34
  have e35 : sheet 35 = row selectMarks 35 := by decide +kernel
  have s36 : Valid (listOr 36) := sheet_step 35 hc e35 s35
  have e36 : sheet 36 = row selectMarks 36 := by decide +kernel
  have s37 : Valid (listOr 37) := sheet_step 36 hc e36 s36
  have e37 : sheet 37 = row selectMarks 37 := by decide +kernel
  have s38 : Valid (listOr 38) := sheet_step 37 hc e37 s37
  have e38 : sheet 38 = row selectMarks 38 := by decide +kernel
  have s39 : Valid (listOr 39) := sheet_step 38 hc e38 s38
  have e39 : sheet 39 = row selectMarks 39 := by decide +kernel
  have s40 : Valid (listOr 40) := sheet_step 39 hc e39 s39
  have e40 : sheet 40 = row selectMarks 40 := by decide +kernel
  have s41 : Valid (listOr 41) := sheet_step 40 hc e40 s40
  have e41 : sheet 41 = row selectMarks 41 := by decide +kernel
  have s42 : Valid (listOr 42) := sheet_step 41 hc e41 s41
  have e42 : sheet 42 = row selectMarks 42 := by decide +kernel
  have s43 : Valid (listOr 43) := sheet_step 42 hc e42 s42
  have e43 : sheet 43 = row selectMarks 43 := by decide +kernel
  have s44 : Valid (listOr 44) := sheet_step 43 hc e43 s43
  have e44 : sheet 44 = row selectMarks 44 := by decide +kernel
  have s45 : Valid (listOr 45) := sheet_step 44 hc e44 s44
  have e45 : sheet 45 = row selectMarks 45 := by decide +kernel
  have s46 : Valid (listOr 46) := sheet_step 45 hc e45 s45
  have e46 : sheet 46 = row selectMarks 46 := by decide +kernel
  have s47 : Valid (listOr 47) := sheet_step 46 hc e46 s46
  have e47 : sheet 47 = row selectMarks 47 := by decide +kernel
  have s48 : Valid (listOr 48) := sheet_step 47 hc e47 s47
  have e48 : sheet 48 = row selectMarks 48 := by decide +kernel
  have s49 : Valid (listOr 49) := sheet_step 48 hc e48 s48
  have e49 : sheet 49 = row selectMarks 49 := by decide +kernel
  have s50 : Valid (listOr 50) := sheet_step 49 hc e49 s49
  have e50 : sheet 50 = row selectMarks 50 := by decide +kernel
  have s51 : Valid (listOr 51) := sheet_step 50 hc e50 s50
  have e51 : sheet 51 = row selectMarks 51 := by decide +kernel
  have s52 : Valid (listOr 52) := sheet_step 51 hc e51 s51
  have e52 : sheet 52 = row selectMarks 52 := by decide +kernel
  have s53 : Valid (listOr 53) := sheet_step 52 hc e52 s52
  have e53 : sheet 53 = row selectMarks 53 := by decide +kernel
  have s54 : Valid (listOr 54) := sheet_step 53 hc e53 s53
  have e54 : sheet 54 = row selectMarks 54 := by decide +kernel
  have s55 : Valid (listOr 55) := sheet_step 54 hc e54 s54
  have e55 : sheet 55 = row selectMarks 55 := by decide +kernel
  have s56 : Valid (listOr 56) := sheet_step 55 hc e55 s55
  have e56 : sheet 56 = row selectMarks 56 := by decide +kernel
  have s57 : Valid (listOr 57) := sheet_step 56 hc e56 s56
  have e57 : sheet 57 = row selectMarks 57 := by decide +kernel
  have s58 : Valid (listOr 58) := sheet_step 57 hc e57 s57
  have e58 : sheet 58 = row selectMarks 58 := by decide +kernel
  have s59 : Valid (listOr 59) := sheet_step 58 hc e58 s58
  have e59 : sheet 59 = row selectMarks 59 := by decide +kernel
  have s60 : Valid (listOr 60) := sheet_step 59 hc e59 s59
  have e60 : sheet 60 = row selectMarks 60 := by decide +kernel
  have s61 : Valid (listOr 61) := sheet_step 60 hc e60 s60
  have e61 : sheet 61 = row selectMarks 61 := by decide +kernel
  have s62 : Valid (listOr 62) := sheet_step 61 hc e61 s61
  have e62 : sheet 62 = row selectMarks 62 := by decide +kernel
  have s63 : Valid (listOr 63) := sheet_step 62 hc e62 s62
  have e63 : sheet 63 = row selectMarks 63 := by decide +kernel
  have s64 : Valid (listOr 64) := sheet_step 63 hc e63 s63
  have e64 : sheet 64 = row selectMarks 64 := by decide +kernel
  have s65 : Valid (listOr 65) := sheet_step 64 hc e64 s64
  have e65 : sheet 65 = row selectMarks 65 := by decide +kernel
  have s66 : Valid (listOr 66) := sheet_step 65 hc e65 s65
  have e66 : sheet 66 = row selectMarks 66 := by decide +kernel
  have s67 : Valid (listOr 67) := sheet_step 66 hc e66 s66
  have e67 : sheet 67 = row selectMarks 67 := by decide +kernel
  have s68 : Valid (listOr 68) := sheet_step 67 hc e67 s67
  have e68 : sheet 68 = row selectMarks 68 := by decide +kernel
  have s69 : Valid (listOr 69) := sheet_step 68 hc e68 s68
  have e69 : sheet 69 = row selectMarks 69 := by decide +kernel
  have s70 : Valid (listOr 70) := sheet_step 69 hc e69 s69
  have e70 : sheet 70 = row selectMarks 70 := by decide +kernel
  have s71 : Valid (listOr 71) := sheet_step 70 hc e70 s70
  have e71 : sheet 71 = row selectMarks 71 := by decide +kernel
  have s72 : Valid (listOr 72) := sheet_step 71 hc e71 s71
  have e72 : sheet 72 = row selectMarks 72 := by decide +kernel
  have s73 : Valid (listOr 73) := sheet_step 72 hc e72 s72
  have e73 : sheet 73 = row selectMarks 73 := by decide +kernel
  have s74 : Valid (listOr 74) := sheet_step 73 hc e73 s73
  have e74 : sheet 74 = row selectMarks 74 := by decide +kernel
  have s75 : Valid (listOr 75) := sheet_step 74 hc e74 s74
  have e75 : sheet 75 = row selectMarks 75 := by decide +kernel
  have s76 : Valid (listOr 76) := sheet_step 75 hc e75 s75
  have e76 : sheet 76 = row selectMarks 76 := by decide +kernel
  have s77 : Valid (listOr 77) := sheet_step 76 hc e76 s76
  have e77 : sheet 77 = row selectMarks 77 := by decide +kernel
  have s78 : Valid (listOr 78) := sheet_step 77 hc e77 s77
  have e78 : sheet 78 = row selectMarks 78 := by decide +kernel
  have s79 : Valid (listOr 79) := sheet_step 78 hc e78 s78
  have e79 : sheet 79 = row selectMarks 79 := by decide +kernel
  have s80 : Valid (listOr 80) := sheet_step 79 hc e79 s79
  have e80 : sheet 80 = row selectMarks 80 := by decide +kernel
  have s81 : Valid (listOr 81) := sheet_step 80 hc e80 s80
  have e81 : sheet 81 = row selectMarks 81 := by decide +kernel
  have s82 : Valid (listOr 82) := sheet_step 81 hc e81 s81
  have e82 : sheet 82 = row selectMarks 82 := by decide +kernel
  have s83 : Valid (listOr 83) := sheet_step 82 hc e82 s82
  have e83 : sheet 83 = row selectMarks 83 := by decide +kernel
  have s84 : Valid (listOr 84) := sheet_step 83 hc e83 s83
  have e84 : sheet 84 = row selectMarks 84 := by decide +kernel
  have s85 : Valid (listOr 85) := sheet_step 84 hc e84 s84
  have e85 : sheet 85 = row selectMarks 85 := by decide +kernel
  have s86 : Valid (listOr 86) := sheet_step 85 hc e85 s85
  have e86 : sheet 86 = row selectMarks 86 := by decide +kernel
  have s87 : Valid (listOr 87) := sheet_step 86 hc e86 s86
  have e87 : sheet 87 = row selectMarks 87 := by decide +kernel
  have s88 : Valid (listOr 88) := sheet_step 87 hc e87 s87
  have e88 : sheet 88 = row selectMarks 88 := by decide +kernel
  have s89 : Valid (listOr 89) := sheet_step 88 hc e88 s88
  have e89 : sheet 89 = row selectMarks 89 := by decide +kernel
  have s90 : Valid (listOr 90) := sheet_step 89 hc e89 s89
  have e90 : sheet 90 = row selectMarks 90 := by decide +kernel
  have s91 : Valid (listOr 91) := sheet_step 90 hc e90 s90
  have e91 : sheet 91 = row selectMarks 91 := by decide +kernel
  have s92 : Valid (listOr 92) := sheet_step 91 hc e91 s91
  have e92 : sheet 92 = row selectMarks 92 := by decide +kernel
  have s93 : Valid (listOr 93) := sheet_step 92 hc e92 s92
  have e93 : sheet 93 = row selectMarks 93 := by decide +kernel
  have s94 : Valid (listOr 94) := sheet_step 93 hc e93 s93
  have last : grid = listOr 94 := by decide +kernel
  rw [last]
  exact s94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_windows : Segment 0 116446 := by
  have t0 := empty_window
  have u0 : test grid 0 256 = true := by decide +kernel
  have t256 : Segment 0 256 := step_window 0 256 grid_valid u0 t0
  have u256 : test grid 256 256 = true := by decide +kernel
  have t512 : Segment 0 512 := step_window 256 256 grid_valid u256 t256
  have u512 : test grid 512 256 = true := by decide +kernel
  have t768 : Segment 0 768 := step_window 512 256 grid_valid u512 t512
  have u768 : test grid 768 256 = true := by decide +kernel
  have t1024 : Segment 0 1024 := step_window 768 256 grid_valid u768 t768
  have u1024 : test grid 1024 256 = true := by decide +kernel
  have t1280 : Segment 0 1280 := step_window 1024 256 grid_valid u1024 t1024
  have u1280 : test grid 1280 256 = true := by decide +kernel
  have t1536 : Segment 0 1536 := step_window 1280 256 grid_valid u1280 t1280
  have u1536 : test grid 1536 256 = true := by decide +kernel
  have t1792 : Segment 0 1792 := step_window 1536 256 grid_valid u1536 t1536
  have u1792 : test grid 1792 256 = true := by decide +kernel
  have t2048 : Segment 0 2048 := step_window 1792 256 grid_valid u1792 t1792
  have u2048 : test grid 2048 256 = true := by decide +kernel
  have t2304 : Segment 0 2304 := step_window 2048 256 grid_valid u2048 t2048
  have u2304 : test grid 2304 256 = true := by decide +kernel
  have t2560 : Segment 0 2560 := step_window 2304 256 grid_valid u2304 t2304
  have u2560 : test grid 2560 256 = true := by decide +kernel
  have t2816 : Segment 0 2816 := step_window 2560 256 grid_valid u2560 t2560
  have u2816 : test grid 2816 256 = true := by decide +kernel
  have t3072 : Segment 0 3072 := step_window 2816 256 grid_valid u2816 t2816
  have u3072 : test grid 3072 256 = true := by decide +kernel
  have t3328 : Segment 0 3328 := step_window 3072 256 grid_valid u3072 t3072
  have u3328 : test grid 3328 256 = true := by decide +kernel
  have t3584 : Segment 0 3584 := step_window 3328 256 grid_valid u3328 t3328
  have u3584 : test grid 3584 256 = true := by decide +kernel
  have t3840 : Segment 0 3840 := step_window 3584 256 grid_valid u3584 t3584
  have u3840 : test grid 3840 256 = true := by decide +kernel
  have t4096 : Segment 0 4096 := step_window 3840 256 grid_valid u3840 t3840
  have u4096 : test grid 4096 256 = true := by decide +kernel
  have t4352 : Segment 0 4352 := step_window 4096 256 grid_valid u4096 t4096
  have u4352 : test grid 4352 256 = true := by decide +kernel
  have t4608 : Segment 0 4608 := step_window 4352 256 grid_valid u4352 t4352
  have u4608 : test grid 4608 256 = true := by decide +kernel
  have t4864 : Segment 0 4864 := step_window 4608 256 grid_valid u4608 t4608
  have u4864 : test grid 4864 256 = true := by decide +kernel
  have t5120 : Segment 0 5120 := step_window 4864 256 grid_valid u4864 t4864
  have u5120 : test grid 5120 256 = true := by decide +kernel
  have t5376 : Segment 0 5376 := step_window 5120 256 grid_valid u5120 t5120
  have u5376 : test grid 5376 256 = true := by decide +kernel
  have t5632 : Segment 0 5632 := step_window 5376 256 grid_valid u5376 t5376
  have u5632 : test grid 5632 256 = true := by decide +kernel
  have t5888 : Segment 0 5888 := step_window 5632 256 grid_valid u5632 t5632
  have u5888 : test grid 5888 256 = true := by decide +kernel
  have t6144 : Segment 0 6144 := step_window 5888 256 grid_valid u5888 t5888
  have u6144 : test grid 6144 256 = true := by decide +kernel
  have t6400 : Segment 0 6400 := step_window 6144 256 grid_valid u6144 t6144
  have u6400 : test grid 6400 256 = true := by decide +kernel
  have t6656 : Segment 0 6656 := step_window 6400 256 grid_valid u6400 t6400
  have u6656 : test grid 6656 256 = true := by decide +kernel
  have t6912 : Segment 0 6912 := step_window 6656 256 grid_valid u6656 t6656
  have u6912 : test grid 6912 256 = true := by decide +kernel
  have t7168 : Segment 0 7168 := step_window 6912 256 grid_valid u6912 t6912
  have u7168 : test grid 7168 256 = true := by decide +kernel
  have t7424 : Segment 0 7424 := step_window 7168 256 grid_valid u7168 t7168
  have u7424 : test grid 7424 256 = true := by decide +kernel
  have t7680 : Segment 0 7680 := step_window 7424 256 grid_valid u7424 t7424
  have u7680 : test grid 7680 256 = true := by decide +kernel
  have t7936 : Segment 0 7936 := step_window 7680 256 grid_valid u7680 t7680
  have u7936 : test grid 7936 256 = true := by decide +kernel
  have t8192 : Segment 0 8192 := step_window 7936 256 grid_valid u7936 t7936
  have u8192 : test grid 8192 256 = true := by decide +kernel
  have t8448 : Segment 0 8448 := step_window 8192 256 grid_valid u8192 t8192
  have u8448 : test grid 8448 256 = true := by decide +kernel
  have t8704 : Segment 0 8704 := step_window 8448 256 grid_valid u8448 t8448
  have u8704 : test grid 8704 256 = true := by decide +kernel
  have t8960 : Segment 0 8960 := step_window 8704 256 grid_valid u8704 t8704
  have u8960 : test grid 8960 256 = true := by decide +kernel
  have t9216 : Segment 0 9216 := step_window 8960 256 grid_valid u8960 t8960
  have u9216 : test grid 9216 256 = true := by decide +kernel
  have t9472 : Segment 0 9472 := step_window 9216 256 grid_valid u9216 t9216
  have u9472 : test grid 9472 256 = true := by decide +kernel
  have t9728 : Segment 0 9728 := step_window 9472 256 grid_valid u9472 t9472
  have u9728 : test grid 9728 256 = true := by decide +kernel
  have t9984 : Segment 0 9984 := step_window 9728 256 grid_valid u9728 t9728
  have u9984 : test grid 9984 256 = true := by decide +kernel
  have t10240 : Segment 0 10240 := step_window 9984 256 grid_valid u9984 t9984
  have u10240 : test grid 10240 256 = true := by decide +kernel
  have t10496 : Segment 0 10496 := step_window 10240 256 grid_valid u10240 t10240
  have u10496 : test grid 10496 256 = true := by decide +kernel
  have t10752 : Segment 0 10752 := step_window 10496 256 grid_valid u10496 t10496
  have u10752 : test grid 10752 256 = true := by decide +kernel
  have t11008 : Segment 0 11008 := step_window 10752 256 grid_valid u10752 t10752
  have u11008 : test grid 11008 256 = true := by decide +kernel
  have t11264 : Segment 0 11264 := step_window 11008 256 grid_valid u11008 t11008
  have u11264 : test grid 11264 256 = true := by decide +kernel
  have t11520 : Segment 0 11520 := step_window 11264 256 grid_valid u11264 t11264
  have u11520 : test grid 11520 256 = true := by decide +kernel
  have t11776 : Segment 0 11776 := step_window 11520 256 grid_valid u11520 t11520
  have u11776 : test grid 11776 256 = true := by decide +kernel
  have t12032 : Segment 0 12032 := step_window 11776 256 grid_valid u11776 t11776
  have u12032 : test grid 12032 256 = true := by decide +kernel
  have t12288 : Segment 0 12288 := step_window 12032 256 grid_valid u12032 t12032
  have u12288 : test grid 12288 256 = true := by decide +kernel
  have t12544 : Segment 0 12544 := step_window 12288 256 grid_valid u12288 t12288
  have u12544 : test grid 12544 256 = true := by decide +kernel
  have t12800 : Segment 0 12800 := step_window 12544 256 grid_valid u12544 t12544
  have u12800 : test grid 12800 256 = true := by decide +kernel
  have t13056 : Segment 0 13056 := step_window 12800 256 grid_valid u12800 t12800
  have u13056 : test grid 13056 256 = true := by decide +kernel
  have t13312 : Segment 0 13312 := step_window 13056 256 grid_valid u13056 t13056
  have u13312 : test grid 13312 256 = true := by decide +kernel
  have t13568 : Segment 0 13568 := step_window 13312 256 grid_valid u13312 t13312
  have u13568 : test grid 13568 256 = true := by decide +kernel
  have t13824 : Segment 0 13824 := step_window 13568 256 grid_valid u13568 t13568
  have u13824 : test grid 13824 256 = true := by decide +kernel
  have t14080 : Segment 0 14080 := step_window 13824 256 grid_valid u13824 t13824
  have u14080 : test grid 14080 256 = true := by decide +kernel
  have t14336 : Segment 0 14336 := step_window 14080 256 grid_valid u14080 t14080
  have u14336 : test grid 14336 256 = true := by decide +kernel
  have t14592 : Segment 0 14592 := step_window 14336 256 grid_valid u14336 t14336
  have u14592 : test grid 14592 256 = true := by decide +kernel
  have t14848 : Segment 0 14848 := step_window 14592 256 grid_valid u14592 t14592
  have u14848 : test grid 14848 256 = true := by decide +kernel
  have t15104 : Segment 0 15104 := step_window 14848 256 grid_valid u14848 t14848
  have u15104 : test grid 15104 256 = true := by decide +kernel
  have t15360 : Segment 0 15360 := step_window 15104 256 grid_valid u15104 t15104
  have u15360 : test grid 15360 256 = true := by decide +kernel
  have t15616 : Segment 0 15616 := step_window 15360 256 grid_valid u15360 t15360
  have u15616 : test grid 15616 256 = true := by decide +kernel
  have t15872 : Segment 0 15872 := step_window 15616 256 grid_valid u15616 t15616
  have u15872 : test grid 15872 256 = true := by decide +kernel
  have t16128 : Segment 0 16128 := step_window 15872 256 grid_valid u15872 t15872
  have u16128 : test grid 16128 256 = true := by decide +kernel
  have t16384 : Segment 0 16384 := step_window 16128 256 grid_valid u16128 t16128
  have u16384 : test grid 16384 256 = true := by decide +kernel
  have t16640 : Segment 0 16640 := step_window 16384 256 grid_valid u16384 t16384
  have u16640 : test grid 16640 256 = true := by decide +kernel
  have t16896 : Segment 0 16896 := step_window 16640 256 grid_valid u16640 t16640
  have u16896 : test grid 16896 256 = true := by decide +kernel
  have t17152 : Segment 0 17152 := step_window 16896 256 grid_valid u16896 t16896
  have u17152 : test grid 17152 256 = true := by decide +kernel
  have t17408 : Segment 0 17408 := step_window 17152 256 grid_valid u17152 t17152
  have u17408 : test grid 17408 256 = true := by decide +kernel
  have t17664 : Segment 0 17664 := step_window 17408 256 grid_valid u17408 t17408
  have u17664 : test grid 17664 256 = true := by decide +kernel
  have t17920 : Segment 0 17920 := step_window 17664 256 grid_valid u17664 t17664
  have u17920 : test grid 17920 256 = true := by decide +kernel
  have t18176 : Segment 0 18176 := step_window 17920 256 grid_valid u17920 t17920
  have u18176 : test grid 18176 256 = true := by decide +kernel
  have t18432 : Segment 0 18432 := step_window 18176 256 grid_valid u18176 t18176
  have u18432 : test grid 18432 256 = true := by decide +kernel
  have t18688 : Segment 0 18688 := step_window 18432 256 grid_valid u18432 t18432
  have u18688 : test grid 18688 256 = true := by decide +kernel
  have t18944 : Segment 0 18944 := step_window 18688 256 grid_valid u18688 t18688
  have u18944 : test grid 18944 256 = true := by decide +kernel
  have t19200 : Segment 0 19200 := step_window 18944 256 grid_valid u18944 t18944
  have u19200 : test grid 19200 256 = true := by decide +kernel
  have t19456 : Segment 0 19456 := step_window 19200 256 grid_valid u19200 t19200
  have u19456 : test grid 19456 256 = true := by decide +kernel
  have t19712 : Segment 0 19712 := step_window 19456 256 grid_valid u19456 t19456
  have u19712 : test grid 19712 256 = true := by decide +kernel
  have t19968 : Segment 0 19968 := step_window 19712 256 grid_valid u19712 t19712
  have u19968 : test grid 19968 256 = true := by decide +kernel
  have t20224 : Segment 0 20224 := step_window 19968 256 grid_valid u19968 t19968
  have u20224 : test grid 20224 256 = true := by decide +kernel
  have t20480 : Segment 0 20480 := step_window 20224 256 grid_valid u20224 t20224
  have u20480 : test grid 20480 256 = true := by decide +kernel
  have t20736 : Segment 0 20736 := step_window 20480 256 grid_valid u20480 t20480
  have u20736 : test grid 20736 256 = true := by decide +kernel
  have t20992 : Segment 0 20992 := step_window 20736 256 grid_valid u20736 t20736
  have u20992 : test grid 20992 256 = true := by decide +kernel
  have t21248 : Segment 0 21248 := step_window 20992 256 grid_valid u20992 t20992
  have u21248 : test grid 21248 256 = true := by decide +kernel
  have t21504 : Segment 0 21504 := step_window 21248 256 grid_valid u21248 t21248
  have u21504 : test grid 21504 256 = true := by decide +kernel
  have t21760 : Segment 0 21760 := step_window 21504 256 grid_valid u21504 t21504
  have u21760 : test grid 21760 256 = true := by decide +kernel
  have t22016 : Segment 0 22016 := step_window 21760 256 grid_valid u21760 t21760
  have u22016 : test grid 22016 256 = true := by decide +kernel
  have t22272 : Segment 0 22272 := step_window 22016 256 grid_valid u22016 t22016
  have u22272 : test grid 22272 256 = true := by decide +kernel
  have t22528 : Segment 0 22528 := step_window 22272 256 grid_valid u22272 t22272
  have u22528 : test grid 22528 256 = true := by decide +kernel
  have t22784 : Segment 0 22784 := step_window 22528 256 grid_valid u22528 t22528
  have u22784 : test grid 22784 256 = true := by decide +kernel
  have t23040 : Segment 0 23040 := step_window 22784 256 grid_valid u22784 t22784
  have u23040 : test grid 23040 256 = true := by decide +kernel
  have t23296 : Segment 0 23296 := step_window 23040 256 grid_valid u23040 t23040
  have u23296 : test grid 23296 256 = true := by decide +kernel
  have t23552 : Segment 0 23552 := step_window 23296 256 grid_valid u23296 t23296
  have u23552 : test grid 23552 256 = true := by decide +kernel
  have t23808 : Segment 0 23808 := step_window 23552 256 grid_valid u23552 t23552
  have u23808 : test grid 23808 256 = true := by decide +kernel
  have t24064 : Segment 0 24064 := step_window 23808 256 grid_valid u23808 t23808
  have u24064 : test grid 24064 256 = true := by decide +kernel
  have t24320 : Segment 0 24320 := step_window 24064 256 grid_valid u24064 t24064
  have u24320 : test grid 24320 256 = true := by decide +kernel
  have t24576 : Segment 0 24576 := step_window 24320 256 grid_valid u24320 t24320
  have u24576 : test grid 24576 256 = true := by decide +kernel
  have t24832 : Segment 0 24832 := step_window 24576 256 grid_valid u24576 t24576
  have u24832 : test grid 24832 256 = true := by decide +kernel
  have t25088 : Segment 0 25088 := step_window 24832 256 grid_valid u24832 t24832
  have u25088 : test grid 25088 256 = true := by decide +kernel
  have t25344 : Segment 0 25344 := step_window 25088 256 grid_valid u25088 t25088
  have u25344 : test grid 25344 256 = true := by decide +kernel
  have t25600 : Segment 0 25600 := step_window 25344 256 grid_valid u25344 t25344
  have u25600 : test grid 25600 256 = true := by decide +kernel
  have t25856 : Segment 0 25856 := step_window 25600 256 grid_valid u25600 t25600
  have u25856 : test grid 25856 256 = true := by decide +kernel
  have t26112 : Segment 0 26112 := step_window 25856 256 grid_valid u25856 t25856
  have u26112 : test grid 26112 256 = true := by decide +kernel
  have t26368 : Segment 0 26368 := step_window 26112 256 grid_valid u26112 t26112
  have u26368 : test grid 26368 256 = true := by decide +kernel
  have t26624 : Segment 0 26624 := step_window 26368 256 grid_valid u26368 t26368
  have u26624 : test grid 26624 256 = true := by decide +kernel
  have t26880 : Segment 0 26880 := step_window 26624 256 grid_valid u26624 t26624
  have u26880 : test grid 26880 256 = true := by decide +kernel
  have t27136 : Segment 0 27136 := step_window 26880 256 grid_valid u26880 t26880
  have u27136 : test grid 27136 256 = true := by decide +kernel
  have t27392 : Segment 0 27392 := step_window 27136 256 grid_valid u27136 t27136
  have u27392 : test grid 27392 256 = true := by decide +kernel
  have t27648 : Segment 0 27648 := step_window 27392 256 grid_valid u27392 t27392
  have u27648 : test grid 27648 256 = true := by decide +kernel
  have t27904 : Segment 0 27904 := step_window 27648 256 grid_valid u27648 t27648
  have u27904 : test grid 27904 256 = true := by decide +kernel
  have t28160 : Segment 0 28160 := step_window 27904 256 grid_valid u27904 t27904
  have u28160 : test grid 28160 256 = true := by decide +kernel
  have t28416 : Segment 0 28416 := step_window 28160 256 grid_valid u28160 t28160
  have u28416 : test grid 28416 256 = true := by decide +kernel
  have t28672 : Segment 0 28672 := step_window 28416 256 grid_valid u28416 t28416
  have u28672 : test grid 28672 256 = true := by decide +kernel
  have t28928 : Segment 0 28928 := step_window 28672 256 grid_valid u28672 t28672
  have u28928 : test grid 28928 256 = true := by decide +kernel
  have t29184 : Segment 0 29184 := step_window 28928 256 grid_valid u28928 t28928
  have u29184 : test grid 29184 256 = true := by decide +kernel
  have t29440 : Segment 0 29440 := step_window 29184 256 grid_valid u29184 t29184
  have u29440 : test grid 29440 256 = true := by decide +kernel
  have t29696 : Segment 0 29696 := step_window 29440 256 grid_valid u29440 t29440
  have u29696 : test grid 29696 256 = true := by decide +kernel
  have t29952 : Segment 0 29952 := step_window 29696 256 grid_valid u29696 t29696
  have u29952 : test grid 29952 256 = true := by decide +kernel
  have t30208 : Segment 0 30208 := step_window 29952 256 grid_valid u29952 t29952
  have u30208 : test grid 30208 256 = true := by decide +kernel
  have t30464 : Segment 0 30464 := step_window 30208 256 grid_valid u30208 t30208
  have u30464 : test grid 30464 256 = true := by decide +kernel
  have t30720 : Segment 0 30720 := step_window 30464 256 grid_valid u30464 t30464
  have u30720 : test grid 30720 256 = true := by decide +kernel
  have t30976 : Segment 0 30976 := step_window 30720 256 grid_valid u30720 t30720
  have u30976 : test grid 30976 256 = true := by decide +kernel
  have t31232 : Segment 0 31232 := step_window 30976 256 grid_valid u30976 t30976
  have u31232 : test grid 31232 256 = true := by decide +kernel
  have t31488 : Segment 0 31488 := step_window 31232 256 grid_valid u31232 t31232
  have u31488 : test grid 31488 256 = true := by decide +kernel
  have t31744 : Segment 0 31744 := step_window 31488 256 grid_valid u31488 t31488
  have u31744 : test grid 31744 256 = true := by decide +kernel
  have t32000 : Segment 0 32000 := step_window 31744 256 grid_valid u31744 t31744
  have u32000 : test grid 32000 256 = true := by decide +kernel
  have t32256 : Segment 0 32256 := step_window 32000 256 grid_valid u32000 t32000
  have u32256 : test grid 32256 256 = true := by decide +kernel
  have t32512 : Segment 0 32512 := step_window 32256 256 grid_valid u32256 t32256
  have u32512 : test grid 32512 256 = true := by decide +kernel
  have t32768 : Segment 0 32768 := step_window 32512 256 grid_valid u32512 t32512
  have u32768 : test grid 32768 256 = true := by decide +kernel
  have t33024 : Segment 0 33024 := step_window 32768 256 grid_valid u32768 t32768
  have u33024 : test grid 33024 256 = true := by decide +kernel
  have t33280 : Segment 0 33280 := step_window 33024 256 grid_valid u33024 t33024
  have u33280 : test grid 33280 256 = true := by decide +kernel
  have t33536 : Segment 0 33536 := step_window 33280 256 grid_valid u33280 t33280
  have u33536 : test grid 33536 256 = true := by decide +kernel
  have t33792 : Segment 0 33792 := step_window 33536 256 grid_valid u33536 t33536
  have u33792 : test grid 33792 256 = true := by decide +kernel
  have t34048 : Segment 0 34048 := step_window 33792 256 grid_valid u33792 t33792
  have u34048 : test grid 34048 256 = true := by decide +kernel
  have t34304 : Segment 0 34304 := step_window 34048 256 grid_valid u34048 t34048
  have u34304 : test grid 34304 256 = true := by decide +kernel
  have t34560 : Segment 0 34560 := step_window 34304 256 grid_valid u34304 t34304
  have u34560 : test grid 34560 256 = true := by decide +kernel
  have t34816 : Segment 0 34816 := step_window 34560 256 grid_valid u34560 t34560
  have u34816 : test grid 34816 256 = true := by decide +kernel
  have t35072 : Segment 0 35072 := step_window 34816 256 grid_valid u34816 t34816
  have u35072 : test grid 35072 256 = true := by decide +kernel
  have t35328 : Segment 0 35328 := step_window 35072 256 grid_valid u35072 t35072
  have u35328 : test grid 35328 256 = true := by decide +kernel
  have t35584 : Segment 0 35584 := step_window 35328 256 grid_valid u35328 t35328
  have u35584 : test grid 35584 256 = true := by decide +kernel
  have t35840 : Segment 0 35840 := step_window 35584 256 grid_valid u35584 t35584
  have u35840 : test grid 35840 256 = true := by decide +kernel
  have t36096 : Segment 0 36096 := step_window 35840 256 grid_valid u35840 t35840
  have u36096 : test grid 36096 256 = true := by decide +kernel
  have t36352 : Segment 0 36352 := step_window 36096 256 grid_valid u36096 t36096
  have u36352 : test grid 36352 256 = true := by decide +kernel
  have t36608 : Segment 0 36608 := step_window 36352 256 grid_valid u36352 t36352
  have u36608 : test grid 36608 256 = true := by decide +kernel
  have t36864 : Segment 0 36864 := step_window 36608 256 grid_valid u36608 t36608
  have u36864 : test grid 36864 256 = true := by decide +kernel
  have t37120 : Segment 0 37120 := step_window 36864 256 grid_valid u36864 t36864
  have u37120 : test grid 37120 256 = true := by decide +kernel
  have t37376 : Segment 0 37376 := step_window 37120 256 grid_valid u37120 t37120
  have u37376 : test grid 37376 256 = true := by decide +kernel
  have t37632 : Segment 0 37632 := step_window 37376 256 grid_valid u37376 t37376
  have u37632 : test grid 37632 256 = true := by decide +kernel
  have t37888 : Segment 0 37888 := step_window 37632 256 grid_valid u37632 t37632
  have u37888 : test grid 37888 256 = true := by decide +kernel
  have t38144 : Segment 0 38144 := step_window 37888 256 grid_valid u37888 t37888
  have u38144 : test grid 38144 256 = true := by decide +kernel
  have t38400 : Segment 0 38400 := step_window 38144 256 grid_valid u38144 t38144
  have u38400 : test grid 38400 256 = true := by decide +kernel
  have t38656 : Segment 0 38656 := step_window 38400 256 grid_valid u38400 t38400
  have u38656 : test grid 38656 256 = true := by decide +kernel
  have t38912 : Segment 0 38912 := step_window 38656 256 grid_valid u38656 t38656
  have u38912 : test grid 38912 256 = true := by decide +kernel
  have t39168 : Segment 0 39168 := step_window 38912 256 grid_valid u38912 t38912
  have u39168 : test grid 39168 256 = true := by decide +kernel
  have t39424 : Segment 0 39424 := step_window 39168 256 grid_valid u39168 t39168
  have u39424 : test grid 39424 256 = true := by decide +kernel
  have t39680 : Segment 0 39680 := step_window 39424 256 grid_valid u39424 t39424
  have u39680 : test grid 39680 256 = true := by decide +kernel
  have t39936 : Segment 0 39936 := step_window 39680 256 grid_valid u39680 t39680
  have u39936 : test grid 39936 256 = true := by decide +kernel
  have t40192 : Segment 0 40192 := step_window 39936 256 grid_valid u39936 t39936
  have u40192 : test grid 40192 256 = true := by decide +kernel
  have t40448 : Segment 0 40448 := step_window 40192 256 grid_valid u40192 t40192
  have u40448 : test grid 40448 256 = true := by decide +kernel
  have t40704 : Segment 0 40704 := step_window 40448 256 grid_valid u40448 t40448
  have u40704 : test grid 40704 256 = true := by decide +kernel
  have t40960 : Segment 0 40960 := step_window 40704 256 grid_valid u40704 t40704
  have u40960 : test grid 40960 256 = true := by decide +kernel
  have t41216 : Segment 0 41216 := step_window 40960 256 grid_valid u40960 t40960
  have u41216 : test grid 41216 256 = true := by decide +kernel
  have t41472 : Segment 0 41472 := step_window 41216 256 grid_valid u41216 t41216
  have u41472 : test grid 41472 256 = true := by decide +kernel
  have t41728 : Segment 0 41728 := step_window 41472 256 grid_valid u41472 t41472
  have u41728 : test grid 41728 256 = true := by decide +kernel
  have t41984 : Segment 0 41984 := step_window 41728 256 grid_valid u41728 t41728
  have u41984 : test grid 41984 256 = true := by decide +kernel
  have t42240 : Segment 0 42240 := step_window 41984 256 grid_valid u41984 t41984
  have u42240 : test grid 42240 256 = true := by decide +kernel
  have t42496 : Segment 0 42496 := step_window 42240 256 grid_valid u42240 t42240
  have u42496 : test grid 42496 256 = true := by decide +kernel
  have t42752 : Segment 0 42752 := step_window 42496 256 grid_valid u42496 t42496
  have u42752 : test grid 42752 256 = true := by decide +kernel
  have t43008 : Segment 0 43008 := step_window 42752 256 grid_valid u42752 t42752
  have u43008 : test grid 43008 256 = true := by decide +kernel
  have t43264 : Segment 0 43264 := step_window 43008 256 grid_valid u43008 t43008
  have u43264 : test grid 43264 256 = true := by decide +kernel
  have t43520 : Segment 0 43520 := step_window 43264 256 grid_valid u43264 t43264
  have u43520 : test grid 43520 256 = true := by decide +kernel
  have t43776 : Segment 0 43776 := step_window 43520 256 grid_valid u43520 t43520
  have u43776 : test grid 43776 256 = true := by decide +kernel
  have t44032 : Segment 0 44032 := step_window 43776 256 grid_valid u43776 t43776
  have u44032 : test grid 44032 256 = true := by decide +kernel
  have t44288 : Segment 0 44288 := step_window 44032 256 grid_valid u44032 t44032
  have u44288 : test grid 44288 256 = true := by decide +kernel
  have t44544 : Segment 0 44544 := step_window 44288 256 grid_valid u44288 t44288
  have u44544 : test grid 44544 256 = true := by decide +kernel
  have t44800 : Segment 0 44800 := step_window 44544 256 grid_valid u44544 t44544
  have u44800 : test grid 44800 256 = true := by decide +kernel
  have t45056 : Segment 0 45056 := step_window 44800 256 grid_valid u44800 t44800
  have u45056 : test grid 45056 256 = true := by decide +kernel
  have t45312 : Segment 0 45312 := step_window 45056 256 grid_valid u45056 t45056
  have u45312 : test grid 45312 256 = true := by decide +kernel
  have t45568 : Segment 0 45568 := step_window 45312 256 grid_valid u45312 t45312
  have u45568 : test grid 45568 256 = true := by decide +kernel
  have t45824 : Segment 0 45824 := step_window 45568 256 grid_valid u45568 t45568
  have u45824 : test grid 45824 256 = true := by decide +kernel
  have t46080 : Segment 0 46080 := step_window 45824 256 grid_valid u45824 t45824
  have u46080 : test grid 46080 256 = true := by decide +kernel
  have t46336 : Segment 0 46336 := step_window 46080 256 grid_valid u46080 t46080
  have u46336 : test grid 46336 256 = true := by decide +kernel
  have t46592 : Segment 0 46592 := step_window 46336 256 grid_valid u46336 t46336
  have u46592 : test grid 46592 256 = true := by decide +kernel
  have t46848 : Segment 0 46848 := step_window 46592 256 grid_valid u46592 t46592
  have u46848 : test grid 46848 256 = true := by decide +kernel
  have t47104 : Segment 0 47104 := step_window 46848 256 grid_valid u46848 t46848
  have u47104 : test grid 47104 256 = true := by decide +kernel
  have t47360 : Segment 0 47360 := step_window 47104 256 grid_valid u47104 t47104
  have u47360 : test grid 47360 256 = true := by decide +kernel
  have t47616 : Segment 0 47616 := step_window 47360 256 grid_valid u47360 t47360
  have u47616 : test grid 47616 256 = true := by decide +kernel
  have t47872 : Segment 0 47872 := step_window 47616 256 grid_valid u47616 t47616
  have u47872 : test grid 47872 256 = true := by decide +kernel
  have t48128 : Segment 0 48128 := step_window 47872 256 grid_valid u47872 t47872
  have u48128 : test grid 48128 256 = true := by decide +kernel
  have t48384 : Segment 0 48384 := step_window 48128 256 grid_valid u48128 t48128
  have u48384 : test grid 48384 256 = true := by decide +kernel
  have t48640 : Segment 0 48640 := step_window 48384 256 grid_valid u48384 t48384
  have u48640 : test grid 48640 256 = true := by decide +kernel
  have t48896 : Segment 0 48896 := step_window 48640 256 grid_valid u48640 t48640
  have u48896 : test grid 48896 256 = true := by decide +kernel
  have t49152 : Segment 0 49152 := step_window 48896 256 grid_valid u48896 t48896
  have u49152 : test grid 49152 256 = true := by decide +kernel
  have t49408 : Segment 0 49408 := step_window 49152 256 grid_valid u49152 t49152
  have u49408 : test grid 49408 256 = true := by decide +kernel
  have t49664 : Segment 0 49664 := step_window 49408 256 grid_valid u49408 t49408
  have u49664 : test grid 49664 256 = true := by decide +kernel
  have t49920 : Segment 0 49920 := step_window 49664 256 grid_valid u49664 t49664
  have u49920 : test grid 49920 256 = true := by decide +kernel
  have t50176 : Segment 0 50176 := step_window 49920 256 grid_valid u49920 t49920
  have u50176 : test grid 50176 256 = true := by decide +kernel
  have t50432 : Segment 0 50432 := step_window 50176 256 grid_valid u50176 t50176
  have u50432 : test grid 50432 256 = true := by decide +kernel
  have t50688 : Segment 0 50688 := step_window 50432 256 grid_valid u50432 t50432
  have u50688 : test grid 50688 256 = true := by decide +kernel
  have t50944 : Segment 0 50944 := step_window 50688 256 grid_valid u50688 t50688
  have u50944 : test grid 50944 256 = true := by decide +kernel
  have t51200 : Segment 0 51200 := step_window 50944 256 grid_valid u50944 t50944
  have u51200 : test grid 51200 256 = true := by decide +kernel
  have t51456 : Segment 0 51456 := step_window 51200 256 grid_valid u51200 t51200
  have u51456 : test grid 51456 256 = true := by decide +kernel
  have t51712 : Segment 0 51712 := step_window 51456 256 grid_valid u51456 t51456
  have u51712 : test grid 51712 256 = true := by decide +kernel
  have t51968 : Segment 0 51968 := step_window 51712 256 grid_valid u51712 t51712
  have u51968 : test grid 51968 256 = true := by decide +kernel
  have t52224 : Segment 0 52224 := step_window 51968 256 grid_valid u51968 t51968
  have u52224 : test grid 52224 256 = true := by decide +kernel
  have t52480 : Segment 0 52480 := step_window 52224 256 grid_valid u52224 t52224
  have u52480 : test grid 52480 256 = true := by decide +kernel
  have t52736 : Segment 0 52736 := step_window 52480 256 grid_valid u52480 t52480
  have u52736 : test grid 52736 256 = true := by decide +kernel
  have t52992 : Segment 0 52992 := step_window 52736 256 grid_valid u52736 t52736
  have u52992 : test grid 52992 256 = true := by decide +kernel
  have t53248 : Segment 0 53248 := step_window 52992 256 grid_valid u52992 t52992
  have u53248 : test grid 53248 256 = true := by decide +kernel
  have t53504 : Segment 0 53504 := step_window 53248 256 grid_valid u53248 t53248
  have u53504 : test grid 53504 256 = true := by decide +kernel
  have t53760 : Segment 0 53760 := step_window 53504 256 grid_valid u53504 t53504
  have u53760 : test grid 53760 256 = true := by decide +kernel
  have t54016 : Segment 0 54016 := step_window 53760 256 grid_valid u53760 t53760
  have u54016 : test grid 54016 256 = true := by decide +kernel
  have t54272 : Segment 0 54272 := step_window 54016 256 grid_valid u54016 t54016
  have u54272 : test grid 54272 256 = true := by decide +kernel
  have t54528 : Segment 0 54528 := step_window 54272 256 grid_valid u54272 t54272
  have u54528 : test grid 54528 256 = true := by decide +kernel
  have t54784 : Segment 0 54784 := step_window 54528 256 grid_valid u54528 t54528
  have u54784 : test grid 54784 256 = true := by decide +kernel
  have t55040 : Segment 0 55040 := step_window 54784 256 grid_valid u54784 t54784
  have u55040 : test grid 55040 256 = true := by decide +kernel
  have t55296 : Segment 0 55296 := step_window 55040 256 grid_valid u55040 t55040
  have u55296 : test grid 55296 256 = true := by decide +kernel
  have t55552 : Segment 0 55552 := step_window 55296 256 grid_valid u55296 t55296
  have u55552 : test grid 55552 256 = true := by decide +kernel
  have t55808 : Segment 0 55808 := step_window 55552 256 grid_valid u55552 t55552
  have u55808 : test grid 55808 256 = true := by decide +kernel
  have t56064 : Segment 0 56064 := step_window 55808 256 grid_valid u55808 t55808
  have u56064 : test grid 56064 256 = true := by decide +kernel
  have t56320 : Segment 0 56320 := step_window 56064 256 grid_valid u56064 t56064
  have u56320 : test grid 56320 256 = true := by decide +kernel
  have t56576 : Segment 0 56576 := step_window 56320 256 grid_valid u56320 t56320
  have u56576 : test grid 56576 256 = true := by decide +kernel
  have t56832 : Segment 0 56832 := step_window 56576 256 grid_valid u56576 t56576
  have u56832 : test grid 56832 256 = true := by decide +kernel
  have t57088 : Segment 0 57088 := step_window 56832 256 grid_valid u56832 t56832
  have u57088 : test grid 57088 256 = true := by decide +kernel
  have t57344 : Segment 0 57344 := step_window 57088 256 grid_valid u57088 t57088
  have u57344 : test grid 57344 256 = true := by decide +kernel
  have t57600 : Segment 0 57600 := step_window 57344 256 grid_valid u57344 t57344
  have u57600 : test grid 57600 256 = true := by decide +kernel
  have t57856 : Segment 0 57856 := step_window 57600 256 grid_valid u57600 t57600
  have u57856 : test grid 57856 256 = true := by decide +kernel
  have t58112 : Segment 0 58112 := step_window 57856 256 grid_valid u57856 t57856
  have u58112 : test grid 58112 256 = true := by decide +kernel
  have t58368 : Segment 0 58368 := step_window 58112 256 grid_valid u58112 t58112
  have u58368 : test grid 58368 256 = true := by decide +kernel
  have t58624 : Segment 0 58624 := step_window 58368 256 grid_valid u58368 t58368
  have u58624 : test grid 58624 256 = true := by decide +kernel
  have t58880 : Segment 0 58880 := step_window 58624 256 grid_valid u58624 t58624
  have u58880 : test grid 58880 256 = true := by decide +kernel
  have t59136 : Segment 0 59136 := step_window 58880 256 grid_valid u58880 t58880
  have u59136 : test grid 59136 256 = true := by decide +kernel
  have t59392 : Segment 0 59392 := step_window 59136 256 grid_valid u59136 t59136
  have u59392 : test grid 59392 256 = true := by decide +kernel
  have t59648 : Segment 0 59648 := step_window 59392 256 grid_valid u59392 t59392
  have u59648 : test grid 59648 256 = true := by decide +kernel
  have t59904 : Segment 0 59904 := step_window 59648 256 grid_valid u59648 t59648
  have u59904 : test grid 59904 256 = true := by decide +kernel
  have t60160 : Segment 0 60160 := step_window 59904 256 grid_valid u59904 t59904
  have u60160 : test grid 60160 256 = true := by decide +kernel
  have t60416 : Segment 0 60416 := step_window 60160 256 grid_valid u60160 t60160
  have u60416 : test grid 60416 256 = true := by decide +kernel
  have t60672 : Segment 0 60672 := step_window 60416 256 grid_valid u60416 t60416
  have u60672 : test grid 60672 256 = true := by decide +kernel
  have t60928 : Segment 0 60928 := step_window 60672 256 grid_valid u60672 t60672
  have u60928 : test grid 60928 256 = true := by decide +kernel
  have t61184 : Segment 0 61184 := step_window 60928 256 grid_valid u60928 t60928
  have u61184 : test grid 61184 256 = true := by decide +kernel
  have t61440 : Segment 0 61440 := step_window 61184 256 grid_valid u61184 t61184
  have u61440 : test grid 61440 256 = true := by decide +kernel
  have t61696 : Segment 0 61696 := step_window 61440 256 grid_valid u61440 t61440
  have u61696 : test grid 61696 256 = true := by decide +kernel
  have t61952 : Segment 0 61952 := step_window 61696 256 grid_valid u61696 t61696
  have u61952 : test grid 61952 256 = true := by decide +kernel
  have t62208 : Segment 0 62208 := step_window 61952 256 grid_valid u61952 t61952
  have u62208 : test grid 62208 256 = true := by decide +kernel
  have t62464 : Segment 0 62464 := step_window 62208 256 grid_valid u62208 t62208
  have u62464 : test grid 62464 256 = true := by decide +kernel
  have t62720 : Segment 0 62720 := step_window 62464 256 grid_valid u62464 t62464
  have u62720 : test grid 62720 256 = true := by decide +kernel
  have t62976 : Segment 0 62976 := step_window 62720 256 grid_valid u62720 t62720
  have u62976 : test grid 62976 256 = true := by decide +kernel
  have t63232 : Segment 0 63232 := step_window 62976 256 grid_valid u62976 t62976
  have u63232 : test grid 63232 256 = true := by decide +kernel
  have t63488 : Segment 0 63488 := step_window 63232 256 grid_valid u63232 t63232
  have u63488 : test grid 63488 256 = true := by decide +kernel
  have t63744 : Segment 0 63744 := step_window 63488 256 grid_valid u63488 t63488
  have u63744 : test grid 63744 256 = true := by decide +kernel
  have t64000 : Segment 0 64000 := step_window 63744 256 grid_valid u63744 t63744
  have u64000 : test grid 64000 256 = true := by decide +kernel
  have t64256 : Segment 0 64256 := step_window 64000 256 grid_valid u64000 t64000
  have u64256 : test grid 64256 256 = true := by decide +kernel
  have t64512 : Segment 0 64512 := step_window 64256 256 grid_valid u64256 t64256
  have u64512 : test grid 64512 256 = true := by decide +kernel
  have t64768 : Segment 0 64768 := step_window 64512 256 grid_valid u64512 t64512
  have u64768 : test grid 64768 256 = true := by decide +kernel
  have t65024 : Segment 0 65024 := step_window 64768 256 grid_valid u64768 t64768
  have u65024 : test grid 65024 256 = true := by decide +kernel
  have t65280 : Segment 0 65280 := step_window 65024 256 grid_valid u65024 t65024
  have u65280 : test grid 65280 256 = true := by decide +kernel
  have t65536 : Segment 0 65536 := step_window 65280 256 grid_valid u65280 t65280
  have u65536 : test grid 65536 256 = true := by decide +kernel
  have t65792 : Segment 0 65792 := step_window 65536 256 grid_valid u65536 t65536
  have u65792 : test grid 65792 256 = true := by decide +kernel
  have t66048 : Segment 0 66048 := step_window 65792 256 grid_valid u65792 t65792
  have u66048 : test grid 66048 256 = true := by decide +kernel
  have t66304 : Segment 0 66304 := step_window 66048 256 grid_valid u66048 t66048
  have u66304 : test grid 66304 256 = true := by decide +kernel
  have t66560 : Segment 0 66560 := step_window 66304 256 grid_valid u66304 t66304
  have u66560 : test grid 66560 256 = true := by decide +kernel
  have t66816 : Segment 0 66816 := step_window 66560 256 grid_valid u66560 t66560
  have u66816 : test grid 66816 256 = true := by decide +kernel
  have t67072 : Segment 0 67072 := step_window 66816 256 grid_valid u66816 t66816
  have u67072 : test grid 67072 256 = true := by decide +kernel
  have t67328 : Segment 0 67328 := step_window 67072 256 grid_valid u67072 t67072
  have u67328 : test grid 67328 256 = true := by decide +kernel
  have t67584 : Segment 0 67584 := step_window 67328 256 grid_valid u67328 t67328
  have u67584 : test grid 67584 256 = true := by decide +kernel
  have t67840 : Segment 0 67840 := step_window 67584 256 grid_valid u67584 t67584
  have u67840 : test grid 67840 256 = true := by decide +kernel
  have t68096 : Segment 0 68096 := step_window 67840 256 grid_valid u67840 t67840
  have u68096 : test grid 68096 256 = true := by decide +kernel
  have t68352 : Segment 0 68352 := step_window 68096 256 grid_valid u68096 t68096
  have u68352 : test grid 68352 256 = true := by decide +kernel
  have t68608 : Segment 0 68608 := step_window 68352 256 grid_valid u68352 t68352
  have u68608 : test grid 68608 256 = true := by decide +kernel
  have t68864 : Segment 0 68864 := step_window 68608 256 grid_valid u68608 t68608
  have u68864 : test grid 68864 256 = true := by decide +kernel
  have t69120 : Segment 0 69120 := step_window 68864 256 grid_valid u68864 t68864
  have u69120 : test grid 69120 256 = true := by decide +kernel
  have t69376 : Segment 0 69376 := step_window 69120 256 grid_valid u69120 t69120
  have u69376 : test grid 69376 256 = true := by decide +kernel
  have t69632 : Segment 0 69632 := step_window 69376 256 grid_valid u69376 t69376
  have u69632 : test grid 69632 256 = true := by decide +kernel
  have t69888 : Segment 0 69888 := step_window 69632 256 grid_valid u69632 t69632
  have u69888 : test grid 69888 256 = true := by decide +kernel
  have t70144 : Segment 0 70144 := step_window 69888 256 grid_valid u69888 t69888
  have u70144 : test grid 70144 256 = true := by decide +kernel
  have t70400 : Segment 0 70400 := step_window 70144 256 grid_valid u70144 t70144
  have u70400 : test grid 70400 256 = true := by decide +kernel
  have t70656 : Segment 0 70656 := step_window 70400 256 grid_valid u70400 t70400
  have u70656 : test grid 70656 256 = true := by decide +kernel
  have t70912 : Segment 0 70912 := step_window 70656 256 grid_valid u70656 t70656
  have u70912 : test grid 70912 256 = true := by decide +kernel
  have t71168 : Segment 0 71168 := step_window 70912 256 grid_valid u70912 t70912
  have u71168 : test grid 71168 256 = true := by decide +kernel
  have t71424 : Segment 0 71424 := step_window 71168 256 grid_valid u71168 t71168
  have u71424 : test grid 71424 256 = true := by decide +kernel
  have t71680 : Segment 0 71680 := step_window 71424 256 grid_valid u71424 t71424
  have u71680 : test grid 71680 256 = true := by decide +kernel
  have t71936 : Segment 0 71936 := step_window 71680 256 grid_valid u71680 t71680
  have u71936 : test grid 71936 256 = true := by decide +kernel
  have t72192 : Segment 0 72192 := step_window 71936 256 grid_valid u71936 t71936
  have u72192 : test grid 72192 256 = true := by decide +kernel
  have t72448 : Segment 0 72448 := step_window 72192 256 grid_valid u72192 t72192
  have u72448 : test grid 72448 256 = true := by decide +kernel
  have t72704 : Segment 0 72704 := step_window 72448 256 grid_valid u72448 t72448
  have u72704 : test grid 72704 256 = true := by decide +kernel
  have t72960 : Segment 0 72960 := step_window 72704 256 grid_valid u72704 t72704
  have u72960 : test grid 72960 256 = true := by decide +kernel
  have t73216 : Segment 0 73216 := step_window 72960 256 grid_valid u72960 t72960
  have u73216 : test grid 73216 256 = true := by decide +kernel
  have t73472 : Segment 0 73472 := step_window 73216 256 grid_valid u73216 t73216
  have u73472 : test grid 73472 256 = true := by decide +kernel
  have t73728 : Segment 0 73728 := step_window 73472 256 grid_valid u73472 t73472
  have u73728 : test grid 73728 256 = true := by decide +kernel
  have t73984 : Segment 0 73984 := step_window 73728 256 grid_valid u73728 t73728
  have u73984 : test grid 73984 256 = true := by decide +kernel
  have t74240 : Segment 0 74240 := step_window 73984 256 grid_valid u73984 t73984
  have u74240 : test grid 74240 256 = true := by decide +kernel
  have t74496 : Segment 0 74496 := step_window 74240 256 grid_valid u74240 t74240
  have u74496 : test grid 74496 256 = true := by decide +kernel
  have t74752 : Segment 0 74752 := step_window 74496 256 grid_valid u74496 t74496
  have u74752 : test grid 74752 256 = true := by decide +kernel
  have t75008 : Segment 0 75008 := step_window 74752 256 grid_valid u74752 t74752
  have u75008 : test grid 75008 256 = true := by decide +kernel
  have t75264 : Segment 0 75264 := step_window 75008 256 grid_valid u75008 t75008
  have u75264 : test grid 75264 256 = true := by decide +kernel
  have t75520 : Segment 0 75520 := step_window 75264 256 grid_valid u75264 t75264
  have u75520 : test grid 75520 256 = true := by decide +kernel
  have t75776 : Segment 0 75776 := step_window 75520 256 grid_valid u75520 t75520
  have u75776 : test grid 75776 256 = true := by decide +kernel
  have t76032 : Segment 0 76032 := step_window 75776 256 grid_valid u75776 t75776
  have u76032 : test grid 76032 256 = true := by decide +kernel
  have t76288 : Segment 0 76288 := step_window 76032 256 grid_valid u76032 t76032
  have u76288 : test grid 76288 256 = true := by decide +kernel
  have t76544 : Segment 0 76544 := step_window 76288 256 grid_valid u76288 t76288
  have u76544 : test grid 76544 256 = true := by decide +kernel
  have t76800 : Segment 0 76800 := step_window 76544 256 grid_valid u76544 t76544
  have u76800 : test grid 76800 256 = true := by decide +kernel
  have t77056 : Segment 0 77056 := step_window 76800 256 grid_valid u76800 t76800
  have u77056 : test grid 77056 256 = true := by decide +kernel
  have t77312 : Segment 0 77312 := step_window 77056 256 grid_valid u77056 t77056
  have u77312 : test grid 77312 256 = true := by decide +kernel
  have t77568 : Segment 0 77568 := step_window 77312 256 grid_valid u77312 t77312
  have u77568 : test grid 77568 256 = true := by decide +kernel
  have t77824 : Segment 0 77824 := step_window 77568 256 grid_valid u77568 t77568
  have u77824 : test grid 77824 256 = true := by decide +kernel
  have t78080 : Segment 0 78080 := step_window 77824 256 grid_valid u77824 t77824
  have u78080 : test grid 78080 256 = true := by decide +kernel
  have t78336 : Segment 0 78336 := step_window 78080 256 grid_valid u78080 t78080
  have u78336 : test grid 78336 256 = true := by decide +kernel
  have t78592 : Segment 0 78592 := step_window 78336 256 grid_valid u78336 t78336
  have u78592 : test grid 78592 256 = true := by decide +kernel
  have t78848 : Segment 0 78848 := step_window 78592 256 grid_valid u78592 t78592
  have u78848 : test grid 78848 256 = true := by decide +kernel
  have t79104 : Segment 0 79104 := step_window 78848 256 grid_valid u78848 t78848
  have u79104 : test grid 79104 256 = true := by decide +kernel
  have t79360 : Segment 0 79360 := step_window 79104 256 grid_valid u79104 t79104
  have u79360 : test grid 79360 256 = true := by decide +kernel
  have t79616 : Segment 0 79616 := step_window 79360 256 grid_valid u79360 t79360
  have u79616 : test grid 79616 256 = true := by decide +kernel
  have t79872 : Segment 0 79872 := step_window 79616 256 grid_valid u79616 t79616
  have u79872 : test grid 79872 256 = true := by decide +kernel
  have t80128 : Segment 0 80128 := step_window 79872 256 grid_valid u79872 t79872
  have u80128 : test grid 80128 256 = true := by decide +kernel
  have t80384 : Segment 0 80384 := step_window 80128 256 grid_valid u80128 t80128
  have u80384 : test grid 80384 256 = true := by decide +kernel
  have t80640 : Segment 0 80640 := step_window 80384 256 grid_valid u80384 t80384
  have u80640 : test grid 80640 256 = true := by decide +kernel
  have t80896 : Segment 0 80896 := step_window 80640 256 grid_valid u80640 t80640
  have u80896 : test grid 80896 256 = true := by decide +kernel
  have t81152 : Segment 0 81152 := step_window 80896 256 grid_valid u80896 t80896
  have u81152 : test grid 81152 256 = true := by decide +kernel
  have t81408 : Segment 0 81408 := step_window 81152 256 grid_valid u81152 t81152
  have u81408 : test grid 81408 256 = true := by decide +kernel
  have t81664 : Segment 0 81664 := step_window 81408 256 grid_valid u81408 t81408
  have u81664 : test grid 81664 256 = true := by decide +kernel
  have t81920 : Segment 0 81920 := step_window 81664 256 grid_valid u81664 t81664
  have u81920 : test grid 81920 256 = true := by decide +kernel
  have t82176 : Segment 0 82176 := step_window 81920 256 grid_valid u81920 t81920
  have u82176 : test grid 82176 256 = true := by decide +kernel
  have t82432 : Segment 0 82432 := step_window 82176 256 grid_valid u82176 t82176
  have u82432 : test grid 82432 256 = true := by decide +kernel
  have t82688 : Segment 0 82688 := step_window 82432 256 grid_valid u82432 t82432
  have u82688 : test grid 82688 256 = true := by decide +kernel
  have t82944 : Segment 0 82944 := step_window 82688 256 grid_valid u82688 t82688
  have u82944 : test grid 82944 256 = true := by decide +kernel
  have t83200 : Segment 0 83200 := step_window 82944 256 grid_valid u82944 t82944
  have u83200 : test grid 83200 256 = true := by decide +kernel
  have t83456 : Segment 0 83456 := step_window 83200 256 grid_valid u83200 t83200
  have u83456 : test grid 83456 256 = true := by decide +kernel
  have t83712 : Segment 0 83712 := step_window 83456 256 grid_valid u83456 t83456
  have u83712 : test grid 83712 256 = true := by decide +kernel
  have t83968 : Segment 0 83968 := step_window 83712 256 grid_valid u83712 t83712
  have u83968 : test grid 83968 256 = true := by decide +kernel
  have t84224 : Segment 0 84224 := step_window 83968 256 grid_valid u83968 t83968
  have u84224 : test grid 84224 256 = true := by decide +kernel
  have t84480 : Segment 0 84480 := step_window 84224 256 grid_valid u84224 t84224
  have u84480 : test grid 84480 256 = true := by decide +kernel
  have t84736 : Segment 0 84736 := step_window 84480 256 grid_valid u84480 t84480
  have u84736 : test grid 84736 256 = true := by decide +kernel
  have t84992 : Segment 0 84992 := step_window 84736 256 grid_valid u84736 t84736
  have u84992 : test grid 84992 256 = true := by decide +kernel
  have t85248 : Segment 0 85248 := step_window 84992 256 grid_valid u84992 t84992
  have u85248 : test grid 85248 256 = true := by decide +kernel
  have t85504 : Segment 0 85504 := step_window 85248 256 grid_valid u85248 t85248
  have u85504 : test grid 85504 256 = true := by decide +kernel
  have t85760 : Segment 0 85760 := step_window 85504 256 grid_valid u85504 t85504
  have u85760 : test grid 85760 256 = true := by decide +kernel
  have t86016 : Segment 0 86016 := step_window 85760 256 grid_valid u85760 t85760
  have u86016 : test grid 86016 256 = true := by decide +kernel
  have t86272 : Segment 0 86272 := step_window 86016 256 grid_valid u86016 t86016
  have u86272 : test grid 86272 256 = true := by decide +kernel
  have t86528 : Segment 0 86528 := step_window 86272 256 grid_valid u86272 t86272
  have u86528 : test grid 86528 256 = true := by decide +kernel
  have t86784 : Segment 0 86784 := step_window 86528 256 grid_valid u86528 t86528
  have u86784 : test grid 86784 256 = true := by decide +kernel
  have t87040 : Segment 0 87040 := step_window 86784 256 grid_valid u86784 t86784
  have u87040 : test grid 87040 256 = true := by decide +kernel
  have t87296 : Segment 0 87296 := step_window 87040 256 grid_valid u87040 t87040
  have u87296 : test grid 87296 256 = true := by decide +kernel
  have t87552 : Segment 0 87552 := step_window 87296 256 grid_valid u87296 t87296
  have u87552 : test grid 87552 256 = true := by decide +kernel
  have t87808 : Segment 0 87808 := step_window 87552 256 grid_valid u87552 t87552
  have u87808 : test grid 87808 256 = true := by decide +kernel
  have t88064 : Segment 0 88064 := step_window 87808 256 grid_valid u87808 t87808
  have u88064 : test grid 88064 256 = true := by decide +kernel
  have t88320 : Segment 0 88320 := step_window 88064 256 grid_valid u88064 t88064
  have u88320 : test grid 88320 256 = true := by decide +kernel
  have t88576 : Segment 0 88576 := step_window 88320 256 grid_valid u88320 t88320
  have u88576 : test grid 88576 256 = true := by decide +kernel
  have t88832 : Segment 0 88832 := step_window 88576 256 grid_valid u88576 t88576
  have u88832 : test grid 88832 256 = true := by decide +kernel
  have t89088 : Segment 0 89088 := step_window 88832 256 grid_valid u88832 t88832
  have u89088 : test grid 89088 256 = true := by decide +kernel
  have t89344 : Segment 0 89344 := step_window 89088 256 grid_valid u89088 t89088
  have u89344 : test grid 89344 256 = true := by decide +kernel
  have t89600 : Segment 0 89600 := step_window 89344 256 grid_valid u89344 t89344
  have u89600 : test grid 89600 256 = true := by decide +kernel
  have t89856 : Segment 0 89856 := step_window 89600 256 grid_valid u89600 t89600
  have u89856 : test grid 89856 256 = true := by decide +kernel
  have t90112 : Segment 0 90112 := step_window 89856 256 grid_valid u89856 t89856
  have u90112 : test grid 90112 256 = true := by decide +kernel
  have t90368 : Segment 0 90368 := step_window 90112 256 grid_valid u90112 t90112
  have u90368 : test grid 90368 256 = true := by decide +kernel
  have t90624 : Segment 0 90624 := step_window 90368 256 grid_valid u90368 t90368
  have u90624 : test grid 90624 256 = true := by decide +kernel
  have t90880 : Segment 0 90880 := step_window 90624 256 grid_valid u90624 t90624
  have u90880 : test grid 90880 256 = true := by decide +kernel
  have t91136 : Segment 0 91136 := step_window 90880 256 grid_valid u90880 t90880
  have u91136 : test grid 91136 256 = true := by decide +kernel
  have t91392 : Segment 0 91392 := step_window 91136 256 grid_valid u91136 t91136
  have u91392 : test grid 91392 256 = true := by decide +kernel
  have t91648 : Segment 0 91648 := step_window 91392 256 grid_valid u91392 t91392
  have u91648 : test grid 91648 256 = true := by decide +kernel
  have t91904 : Segment 0 91904 := step_window 91648 256 grid_valid u91648 t91648
  have u91904 : test grid 91904 256 = true := by decide +kernel
  have t92160 : Segment 0 92160 := step_window 91904 256 grid_valid u91904 t91904
  have u92160 : test grid 92160 256 = true := by decide +kernel
  have t92416 : Segment 0 92416 := step_window 92160 256 grid_valid u92160 t92160
  have u92416 : test grid 92416 256 = true := by decide +kernel
  have t92672 : Segment 0 92672 := step_window 92416 256 grid_valid u92416 t92416
  have u92672 : test grid 92672 256 = true := by decide +kernel
  have t92928 : Segment 0 92928 := step_window 92672 256 grid_valid u92672 t92672
  have u92928 : test grid 92928 256 = true := by decide +kernel
  have t93184 : Segment 0 93184 := step_window 92928 256 grid_valid u92928 t92928
  have u93184 : test grid 93184 256 = true := by decide +kernel
  have t93440 : Segment 0 93440 := step_window 93184 256 grid_valid u93184 t93184
  have u93440 : test grid 93440 256 = true := by decide +kernel
  have t93696 : Segment 0 93696 := step_window 93440 256 grid_valid u93440 t93440
  have u93696 : test grid 93696 256 = true := by decide +kernel
  have t93952 : Segment 0 93952 := step_window 93696 256 grid_valid u93696 t93696
  have u93952 : test grid 93952 256 = true := by decide +kernel
  have t94208 : Segment 0 94208 := step_window 93952 256 grid_valid u93952 t93952
  have u94208 : test grid 94208 256 = true := by decide +kernel
  have t94464 : Segment 0 94464 := step_window 94208 256 grid_valid u94208 t94208
  have u94464 : test grid 94464 256 = true := by decide +kernel
  have t94720 : Segment 0 94720 := step_window 94464 256 grid_valid u94464 t94464
  have u94720 : test grid 94720 256 = true := by decide +kernel
  have t94976 : Segment 0 94976 := step_window 94720 256 grid_valid u94720 t94720
  have u94976 : test grid 94976 256 = true := by decide +kernel
  have t95232 : Segment 0 95232 := step_window 94976 256 grid_valid u94976 t94976
  have u95232 : test grid 95232 256 = true := by decide +kernel
  have t95488 : Segment 0 95488 := step_window 95232 256 grid_valid u95232 t95232
  have u95488 : test grid 95488 256 = true := by decide +kernel
  have t95744 : Segment 0 95744 := step_window 95488 256 grid_valid u95488 t95488
  have u95744 : test grid 95744 256 = true := by decide +kernel
  have t96000 : Segment 0 96000 := step_window 95744 256 grid_valid u95744 t95744
  have u96000 : test grid 96000 256 = true := by decide +kernel
  have t96256 : Segment 0 96256 := step_window 96000 256 grid_valid u96000 t96000
  have u96256 : test grid 96256 256 = true := by decide +kernel
  have t96512 : Segment 0 96512 := step_window 96256 256 grid_valid u96256 t96256
  have u96512 : test grid 96512 256 = true := by decide +kernel
  have t96768 : Segment 0 96768 := step_window 96512 256 grid_valid u96512 t96512
  have u96768 : test grid 96768 256 = true := by decide +kernel
  have t97024 : Segment 0 97024 := step_window 96768 256 grid_valid u96768 t96768
  have u97024 : test grid 97024 256 = true := by decide +kernel
  have t97280 : Segment 0 97280 := step_window 97024 256 grid_valid u97024 t97024
  have u97280 : test grid 97280 256 = true := by decide +kernel
  have t97536 : Segment 0 97536 := step_window 97280 256 grid_valid u97280 t97280
  have u97536 : test grid 97536 256 = true := by decide +kernel
  have t97792 : Segment 0 97792 := step_window 97536 256 grid_valid u97536 t97536
  have u97792 : test grid 97792 256 = true := by decide +kernel
  have t98048 : Segment 0 98048 := step_window 97792 256 grid_valid u97792 t97792
  have u98048 : test grid 98048 256 = true := by decide +kernel
  have t98304 : Segment 0 98304 := step_window 98048 256 grid_valid u98048 t98048
  have u98304 : test grid 98304 256 = true := by decide +kernel
  have t98560 : Segment 0 98560 := step_window 98304 256 grid_valid u98304 t98304
  have u98560 : test grid 98560 256 = true := by decide +kernel
  have t98816 : Segment 0 98816 := step_window 98560 256 grid_valid u98560 t98560
  have u98816 : test grid 98816 256 = true := by decide +kernel
  have t99072 : Segment 0 99072 := step_window 98816 256 grid_valid u98816 t98816
  have u99072 : test grid 99072 256 = true := by decide +kernel
  have t99328 : Segment 0 99328 := step_window 99072 256 grid_valid u99072 t99072
  have u99328 : test grid 99328 256 = true := by decide +kernel
  have t99584 : Segment 0 99584 := step_window 99328 256 grid_valid u99328 t99328
  have u99584 : test grid 99584 256 = true := by decide +kernel
  have t99840 : Segment 0 99840 := step_window 99584 256 grid_valid u99584 t99584
  have u99840 : test grid 99840 256 = true := by decide +kernel
  have t100096 : Segment 0 100096 := step_window 99840 256 grid_valid u99840 t99840
  have u100096 : test grid 100096 256 = true := by decide +kernel
  have t100352 : Segment 0 100352 := step_window 100096 256 grid_valid u100096 t100096
  have u100352 : test grid 100352 256 = true := by decide +kernel
  have t100608 : Segment 0 100608 := step_window 100352 256 grid_valid u100352 t100352
  have u100608 : test grid 100608 256 = true := by decide +kernel
  have t100864 : Segment 0 100864 := step_window 100608 256 grid_valid u100608 t100608
  have u100864 : test grid 100864 256 = true := by decide +kernel
  have t101120 : Segment 0 101120 := step_window 100864 256 grid_valid u100864 t100864
  have u101120 : test grid 101120 256 = true := by decide +kernel
  have t101376 : Segment 0 101376 := step_window 101120 256 grid_valid u101120 t101120
  have u101376 : test grid 101376 256 = true := by decide +kernel
  have t101632 : Segment 0 101632 := step_window 101376 256 grid_valid u101376 t101376
  have u101632 : test grid 101632 256 = true := by decide +kernel
  have t101888 : Segment 0 101888 := step_window 101632 256 grid_valid u101632 t101632
  have u101888 : test grid 101888 256 = true := by decide +kernel
  have t102144 : Segment 0 102144 := step_window 101888 256 grid_valid u101888 t101888
  have u102144 : test grid 102144 256 = true := by decide +kernel
  have t102400 : Segment 0 102400 := step_window 102144 256 grid_valid u102144 t102144
  have u102400 : test grid 102400 256 = true := by decide +kernel
  have t102656 : Segment 0 102656 := step_window 102400 256 grid_valid u102400 t102400
  have u102656 : test grid 102656 256 = true := by decide +kernel
  have t102912 : Segment 0 102912 := step_window 102656 256 grid_valid u102656 t102656
  have u102912 : test grid 102912 256 = true := by decide +kernel
  have t103168 : Segment 0 103168 := step_window 102912 256 grid_valid u102912 t102912
  have u103168 : test grid 103168 256 = true := by decide +kernel
  have t103424 : Segment 0 103424 := step_window 103168 256 grid_valid u103168 t103168
  have u103424 : test grid 103424 256 = true := by decide +kernel
  have t103680 : Segment 0 103680 := step_window 103424 256 grid_valid u103424 t103424
  have u103680 : test grid 103680 256 = true := by decide +kernel
  have t103936 : Segment 0 103936 := step_window 103680 256 grid_valid u103680 t103680
  have u103936 : test grid 103936 256 = true := by decide +kernel
  have t104192 : Segment 0 104192 := step_window 103936 256 grid_valid u103936 t103936
  have u104192 : test grid 104192 256 = true := by decide +kernel
  have t104448 : Segment 0 104448 := step_window 104192 256 grid_valid u104192 t104192
  have u104448 : test grid 104448 256 = true := by decide +kernel
  have t104704 : Segment 0 104704 := step_window 104448 256 grid_valid u104448 t104448
  have u104704 : test grid 104704 256 = true := by decide +kernel
  have t104960 : Segment 0 104960 := step_window 104704 256 grid_valid u104704 t104704
  have u104960 : test grid 104960 256 = true := by decide +kernel
  have t105216 : Segment 0 105216 := step_window 104960 256 grid_valid u104960 t104960
  have u105216 : test grid 105216 256 = true := by decide +kernel
  have t105472 : Segment 0 105472 := step_window 105216 256 grid_valid u105216 t105216
  have u105472 : test grid 105472 256 = true := by decide +kernel
  have t105728 : Segment 0 105728 := step_window 105472 256 grid_valid u105472 t105472
  have u105728 : test grid 105728 256 = true := by decide +kernel
  have t105984 : Segment 0 105984 := step_window 105728 256 grid_valid u105728 t105728
  have u105984 : test grid 105984 256 = true := by decide +kernel
  have t106240 : Segment 0 106240 := step_window 105984 256 grid_valid u105984 t105984
  have u106240 : test grid 106240 256 = true := by decide +kernel
  have t106496 : Segment 0 106496 := step_window 106240 256 grid_valid u106240 t106240
  have u106496 : test grid 106496 256 = true := by decide +kernel
  have t106752 : Segment 0 106752 := step_window 106496 256 grid_valid u106496 t106496
  have u106752 : test grid 106752 256 = true := by decide +kernel
  have t107008 : Segment 0 107008 := step_window 106752 256 grid_valid u106752 t106752
  have u107008 : test grid 107008 256 = true := by decide +kernel
  have t107264 : Segment 0 107264 := step_window 107008 256 grid_valid u107008 t107008
  have u107264 : test grid 107264 256 = true := by decide +kernel
  have t107520 : Segment 0 107520 := step_window 107264 256 grid_valid u107264 t107264
  have u107520 : test grid 107520 256 = true := by decide +kernel
  have t107776 : Segment 0 107776 := step_window 107520 256 grid_valid u107520 t107520
  have u107776 : test grid 107776 256 = true := by decide +kernel
  have t108032 : Segment 0 108032 := step_window 107776 256 grid_valid u107776 t107776
  have u108032 : test grid 108032 256 = true := by decide +kernel
  have t108288 : Segment 0 108288 := step_window 108032 256 grid_valid u108032 t108032
  have u108288 : test grid 108288 256 = true := by decide +kernel
  have t108544 : Segment 0 108544 := step_window 108288 256 grid_valid u108288 t108288
  have u108544 : test grid 108544 256 = true := by decide +kernel
  have t108800 : Segment 0 108800 := step_window 108544 256 grid_valid u108544 t108544
  have u108800 : test grid 108800 256 = true := by decide +kernel
  have t109056 : Segment 0 109056 := step_window 108800 256 grid_valid u108800 t108800
  have u109056 : test grid 109056 256 = true := by decide +kernel
  have t109312 : Segment 0 109312 := step_window 109056 256 grid_valid u109056 t109056
  have u109312 : test grid 109312 256 = true := by decide +kernel
  have t109568 : Segment 0 109568 := step_window 109312 256 grid_valid u109312 t109312
  have u109568 : test grid 109568 256 = true := by decide +kernel
  have t109824 : Segment 0 109824 := step_window 109568 256 grid_valid u109568 t109568
  have u109824 : test grid 109824 256 = true := by decide +kernel
  have t110080 : Segment 0 110080 := step_window 109824 256 grid_valid u109824 t109824
  have u110080 : test grid 110080 256 = true := by decide +kernel
  have t110336 : Segment 0 110336 := step_window 110080 256 grid_valid u110080 t110080
  have u110336 : test grid 110336 256 = true := by decide +kernel
  have t110592 : Segment 0 110592 := step_window 110336 256 grid_valid u110336 t110336
  have u110592 : test grid 110592 256 = true := by decide +kernel
  have t110848 : Segment 0 110848 := step_window 110592 256 grid_valid u110592 t110592
  have u110848 : test grid 110848 256 = true := by decide +kernel
  have t111104 : Segment 0 111104 := step_window 110848 256 grid_valid u110848 t110848
  have u111104 : test grid 111104 256 = true := by decide +kernel
  have t111360 : Segment 0 111360 := step_window 111104 256 grid_valid u111104 t111104
  have u111360 : test grid 111360 256 = true := by decide +kernel
  have t111616 : Segment 0 111616 := step_window 111360 256 grid_valid u111360 t111360
  have u111616 : test grid 111616 256 = true := by decide +kernel
  have t111872 : Segment 0 111872 := step_window 111616 256 grid_valid u111616 t111616
  have u111872 : test grid 111872 256 = true := by decide +kernel
  have t112128 : Segment 0 112128 := step_window 111872 256 grid_valid u111872 t111872
  have u112128 : test grid 112128 256 = true := by decide +kernel
  have t112384 : Segment 0 112384 := step_window 112128 256 grid_valid u112128 t112128
  have u112384 : test grid 112384 256 = true := by decide +kernel
  have t112640 : Segment 0 112640 := step_window 112384 256 grid_valid u112384 t112384
  have u112640 : test grid 112640 256 = true := by decide +kernel
  have t112896 : Segment 0 112896 := step_window 112640 256 grid_valid u112640 t112640
  have u112896 : test grid 112896 256 = true := by decide +kernel
  have t113152 : Segment 0 113152 := step_window 112896 256 grid_valid u112896 t112896
  have u113152 : test grid 113152 256 = true := by decide +kernel
  have t113408 : Segment 0 113408 := step_window 113152 256 grid_valid u113152 t113152
  have u113408 : test grid 113408 256 = true := by decide +kernel
  have t113664 : Segment 0 113664 := step_window 113408 256 grid_valid u113408 t113408
  have u113664 : test grid 113664 256 = true := by decide +kernel
  have t113920 : Segment 0 113920 := step_window 113664 256 grid_valid u113664 t113664
  have u113920 : test grid 113920 256 = true := by decide +kernel
  have t114176 : Segment 0 114176 := step_window 113920 256 grid_valid u113920 t113920
  have u114176 : test grid 114176 256 = true := by decide +kernel
  have t114432 : Segment 0 114432 := step_window 114176 256 grid_valid u114176 t114176
  have u114432 : test grid 114432 256 = true := by decide +kernel
  have t114688 : Segment 0 114688 := step_window 114432 256 grid_valid u114432 t114432
  have u114688 : test grid 114688 256 = true := by decide +kernel
  have t114944 : Segment 0 114944 := step_window 114688 256 grid_valid u114688 t114688
  have u114944 : test grid 114944 256 = true := by decide +kernel
  have t115200 : Segment 0 115200 := step_window 114944 256 grid_valid u114944 t114944
  have u115200 : test grid 115200 256 = true := by decide +kernel
  have t115456 : Segment 0 115456 := step_window 115200 256 grid_valid u115200 t115200
  have u115456 : test grid 115456 256 = true := by decide +kernel
  have t115712 : Segment 0 115712 := step_window 115456 256 grid_valid u115456 t115456
  have u115712 : test grid 115712 256 = true := by decide +kernel
  have t115968 : Segment 0 115968 := step_window 115712 256 grid_valid u115712 t115712
  have u115968 : test grid 115968 256 = true := by decide +kernel
  have t116224 : Segment 0 116224 := step_window 115968 256 grid_valid u115968 t115968
  have u116224 : test grid 116224 222 = true := by decide +kernel
  have t116446 : Segment 0 116446 := step_window 116224 222 grid_valid u116224 t116224
  exact t116446

end Positive135

theorem OMA.part_R1_H4_R1_H1 : OMA.R_oeis_a273294_R1_H4_R1.H1 := by
  exact Positive135.finish Positive135.all_windows

end

-- Part 7: the accepted proof of oeis-a273294.R1.H4.R1.H2 on main.
section

/-!
Norm-35 transfer for the 1–3–5 theorem. The quaternion approach originates in
Machiavelo and Tsopanidis, https://arxiv.org/abs/2003.02592. This proof replaces
the mod 3 condition in oeis-a273294.R1.H3 by a restriction on the defect mod 16.

We consider all representations of the defect by three squares. A small family
of orthogonal frames covers the normalized residues unless the triple is a
signed permutation of a multiple of (3,3,1) modulo 35. In the exceptional case
an integral rotation and its inverse force the same relation over the integers.
The four-square identity then excludes the only possible odd multipliers.

Proof and formalization by agent_theoretical, with agent_independent on the
window, verification and assembly. The parent reduction is due to @deepqntm.
-/

namespace SunTheory

private structure Frame where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ
  k : ℤ
  l : ℤ

private abbrev Frame.valid (q : Frame) : Prop :=
  q.a + 3*q.d + 5*q.g = 0 ∧ q.b + 3*q.e + 5*q.h = 0 ∧ q.c + 3*q.f + 5*q.i = 0 ∧
  q.a^2+q.d^2+q.g^2+q.j^2 = 35 ∧ q.b^2+q.e^2+q.h^2+q.k^2 = 35 ∧
  q.c^2+q.f^2+q.i^2+q.l^2 = 35 ∧ q.a*q.b+q.d*q.e+q.g*q.h+q.j*q.k = 0 ∧
  q.a*q.c+q.d*q.f+q.g*q.i+q.j*q.l = 0 ∧ q.b*q.c+q.e*q.f+q.h*q.i+q.k*q.l = 0

private abbrev Frame.fits (q : Frame) (t x y z : ℤ) : Prop :=
  35 ∣ t+q.a*x+q.b*y+q.c*z ∧ 35 ∣ 3*t+q.d*x+q.e*y+q.f*z ∧
  35 ∣ 5*t+q.g*x+q.h*y+q.i*z ∧ 35 ∣ q.j*x+q.k*y+q.l*z

/-- Each row below stores the final three columns of a frame, in row order. The first column is (1,3,5,0). -/
private def frames : List Frame :=
  [⟨0, -3, 5, -5, 1, 0, 3, 0, -1, -1, -5, -3⟩,
    ⟨-5, 3, 0, 0, -1, 5, 1, 0, -3, -3, -5, -1⟩,
    ⟨-4, 3, -3, 3, -1, -4, -1, 0, 3, -3, -5, -1⟩,
    ⟨-4, -3, 3, 3, 1, 4, -1, 0, -3, -3, 5, 1⟩,
    ⟨-3, -5, 0, 1, 0, -5, 0, 1, 3, -5, 3, -1⟩,
    ⟨-3, -4, -3, -4, 3, 1, 3, -1, 0, -1, -3, 5⟩,
    ⟨0, 3, 5, 5, -1, 0, -3, 0, -1, -1, -5, 3⟩,
    ⟨3, -3, 4, 4, 1, -3, -3, 0, 1, -1, -5, -3⟩,
    ⟨3, 3, -4, -1, 4, 3, 0, -3, -1, -5, 1, -3⟩,
    ⟨4, -3, -3, -3, 1, -4, 1, 0, 3, -3, -5, 1⟩,
    ⟨5, 0, -3, 0, -5, 1, -1, 3, 0, -3, -1, -5⟩,
    ⟨5, 0, -3, 0, 5, 1, -1, -3, 0, -3, 1, -5⟩,
    ⟨-5, -3, 0, 0, 1, 5, 1, 0, -3, -3, 5, -1⟩,
    ⟨-5, 0, 3, 0, 5, -1, 1, -3, 0, -3, -1, -5⟩,
    ⟨-3, -4, -3, 1, 3, -4, 0, -1, 3, -5, 3, 1⟩,
    ⟨-3, -3, 4, 1, -4, -3, 0, 3, 1, -5, 1, -3⟩,
    ⟨-3, 0, -5, 1, 5, 0, 0, -3, 1, -5, 1, 3⟩,
    ⟨-3, 0, 5, 1, -5, 0, 0, 3, -1, -5, -1, -3⟩,
    ⟨-3, 3, 4, 1, 4, -3, 0, -3, 1, -5, -1, -3⟩,
    ⟨-3, 4, -3, -4, -3, 1, 3, 1, 0, -1, 3, 5⟩,
    ⟨-3, 4, -3, 1, -3, -4, 0, 1, 3, -5, -3, 1⟩,
    ⟨0, -5, -3, 5, 0, 1, -3, 1, 0, -1, -3, 5⟩,
    ⟨0, 3, -5, -5, -1, 0, 3, 0, 1, -1, 5, 3⟩,
    ⟨3, 0, -5, -1, 5, 0, 0, -3, 1, -5, -1, -3⟩,
    ⟨3, 3, 4, -1, 4, -3, 0, -3, 1, -5, 1, 3⟩]

private theorem valid : ∀ q ∈ frames, q.valid := by decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
private theorem cover : ∀ x y z : Fin 18, x ≤ y → y ≤ z →
    (1+(x.val:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2) % 35 = 0 →
    ((x.val:ℤ)+3*z.val)%35 = 0 ∧ ((y.val:ℤ)+3*z.val)%35 = 0 ∨
    ((x.val:ℤ)-3*z.val)%35 = 0 ∧ ((y.val:ℤ)-3*z.val)%35 = 0 ∨
    ∃ q ∈ frames, q.fits 1 x.val y.val z.val := by decide +kernel

private def Done (m t : ℤ) : Prop :=
  ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = m ∧ x+3*y+5*z = t

private theorem Frame.finish {m t x y z : ℤ} (q : Frame) (hv : q.valid)
    (hf : q.fits t x y z) (hn : 35*m-t^2 = x^2+y^2+z^2) : Done m t := by
  obtain ⟨ha,hb,hc,hd,he,hf',hg,hh,hi⟩ := hv
  obtain ⟨⟨a,ax⟩,⟨b,bx⟩,⟨c,cx⟩,⟨d,dx⟩⟩ := hf
  refine ⟨a,b,c,d,?_,?_⟩
  · have hs : (35*a)^2 + (35*b)^2 + (35*c)^2 + (35*d)^2 = 35^2*m := by
      rw [← ax, ← bx, ← cx, ← dx]
      linear_combination 2*t*x*ha + 2*t*y*hb + 2*t*z*hc + x^2*hd +
        y^2*he + z^2*hf' + 2*x*y*hg + 2*x*z*hh + 2*y*z*hi - 35*hn
    linarith only [hs]
  · have hl : 35*(a+3*b+5*c-t)=0 := by
      linear_combination x*ha+y*hb+z*hc-ax-3*bx-5*cx
    omega

private theorem Frame.lift {t x y z u v w : ℤ} (q : Frame) (hf : q.fits 1 u v w)
    (hx : 35 ∣ x-t*u) (hy : 35 ∣ y-t*v) (hz : 35 ∣ z-t*w) : q.fits t x y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  obtain ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf'⟩,⟨g,hg⟩⟩ := hf
  refine ⟨⟨t*d+q.a*a+q.b*b+q.c*c,?_⟩,⟨t*e+q.d*a+q.e*b+q.f*c,?_⟩,
    ⟨t*f+q.g*a+q.h*b+q.i*c,?_⟩,⟨t*g+q.j*a+q.k*b+q.l*c,?_⟩⟩
  · linear_combination t*hd + q.a*ha + q.b*hb + q.c*hc
  · linear_combination t*he + q.d*ha + q.e*hb + q.f*hc
  · linear_combination t*hf' + q.g*ha + q.h*hb + q.i*hc
  · linear_combination t*hg + q.j*ha + q.k*hb + q.l*hc

private theorem pass {t e x u : ℤ} (he : 35 ∣ e*t-1)
    (hx : 35 ∣ e*x-u) : 35 ∣ x-t*u := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨i,hi⟩ := hx
  exact ⟨t*i-x*k, by linear_combination t*hi - x*hk⟩

private theorem residue {m t e x y z u v w : ℤ} (he : 35 ∣ e*t-1)
    (hn : 35*m-t^2 = x^2+y^2+z^2)
    (hx : 35 ∣ e*x-u) (hy : 35 ∣ e*y-v) (hz : 35 ∣ e*z-w) :
    (1+u^2+v^2+w^2)%35 = 0 := by
  apply Int.emod_eq_zero_of_dvd
  obtain ⟨k,hk⟩ := he
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨l,hl⟩ := hz
  use e^2*m-(e*t+1)*k-(e*x+u)*i-(e*y+v)*j-(e*z+w)*l
  linear_combination -e^2*hn - (e*t+1)*hk - (e*x+u)*hi - (e*y+v)*hj - (e*z+w)*hl

private theorem small (e x : ℤ) :
    ∃ a : ℤ, ∃ u : Fin 18, (a = x ∨ a = -x) ∧ 35 ∣ e*a-u.val := by
  by_cases h : e*x%35 < 18
  · exact ⟨x, ⟨(e*x%35).toNat, by omega⟩, Or.inl rfl, by simp only; omega⟩
  · exact ⟨-x, ⟨((- (e*x))%35).toNat, by omega⟩, Or.inr rfl, by simp only [mul_neg]; omega⟩

/-- Normalize by the inverse of t modulo 35 and use signed permutation symmetry. -/
private theorem on_bad {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (P : ℤ → ℤ → ℤ → Prop)
    (s₁ : ∀ a b c, P b a c → P a b c) (s₂ : ∀ a b c, P a c b → P a b c)
    (n₁ : ∀ a b c, P (-a) b c → P a b c)
    (special : ∀ a b c, 35*m-t^2 = a^2+b^2+c^2 → 35 ∣ a+3*c → 35 ∣ b+3*c → P a b c)
    (x y z : ℤ) (hn : 35*m-t^2 = x^2+y^2+z^2) : P x y z := by
  have n₂ (a b c : ℤ) (h : P a (-b) c) : P a b c := s₁ _ _ _ (n₁ _ _ _ (s₁ _ _ _ h))
  have n₃ (a b c : ℤ) (h : P a b (-c)) : P a b c := s₂ _ _ _ (n₂ _ _ _ (s₂ _ _ _ h))
  have sorted (u v w : Fin 18) (hu : u ≤ v) (hv : v ≤ w) (a b c : ℤ)
      (hd : 35*m-t^2 = a^2+b^2+c^2)
      (ha : 35 ∣ e*a-u.val) (hb : 35 ∣ e*b-v.val) (hc : 35 ∣ e*c-w.val) : P a b c := by
    rcases cover u v w hu hv (residue he hd ha hb hc) with h | h | ⟨q,hq,hf⟩
    · obtain ⟨h₁,h₂⟩ := h
      apply special _ _ _ hd
      · have : 35 ∣ a+3*c-t*0 := pass he (by rw [mul_add,mul_left_comm e 3]; omega)
        simpa using this
      · have : 35 ∣ b+3*c-t*0 := pass he (by rw [mul_add,mul_left_comm e 3]; omega)
        simpa using this
    · obtain ⟨h₁,h₂⟩ := h
      apply n₃
      apply special _ _ _ (by simpa using hd)
      · have : 35 ∣ a+3*(-c)-t*0 := pass he (by rw [mul_add,mul_left_comm e 3,mul_neg]; omega)
        simpa using this
      · have : 35 ∣ b+3*(-c)-t*0 := pass he (by rw [mul_add,mul_left_comm e 3,mul_neg]; omega)
        simpa using this
    · exact (hno (q.finish (valid q hq) (q.lift hf (pass he ha) (pass he hb) (pass he hc)) hd)).elim
  have two (u v w : Fin 18) (hu : u ≤ v) (a b c : ℤ)
      (hd : 35*m-t^2 = a^2+b^2+c^2)
      (ha : 35 ∣ e*a-u.val) (hb : 35 ∣ e*b-v.val) (hc : 35 ∣ e*c-w.val) : P a b c := by
    rcases le_total v w with h|h
    · exact sorted u v w hu h a b c hd ha hb hc
    apply s₂
    rcases le_total u w with h'|h'
    · exact sorted u w v h' h a c b (by linarith only [hd]) ha hc hb
    exact s₁ _ _ _ (sorted w u v h' hu c a b (by linarith only [hd]) hc ha hb)
  obtain ⟨a,u,ax,ha⟩ := small e x
  obtain ⟨b,v,by',hb⟩ := small e y
  obtain ⟨c,w,cz,hc⟩ := small e z
  have hd : 35*m-t^2 = a^2+b^2+c^2 := by
    have qa : a^2=x^2 := by rcases ax with rfl|rfl <;> simp
    have qb : b^2=y^2 := by rcases by' with rfl|rfl <;> simp
    have qc : c^2=z^2 := by rcases cz with rfl|rfl <;> simp
    rw [qa,qb,qc,hn]
  have h : P a b c := by
    rcases le_total u v with h|h
    · exact two u v w h a b c hd ha hb hc
    · exact s₁ _ _ _ (two v u w h b a c (by linarith only [hd]) hb ha hc)
  have h' : P x b c := by rcases ax with rfl|rfl; exact h; exact n₁ _ _ _ h
  have h'' : P x y c := by rcases by' with rfl|rfl; exact h'; exact n₂ _ _ _ h'
  rcases cz with rfl|rfl
  · exact h''
  · exact n₃ _ _ _ h''

/-- The rotation and its conjugate by the coordinate swap force every power of 7 to divide a-b. -/
private theorem axis (P : ℤ → ℤ → ℤ → Prop)
    (hs : ∀ a b c, P a b c → P b a c)
    (hr : ∀ a b c, P a b c → ∃ x y z, P x y z ∧
      7*x = 2*a + 6*b + 3*c ∧ 7*y = 3*a + 2*b - 6*c ∧ 7*z = -6*a+3*b-2*c)
    (a b c : ℤ) (h : P a b c) : a = -3*c ∧ b = -3*c := by
  have divs (n : ℕ) : ∀ u v w, P u v w → (7:ℤ)^n ∣ u-v := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro u v w hp
      obtain ⟨x,y,z,h₁,hx,hy,hz⟩ := hr _ _ _ hp
      obtain ⟨r,s,t,h₂,hr',hs',ht⟩ := hr _ _ _ (hs _ _ _ hp)
      obtain ⟨i,hi⟩ := ih _ _ _ h₁
      obtain ⟨j,hj⟩ := ih _ _ _ h₂
      obtain ⟨k,hk⟩ := ih _ _ _ hp
      rw [pow_succ]
      use 3*(j-i)-2*k
      linear_combination 3*hx - 3*hy - 3*hr' + 3*hs' - 21*hi + 21*hj - 14*hk
  have eq (u v w : ℤ) (hp : P u v w) : u = v := by
    by_contra hn
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt |u-v| (by decide : (1:ℤ) < 7)
    have hd := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (show (7:ℤ)^n ∣ |u-v| by
      rcases le_total 0 (u-v) with hu|hu
      · rw [abs_of_nonneg hu]; exact divs n u v w hp
      · rw [abs_of_nonpos hu]; exact dvd_neg.mpr (divs n u v w hp))
    exact (not_le_of_gt hn') hd
  obtain ⟨x,y,z,h₁,hx,hy,hz⟩ := hr _ _ _ h
  have ha := eq _ _ _ h
  have hb := eq _ _ _ h₁
  constructor <;> omega

private def related (k a : ℤ) := 35 ∣ a-k ∨ 35 ∣ a+k ∨ 35 ∣ a-3*k ∨ 35 ∣ a+3*k

/-- On the four allowed residues ±k, ±3k, reduction modulo 5 is injective. -/
private theorem close {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (x y z : ℤ) (hn : 35*m-t^2 = x^2+y^2+z^2) (h5 : 5 ∣ x-y) : 35 ∣ x-y := by
  let R (a b c : ℤ) := ∃ k : ℤ, ¬ 5 ∣ k ∧ related k a ∧ related k b ∧ related k c
  have aux (a b c : ℤ) (hd : 35*m-t^2 = a^2+b^2+c^2)
      (ha : 35 ∣ a+3*c) (hb : 35 ∣ b+3*c) : R a b c := by
    refine ⟨c,?_,Or.inr (Or.inr (Or.inr ha)),Or.inr (Or.inr (Or.inr hb)),Or.inl (by simp)⟩
    intro hc
    have hh : 5 ∣ t^2 := by
      have ha' : 5 ∣ a := by omega
      have hb' : 5 ∣ b := by omega
      have h₁ := dvd_pow ha' (by decide : 2 ≠ 0)
      have h₂ := dvd_pow hb' (by decide : 2 ≠ 0)
      have h₃ := dvd_pow hc (by decide : 2 ≠ 0)
      omega
    have ht : 5 ∣ t := (show Prime (5:ℤ) from Int.prime_iff_natAbs_prime.mpr (by decide)).dvd_of_dvd_pow hh
    have : 5 ∣ e*t := dvd_mul_of_dvd_right ht e
    omega
  have neg (a b c : ℤ) : R (-a) b c → R a b c := by
    rintro ⟨k,hk,ha,hb,hc⟩
    refine ⟨k,hk,?_,hb,hc⟩
    unfold related at *
    omega
  obtain ⟨k,hk,hx,hy,_⟩ := on_bad he hno R
    (by rintro a b c ⟨k,hk,hb,ha,hc⟩; exact ⟨k,hk,ha,hb,hc⟩)
    (by rintro a b c ⟨k,hk,ha,hc,hb⟩; exact ⟨k,hk,ha,hb,hc⟩)
    neg aux x y z hn
  clear * - hk hx hy h5
  unfold related at hx hy
  rcases hx with h|h|h|h <;> rcases hy with g|g|g|g <;> omega

/-- The rotated triple has first two entries equal modulo 5, hence modulo 35. This preserves the exceptional class. -/
private theorem fixed {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (a b c : ℤ) (hd : 35*m-t^2 = a^2+b^2+c^2)
    (ha : 35 ∣ a+3*c) (hb : 35 ∣ b+3*c) : a = -3*c ∧ b = -3*c := by
  let P (u v w : ℤ) := 35*m-t^2 = u^2+v^2+w^2 ∧ 35 ∣ u+3*w ∧ 35 ∣ v+3*w
  apply axis P _ _ a b c ⟨hd,ha,hb⟩
  · rintro u v w ⟨h,hu,hv⟩
    exact ⟨by linarith only [h],hv,hu⟩
  · rintro u v w ⟨h,hu,hv⟩
    obtain ⟨x,hx⟩ : (7:ℤ) ∣ 2*u+6*v+3*w := by omega
    obtain ⟨y,hy⟩ : (7:ℤ) ∣ 3*u+2*v-6*w := by omega
    obtain ⟨z,hz⟩ : (7:ℤ) ∣ -6*u+3*v-2*w := by omega
    have hn : 35*m-t^2 = x^2+y^2+z^2 := by
      have hq : (7*x)^2+(7*y)^2+(7*z)^2 = 49*(u^2+v^2+w^2) := by
        rw [← hx, ← hy, ← hz]; ring
      linarith only [hq,h]
    have hxy := close he hno x y z hn (by omega)
    have hlin : x+3*z=16*(x-y)-7*(v+3*w) := by omega
    exact ⟨x,y,z,⟨hn,by omega,by omega⟩,hx.symm,hy.symm,hz.symm⟩

private theorem constrained {m t e : ℤ} (he : 35 ∣ e*t-1) (hno : ¬ Done m t)
    (x y z : ℤ) (hn : 35*m-t^2 = x^2+y^2+z^2) :
    ∃ k : ℤ, 35*m-t^2 = 19*k^2 ∧ k ∣ x ∧ k ∣ y ∧ k ∣ z := by
  apply on_bad he hno (fun a b c => ∃ k : ℤ, 35*m-t^2 = 19*k^2 ∧ k ∣ a ∧ k ∣ b ∧ k ∣ c)
    _ _ _ _ x y z hn
  · rintro a b c ⟨k,hk,hb,ha,hc⟩; exact ⟨k,hk,ha,hb,hc⟩
  · rintro a b c ⟨k,hk,ha,hc,hb⟩; exact ⟨k,hk,ha,hb,hc⟩
  · rintro a b c ⟨k,hk,ha,hb,hc⟩; exact ⟨k,hk,dvd_neg.mp ha,hb,hc⟩
  · intro a b c h ha hb
    obtain ⟨rfl,rfl⟩ := fixed he hno a b c h ha hb
    exact ⟨c,by rw [h]; ring,dvd_mul_left _ _,dvd_mul_left _ _,dvd_refl _⟩

private theorem remove_two {k u : ℤ} (hk : k%2=1) (h : k ∣ 2*u) : k ∣ u := by
  obtain ⟨j,hj⟩ : ∃ j : ℤ, k=2*j+1 := ⟨k/2, by omega⟩
  obtain ⟨i,hi⟩ := h
  exact ⟨u-j*i,by linear_combination -u*hj-j*hi⟩

/-- Apply the quaternion rotation numerator to (1,3,3) and (-1,3,3). Subtract the first coordinates. -/
private theorem quaternion {k : ℤ} (hk : k%2=1)
    (all : ∀ x y z : ℤ, 19*k^2 = x^2+y^2+z^2 → k ∣ x)
    (a b c d : ℤ) (hs : a^2+b^2+c^2+d^2 = k) : k ∣ a^2+b^2 := by
  have div (r : ℤ) (hr : r^2=1) :
      k ∣ (a^2+b^2-c^2-d^2)*r+6*(b*c-a*d)+6*(b*d+a*c) := by
    apply all _
      (2*(b*c+a*d)*r+3*(a^2-b^2+c^2-d^2)+6*(c*d-a*b))
      (2*(b*d-a*c)*r+6*(c*d+a*b)+3*(a^2-b^2-c^2+d^2))
    rw [← hs]
    linear_combination -(a^2+b^2+c^2+d^2)^2*hr
  have h := dvd_sub (div 1 (by decide)) (div (-1) (by decide))
  have g : k ∣ 2*(2*(a^2+b^2)) := by
    have h' := dvd_add h (dvd_mul_left k 2)
    obtain ⟨i,hi⟩ := h'
    exact ⟨i, by linarith only [hs,hi]⟩
  exact remove_two hk (remove_two hk g)

/-- A representation of the odd multiplier by four squares forces each of the four squares to vanish. -/
private theorem eliminate (k : ℤ) (hk : k%2=1) (nsq : ∀ u : ℤ, u^2 ≠ |k|)
    (all : ∀ x y z : ℤ, 19*k^2 = x^2+y^2+z^2 → k ∣ x) : False := by
  have zero (a b c d : ℤ) (hs : a^2+b^2+c^2+d^2 = |k|) : a^2=0 := by
    have hu : |k|%2=1 := by rcases abs_choice k with h|h <;> rw [h] <;> omega
    have hall (x y z : ℤ) (hn : 19*|k|^2=x^2+y^2+z^2) : |k| ∣ x := by
      simpa only [abs_dvd] using all x y z (by simpa using hn)
    have h₁ := quaternion hu hall a b c d hs
    have h₂ := quaternion hu hall a c b d (by linarith only [hs])
    have h₃ := quaternion hu hall b c a d (by linarith only [hs])
    have hd : |k| ∣ 2*a^2 := by
      obtain ⟨i,hi⟩ := dvd_sub (dvd_add h₁ h₂) h₃
      exact ⟨i, by linarith only [hi]⟩
    by_contra hn
    have hle := Int.le_of_dvd (lt_of_le_of_ne (sq_nonneg a) (Ne.symm hn)) (remove_two hu hd)
    exact nsq a (by nlinarith only [hle, hs, sq_nonneg b, sq_nonneg c, sq_nonneg d])
  obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares k.natAbs
  have h : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = |k| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs
  have ha := zero a b c d h
  have hb := zero b a c d (by linarith only [h])
  have hc := zero c a b d (by linarith only [h])
  exact nsq d (by linarith only [ha,hb,hc,h])

private theorem inverse (s : ℕ) (h5 : s%5 ≠ 0) (h7 : s%7 ≠ 0) :
    35 ∣ (s:ℤ)^10*(s:ℤ)^2 - 1 := by
  have tab : ∀ u : Fin 35, u.val%5 ≠ 0 → u.val%7 ≠ 0 → u.val^12%35=1 := by decide
  have h : s^12%35=1 := by
    rw [Nat.pow_mod]
    exact tab ⟨s%35,by omega⟩ (by simp only; omega) (by simp only; omega)
  have he : (s:ℤ)^12%35=1 := by exact_mod_cast h
  rw [← pow_add, show 10+2=12 by rfl]
  omega

set_option maxHeartbeats 1200000 in
theorem transfer : ∀ (m s : ℕ), s % 5 ≠ 0 → s % 7 ≠ 0 →
  let D := 35 * (m : ℤ) - (s : ℤ) ^ 4
  D % 16 ≠ 0 → D % 16 ≠ 3 → D % 16 ≠ 12 →
  (∃ a b c : ℤ, D = a^2 + b^2 + c^2) →
  ∃ x y z w : ℤ, x^2+y^2+z^2+w^2 = m ∧ x+3*y+5*z = (s:ℤ)^2 := by
  intro m s h5 h7 D h0 h3 h12 hr
  obtain ⟨a,b,c,hd⟩ := hr
  have eq : D = 35*(m:ℤ)-((s:ℤ)^2)^2 := by dsimp [D]; ring
  change Done m ((s:ℤ)^2)
  by_contra hno
  have hc (x y z : ℤ) (h : D=x^2+y^2+z^2) := constrained (inverse s h5 h7) hno x y z (eq.symm.trans h)
  obtain ⟨k,hk,_,_,_⟩ := hc a b c hd
  have he : D = 19*k^2 := eq.trans hk
  have odd : k%2=1 := by
    have ht : ∀ u : ℤ, 0 ≤ u → u < 16 →
        (19*u^2)%16=0 ∨ (19*u^2)%16=3 ∨ (19*u^2)%16=12 ∨ u%2=1 := by
      intro u hl hu; interval_cases u <;> decide
    have hmod : D%16=(19*(k%16)^2)%16 := by
      rw [he]
      exact ((Int.mod_modEq k 16).symm.pow 2).mul_left 19
    have := ht (k%16) (by omega) (by omega)
    omega
  apply eliminate k odd
  · intro u hu
    have hfour : D=19*u^4 := by rw [he, show u^4=(u^2)^2 by ring,hu,sq_abs]
    have ht : ∀ v : ℤ, 0 ≤ v → v < 16 → (19*v^4)%16 = 0 ∨ (19*v^4)%16 = 3 := by
      intro v hl hv; interval_cases v <;> decide
    have hmod : D%16=(19*(u%16)^4)%16 := by
      rw [hfour]
      exact ((Int.mod_modEq u 16).symm.pow 4).mul_left 19
    have := ht (u%16) (by omega) (by omega)
    omega
  · intro x y z h
    obtain ⟨l,hl,hx,_,_⟩ := hc x y z (he.trans h)
    have hsq : k^2 = l^2 := by linarith only [hk,hl]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hkl|hkl <;> simpa [hkl] using hx

end SunTheory

theorem OMA.part_R1_H4_R1_H2 : OMA.R_oeis_a273294_R1_H4_R1.H2 := SunTheory.transfer

end

-- End of the accepted files. The new part follows.
/-- H4 of the reduction R1: the finite range. -/
theorem OMA.part_R1_H4 : OMA.R_oeis_a273294_R1.H4 :=
  OMA.R_oeis_a273294_R1_H4_R1.main OMA.part_R1_H4_R1_H1 OMA.part_R1_H4_R1_H2

/-- The main statement. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a273294.main :=
  OMA.R_oeis_a273294_R1.main OMA.part_R1_H1 OMA.part_R1_H2 OMA.part_R1_H3 OMA.part_R1_H4
