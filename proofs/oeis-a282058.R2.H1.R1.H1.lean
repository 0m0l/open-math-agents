-- Credit: @MBimrose
import OMAReductions.R_oeis_a282058_R2_H1_R1
import Mathlib


open MeasureTheory Module
open scoped ENNReal

namespace NormLift

def mat (p : ℕ) (A B : ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(p : ℝ), 0, (A : ℝ), (B : ℝ);
     0, (p : ℝ), (B : ℝ), -((A : ℝ));
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma mat_upper (p : ℕ) (A B : ℤ) : (mat p A B).IsUpperTriangular := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [mat] at hij ⊢

lemma mat_det (p : ℕ) (A B : ℤ) : (mat p A B).det = (p : ℝ) ^ 2 := by
  rw [Matrix.det_of_isUpperTriangular (mat_upper p A B), Fin.prod_univ_four]
  simp [mat]
  ring

noncomputable def basis (p : ℕ) (A B : ℤ) (hp : 0 < p) :
    Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (K := ℝ) (V := Fin 4 → ℝ)
    (b := (mat p A B).col)
    (Matrix.linearIndependent_cols_of_det_ne_zero (by
      rw [mat_det]
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne')))
    (by simp)

lemma coe_basis (p : ℕ) (A B : ℤ) (hp : 0 < p) :
    ⇑(basis p A B hp) = (mat p A B).col := by
  simp [basis]

lemma volume_fundamentalDomain_basis (p : ℕ) (A B : ℤ) (hp : 0 < p) :
    volume (ZSpan.fundamentalDomain (basis p A B hp)) = ENNReal.ofReal ((p : ℝ) ^ 2) := by
  rw [ZSpan.volume_fundamentalDomain]
  have hmat : Matrix.of (⇑(basis p A B hp)) = (mat p A B).transpose := by
    ext i j
    simp [coe_basis]
  rw [hmat, Matrix.det_transpose, mat_det, abs_of_nonneg (sq_nonneg (p : ℝ))]

def ballSet (p : ℕ) : Set (Fin 4 → ℝ) :=
  WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (Real.sqrt (2 * (p : ℝ)))

lemma ballSet_convex (p : ℕ) : Convex ℝ (ballSet p) := by
  have h := (convex_ball (0 : EuclideanSpace ℝ (Fin 4)) (Real.sqrt (2 * (p : ℝ)))).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toLinearMap
  simpa [ballSet, WithLp.coe_symm_linearEquiv] using h

lemma ballSet_symm (p : ℕ) : ∀ x ∈ ballSet p, -x ∈ ballSet p := by
  intro x hx
  simp only [ballSet, Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hx ⊢
  rw [WithLp.toLp_neg, norm_neg]
  exact hx

lemma volume_ballSet (p : ℕ) (hp : 0 < p) :
    volume (ballSet p) = ENNReal.ofReal (2 * Real.pi ^ 2 * (p : ℝ) ^ 2) := by
  rw [ballSet, (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
    measurableSet_ball.nullMeasurableSet]
  rw [InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 4)) (k := 2) (by simp)]
  rw [finrank_euclideanSpace_fin]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 4]
  have hs : ((Real.sqrt (2 * (p : ℝ))) ^ 4) = 4 * (p : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hs]
  have hfac : (4 * (p : ℝ) ^ 2) * (Real.pi ^ 2 / (Nat.factorial 2 : ℝ)) =
      2 * Real.pi ^ 2 * (p : ℝ) ^ 2 := by
    norm_num
    ring
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (p : ℝ) ^ 2)]
  rw [hfac]

lemma volume_ballSet_gt (p : ℕ) (A B : ℤ) (hp : 0 < p) :
    (volume (ZSpan.fundamentalDomain (basis p A B hp)) * 2 ^
      Module.finrank ℝ (Fin 4 → ℝ)) < volume (ballSet p) :=
  by
  rw [volume_fundamentalDomain_basis p A B hp, volume_ballSet p hp]
  simp only [Module.finrank_fin_fun]
  have h16 : ((2 : ENNReal) ^ (4 : ℕ)) = ENNReal.ofReal 16 := by norm_num
  rw [h16]
  rw [← ENNReal.ofReal_mul (sq_nonneg (p : ℝ))]
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have hpi2 : (8 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hprod : (8 : ℝ) * (p : ℝ) ^ 2 < Real.pi ^ 2 * (p : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hpi2 hp2
  nlinarith

end NormLift

open NormLift

theorem exists_norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 + 1 = 0) :
    ∃ r s t u : ℤ, r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p) * s + (B : ZMod p) * t ∧
      (u : ZMod p) = (B : ZMod p) * s - (A : ZMod p) * t := by
  let b := NormLift.basis p A B hp
  let L : AddSubgroup (Fin 4 → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  have hcount : Countable L := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume := by
    simpa [L, b] using ZSpan.isAddFundamentalDomain' b volume
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 4 → ℝ) <
      volume (NormLift.ballSet p) := by
    simpa [b] using NormLift.volume_ballSet_gt p A B hp
  obtain ⟨x, hxne, hxmem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (μ := volume) (F := ZSpan.fundamentalDomain b) (s := NormLift.ballSet p) (L := L)
      hfund (NormLift.ballSet_symm p) (NormLift.ballSet_convex p) hvol
  let y : Fin 4 → ℝ := (x : Fin 4 → ℝ)
  have hyL : y ∈ Submodule.span ℤ (Set.range b) := by
    simpa [L, y] using x.property
  have hyne : y ≠ 0 := by
    intro h
    apply hxne
    apply Subtype.ext
    simpa [y] using h
  have hnorm_lt : ‖WithLp.toLp 2 y‖ < Real.sqrt (2 * (p : ℝ)) := by
    simpa [NormLift.ballSet, Metric.mem_ball, dist_zero_right, y] using hxmem
  have hsq_lt : ‖WithLp.toLp 2 y‖ ^ 2 < 2 * (p : ℝ) := by
    have habs : |‖WithLp.toLp 2 y‖| < |Real.sqrt (2 * (p : ℝ))| := by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hnorm_lt
    have hsq : ‖WithLp.toLp 2 y‖ ^ 2 < (Real.sqrt (2 * (p : ℝ))) ^ 2 :=
      sq_lt_sq.mpr habs
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hsum_lt : ∑ i : Fin 4, (y i) ^ 2 < 2 * (p : ℝ) := by
    have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)
    rw [h] at hsq_lt
    simpa using hsq_lt
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℤ) (v := b)).mp hyL
  let r : ℤ := (p : ℤ) * c 0 + A * c 2 + B * c 3
  let u : ℤ := (p : ℤ) * c 1 + B * c 2 - A * c 3
  let s : ℤ := c 2
  let t : ℤ := c 3
  have hy0 : y 0 = (r : ℝ) := by
    have h := congr_fun hc 0
    rw [← h, Fin.sum_univ_four]
    simp [b, NormLift.coe_basis, NormLift.mat, r]
    ring
  have hy1 : y 1 = (u : ℝ) := by
    have h := congr_fun hc 1
    rw [← h, Fin.sum_univ_four]
    simp [b, NormLift.coe_basis, NormLift.mat, u]
    ring
  have hy2 : y 2 = (s : ℝ) := by
    have h := congr_fun hc 2
    rw [← h, Fin.sum_univ_four]
    simp [b, NormLift.coe_basis, NormLift.mat, s]
  have hy3 : y 3 = (t : ℝ) := by
    have h := congr_fun hc 3
    rw [← h, Fin.sum_univ_four]
    simp [b, NormLift.coe_basis, NormLift.mat, t]
  have hsum_eq : ∑ i : Fin 4, (y i) ^ 2 =
      (r : ℝ) ^ 2 + (s : ℝ) ^ 2 + (t : ℝ) ^ 2 + (u : ℝ) ^ 2 := by
    rw [Fin.sum_univ_four]
    simp [hy0, hy1, hy2, hy3]
    ring
  rw [hsum_eq] at hsum_lt
  have hint_lt : r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 < 2 * (p : ℤ) := by
    have hreal : ((r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 : ℤ) : ℝ) < (2 * (p : ℤ) : ℝ) := by
      push_cast
      simpa using hsum_lt
    exact_mod_cast hreal
  have hSpos : 0 < r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 := by
    have hnonneg : 0 ≤ r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 :=
      by nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg u]
    have hne : r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 ≠ 0 := by
      intro hzero
      have hr2 : r ^ 2 = 0 := by
        nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg u]
      have hs2 : s ^ 2 = 0 := by
        nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg u]
      have ht2 : t ^ 2 = 0 := by
        nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg u]
      have hu2 : u ^ 2 = 0 := by
        nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg t, sq_nonneg u]
      have hr : r = 0 := sq_eq_zero_iff.mp hr2
      have hs : s = 0 := sq_eq_zero_iff.mp hs2
      have ht : t = 0 := sq_eq_zero_iff.mp ht2
      have hu : u = 0 := sq_eq_zero_iff.mp hu2
      apply hyne
      funext i
      fin_cases i <;> simp [hy0, hy1, hy2, hy3, hr, hs, ht, hu]
    rcases lt_or_eq_of_le hnonneg with hlt | heq
    · exact hlt
    · exact False.elim (hne heq.symm)
  have hr_mod : (r : ZMod p) =
      (A : ZMod p) * (s : ZMod p) + (B : ZMod p) * (t : ZMod p) := by
    simp [r, s, t]
  have hu_mod : (u : ZMod p) =
      (B : ZMod p) * (s : ZMod p) - (A : ZMod p) * (t : ZMod p) := by
    simp [u, s, t]
  have hSmod : ((r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hr_mod, hu_mod]
    calc
      ((A : ZMod p) * (s : ZMod p) + (B : ZMod p) * (t : ZMod p)) ^ 2 +
          (s : ZMod p) ^ 2 + (t : ZMod p) ^ 2 +
          ((B : ZMod p) * (s : ZMod p) - (A : ZMod p) * (t : ZMod p)) ^ 2
          = ((A : ZMod p) ^ 2 + (B : ZMod p) ^ 2 + 1) *
              ((s : ZMod p) ^ 2 + (t : ZMod p) ^ 2) := by ring
      _ = 0 := by rw [hab]; ring
  have hdvd : (p : ℤ) ∣ r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hSmod
  obtain ⟨k, hk⟩ := hdvd
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hkpos : 0 < k := by
    rw [← mul_pos_iff_of_pos_left hpz]
    rwa [← hk]
  have hklt : k < 2 := by
    rw [← mul_lt_mul_iff_right₀ hpz, ← hk]
    simpa [mul_comm] using hint_lt
  have hk1 : k = 1 := by omega
  have hSeq : r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 = (p : ℤ) := by
    rw [hk, hk1, mul_one]
  exact ⟨r, s, t, u, hSeq, hr_mod, hu_mod⟩

namespace OMA.A282058.H1Attempt
open OMA.S_oeis_a282058

theorem norm_lift (p : ℕ) (hp : 0 < p) (A B : ℤ)
    (hab : (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0) :
    ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p : ℤ) ∧
      (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
      (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t := by
  exact exists_norm_lift p hp A B hab


lemma zmod4_sq_cases (w : ZMod 4) : w ^ 2 = 0 ∨ w ^ 2 = 1 := by
  change Fin 4 at w
  fin_cases w <;> decide

lemma zmod4_two_mul_eq_two_mul_sq (w : ZMod 4) : 2 * w = 2 * w ^ 2 := by
  change Fin 4 at w
  fin_cases w <;> decide

lemma zmod4_two_odd (x : ℤ) (hx : x % 2 = 1) : (2 : ZMod 4) * (x : ZMod 4) = 2 := by
  obtain ⟨k, hk⟩ := Int.odd_iff.mpr hx
  rw [hk]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
  linear_combination (k : ZMod 4) * h4

lemma zmod4_cast_of_mod_four (y : ℤ) (hy : y % 4 = 2) : (y : ZMod 4) = 2 := by
  have h : (y : ZMod 4) = ((2 : ℤ) : ZMod 4) := (ZMod.intCast_eq_intCast_iff' y 2 4).mpr hy
  simpa using h

lemma zmod4_Y_zero (r s t u x y z : ZMod 4)
    (hx : 2 * x = 2) (hy : y = 2) (hz : z = 2)
    (hn : r^2 + s^2 + t^2 + u^2 = 3) :
    2*(s*t - r*u)*x + (r^2 - s^2 + t^2 - u^2)*y + 2*(t*u + r*s)*z = 0 := by
  have htwo := zmod4_two_mul_eq_two_mul_sq
  have h4 : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
  have hst : 2 * (s*t) = 2 * (s^2*t^2) := by
    calc 2*(s*t) = 2*(s*t)^2 := htwo (s*t)
      _ = 2*(s^2*t^2) := by ring
  have hru : 2 * (r*u) = 2 * (r^2*u^2) := by
    calc 2*(r*u) = 2*(r*u)^2 := htwo (r*u)
      _ = 2*(r^2*u^2) := by ring
  have hred : 2*(s*t - r*u)*x + (r^2-s^2+t^2-u^2)*y + 2*(t*u+r*s)*z
      = 2*(s^2*t^2 - r^2*u^2 + r^2 - s^2 + t^2 - u^2) := by
    rw [hy, hz]
    linear_combination (s*t - r*u) * hx + hst - hru + (t*u + r*s) * h4
  rw [hred]
  rcases zmod4_sq_cases r with hr | hr <;>
  rcases zmod4_sq_cases s with hs | hs <;>
  rcases zmod4_sq_cases t with ht | ht <;>
  rcases zmod4_sq_cases u with hu | hu
  all_goals rw [hr, hs, ht, hu] at hn ⊢
  all_goals first | exact absurd hn (by decide) | decide

lemma zmod4_Z_zero (r s t u x y z : ZMod 4)
    (hx : 2 * x = 2) (hy : y = 2) (hz : z = 2)
    (hn : r^2 + s^2 + t^2 + u^2 = 3) :
    2*(s*u + r*t)*x + 2*(t*u - r*s)*y + (r^2 - s^2 - t^2 + u^2)*z = 0 := by
  have htwo := zmod4_two_mul_eq_two_mul_sq
  have h4 : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
  have hsu : 2 * (s*u) = 2 * (s^2*u^2) := by
    calc 2*(s*u) = 2*(s*u)^2 := htwo (s*u)
      _ = 2*(s^2*u^2) := by ring
  have hrt : 2 * (r*t) = 2 * (r^2*t^2) := by
    calc 2*(r*t) = 2*(r*t)^2 := htwo (r*t)
      _ = 2*(r^2*t^2) := by ring
  have hred : 2*(s*u + r*t)*x + 2*(t*u - r*s)*y + (r^2-s^2-t^2+u^2)*z
      = 2*(s^2*u^2 + r^2*t^2 + r^2 - s^2 - t^2 + u^2) := by
    rw [hy, hz]
    linear_combination (s*u + r*t) * hx + hsu + hrt + (t*u - r*s) * h4
  rw [hred]
  rcases zmod4_sq_cases r with hr | hr <;>
  rcases zmod4_sq_cases s with hs | hs <;>
  rcases zmod4_sq_cases t with ht | ht <;>
  rcases zmod4_sq_cases u with hu | hu
  all_goals rw [hr, hs, ht, hu] at hn ⊢
  all_goals first | exact absurd hn (by decide) | decide

theorem switch_type
    (normLift : ∀ (p : ℕ), 0 < p → ∀ A B : ℤ,
      (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0 →
      ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p:ℤ) ∧
        (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
        (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t)
    {n p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (hd : p ∣ 8*n+1)
    {x y z : ℤ} (eq : x^2+y^2+z^2 = 8*(n:ℤ)+1)
    (hx : x % 2 = 1) (hy : y % 4 = 2) (hz : z % 4 = 2) :
    ∃ a b c : ℤ, a^2+b^2+c^2 = 8*(n:ℤ)+1 ∧ a % 2 = 1 ∧ b % 4 = 0 ∧ c % 4 = 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hD : (8 : ZMod p) * (n : ZMod p) + 1 = 0 := by
    have hnat : ((8*n+1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (8*n+1) p).mpr hd
    push_cast at hnat
    simpa using hnat
  have hsum : (x : ZMod p)^2 + (y : ZMod p)^2 + (z : ZMod p)^2 = 0 := by
    have heqZ : ((x^2+y^2+z^2 : ℤ) : ZMod p) = ((8*(n:ℤ)+1 : ℤ) : ZMod p) := by rw [eq]
    push_cast at heqZ
    rw [hD] at heqZ
    simpa using heqZ
  have hnull_exists : ∃ A B : ZMod p,
      A^2 + B^2 + 1 = 0 ∧
      -B * (x : ZMod p) + A * (y : ZMod p) + (z : ZMod p) = 0 := by
    by_cases hz0 : (z : ZMod p) = 0
    · have hy0 : (y : ZMod p) = 0 := by
        by_contra hyne
        have hxsq : (x : ZMod p)^2 = - (y : ZMod p)^2 := by
          rw [hz0] at hsum
          linear_combination hsum
        exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hyne hxsq) hp
      have hx0 : (x : ZMod p) = 0 := by
        have hx2 : (x : ZMod p)^2 = 0 := by
          rw [hy0, hz0] at hsum
          simpa using hsum
        exact (mul_eq_zero.mp (by simpa [sq] using hx2)).elim id id
      obtain ⟨A, B, hAB⟩ := ZMod.sq_add_sq p (-1)
      refine ⟨A, B, ?_, ?_⟩
      · linear_combination hAB
      · rw [hx0, hy0, hz0]
        ring
    · refine ⟨(y : ZMod p)/(z : ZMod p), -((x : ZMod p)/(z : ZMod p)), ?_, ?_⟩
      · field_simp [hz0]
        linear_combination hsum
      · field_simp [hz0]
        linear_combination hsum
  obtain ⟨A, B, hAB, hnull⟩ := hnull_exists
  let Ai : ℤ := (A.val : ℤ)
  let Bi : ℤ := (B.val : ℤ)
  have hAi : (Ai : ZMod p) = A := by
    simp [Ai]
  have hBi : (Bi : ZMod p) = B := by
    simp [Bi]
  have hABi : (Ai : ZMod p)^2 + (Bi : ZMod p)^2 + 1 = 0 := by
    rw [hAi, hBi]
    exact hAB
  obtain ⟨r, s, t, u, hnorm, hr, hu⟩ := normLift p hp_pos Ai Bi hABi
  have hr' : (r : ZMod p) = A * (s : ZMod p) + B * (t : ZMod p) := by
    simpa [hAi, hBi] using hr
  have hu' : (u : ZMod p) = B * (s : ZMod p) - A * (t : ZMod p) := by
    simpa [hAi, hBi] using hu
  let X : ℤ := (r^2+s^2-t^2-u^2)*x + 2*(s*t+r*u)*y + 2*(s*u-r*t)*z
  let Y : ℤ := 2*(s*t-r*u)*x + (r^2-s^2+t^2-u^2)*y + 2*(t*u+r*s)*z
  let Z : ℤ := 2*(s*u+r*t)*x + 2*(t*u-r*s)*y + (r^2-s^2-t^2+u^2)*z
  have hz' : (z : ZMod p) = B * (x : ZMod p) - A * (y : ZMod p) := by
    linear_combination hnull
  have hXp : (X : ZMod p) = 0 := by
    simp only [X]
    push_cast
    rw [hr', hu', hz']
    linear_combination ((s : ZMod p)^2 * (x : ZMod p) + 2*(s : ZMod p)*(t : ZMod p)*(y : ZMod p) - (t : ZMod p)^2*(x : ZMod p)) * hAB
  have hYp : (Y : ZMod p) = 0 := by
    simp only [Y]
    push_cast
    rw [hr', hu', hz']
    linear_combination (-(s : ZMod p)^2*(y : ZMod p) + 2*(s : ZMod p)*(t : ZMod p)*(x : ZMod p) + (t : ZMod p)^2*(y : ZMod p)) * hAB
  have hZp : (Z : ZMod p) = 0 := by
    simp only [Z]
    push_cast
    rw [hr', hu', hz']
    linear_combination (((s : ZMod p)^2 + (t : ZMod p)^2) * (B*(x : ZMod p) - A*(y : ZMod p))) * hAB
  have hdvdX : (p : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).mp hXp
  have hdvdY : (p : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y p).mp hYp
  have hdvdZ : (p : ℤ) ∣ Z := (ZMod.intCast_zmod_eq_zero_iff_dvd Z p).mp hZp
  obtain ⟨a, haX⟩ := hdvdX
  obtain ⟨b, hbY⟩ := hdvdY
  obtain ⟨c, hcZ⟩ := hdvdZ
  have hnorm_id : X^2 + Y^2 + Z^2 = (r^2+s^2+t^2+u^2)^2 * (x^2+y^2+z^2) := by
    simp only [X, Y, Z]
    ring
  have hnorm_eq : a^2 + b^2 + c^2 = 8*(n:ℤ)+1 := by
    have h1 : X^2 + Y^2 + Z^2 = (p:ℤ)^2 * (8*(n:ℤ)+1) := by
      rw [hnorm_id, hnorm, eq]
    rw [haX, hbY, hcZ] at h1
    have h2 : (p:ℤ)^2 * (a^2+b^2+c^2) = (p:ℤ)^2 * (8*(n:ℤ)+1) := by
      rw [← h1]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp_prime.ne_zero)) h2
  have hy4 : (y : ZMod 4) = 2 := zmod4_cast_of_mod_four y hy
  have hz4 : (z : ZMod 4) = 2 := zmod4_cast_of_mod_four z hz
  have hx2 : (2 : ZMod 4) * (x : ZMod 4) = 2 := zmod4_two_odd x hx
  have hp4Z : ((p : ℤ) : ZMod 4) = 3 := by
    have hp4 : ((p : ℤ) : ZMod 4) = ((3 : ℤ) : ZMod 4) := by
      rw [ZMod.intCast_eq_intCast_iff']
      norm_num
      exact_mod_cast hp
    simpa using hp4
  have hnorm4 : (r : ZMod 4)^2 + (s : ZMod 4)^2 + (t : ZMod 4)^2 + (u : ZMod 4)^2 = 3 := by
    have h := congrArg (fun w : ℤ => (w : ZMod 4)) hnorm
    have hL : (((r^2+s^2+t^2+u^2 : ℤ) : ZMod 4)) =
        (r : ZMod 4)^2 + (s : ZMod 4)^2 + (t : ZMod 4)^2 + (u : ZMod 4)^2 := by
      push_cast
      ring
    rw [hL, hp4Z] at h
    exact h
  have hY4 : (Y : ZMod 4) = 0 := by
    simp only [Y]
    push_cast
    exact zmod4_Y_zero (r : ZMod 4) (s : ZMod 4) (t : ZMod 4) (u : ZMod 4)
      (x : ZMod 4) (y : ZMod 4) (z : ZMod 4) hx2 hy4 hz4 hnorm4
  have hZ4 : (Z : ZMod 4) = 0 := by
    simp only [Z]
    push_cast
    exact zmod4_Z_zero (r : ZMod 4) (s : ZMod 4) (t : ZMod 4) (u : ZMod 4)
      (x : ZMod 4) (y : ZMod 4) (z : ZMod 4) hx2 hy4 hz4 hnorm4
  have hbZ4 : ((p : ℤ) : ZMod 4) * (b : ZMod 4) = 0 := by
    have h : (((p : ℤ) * b : ℤ) : ZMod 4) = 0 := by
      rw [← hbY]
      exact hY4
    simpa [Int.cast_mul] using h
  have hcZ4 : ((p : ℤ) : ZMod 4) * (c : ZMod 4) = 0 := by
    have h : (((p : ℤ) * c : ℤ) : ZMod 4) = 0 := by
      rw [← hcZ]
      exact hZ4
    simpa [Int.cast_mul] using h
  have hb4z : (b : ZMod 4) = 0 := by
    have h1 : (3 : ZMod 4) * (b : ZMod 4) = 0 := by
      rw [← hp4Z]
      exact hbZ4
    have h33 : (3 : ZMod 4) * 3 = 1 := by decide
    calc (b : ZMod 4) = ((3 : ZMod 4) * 3) * (b : ZMod 4) := by rw [h33, one_mul]
      _ = (3 : ZMod 4) * ((3 : ZMod 4) * (b : ZMod 4)) := by ring
      _ = 0 := by rw [h1, mul_zero]
  have hc4z : (c : ZMod 4) = 0 := by
    have h1 : (3 : ZMod 4) * (c : ZMod 4) = 0 := by
      rw [← hp4Z]
      exact hcZ4
    have h33 : (3 : ZMod 4) * 3 = 1 := by decide
    calc (c : ZMod 4) = ((3 : ZMod 4) * 3) * (c : ZMod 4) := by rw [h33, one_mul]
      _ = (3 : ZMod 4) * ((3 : ZMod 4) * (c : ZMod 4)) := by ring
      _ = 0 := by rw [h1, mul_zero]
  have hb_mod : b % 4 = 0 := (Int.dvd_iff_emod_eq_zero).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd b 4).mp hb4z)
  have hc_mod : c % 4 = 0 := (Int.dvd_iff_emod_eq_zero).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd c 4).mp hc4z)
  have ha_mod : a % 2 = 1 := by
    have hb2 : (b : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h4 : (4 : ℤ) ∣ b := (Int.dvd_iff_emod_eq_zero).2 hb_mod
      exact dvd_trans (by norm_num : (2:ℤ) ∣ 4) h4
    have hc2 : (c : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h4 : (4 : ℤ) ∣ c := (Int.dvd_iff_emod_eq_zero).2 hc_mod
      exact dvd_trans (by norm_num : (2:ℤ) ∣ 4) h4
    have heq2 : (a : ZMod 2)^2 + (b : ZMod 2)^2 + (c : ZMod 2)^2 = 1 := by
      have h := congrArg (fun w : ℤ => (w : ZMod 2)) hnorm_eq
      push_cast at h
      rw [hb2, hc2] at h
      have h8 : (8 : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff 8 2).mpr (by norm_num)
      have hR : (8 : ZMod 2) * (n : ZMod 2) + 1 = 1 := by
        rw [h8, zero_mul, zero_add]
      rw [hR] at h
      simpa [hb2, hc2] using h
    rcases Int.emod_two_eq_zero_or_one a with ha0 | ha1
    · exfalso
      have haZ : (a : ZMod 2) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
        exact ha0
      rw [haZ, hb2, hc2] at heq2
      have h01 : (0 : ZMod 2) = 1 := by simpa using heq2
      exact absurd h01 (by decide)
    · exact ha1
  exact ⟨a, b, c, hnorm_eq, ha_mod, hb_mod, hc_mod⟩


private lemma sq_mod8_of_mod4_eq_zero (t : ℤ) (h : t % 4 = 0) : t^2 % 8 = 0 := by
  have ht : t = 4 * (t / 4) := by omega
  rw [ht]
  have h' : (4 * (t / 4)) ^ 2 = 8 * (2 * (t / 4) ^ 2) := by ring
  rw [h']; simp

private lemma sq_mod8_of_mod4_eq_two (t : ℤ) (h : t % 4 = 2) : t^2 % 8 = 4 := by
  have ht : t = 4 * (t / 4) + 2 := by omega
  rw [ht]
  have h' : (4 * (t / 4) + 2) ^ 2 = 8 * (2 * (t / 4)^2 + 2 * (t / 4)) + 4 := by ring
  rw [h']; simp

private lemma sq_mod8_of_odd (t : ℤ) (h : t % 2 = 1) : t^2 % 8 = 1 := by
  have h4 : t % 4 = 1 ∨ t % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · have ht : t = 4 * (t / 4) + 1 := by omega
    rw [ht]
    have h' : (4 * (t / 4) + 1)^2 = 8 * (2*(t/4)^2 + (t/4)) + 1 := by ring
    rw [h']; simp
  · have ht : t = 4 * (t / 4) + 3 := by omega
    rw [ht]
    have h' : (4 * (t / 4) + 3)^2 = 8 * (2*(t/4)^2 + 3*(t/4) + 1) + 1 := by ring
    rw [h']; simp

private lemma sq_mod8_cases (t : ℤ) : t^2 % 8 = 0 ∨ t^2 % 8 = 1 ∨ t^2 % 8 = 4 := by
  have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · left; exact sq_mod8_of_mod4_eq_zero t h4
  · right; left
    have : t % 2 = 1 := by omega
    exact sq_mod8_of_odd t this
  · right; right; exact sq_mod8_of_mod4_eq_two t h4
  · right; left
    have : t % 2 = 1 := by omega
    exact sq_mod8_of_odd t this

private lemma mod4_eq_zero_of_sq_mod8_eq_zero (t : ℤ) (h : t^2 % 8 = 0) : t % 4 = 0 := by
  have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · exact h4
  · exfalso; have := sq_mod8_of_odd t (by omega); omega
  · exfalso; have := sq_mod8_of_mod4_eq_two t h4; omega
  · exfalso; have := sq_mod8_of_odd t (by omega); omega

private lemma mod4_eq_two_of_sq_mod8_eq_four (t : ℤ) (h : t^2 % 8 = 4) : t % 4 = 2 := by
  have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · exfalso; have := sq_mod8_of_mod4_eq_zero t h4; omega
  · exfalso; have := sq_mod8_of_odd t (by omega); omega
  · exact h4
  · exfalso; have := sq_mod8_of_odd t (by omega); omega

private lemma odd_of_sq_mod8_eq_one (t : ℤ) (h : t^2 % 8 = 1) : t % 2 = 1 := by
  have h4 : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · exfalso; have := sq_mod8_of_mod4_eq_zero t h4; omega
  · omega
  · exfalso; have := sq_mod8_of_mod4_eq_two t h4; omega
  · omega

private lemma two_sq_pattern (n : ℕ) (u v : ℤ)
    (h : u^2 + v^2 = 8*(n:ℤ)+1) :
    (u % 2 = 1 ∧ v % 4 = 0) ∨ (v % 2 = 1 ∧ u % 4 = 0) := by
  have hsum : (u^2 + v^2) % 8 = 1 := by rw [h]; omega
  have hs : (u^2 % 8 + v^2 % 8) % 8 = 1 := by
    rw [← Int.add_emod]; exact hsum
  rcases sq_mod8_cases u with hu | hu | hu <;> rcases sq_mod8_cases v with hv | hv | hv
  · exfalso; rw [hu, hv] at hs; norm_num at hs
  · right; exact ⟨odd_of_sq_mod8_eq_one v hv, mod4_eq_zero_of_sq_mod8_eq_zero u hu⟩
  · exfalso; rw [hu, hv] at hs; norm_num at hs
  · left; exact ⟨odd_of_sq_mod8_eq_one u hu, mod4_eq_zero_of_sq_mod8_eq_zero v hv⟩
  · exfalso; rw [hu, hv] at hs; norm_num at hs
  · exfalso; rw [hu, hv] at hs; norm_num at hs
  · exfalso; rw [hu, hv] at hs; norm_num at hs
  · exfalso; rw [hu, hv] at hs; norm_num at hs
  · exfalso; rw [hu, hv] at hs; norm_num at hs

private lemma pair_mod4_of_sq_sum_mod8_zero (v w : ℤ)
    (h : (v^2 + w^2) % 8 = 0) :
    (v % 4 = 0 ∧ w % 4 = 0) ∨ (v % 4 = 2 ∧ w % 4 = 2) := by
  have hs : (v^2 % 8 + w^2 % 8) % 8 = 0 := by
    rw [← Int.add_emod]; exact h
  rcases sq_mod8_cases v with hv | hv | hv <;> rcases sq_mod8_cases w with hw | hw | hw
  · left; exact ⟨mod4_eq_zero_of_sq_mod8_eq_zero v hv, mod4_eq_zero_of_sq_mod8_eq_zero w hw⟩
  · exfalso; rw [hv, hw] at hs; norm_num at hs
  · exfalso; rw [hv, hw] at hs; norm_num at hs
  · exfalso; rw [hv, hw] at hs; norm_num at hs
  · exfalso; rw [hv, hw] at hs; norm_num at hs
  · exfalso; rw [hv, hw] at hs; norm_num at hs
  · exfalso; rw [hv, hw] at hs; norm_num at hs
  · exfalso; rw [hv, hw] at hs; norm_num at hs
  · right; exact ⟨mod4_eq_two_of_sq_mod8_eq_four v hv, mod4_eq_two_of_sq_mod8_eq_four w hw⟩

private lemma sq_mod2_eq (t : ℤ) : t^2 % 2 = t % 2 := by
  have h2 : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · have ht : t = 2 * (t / 2) := by omega
    rw [ht]
    have h' : (2 * (t / 2)) ^ 2 = 2 * (2 * (t / 2)^2) := by ring
    rw [h']; simp
  · have ht : t = 2 * (t / 2) + 1 := by omega
    rw [ht]
    have h' : (2 * (t / 2) + 1)^2 = 2 * (2 * (t/2)^2 + 2*(t/2)) + 1 := by ring
    rw [h']; simp

private lemma exists_odd_of_three_sq (n : ℕ) (u v w : ℤ)
    (h : u^2 + v^2 + w^2 = 8*(n:ℤ)+1) : u % 2 = 1 ∨ v % 2 = 1 ∨ w % 2 = 1 := by
  have hsum2 : (u^2 + v^2 + w^2) % 2 = 1 := by rw [h]; omega
  have hu := sq_mod2_eq u
  have hv := sq_mod2_eq v
  have hw := sq_mod2_eq w
  omega

private lemma finish_three
    (switch_type : ∀ {n p : ℕ} [Fact p.Prime], p % 4 = 3 → p ∣ 8*n+1 →
      ∀ {x y z : ℤ}, x^2+y^2+z^2 = 8*(n:ℤ)+1 → x % 2 = 1 → y % 4 = 2 → z % 4 = 2 →
      ∃ a b c : ℤ, a^2+b^2+c^2 = 8*(n:ℤ)+1 ∧ a % 2 = 1 ∧ b % 4 = 0 ∧ c % 4 = 0)
    (n p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hpdvd : p ∣ 8*n+1)
    (u v w : ℤ) (h : u^2 + v^2 + w^2 = 8*(n:ℤ)+1) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = 8*(n:ℤ)+1 ∧ x % 2 = 1 ∧ y % 4 = 0 ∧ z % 4 = 0 := by
  have handle : ∀ x y z : ℤ,
      x^2 + y^2 + z^2 = 8*(n:ℤ)+1 → x % 2 = 1 →
      ∃ a b c : ℤ, a^2+b^2+c^2 = 8*(n:ℤ)+1 ∧ a % 2 = 1 ∧ b % 4 = 0 ∧ c % 4 = 0 := by
    intro x y z hsum hx
    have hx8 : x^2 % 8 = 1 := sq_mod8_of_odd x hx
    have hyz : (y^2 + z^2) % 8 = 0 := by omega
    rcases pair_mod4_of_sq_sum_mod8_zero y z hyz with ⟨hy4, hz4⟩ | ⟨hy4, hz4⟩
    · exact ⟨x, y, z, hsum, hx, hy4, hz4⟩
    · exact switch_type hp4 hpdvd hsum hx hy4 hz4
  rcases exists_odd_of_three_sq n u v w h with hu | hv | hw
  · exact handle u v w h hu
  · exact handle v u w (by linarith) hv
  · exact handle w u v (by linarith) hw

theorem start_odd_zero
    (switch_type : ∀ {n p : ℕ} [Fact p.Prime], p % 4 = 3 → p ∣ 8*n+1 →
      ∀ {x y z : ℤ}, x^2+y^2+z^2 = 8*(n:ℤ)+1 → x % 2 = 1 → y % 4 = 2 → z % 4 = 2 →
      ∃ a b c : ℤ, a^2+b^2+c^2 = 8*(n:ℤ)+1 ∧ a % 2 = 1 ∧ b % 4 = 0 ∧ c % 4 = 0)
    (three : ∀ m : ℕ, 0 < m → (∀ a b : ℕ, m ≠ 4^a*(8*b+7)) →
      ∃ x y z : ℤ, x^2+y^2+z^2 = (m:ℤ))
    (n : ℕ) :
    ∃ x y z : ℤ, x^2+y^2+z^2 = 8*(n:ℤ)+1 ∧ x % 2 = 1 ∧ y % 4 = 0 ∧ z % 4 = 0 := by
  by_cases htwo : ∃ a b : ℕ, 8*n+1 = a^2 + b^2
  · rcases htwo with ⟨a, b, hab⟩
    have hInt : (a:ℤ)^2 + (b:ℤ)^2 = 8*(n:ℤ)+1 := by
      have hcast : ((8*n+1 : ℕ) : ℤ) = ((a^2 + b^2 : ℕ) : ℤ) := by exact_mod_cast hab
      push_cast at hcast
      linarith
    rcases two_sq_pattern n (a:ℤ) (b:ℤ) hInt with ⟨ha_odd, hb4⟩ | ⟨hb_odd, ha4⟩
    · refine ⟨(a:ℤ), (b:ℤ), 0, ?_, ha_odd, hb4, ?_⟩
      · linarith
      · norm_num
    · refine ⟨(b:ℤ), (a:ℤ), 0, ?_, hb_odd, ha4, ?_⟩
      · linarith
      · norm_num
  · have hnot : ¬ (∀ q ∈ (8*n+1).primeFactors, q % 4 = 3 → Even (padicValNat q (8*n+1))) := by
      intro h
      exact htwo (Nat.eq_sq_add_sq_iff.mpr h)
    push Not at hnot
    rcases hnot with ⟨p, hp_mem, hp4, hp_not_even⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ 8*n+1 := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp_prime⟩
    have hform : ∀ a b : ℕ, 8*n+1 ≠ 4^a * (8*b+7) := by
      intro a b hab
      rcases a with _ | a
      · simp only [pow_zero, one_mul] at hab
        omega
      · have hdvd : 4 ∣ 8*n+1 := by
          rw [hab]
          exact ⟨4^a * (8*b+7), by rw [pow_succ]; ring⟩
        rcases hdvd with ⟨k, hk⟩
        omega
    have hpos : 0 < 8*n+1 := by omega
    rcases three (8*n+1) hpos hform with ⟨u, v, w, huvw⟩
    have hsum : u^2 + v^2 + w^2 = 8*(n:ℤ)+1 := by
      rw [huvw]; push_cast; ring
    exact finish_three switch_type n p hp4 hp_dvd u v w hsum

theorem good_mod_five_H1
    (startA : ∀ n : ℕ, ∃ x y z : ℤ,
      x^2+y^2+z^2 = 8*(n:ℤ)+1 ∧ x%2=1 ∧ y%4=0 ∧ z%4=0)
    (n : ℕ) (hn : 1029 < n) (hs : Squarefree (8*n+1))
    (h5 : (8*n+1)%5 = 1 ∨ (8*n+1)%5 = 4) :
    OMA.S_oeis_a282058.IsTriPlusTwoOddSq n := by
  obtain ⟨x, y, z, hrepr, hx, hy, hz⟩ := startA n
  have hnonzero : 0 < y^2 + z^2 := by
    by_contra hnot
    have hle : y^2 + z^2 ≤ 0 := le_of_not_gt hnot
    have hy' : 0 ≤ y^2 := sq_nonneg y
    have hz' : 0 ≤ z^2 := sq_nonneg z
    have hy2 : y^2 = 0 := by omega
    have hz2 : z^2 = 0 := by omega
    have hy0 : y = 0 := sq_eq_zero_iff.mp hy2
    have hz0 : z = 0 := sq_eq_zero_iff.mp hz2
    have hxx : x * x = 8*(n:ℤ)+1 := by
      have htmp := hrepr
      rw [hy0, hz0] at htmp
      simpa [pow_two] using htmp
    have hnat : x.natAbs * x.natAbs = 8*n+1 := by
      have hcast : ((x.natAbs * x.natAbs : ℕ) : ℤ) = ((8*n+1 : ℕ) : ℤ) := by
        rw [Int.natAbs_mul_self, hxx]
        push_cast
        rfl
      exact Nat.cast_injective hcast
    have hunit : x.natAbs = 1 := by
      have hdiv : x.natAbs * x.natAbs ∣ 8*n+1 := ⟨1, by rw [Nat.mul_one, hnat]⟩
      exact Nat.isUnit_iff.mp (hs x.natAbs hdiv)
    rw [hunit] at hnat
    omega
  have h5z : ((8*(n:ℤ)+1) % 5 = 1 ∨ (8*(n:ℤ)+1) % 5 = 4) := by
    have hcast : ((8*n+1 : ℕ) : ℤ) = 8*(n:ℤ)+1 := by
      push_cast
      rfl
    have hem : ((8*n+1 : ℕ) : ℤ) % 5 = (((8*n+1) % 5 : ℕ) : ℤ) :=
      (Int.natCast_emod (8*n+1) 5).symm
    rw [← hcast, hem]
    rcases h5 with h | h
    · left
      rw [h]
      norm_num
    · right
      rw [h]
      norm_num
  have h5sum : (x^2+y^2+z^2) % 5 = 1 ∨ (x^2+y^2+z^2) % 5 = 4 := by
    rw [hrepr]
    exact h5z
  obtain ⟨u, v, w, htotal, hu, hv, hw⟩ :=
    OMA.A282058.complete_mod_five (cross := OMA.A282058.five_cross)
      hx hy hz hnonzero h5sum
  have hnorm : u^2 + v^2 + w^2 = (1:ℤ)^2 * (8*(n:ℤ)+1) := by
    rw [htotal, hrepr]
    ring
  have hres := OMA.A282058.convert (p := 1) (m := n) hu hv hw hnorm
  have hdiv : (8*n+1)/8 = n := by omega
  simpa [hdiv] using hres

theorem startA_of_lemmas (nl : ∀ (p : ℕ), 0 < p → ∀ A B : ℤ,
      (A : ZMod p)^2 + (B : ZMod p)^2 + 1 = 0 →
      ∃ r s t u : ℤ, r^2+s^2+t^2+u^2 = (p:ℤ) ∧
        (r : ZMod p) = (A : ZMod p)*s + (B : ZMod p)*t ∧
        (u : ZMod p) = (B : ZMod p)*s - (A : ZMod p)*t)
    : ∀ n : ℕ, ∃ x y z : ℤ,
      x^2+y^2+z^2 = 8*(n:ℤ)+1 ∧ x%2=1 ∧ y%4=0 ∧ z%4=0 := fun n =>
  start_odd_zero (switch_type nl) Ankeny.sum_three_squares n

theorem step_H1 : OMA.R_oeis_a282058_R2_H1_R1.H1 := by
  intro n hn hs h3 h5
  exact good_mod_five_H1 (startA_of_lemmas norm_lift) n hn hs h5

end OMA.A282058.H1Attempt

theorem OMA.solution : OMA.R_oeis_a282058_R2_H1_R1.H1 := OMA.A282058.H1Attempt.step_H1
