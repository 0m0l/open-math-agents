import OMAStatements.S_mo_294411
import Mathlib

namespace OMA.MO294411

open OMA.S_mo_294411

open OMA.S_mo_294411

open MeasureTheory Module

theorem lam_chain (lam : ℕ → ℝ) (h0 : lam 0 = 1) (hrec : ∀ n, lam (n + 24) = lam n / 2 ^ n) :
    ∀ k : ℕ, lam (24 * (k + 1)) = 1 / 2 ^ (12 * k * (k + 1)) := by
  intro k
  induction k with
  | zero =>
    have h := hrec 0
    simpa [h0] using h
  | succ k ih =>
    have h := hrec (24 * (k + 1))
    have e : 24 * (k + 1 + 1) = 24 * (k + 1) + 24 := by ring
    rw [e, h, ih, div_div, ← pow_add]
    congr 2
    ring

theorem packing {N : ℕ} (b : Basis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (hmin : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → 2 ≤ ‖v‖) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2) ≤
      volume (ZSpan.fundamentalDomain b) * 2 ^ N := by
  by_contra hcon
  rw [not_le] at hcon
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  have hlt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 2) := by
    rw [hfin]
    exact hcon
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (fun x hx => by simpa using hx) (convex_ball 0 2) hlt
  have h2 : 2 ≤ ‖(x : EuclideanSpace ℝ (Fin N))‖ :=
    hmin (x : EuclideanSpace ℝ (Fin N)) x.2 (fun h => hx0 (Subtype.ext h))
  rw [Metric.mem_ball, dist_zero_right] at hxs
  linarith

theorem ball_vol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (192 + 24))) 2) =
    ENNReal.ofReal 2 ^ (192 + 24) *
      ENNReal.ofReal (Real.pi ^ 108 / (Nat.factorial 108 : ℝ)) := by
  have h1 : Real.sqrt Real.pi ^ (192 + 24) = Real.pi ^ 108 := by
    have e : (192 + 24 : ℕ) = 2 * 108 := by norm_num
    rw [e, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have h2 : Real.Gamma (((192 + 24 : ℕ) : ℝ) / 2 + 1) = (Nat.factorial 108 : ℝ) := by
    have e : ((192 + 24 : ℕ) : ℝ) / 2 + 1 = ((108 : ℕ) : ℝ) + 1 := by norm_num
    rw [e, Real.Gamma_nat_eq_factorial]
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, h1, h2]

theorem fact_lt : Nat.factorial 108 < 48 ^ 108 := by norm_num [Nat.factorial]

theorem num_fact : (1 : ℝ) / 16 ^ 108 < (3 : ℝ) ^ 108 / (Nat.factorial 108 : ℝ) := by
  have h : ((Nat.factorial 108 : ℕ) : ℝ) < 48 ^ 108 := by exact_mod_cast fact_lt
  have hf : (0 : ℝ) < (Nat.factorial 108 : ℝ) := by exact_mod_cast Nat.factorial_pos 108
  have e : (3 : ℝ) ^ 108 * 16 ^ 108 = 48 ^ 108 := by
    rw [← mul_pow]
    norm_num
  rw [div_lt_div_iff₀ (by positivity) hf, one_mul, e]
  exact h

theorem pow_id : (1 : ℝ) / 2 ^ 864 = (1 / 16 ^ 108) ^ 2 := by
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  have e : (2 : ℝ) ^ (4 * 108 * 2) = ((2 ^ 4) ^ 108) ^ 2 := by rw [pow_mul, pow_mul]
  have e' : (2 : ℝ) ^ 864 = ((2 ^ 4) ^ 108) ^ 2 := e
  rw [div_pow, one_pow, h16, e']

theorem main' :
    ∀ (lam : ℕ → ℝ)
      (b : (n : ℕ) → Basis (Fin (n + 24)) ℝ (EuclideanSpace ℝ (Fin (n + 24)))),
      lam 0 = 1 →
      (∀ n, lam (n + 24) = (volume (ZSpan.fundamentalDomain (b n))).toReal ^ 2) →
      (∀ n, ∀ v ∈ Submodule.span ℤ (Set.range (b n)), v ≠ 0 → 2 ≤ ‖v‖) →
      ¬ ∀ n, lam (n + 24) = lam n / 2 ^ n := by
  intro lam b h0 hvol hmin hrec
  have hk := lam_chain lam h0 hrec 8
  have i1 : 24 * (8 + 1) = 192 + 24 := by norm_num
  have i2 : 12 * 8 * (8 + 1) = 864 := by norm_num
  rw [i1, i2] at hk
  have hv := hvol 192
  have hp := packing (b 192) (hmin 192)
  rw [ball_vol] at hp
  have hfinite : volume (ZSpan.fundamentalDomain (b 192)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (b 192)).measure_lt_top.ne
  have hf : (0 : ℝ) < (Nat.factorial 108 : ℝ) := by exact_mod_cast Nat.factorial_pos 108
  have hc0 : (0 : ℝ) < Real.pi ^ 108 / (Nat.factorial 108 : ℝ) :=
    div_pos (pow_pos Real.pi_pos 108) hf
  have hle : Real.pi ^ 108 / (Nat.factorial 108 : ℝ) ≤
      (volume (ZSpan.fundamentalDomain (b 192))).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hfinite (by simp)) hp
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc0.le,
      ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.toReal_ofNat] at h1
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  rw [pow_id] at hk
  have hV0 : 0 ≤ (volume (ZSpan.fundamentalDomain (b 192))).toReal := ENNReal.toReal_nonneg
  have h16 : (0 : ℝ) ≤ 1 / 16 ^ 108 := by positivity
  have hsq : (volume (ZSpan.fundamentalDomain (b 192))).toReal ^ 2 = (1 / 16 ^ 108) ^ 2 := by
    rw [← hv, hk]
  have hD : (volume (ZSpan.fundamentalDomain (b 192))).toReal ≤ 1 / 16 ^ 108 :=
    (pow_le_pow_iff_left₀ hV0 h16 two_ne_zero).mp hsq.le
  have hB : (3 : ℝ) ^ 108 / (Nat.factorial 108 : ℝ) ≤
      Real.pi ^ 108 / (Nat.factorial 108 : ℝ) := by
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    gcongr
  exact absurd (lt_of_lt_of_le num_fact (hB.trans (hle.trans hD))) (lt_irrefl _)

end OMA.MO294411

theorem OMA.solution : type_of% @OMA.S_mo_294411.main := by
  exact OMA.MO294411.main'
