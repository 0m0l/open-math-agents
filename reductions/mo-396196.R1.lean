import OMAStatements.S_mo_396196

-- Credit: @bigdegenenergy
namespace OMA.R_mo_396196_R1

open MeasureTheory
open OMA.S_mo_396196 (Homogeneous RankConditionAtZero ball lieAlgebra bracket)

/-- In weights `(1,2)`, the ball at `(1,0)` has a quadratic lower volume bound. -/
def H1 : Prop :=
  ∀ (m : ℕ) (X : Fin m → (Fin 2 → ℝ) → Fin 2 → ℝ) (α : Fin 2 → ℕ),
    α 0 = 1 → α 1 = 2 → (∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) →
    Homogeneous X α → RankConditionAtZero X →
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
      ENNReal.ofReal (c * r ^ 2) ≤ volume (ball X (Pi.single 0 1) r)

/-- Local lower ball-box estimate off the planar `(1,2)` case. Universal membership
in bracket-closed families encodes a bracket word of the stated length. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (α : Fin n → ℕ),
    1 ≤ n → (∀ e : n = 2, α (Fin.cast e.symm 0) ≠ 1 ∨ α (Fin.cast e.symm 1) ≠ 2) →
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) → Homogeneous X α → RankConditionAtZero X →
    ∀ (x : Fin n → ℝ) (Y : Fin n → (Fin n → ℝ) → Fin n → ℝ) (d : Fin n → ℕ),
      (∀ i, 0 < d i) →
      (∀ (S : ℕ → Set ((Fin n → ℝ) → Fin n → ℝ)),
        (∀ j, X j ∈ S 1) →
        (∀ p q U V, U ∈ S p → V ∈ S q → bracket U V ∈ S (p + q)) →
        ∀ i, Y i ∈ S (d i)) →
      LinearIndependent ℝ (fun i => Y i x) →
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ r : ℝ, 0 < r → r < ε →
        ENNReal.ofReal (c * r ^ (∑ i, d i)) ≤ volume (ball X x r)

/-- The algebraic frame-shortening step off the planar `(1,2)` case. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) (α : Fin n → ℕ),
    1 ≤ n → (∀ e : n = 2, α (Fin.cast e.symm 0) ≠ 1 ∨ α (Fin.cast e.symm 1) ≠ 2) →
    (∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) → Homogeneous X α → RankConditionAtZero X →
    Module.finrank ℝ (lieAlgebra X) ≠ n →
    ∃ (x : Fin n → ℝ) (Y : Fin n → (Fin n → ℝ) → Fin n → ℝ) (d : Fin n → ℕ),
      (∀ i, 0 < d i) ∧
      (∀ (S : ℕ → Set ((Fin n → ℝ) → Fin n → ℝ)),
        (∀ j, X j ∈ S 1) →
        (∀ p q U V, U ∈ S p → V ∈ S q → bracket U V ∈ S (p + q)) →
        ∀ i, Y i ∈ S (d i)) ∧
      LinearIndependent ℝ (fun i => Y i x) ∧ (∑ i, d i) < ∑ i, α i

lemma growth_incompatible {C c ε : ℝ} {d Q : ℕ}
    (hc : 0 < c) (hε : 0 < ε) (hd : d < Q)
    (h : ∀ r : ℝ, 0 < r → r < ε →
      ENNReal.ofReal (c * r ^ d) ≤ ENNReal.ofReal (C * r ^ Q)) : False := by
  let r := min (ε / 2) (min (1 / 2 : ℝ) (c / (2 * (|C| + 1))))
  have hden : 0 < 2 * (|C| + 1) := by positivity
  have hr : 0 < r := lt_min (by positivity) (lt_min (by norm_num) (div_pos hc hden))
  have hrε : r < ε := (min_le_left ..).trans_lt (by linarith)
  have hr' : r ≤ 1 := (min_le_right ..).trans ((min_le_left ..).trans (by norm_num))
  have hb : r ≤ c / (2 * (|C| + 1)) := (min_le_right ..).trans (min_le_right ..)
  have hC : 0 ≤ C := by
    by_contra! hneg
    have hz := ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le (pow_nonneg hr.le Q))
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hc (pow_pos hr d)))) (hz ▸ h r hr hrε)
  have he := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (pow_nonneg hr.le Q))).mp (h r hr hrε)
  have hpow : r ^ (Q - d) ≤ r := by
    simpa using (pow_le_pow_of_le_one hr.le hr' (show 1 ≤ Q - d by omega))
  have hpower : r ^ Q = r ^ d * r ^ (Q - d) := by rw [← pow_add, Nat.add_sub_of_le hd.le]
  rw [hpower, ← mul_assoc, mul_comm C (r ^ d), mul_assoc] at he
  have hcancel : c ≤ C * r ^ (Q - d) := le_of_mul_le_mul_left
    (by simpa only [mul_comm c (r ^ d)] using he) (pow_pos hr d)
  have hsmall := (le_div_iff₀ hden).mp hb
  rw [abs_of_nonneg hC] at hsmall
  nlinarith [mul_le_mul_of_nonneg_left hpow hC]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_396196.main := by
  intro h1 h2 h3 n m X α hn hs hh hr hg
  obtain ⟨C, hC⟩ := hg
  classical
  by_cases hp : ∃ e : n = 2, α (Fin.cast e.symm 0) = 1 ∧ α (Fin.cast e.symm 1) = 2
  · obtain ⟨e, ha, hb⟩ := hp
    subst n
    obtain ⟨c, ε, hc, hε, hl⟩ := h1 m X α ha hb hs hh hr
    change α 0 = 1 at ha
    change α 1 = 2 at hb
    have hQ : ∑ i, α i = 3 := by simp [Fin.sum_univ_two, ha, hb]
    exact (growth_incompatible hc hε (show 2 < 3 by decide) (fun r hr' hrε => by
      simpa only [hC _ _ hr', hQ] using hl r hr' hrε)).elim
  · have hother : ∀ e : n = 2,
        α (Fin.cast e.symm 0) ≠ 1 ∨ α (Fin.cast e.symm 1) ≠ 2 := by
      intro e
      by_contra h
      push_neg at h
      exact hp ⟨e, h⟩
    by_contra hdim
    obtain ⟨x, Y, d, hd, hw, hi, hlt⟩ := h3 n m X α hn hother hs hh hr hdim
    obtain ⟨c, ε, hc, hε, hl⟩ := h2 n m X α hn hother hs hh hr x Y d hd hw hi
    exact growth_incompatible hc hε hlt (fun r hr' hrε => by
      simpa only [hC _ _ hr'] using hl r hr' hrε)

end OMA.R_mo_396196_R1
