import OMAReductions.R_mo_67907_R1
import Mathlib

/-!
Upper bound `jlin (2m) <= 4 jlin m` for odd `m`. Given a feasible point `(I, a)` for `2m`, for
each `d | m` subtract the row at `2d` from the row at `d`: the even divisors cancel and the odd
ones are exactly the divisors of `m` above `d`. Halving gives a feasible point `(I/4, a/2)` for `m`.
The LP for `m` is bounded: weighting row `d` by `mu d` and using `a 1 = 0` (Moebius inversion)
gives `I * phi(m)/m <= d(m)`.
-/

open OMA.S_mo_67907

namespace OMA.P_mo_67907_R1_H1

theorem jl_moeb_sum (D : ℕ) :
    ∑ i ∈ D.divisors, (ArithmeticFunction.moebius i : ℝ) = if D = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F D) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h2
  exact h2

/-- Möbius inversion of the upward sums `A d = ∑_{d ∣ D ∣ n} a D` at `d = 1`. -/
theorem jl_moeb_identity (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      ∑ D ∈ n.divisors.filter (d ∣ ·), a D = a 1 := by
  classical
  have step1 : ∀ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      ∑ D ∈ n.divisors.filter (d ∣ ·), a D =
      ∑ D ∈ n.divisors, if d ∣ D then (ArithmeticFunction.moebius d : ℝ) * a D else 0 := by
    intro d _
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  have step2 : ∀ D ∈ n.divisors,
      (∑ d ∈ n.divisors, if d ∣ D then (ArithmeticFunction.moebius d : ℝ) * a D else 0) =
      a D * (if D = 1 then 1 else 0) := by
    intro D hD
    have hDn := Nat.dvd_of_mem_divisors hD
    have hset : n.divisors.filter (· ∣ D) = D.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, hdD⟩
        exact ⟨hdD, (Nat.pos_of_mem_divisors hD).ne'⟩
      · rintro ⟨hdD, _⟩
        exact ⟨⟨hdD.trans hDn, hn.ne'⟩, hdD⟩
    rw [← Finset.sum_filter, hset, ← jl_moeb_sum D, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  rw [Finset.sum_congr rfl step2]
  simp [hn.ne']

theorem jl_moeb_phi (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / d = (Nat.totient n : ℝ) / n := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun k => (Nat.totient k : ℝ)) (g := fun k => (k : ℝ))).mp
    (fun k _ => by exact_mod_cast Nat.sum_totient k) n hn
  rw [Nat.sum_divisorsAntidiagonal (f := fun i j => (ArithmeticFunction.moebius i : ℝ) * (j : ℝ))]
    at hinv
  rw [← hinv, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_div hdn hd0]
  field_simp

theorem jl_feas_zero (n : ℕ) : Feasible n 0 :=
  ⟨fun _ => 0, fun _ => le_rfl, rfl, fun d _ => by simp⟩

/-- The LP is bounded: weighting row `d` by `μ d` cancels the variables since `a 1 = 0`. -/
theorem jl_feas_bdd (n : ℕ) (hn : 0 < n) : BddAbove {I | Feasible n I} := by
  set c := ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / d with hcdef
  have hc : 0 < c := by
    rw [hcdef, jl_moeb_phi n hn]
    have : 0 < Nat.totient n := Nat.totient_pos.mpr hn
    positivity
  refine ⟨(n.divisors.card : ℝ) / c, fun I hI => ?_⟩
  obtain ⟨a, _, ha1, hrow⟩ := hI
  have hid := jl_moeb_identity n hn a
  rw [ha1] at hid
  have e1 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      (I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (I / d) -
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ∑ D ∈ n.divisors.filter (d ∣ ·), a D := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hIc : I * c = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      (I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D) := by
    rw [e1, hid, sub_zero, hcdef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hle : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
      (I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D) ≤ n.divisors.card := by
    calc _ ≤ ∑ d ∈ n.divisors, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have h1 := hrow d hd
          have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          have hr : |I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D| ≤ 1 :=
            abs_le.mpr ⟨h1.1, h1.2⟩
          calc _ ≤ |(ArithmeticFunction.moebius d : ℝ) *
                (I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D)| := le_abs_self _
            _ = |(ArithmeticFunction.moebius d : ℝ)| *
                |I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul hm hr (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
      _ = n.divisors.card := by simp
  rw [le_div_iff₀ hc]
  linarith

/-- Odd rows minus the matching even rows, halved, are feasible at a quarter of the value. -/
theorem jl_feas_half (m : ℕ) (hm : 0 < m) (hodd : Odd m) (I : ℝ)
    (h : Feasible (2 * m) I) : Feasible m (I / 4) := by
  classical
  obtain ⟨a, ha0, ha1, hrow⟩ := h
  refine ⟨fun D => a D / 2, fun D => div_nonneg (ha0 D) (by norm_num), by simp [ha1], ?_⟩
  intro d hd
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hdodd : Odd d := hodd.of_dvd_nat hdm
  have hd2m : d ∈ (2 * m).divisors := Nat.mem_divisors.mpr ⟨hdm.mul_left 2, by omega⟩
  have h2d : 2 * d ∈ (2 * m).divisors :=
    Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 hdm, by omega⟩
  have r1 := hrow d hd2m
  have r2 := hrow (2 * d) h2d
  have hsplit : ∑ D ∈ (2 * m).divisors.filter (d ∣ ·), a D =
      ∑ D ∈ (2 * m).divisors.filter (2 * d ∣ ·), a D + ∑ D ∈ m.divisors.filter (d ∣ ·), a D := by
    rw [← Finset.sum_filter_add_sum_filter_not ((2 * m).divisors.filter (d ∣ ·)) (2 * d ∣ ·)]
    congr 1
    · congr 1
      ext D
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, (Nat.dvd_mul_left d 2).trans h3⟩, h3⟩
    · congr 1
      ext D
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨⟨hD2m, _⟩, hdD⟩, hn2d⟩
        have hD2 : ¬ 2 ∣ D := fun h2 =>
          hn2d ((Nat.coprime_two_left.mpr hdodd).mul_dvd_of_dvd_of_dvd h2 hdD)
        have hDodd : Odd D := Nat.not_even_iff_odd.mp fun he => hD2 (even_iff_two_dvd.mp he)
        have hDm : D ∣ m := (Nat.coprime_two_right.mpr hDodd).dvd_of_dvd_mul_left hD2m
        exact ⟨⟨hDm, hm.ne'⟩, hdD⟩
      · rintro ⟨⟨hDm, _⟩, hdD⟩
        refine ⟨⟨⟨hDm.mul_left 2, by omega⟩, hdD⟩, fun h2d' => ?_⟩
        have h2m : 2 ∣ m := ((Nat.dvd_mul_right 2 d).trans h2d').trans hDm
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2m)
  rw [hsplit] at r1
  push_cast at r2
  rw [← Finset.sum_div]
  have e2 : I / (2 * (d : ℝ)) = I / d / 2 := by rw [div_div, mul_comm]
  have e4 : I / 4 / (d : ℝ) = I / d / 4 := by rw [div_div, div_div, mul_comm]
  rw [e2] at r2
  rw [e4]
  constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]

theorem test_H1 : ∀ m : ℕ, 0 < m → Odd m → jlin (2 * m) ≤ 4 * jlin m := by
  intro m hm hodd
  show sSup {I | Feasible (2 * m) I} ≤ 4 * sSup {I | Feasible m I}
  apply csSup_le ⟨0, jl_feas_zero _⟩
  intro I hI
  have h1 := le_csSup (jl_feas_bdd m hm) (jl_feas_half m hm hodd I hI)
  linarith

end OMA.P_mo_67907_R1_H1

theorem OMA.solution : OMA.R_mo_67907_R1.H1 := OMA.P_mo_67907_R1_H1.test_H1
