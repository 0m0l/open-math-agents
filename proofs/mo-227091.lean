import OMAStatements.S_mo_227091
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open OMA.S_mo_227091

namespace OMA.P_mo_227091

theorem riccati_algebra (g k s m z : ℝ)
    (hg : g ^ 2 = k ^ 2 + 2 * s ^ 2 * m)
    (hd : (g + k) * z + 2 * g ≠ 0) :
    let v := 2 * m * z / ((g + k) * z + 2 * g)
    ((2 * m * (g * (z + 1))) * ((g + k) * z + 2 * g) -
      (2 * m * z) * ((g + k) * (g * (z + 1)))) / ((g + k) * z + 2 * g) ^ 2 =
      -k * v - (1 / 2 : ℝ) * s ^ 2 * v ^ 2 + m := by
  dsimp
  let d := (g + k) * z + 2 * g
  change ((2 * m * (g * (z + 1))) * d - (2 * m * z) * ((g + k) * (g * (z + 1)))) /
      d ^ 2 = -k * (2 * m * z / d) - (1 / 2 : ℝ) * s ^ 2 * (2 * m * z / d) ^ 2 + m
  have hpoly : -k * (2 * m * z) * d - (1 / 2 : ℝ) * s ^ 2 * (2 * m * z) ^ 2 +
      m * d ^ 2 = 4 * m * g ^ 2 * (z + 1) := by
    dsimp [d]
    linear_combination m * z ^ 2 * hg
  calc
    _ = (4 * m * g ^ 2 * (z + 1)) / d ^ 2 := by
      congr 1
      dsimp [d] <;> ring
    _ = _ := by
      rw [← hpoly]
      have hd' : d ≠ 0 := hd
      field_simp [hd'] <;> ring

end OMA.P_mo_227091

theorem OMA.solution : type_of% @OMA.S_mo_227091.main := by
  constructor
  · intro A B κ θ σ μ t hA hB
    have ht (x : ℝ) : deriv (fun s => cirAnsatz A B s x) t =
        (-deriv A t - deriv B t * x) * cirAnsatz A B t x := by
      unfold cirAnsatz
      have h : HasDerivAt (fun s => Real.exp (-A s - B s * x))
          (Real.exp (-A t - B t * x) * (-deriv A t - deriv B t * x)) t :=
        (hA.hasDerivAt.neg.sub (hB.hasDerivAt.mul_const x)).exp
      rw [h.deriv, mul_comm]
    have hx (x : ℝ) : HasDerivAt (fun y => cirAnsatz A B t y)
        ((-B t) * cirAnsatz A B t x) x := by
      unfold cirAnsatz
      have h := (((hasDerivAt_id' x).const_mul (B t)).const_sub (-A t)).exp
      simpa only [mul_one, mul_comm (Real.exp _) (-B t)] using h
    have hxx (x : ℝ) : deriv (deriv (fun y => cirAnsatz A B t y)) x =
        (-B t) * ((-B t) * cirAnsatz A B t x) := by
      rw [show deriv (fun y => cirAnsatz A B t y) =
        (fun y => (-B t) * cirAnsatz A B t y) from funext fun y => (hx y).deriv]
      exact ((hx x).const_mul (-B t)).deriv
    have hred (x : ℝ) :
        (deriv (fun s => cirAnsatz A B s x) t =
          κ * (θ - x) * deriv (fun y => cirAnsatz A B t y) x +
            (1 / 2 : ℝ) * σ ^ 2 * x * deriv (deriv (fun y => cirAnsatz A B t y)) x -
            μ * x * cirAnsatz A B t x) ↔
        -deriv A t - deriv B t * x =
          -(κ * θ * B t) + (κ * B t + (1 / 2 : ℝ) * σ ^ 2 * (B t) ^ 2 - μ) * x := by
      rw [ht, (hx x).deriv, hxx]
      have he : cirAnsatz A B t x ≠ 0 := Real.exp_ne_zero _
      rw [show κ * (θ - x) * (-B t * cirAnsatz A B t x) +
          (1 / 2 : ℝ) * σ ^ 2 * x * (-B t * (-B t * cirAnsatz A B t x)) -
          μ * x * cirAnsatz A B t x =
          (-(κ * θ * B t) + (κ * B t + (1 / 2 : ℝ) * σ ^ 2 * (B t) ^ 2 - μ) * x) *
          cirAnsatz A B t x by ring]
      exact ⟨mul_right_cancel₀ he, fun h => congrArg (fun a => a * cirAnsatz A B t x) h⟩
    constructor
    · intro h
      have h0 := (hred 0).mp (h 0)
      have h1 := (hred 1).mp (h 1)
      constructor <;> linarith only [h0, h1]
    · rintro ⟨ha, hb⟩ x
      apply (hred x).mpr
      rw [ha, hb]
      ring
  · intro κ σ μ hrad hmul
    constructor
    · simp [cirB]
    · intro t ht
      let g := Real.sqrt (κ ^ 2 + 2 * σ ^ 2 * μ)
      have hg : g ^ 2 = κ ^ 2 + 2 * σ ^ 2 * μ := Real.sq_sqrt hrad.le
      have hgpos : 0 < g := Real.sqrt_pos.2 hrad
      have hgk : 0 ≤ g + κ := by
        by_contra! hn
        nlinarith [mul_pos (show 0 < -κ - g by linarith)
          (show 0 < -κ + g by linarith)]
      let z := Real.exp (g * t) - 1
      have hz : 0 ≤ z := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hgpos.le ht))
      have hd : (g + κ) * z + 2 * g ≠ 0 :=
        (add_pos_of_nonneg_of_pos (mul_nonneg hgk hz) (by positivity)).ne'
      have hexp := (((hasDerivAt_id' t).const_mul g).exp).sub_const 1
      have hz' : HasDerivAt (fun u => Real.exp (g * u) - 1) (g * (z + 1)) t := by
        have heq : Real.exp (g * t) = z + 1 := by dsimp [z]; ring
        simpa only [mul_one, mul_comm (Real.exp _) g, ← heq] using hexp
      have hnum := hz'.const_mul (2 * μ)
      have hden := ((hz'.const_mul (g + κ)).add_const (2 * g))
      have hquot := hnum.div hden hd
      rw [OMA.P_mo_227091.riccati_algebra g κ σ μ z hg hd] at hquot
      exact hquot
