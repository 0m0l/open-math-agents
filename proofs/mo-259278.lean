import OMAStatements.S_mo_259278
import Mathlib

/-! Below its fixed point L = exp q the exponential iteration has a one-step
error at most q times the previous error. The tangent inequality for exp at
zero proves this without differentiating the iterates. -/

open OMA.S_mo_259278 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  let L := Real.exp q
  let a := q/L
  have hL : 0 < L := Real.exp_pos _
  have ha : 0 < a := div_pos h₀ hL
  have fixed : a*L = q := div_mul_cancel₀ _ hL.ne'
  have step (n : ℕ) : tower q (n+1) = Real.exp (a*tower q n) := by
    rw [tower, ← Real.exp_mul]
  have first : 1 < L := Real.one_lt_exp_iff.mpr h₀
  have below (n : ℕ) : tower q n < L := by
    induction n with
    | zero => exact first
    | succ n ih =>
      rw [step]
      exact Real.exp_lt_exp.mpr ((mul_lt_mul_of_pos_left ih ha).trans_eq fixed)
  have growing : StrictMono (tower q) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      rw [step]
      simpa [tower] using Real.one_lt_exp_iff.mpr ha
    | succ n ih =>
      calc
        tower q (n+1) = Real.exp (a*tower q n) := step n
        _ < Real.exp (a*tower q (n+1)) := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih ha)
        _ = _ := (step (n+1)).symm
  have contract (n : ℕ) : L-tower q (n+1) ≤ q*(L-tower q n) := by
    let x := tower q n
    have factor : Real.exp (a*x) = L * Real.exp (a*x-q) := by
      dsimp [L]
      rw [← Real.exp_add]
      ring_nf
    rw [step]
    change L-Real.exp (a*x) ≤ q*(L-x)
    rw [factor]
    have tangent := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*x-q)) hL.le
    nlinarith only [tangent, congrArg (fun z : ℝ => z*x) fixed]
  have error (n : ℕ) : L-tower q n ≤ q^n*(L-1) := by
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      exact (contract n).trans (by
        simpa only [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left ih h₀.le)
  have lim : Tendsto (fun n => L-tower q n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sub_nonneg.mpr (below n).le) error
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (L-1)
  exact ⟨growing,fun n => ⟨sub_nonneg.mpr (below n).le,error n⟩,
    by simpa using (tendsto_const_nhds (x:=L)).sub lim⟩
