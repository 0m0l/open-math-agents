import OMAReductions.R_mo_322491_R1
import Mathlib

/-! A logarithmic discrepancy criterion for the signed prime-gap sum. -/

open Finset Filter
open scoped Topology

namespace OMA.R_mo_322491_R1_H2_R2

theorem sum_by_parts (a b : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, a k * b k) =
      (∑ j ∈ range n, a j) * b n + ∑ k ∈ range n, (∑ j ∈ range (k+1), a j) * (b k - b (k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun k => a k * b k) n, ih,
      sum_range_succ (fun k => (∑ j ∈ range (k+1), a j) * (b k - b (k+1))) n,
      sum_range_succ a n]
    ring

theorem log_potential {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hcomp : Real.log y ≤ 2*Real.log x) :
    (1-x/y)/(Real.log x)^2 ≤ 2*((Real.log x)⁻¹ - (Real.log y)⁻¹) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hL : 0 < Real.log x := Real.log_pos hx
  have hR : 0 < Real.log y := Real.log_pos (hx.trans_le hxy)
  have log_le : 1-x/y ≤ Real.log y - Real.log x := by
    have t := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at t
    linarith
  have hd : 0 ≤ Real.log y - Real.log x := sub_nonneg.mpr (Real.log_le_log hx0 hxy)
  have hprod : Real.log x * Real.log y ≤ 2*(Real.log x)^2 := by
    have t := mul_le_mul_of_nonneg_left hcomp hL.le
    nlinarith only [t]
  calc
    _ ≤ (Real.log y - Real.log x)/(Real.log x)^2 :=
      div_le_div_of_nonneg_right log_le (by positivity)
    _ ≤ (2*(Real.log y - Real.log x))/(Real.log x * Real.log y) := by
      apply (div_le_div_iff₀ (by positivity) (mul_pos hL hR)).mpr
      have t := mul_le_mul_of_nonneg_left hprod hd
      nlinarith only [t]
    _ = _ := by field_simp

theorem weight_bound {x y A C : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (hcomp : Real.log y ≤ 2*Real.log x) (hC : 0 ≤ C)
    (hb : |A| ≤ C*x/(Real.log x)^2) :
    |A*(x⁻¹-y⁻¹)| ≤ (2*C)*((Real.log x)⁻¹-(Real.log y)⁻¹) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hv : 0 ≤ x⁻¹-y⁻¹ := sub_nonneg.mpr (inv_anti₀ hx0 hxy)
  rw [abs_mul, abs_of_nonneg hv]
  calc
    _ ≤ (C*x/(Real.log x)^2)*(x⁻¹-y⁻¹) := mul_le_mul_of_nonneg_right hb hv
    _ = C*((1-x/y)/(Real.log x)^2) := by
      have hl := Real.log_pos hx
      field_simp
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left (log_potential hx hxy hcomp) hC



theorem telescoping (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range n, (f k-f (k+1))) = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

theorem convergence (a x : ℕ → ℝ)
    (hx : ∀ k, 1 < x k) (hmono : Monotone x) (hInf : Tendsto x atTop atTop)
    (hlog : ∀ᶠ k in atTop, Real.log (x (k+1)) ≤ 2*Real.log (x k))
    (hA : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      |(∑ j ∈ range (k+1), a j)| ≤ C*x k/(Real.log (x k))^2) :
    ∃ s : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ range n, a k/x k) atTop (𝓝 s) := by
  obtain ⟨C,hC,hA⟩ := hA
  let b (k : ℕ) := (x k)⁻¹
  let L (k : ℕ) := (Real.log (x k))⁻¹
  let W (k : ℕ) := (∑ j ∈ range (k+1), a j) * (b k-b (k+1))
  have hLinf : Tendsto L atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hInf)
  have hLanti : Antitone L := by
    intro i j h
    exact inv_anti₀ (Real.log_pos (hx i))
      (Real.log_le_log (zero_lt_one.trans (hx i)) (hmono h))
  have htel : Summable (fun k => L k-L (k+1)) := by
    refine ((hasSum_iff_tendsto_nat_of_nonneg
      (fun k => sub_nonneg.mpr (hLanti (Nat.le_succ k))) (L 0)).mpr ?_).summable
    simp_rw [telescoping]
    simpa using tendsto_const_nhds.sub hLinf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlog.and hA)
  have hW : Summable W := by
    apply (summable_nat_add_iff N).mp
    have hdom : Summable (fun k : ℕ => (2*C)*(L (k+N)-L (k+N+1))) :=
      (summable_nat_add_iff N).mpr (htel.mul_left (2*C))
    refine hdom.of_norm_bounded fun k => ?_
    simp only [W,b,L,Real.norm_eq_abs]
    obtain ⟨hc,ha⟩ := hN (k+N) (by omega)
    exact weight_bound (hx _) (hmono (Nat.le_succ _)) hc hC ha
  have hL2 : Tendsto (fun k => C*(L k)^2) atTop (𝓝 0) := by
    simpa using (hLinf.pow 2).const_mul C
  have habs : ∀ᶠ k in atTop, |(∑ j ∈ range (k+1), a j)*b (k+1)| ≤ C*(L k)^2 := by
    filter_upwards [hA] with k hk
    have hpos : 0 < x k := zero_lt_one.trans (hx k)
    have hpos' : 0 < x (k+1) := zero_lt_one.trans (hx (k+1))
    have hb : b (k+1) ≤ b k := inv_anti₀ hpos (hmono (Nat.le_succ _))
    rw [abs_mul, abs_of_pos (show 0 < b (k+1) from inv_pos.mpr hpos')]
    calc
      _ ≤ |(∑ j ∈ range (k+1), a j)| * b k := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ ≤ (C*x k/(Real.log (x k))^2)*b k :=
        mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hpos.le)
      _ = _ := by
        dsimp only [b,L]
        have hL := Real.log_pos (hx k)
        field_simp
  have hshift : Tendsto (fun k => (∑ j ∈ range (k+1), a j)*b (k+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hL2.neg) hL2
    · exact habs.mono fun k h => (abs_le.mp h).1
    · exact habs.mono fun k h => (abs_le.mp h).2
  have hbd : Tendsto (fun k => (∑ j ∈ range k, a j) * b k) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hshift
  have hs := hbd.add hW.hasSum.tendsto_sum_nat
  refine ⟨∑' k, W k, ?_⟩
  simp only [div_eq_mul_inv]
  change Tendsto (fun n : ℕ => ∑ k ∈ range n, a k * b k) atTop _
  simp_rw [sum_by_parts a b]
  simpa only [zero_add] using hs


open OMA.S_mo_322491

/-- A logarithmic saving in the signed absolute-gap sums suffices for the weighted series. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
    |∑ j ∈ range (k+1), (if Even j then (-1 : ℝ) else 1)*(q (2*j+1)-q (2*j))| ≤
      C*q (2*k)/(Real.log (q (2*k)))^2

/-- Successive selected primes have comparable logarithms. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, Real.log (q (2*(k+1))) ≤ 2*Real.log (q (2*k))

theorem main : H1 → H2 → OMA.R_mo_322491_R1.H2 := by
  intro hsum hlog
  let a (k : ℕ) := (if Even k then (-1 : ℝ) else 1)*(q (2*k+1)-q (2*k))
  let x (k : ℕ) := q (2*k)
  have hp (k : ℕ) : 1 < x k := by
    dsimp [x,q]
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (2*k)).one_lt
  have hm : Monotone x := by
    intro i j hij
    dsimp [x,q]
    exact_mod_cast (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (show 2*i ≤ 2*j by omega)
  have hInf : Tendsto x atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    obtain ⟨N,hN⟩ := exists_nat_ge R
    refine ⟨N, fun k hk => hN.trans ?_⟩
    have hle : 2*k ≤ Nat.nth Nat.Prime (2*k) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
    dsimp [x,q]
    exact_mod_cast (show N ≤ Nat.nth Nat.Prime (2*k) by omega)
  obtain ⟨s, hs⟩ := convergence a x hp hm hInf hlog hsum
  refine ⟨s, ?_⟩
  convert hs using 1
  funext n
  apply sum_congr rfl
  intro k _
  dsimp [a,x]
  ring

end OMA.R_mo_322491_R1_H2_R2

