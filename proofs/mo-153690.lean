import OMAStatements.S_mo_153690

-- Problem: A queuing process where customers must be detected
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_153690.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace RaceAux
open OMA.S_mo_153690 MeasureTheory

lemma race (w o s : ℝ) (h : 0 < w + o + s) : raceMoment w o s = w / (w + o + s) := by
  unfold raceMoment
  have key : ∀ t : ℝ, w * Real.exp (-(w * t)) * Real.exp (-(o * t)) * Real.exp (-(s * t))
      = w * Real.exp (-(w + o + s) * t) := by
    intro t
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  simp_rw [key]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]
  field_simp

lemma closed (a d s : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (hs : 0 ≤ s) : ∀ (m k : ℕ), 0 < k →
    jointMoment a d s m k =
      (∏ i ∈ Finset.range m, a / (a + ((k + i : ℕ) : ℝ) * d + s)) *
        (((k + m : ℕ) : ℝ) * d / (a + ((k + m : ℕ) : ℝ) * d + s)) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkd : 0 < (k : ℝ) * d := by positivity
    rw [jointMoment, race _ _ _ (by linarith)]
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, add_zero]
    rw [show (k : ℝ) * d + a + s = a + k * d + s by ring]
  | succ m ih =>
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkd : 0 < (k : ℝ) * d := by positivity
    rw [jointMoment, race _ _ _ (by linarith), ih (k + 1) (by omega), Finset.prod_range_succ']
    have e1 : ∀ i : ℕ, k + 1 + i = k + (i + 1) := by intro i; omega
    have e2 : k + 1 + m = k + (m + 1) := by omega
    simp only [e1, add_zero]
    ring

lemma tele (a d : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (k : ℕ) (hk : 0 < k) : ∀ n : ℕ,
    ∑ m ∈ Finset.range n, jointMoment a d 0 m k =
      1 - ∏ i ∈ Finset.range n, a / (a + ((k + i : ℕ) : ℝ) * d + 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, closed a d 0 ha hd le_rfl n k hk, Finset.prod_range_succ]
    have hpos : (0 : ℝ) < a + ((k + n : ℕ) : ℝ) * d + 0 := by
      have h1 : (0 : ℝ) < ((k + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + n)
      have h2 := mul_pos h1 hd
      linarith
    generalize (∏ i ∈ Finset.range n, a / (a + ((k + i : ℕ) : ℝ) * d + 0)) = P
    field_simp
    ring

end RaceAux

theorem OMA.solution : type_of% @OMA.S_mo_153690.main := by
  intro a d k ha hd hk
  refine ⟨fun s m hs => RaceAux.closed a d s ha hd hs m k hk, ?_⟩
  have had : 0 < a + d := by linarith
  have hρ0 : 0 ≤ a / (a + d) := div_nonneg ha had.le
  have hρ1 : a / (a + d) < 1 := by rw [div_lt_one had]; linarith
  have hden : ∀ i : ℕ, a + d ≤ a + ((k + i : ℕ) : ℝ) * d + 0 := by
    intro i
    have h1 : (1 : ℝ) ≤ ((k + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + i)
    nlinarith
  have hP : Filter.Tendsto
      (fun n => ∏ i ∈ Finset.range n, a / (a + ((k + i : ℕ) : ℝ) * d + 0))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => Finset.prod_nonneg fun i _ => ?_) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    · exact div_nonneg ha (le_trans had.le (hden i))
    · calc ∏ i ∈ Finset.range n, a / (a + ((k + i : ℕ) : ℝ) * d + 0)
          ≤ ∏ _i ∈ Finset.range n, a / (a + d) :=
            Finset.prod_le_prod (fun i _ => div_nonneg ha (le_trans had.le (hden i)))
              (fun i _ => div_le_div_of_nonneg_left ha had (hden i))
        _ = (a / (a + d)) ^ n := by rw [Finset.prod_const, Finset.card_range]
  rw [show (fun n => ∑ m ∈ Finset.range n, OMA.S_mo_153690.jointMoment a d 0 m k) =
      fun n => 1 - ∏ i ∈ Finset.range n, a / (a + ((k + i : ℕ) : ℝ) * d + 0) from
      funext (RaceAux.tele a d ha hd k hk)]
  have h := hP.const_sub 1
  rw [sub_zero] at h
  exact h
