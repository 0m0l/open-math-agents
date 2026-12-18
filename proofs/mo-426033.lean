import OMAStatements.S_mo_426033
import Mathlib
open MeasureTheory Filter Set Topology OMA.S_mo_426033
open ProbabilityTheory
theorem OMA.solution : type_of% @OMA.S_mo_426033.main := by
  intro X _ μ _ T hT f hf v hv h p hp he
  have per (k : ℕ) : T^[p*k] = id := by simp [Function.iterate_mul, he]
  have mul (k : ℕ) (x : X) : birkhoffSum T f (p*k) x = (k : ℝ) * birkhoffSum T f p x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, birkhoffSum_add, per, id_eq, ih, Nat.cast_succ]; ring
  have scale (k : ℕ) (x : X) : stat T f (p*(4*k)) x = 2 * stat T f (p*k) x := by
    unfold stat
    rw [mul, mul, show p*(4*k) = 4*(p*k) by ring, Nat.cast_mul 4 (p*k), Real.sqrt_mul (by positivity)]
    norm_num [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
    <;> ring
  have go (q : ℕ) (hq : 0 < q) : Tendsto (fun k : ℕ => q*k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (Nat.le_mul_of_pos_left k hq)
  have h1 := (h 1).comp (go p hp)
  have h2 := (h 2).comp ((go p hp).comp (go 4 (by decide)))
  have eqs (k : ℕ) : {x | stat T f (p*(4*k)) x ≤ 2} = {x | stat T f (p*k) x ≤ 1} := by ext x; simp only [mem_setOf_eq, scale]; constructor <;> intro a <;> linarith
  simp only [Function.comp_def, eqs] at h2 h1
  have eq := tendsto_nhds_unique h1 h2
  have D : Iic (2:ℝ) \ Iic 1 = Ioc 1 2 := by ext x; simp [and_comm]
  have z := measureReal_diff (μ := gaussianReal 0 v) (Iic_subset_Iic.mpr (by norm_num : (1:ℝ) ≤ 2)) measurableSet_Iic
  rw [D, eq, sub_self] at z
  have nz : gaussianReal 0 v (Ioc 1 2) ≠ 0 := by
    intro hz
    have hz' := gaussianReal_absolutelyContinuous' 0 hv hz
    norm_num [Real.volume_Ioc] at hz'
  exact (ENNReal.toReal_ne_zero.mpr ⟨nz, measure_ne_top _ _⟩) z
