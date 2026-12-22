import OMAStatements.S_mo_455634
import Mathlib

namespace OMA.P_mo_455634

open OMA.S_mo_455634

lemma const_of_pm (f : unitInterval → ℝ) (hf : Continuous f) (h : ∀ t, f t = 1 ∨ f t = -1) :
    f 0 = f 1 := by
  by_contra hne
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1
  · exact hne (h0.trans h1.symm)
  · have hi := intermediate_value_univ (1 : unitInterval) 0 hf
    have h0' : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [h0, h1]; constructor <;> norm_num
    obtain ⟨t, ht⟩ := hi h0'
    rcases h t with h | h <;> rw [ht] at h <;> norm_num at h
  · have hi := intermediate_value_univ (0 : unitInterval) 1 hf
    have h0' : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [h0, h1]; constructor <;> norm_num
    obtain ⟨t, ht⟩ := hi h0'
    rcases h t with h | h <;> rw [ht] at h <;> norm_num at h
  · exact hne (h0.trans h1.symm)

/-- weight of a point of the total space -/
def g (e : unitInterval × Bool) : ℝ := (e.1 : ℝ) * (if e.2 then 1 else -1)

lemma g_cont : Continuous g := by
  unfold g
  exact (continuous_subtype_val.comp continuous_fst).mul
    ((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
      continuous_snd)

/-- the invariant -/
def Psi : SP 2 (unitInterval × Bool) → ℝ :=
  Quotient.lift (fun f => ∑ i, g (f i)) (by
    rintro f _ ⟨σ, rfl⟩
    exact (Equiv.sum_comp σ (fun i => g (f i))).symm)

lemma Psi_cont : Continuous Psi :=
  Continuous.quotient_lift
    (continuous_finsetSum _ fun i _ => g_cont.comp (continuous_apply i)) _

lemma Psi_fibre (q : SP 2 (unitInterval × Bool))
    (hq : spMap 2 Prod.fst q = Quotient.mk _ ![0, 1]) : Psi q = 1 ∨ Psi q = -1 := by
  induction q using Quotient.inductionOn with
  | h f =>
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 2), (Prod.fst ∘ f) ∘ σ = ![0, 1] := Quotient.exact hq
    have e0 : (f (σ 0)).1 = 0 := congrFun hσ 0
    have e1 : (f (σ 1)).1 = 1 := congrFun hσ 1
    have hP : Psi (Quotient.mk _ f) = g (f (σ 0)) + g (f (σ 1)) := by
      show ∑ i, g (f i) = _
      rw [← Equiv.sum_comp σ (fun i => g (f i)), Fin.sum_univ_two]
    rw [hP]
    unfold g
    rw [e0, e1]
    by_cases hb : (f (σ 1)).2 <;> simp [hb]

lemma fst_hurewicz : IsHurewiczFibration (Prod.fst : unitInterval × Bool → unitInterval) := by
  refine ⟨continuous_fst, ?_⟩
  intro Y _ H h hH hh hc
  refine ⟨fun z => (H z, (h z.1).2), hH.prodMk (continuous_snd.comp (hh.comp continuous_fst)),
    fun y => Prod.ext (hc y).symm rfl, fun z => rfl⟩

/-- the coordinate of the homotopy -/
def w (z : (Fin 1 → unitInterval) × unitInterval) : unitInterval :=
  unitInterval.symm z.2 * min (z.1 0) (unitInterval.symm (z.1 0))

lemma w_cont : Continuous w := by
  unfold w
  fun_prop

lemma w_zero (z : (Fin 1 → unitInterval) × unitInterval)
    (hz : z.1 0 = 0 ∨ z.1 0 = 1 ∨ z.2 = 1) : w z = 0 := by
  unfold w
  rcases hz with h | h | h <;> rw [h] <;> simp

/-- the homotopy in the base -/
def HH (z : (Fin 1 → unitInterval) × unitInterval) : SP 2 unitInterval :=
  Quotient.mk _ ![w z, unitInterval.symm (w z)]

lemma HH_cont : Continuous HH := by
  unfold HH
  refine continuous_quot_mk.comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using w_cont
  · simp
    exact unitInterval.continuous_symm.comp w_cont

/-- the initial lift -/
def h0 (x : Fin 1 → unitInterval) : SP 2 (unitInterval × Bool) :=
  Quotient.mk _ ![(x 0, false), (unitInterval.symm (x 0), true)]

lemma h0_cont : Continuous h0 := by
  unfold h0
  refine continuous_quot_mk.comp (continuous_pi fun i => ?_)
  fin_cases i
  · simp
    constructor <;> fun_prop
  · simp
    constructor <;> fun_prop

lemma compat (x : Fin 1 → unitInterval) : spMap 2 Prod.fst (h0 x) = HH (x, 0) := by
  unfold h0 HH
  apply Quotient.sound
  have hw : w (x, 0) = min (x 0) (unitInterval.symm (x 0)) := by
    unfold w
    simp
  rw [hw]
  rcases le_total (x 0) (unitInterval.symm (x 0)) with hle | hle
  · refine ⟨1, ?_⟩
    rw [min_eq_left hle]
    funext i
    fin_cases i <;> simp
  · refine ⟨Equiv.swap 0 1, ?_⟩
    rw [min_eq_right hle]
    funext i
    fin_cases i <;> simp

end OMA.P_mo_455634

open OMA.S_mo_455634 OMA.P_mo_455634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455634.main) := by
  intro hmain
  obtain ⟨-, hS⟩ := hmain (unitInterval × Bool) unitInterval Prod.fst fst_hurewicz 2
  obtain ⟨L, hL, hL0, hLp⟩ := hS 1 HH h0 HH_cont h0_cont compat
  have key : ∀ z : (Fin 1 → unitInterval) × unitInterval,
      (z.1 0 = 0 ∨ z.1 0 = 1 ∨ z.2 = 1) → Psi (L z) = 1 ∨ Psi (L z) = -1 := by
    intro z hz
    apply Psi_fibre
    rw [hLp z]
    unfold HH
    rw [w_zero z hz]
    simp
  have c1 := const_of_pm (fun v => Psi (L (fun _ => 0, v)))
    (Psi_cont.comp (hL.comp (by fun_prop))) (fun v => key _ (Or.inl rfl))
  have c2 := const_of_pm (fun u => Psi (L (fun _ => u, 1)))
    (Psi_cont.comp (hL.comp (by fun_prop))) (fun u => key _ (Or.inr (Or.inr rfl)))
  have c3 := const_of_pm (fun v => Psi (L (fun _ => 1, v)))
    (Psi_cont.comp (hL.comp (by fun_prop))) (fun v => key _ (Or.inr (Or.inl rfl)))
  have a0 : Psi (L (fun _ => 0, 0)) = 1 := by
    rw [hL0]
    show ∑ i, g (![((0 : unitInterval), false), (unitInterval.symm 0, true)] i) = 1
    simp [Fin.sum_univ_two, g]
  have a1 : Psi (L (fun _ => 1, 0)) = -1 := by
    rw [hL0]
    show ∑ i, g (![((1 : unitInterval), false), (unitInterval.symm 1, true)] i) = -1
    simp [Fin.sum_univ_two, g]
  rw [a0] at c1
  rw [a1] at c3
  linarith
