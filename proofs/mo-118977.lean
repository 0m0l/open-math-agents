import OMAStatements.S_mo_118977
import Mathlib

/-!
The statement is false. Take f = 0 and g the indicator of trace = 2. Then logFn f = 0, while
logFn g is the indicator of the point 0 (on the fundamental interval, cos x = 1 only at x = 0).
Both vanish almost everywhere, so their Fourier transforms agree (both are 0), both supports are
convex (empty and a singleton), but the supports differ.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118977.main) := by
  classical
  intro h
  have hpi := Real.pi_pos
  have h0mem : (0:ℝ) ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, hpi.le⟩
  have L1 : ∀ x : ℝ, OMA.S_mo_118977.logFn (fun A => if A.trace = 2 then 1 else 0) x
      = if x = 0 then 1 else 0 := by
    intro x
    simp only [OMA.S_mo_118977.logFn]
    by_cases hx : x ∈ Set.Ioc (-Real.pi) Real.pi
    · have key : Matrix.trace !![Complex.exp (x * Complex.I), 0; 0,
          Complex.exp (-(x : ℂ) * Complex.I)] = 2 ↔ x = 0 := by
        rw [Matrix.trace_fin_two_of, ← Complex.two_cos, ← Complex.ofReal_cos,
          ← Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1]) (by linarith [hx.2])]
        constructor
        · intro h2
          have h3 : (2:ℝ) * Real.cos x = 2 := by exact_mod_cast h2
          linarith
        · intro h2
          rw [h2]
          norm_num
      rw [if_pos hx]
      by_cases h0 : x = 0
      · rw [if_pos (key.2 h0), if_pos h0]
      · rw [if_neg (mt key.1 h0), if_neg h0]
    · have h0 : x ≠ 0 := fun e => hx (by rw [e]; exact h0mem)
      rw [if_neg hx, if_neg h0]
  have L0 : OMA.S_mo_118977.logFn (fun _ => (0:ℂ)) = fun _ => 0 := by
    funext x
    simp only [OMA.S_mo_118977.logFn, ite_self]
  have S1 : tsupport (OMA.S_mo_118977.logFn (fun _ => (0:ℂ))) = ∅ := by
    rw [L0, tsupport, (Function.support_eq_empty_iff (f := fun _ : ℝ => (0:ℂ))).2 rfl, closure_empty]
  have S2 : tsupport (OMA.S_mo_118977.logFn (fun A => if A.trace = 2 then 1 else 0)) = {0} := by
    have hs : Function.support (OMA.S_mo_118977.logFn (fun A => if A.trace = 2 then 1 else 0))
        = {0} := by
      ext x
      rw [Function.mem_support, L1, Set.mem_singleton_iff]
      by_cases hx : x = 0 <;> simp [hx]
    rw [tsupport, hs, closure_singleton]
  have hg : OMA.S_mo_118977.ClassFn (fun A => if A.trace = 2 then 1 else 0) := by
    intro a _ b _
    simp only [Matrix.trace_mul_comm a b]
  have F : OMA.S_mo_118977.ft (OMA.S_mo_118977.logFn (fun _ => (0:ℂ)))
      = OMA.S_mo_118977.ft (OMA.S_mo_118977.logFn (fun A => if A.trace = 2 then 1 else 0)) := by
    funext ξ
    unfold OMA.S_mo_118977.ft
    rw [L0]
    simp only [mul_zero, MeasureTheory.integral_zero]
    symm
    apply MeasureTheory.integral_eq_zero_of_ae
    filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem MeasureTheory.volume] with x hx
    rw [Set.mem_singleton_iff] at hx
    simp [L1, hx]
  have C1 : Convex ℝ (tsupport (OMA.S_mo_118977.logFn (fun _ => (0:ℂ)))) := by
    rw [S1]
    exact convex_empty
  have C2 : Convex ℝ
      (tsupport (OMA.S_mo_118977.logFn (fun A => if A.trace = 2 then 1 else 0))) := by
    rw [S2]
    exact convex_singleton 0
  have key := h (fun _ => (0:ℂ)) (fun A => if A.trace = 2 then 1 else 0) (fun _ _ _ _ => rfl)
    hg C1 C2 F
  rw [S1, S2] at key
  exact Set.singleton_ne_empty (0:ℝ) key.symm
