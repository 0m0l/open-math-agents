import OMAStatements.S_mo_52516

open OMA.S_mo_52516

theorem OMA.solution : type_of% @OMA.S_mo_52516.main := by
  let i : ℤ →+ ℂ :=
    { toFun := fun k => (2 * Real.pi * k : ℂ) * Complex.I
      map_zero' := by simp
      map_add' := by
        intro a b
        push_cast
        ring }
  let p : Multiplicative ℂ →* ℂˣ :=
    { toFun := fun z => Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _)
      map_one' := by
        apply Units.ext
        exact Complex.exp_zero
      map_mul' := by
        intro a b
        apply Units.ext
        exact Complex.exp_add a.toAdd b.toAdd }
  refine ⟨i, p, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro a b h
    change (2 * Real.pi * a : ℂ) * Complex.I =
      (2 * Real.pi * b : ℂ) * Complex.I at h
    have hc : (a : ℂ) * (2 * Real.pi * Complex.I) =
        (b : ℂ) * (2 * Real.pi * Complex.I) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero hc
  · intro u
    refine ⟨Multiplicative.ofAdd (Complex.log (u : ℂ)), Units.ext ?_⟩
    exact Complex.exp_log u.ne_zero
  · intro z
    have he : p (Multiplicative.ofAdd z) = 1 ↔ Complex.exp z = 1 :=
      ⟨fun h => congrArg (fun u : ℂˣ => (u : ℂ)) h, fun h => Units.ext h⟩
    rw [he, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by change (2 * Real.pi * k : ℂ) * Complex.I = _; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by change (2 * Real.pi * k : ℂ) * Complex.I = _; ring⟩
  · rintro ⟨s, hs⟩
    let u : ℂˣ := Units.mk0 (-1) (by norm_num)
    have hu : u * u = 1 := by
      apply Units.ext
      change (-1 : ℂ) * (-1) = 1
      ring
    have hsq : s u * s u = 1 := by rw [← map_mul, hu, map_one]
    have hz : (s u).toAdd + (s u).toAdd = 0 :=
      congrArg Multiplicative.toAdd hsq
    have hsone : s u = 1 := by
      change Multiplicative.ofAdd (s u).toAdd = Multiplicative.ofAdd (0 : ℂ)
      exact congrArg Multiplicative.ofAdd (by linear_combination (1 / 2 : ℂ) * hz)
    have heq := hs u
    rw [hsone, map_one] at heq
    have hc : (1 : ℂ) = -1 := congrArg (fun v : ℂˣ => (v : ℂ)) heq
    norm_num at hc
