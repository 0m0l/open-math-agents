import OMAStatements.S_mo_20837

open OMA.S_mo_20837

theorem OMA.solution : type_of% @OMA.S_mo_20837.main := by
  classical
  intro ι a f o t
  have hterm (k : ι) :
      a k * Real.sin (2 * Real.pi * (f k + o) * t) =
        (carrier o t * ((a k : ℂ) * carrier (f k) t)).im := by
    rw [mul_left_comm, show carrier o t * carrier (f k) t = carrier (f k + o) t by
      unfold carrier
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, show 2 * Real.pi * o * t + 2 * Real.pi * f k * t =
        2 * Real.pi * (f k + o) * t by ring]]
    simp [carrier, Complex.exp_im, Complex.mul_im]
  have hfin (s : Finset ι) :
      (∑ k ∈ s, a k * Real.sin (2 * Real.pi * (f k + o) * t)) =
        (carrier o t * ∑ k ∈ s, (a k : ℂ) * carrier (f k) t).im := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih => simp only [Finset.sum_insert hk, mul_add, Complex.add_im, ← hterm k, ← ih]
  exact ⟨hfin, fun z hz => by
    simpa only [HasSum, Function.comp_def, ← hfin] using (Complex.continuous_im.tendsto (carrier o t * z)).comp (tendsto_const_nhds.mul hz)⟩
