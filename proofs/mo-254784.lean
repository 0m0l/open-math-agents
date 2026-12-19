import OMAStatements.S_mo_254784
open OMA.S_mo_254784
-- each part: one refine with all holes closed by a single simp/simp_all; the 1/2 case kills g n via one linear_combination.
theorem OMA.solution : type_of% @OMA.S_mo_254784.main :=
  ⟨fun ξ h => by refine ⟨fun _ _ e => ?_, fun u v => ⟨fun e => ⟨u / ξ, ?_⟩, fun ⟨z, e⟩ => ?_⟩, fun w => ⟨(0, w / ξ), ?_⟩⟩ <;> simp_all [mul_div_cancel₀],
   by refine ⟨Pi.single 0 1, -Pi.single 0 1, ⟨fun k => ⟨1, fun n => ?_⟩, fun k => ⟨1, fun n => ?_⟩, fun n => ?_⟩, fun e => one_ne_zero (congrFun e 0)⟩ <;> by_cases h : n = 0 <;> simp [roll, freq, h],
   fun f g ⟨_, _, h⟩ => by
     simp [funext_iff, ← forall_and]
     intro n
     have := h n
     simp [roll] at this
     have : (1 - freq n) * (1 - 2 * freq n) * g n = 0 := by linear_combination 2 * this.1 - 2 * freq n * this.2
     simp_all [freq, Complex.ext_iff]⟩
