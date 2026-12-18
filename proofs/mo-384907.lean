import OMAStatements.S_mo_384907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α hc _ a g hreg x hx
  set b := g * a * g⁻¹ with hb
  set x' := g⁻¹ * x * g with hx'
  have hgx : g * x' = x * g := by rw [hx']; group
  have hga : g * a = b * g := by rw [hb]; group
  have hbx : x * b = b * x := hx
  have hxa : x' * a = a * x' := by
    rw [hx']
    calc g⁻¹ * x * g * a = g⁻¹ * (x * b) * g := by rw [hb]; group
      _ = g⁻¹ * (b * x) * g := by rw [hbx]
      _ = a * (g⁻¹ * x * g) := by rw [hb]; group
  have A1 := hc g x' a
  have A2 := hc g a x'
  have hr := hreg x' hxa
  rw [hxa, hr] at A1
  rw [hgx] at A1
  rw [hga] at A2
  -- E1 : α g x' * α (x*g) a = α g a * α (b*g) x'
  have E1 : α g x' * α (x * g) a = α g a * α (b * g) x' := by
    rw [A1, ← A2]
  have C1 := hc x g a
  rw [hga] at C1
  have C2 := hc x b g
  have C3 := hc b g x'
  rw [hgx] at C3
  have C4 := hc b x g
  rw [← hbx] at C4
  have E1' := congrArg Units.val E1
  have C1' := congrArg Units.val C1
  have C2' := congrArg Units.val C2
  have C3' := congrArg Units.val C3
  have C4' := congrArg Units.val C4
  simp only [Units.val_mul] at E1' C1' C2' C3' C4'
  apply Units.ext
  have hZ : ((α (x * b) g : kˣ) : k) ≠ 0 := Units.ne_zero _
  have hr0 : ((α g a : kˣ) : k) ≠ 0 := Units.ne_zero _
  have hp0 : ((α g x' : kˣ) : k) ≠ 0 := Units.ne_zero _
  have key : ((α x b : kˣ) : k) * (α (x * b) g : k) * (α g a : k) * (α g x' : k) =
      ((α b x : kˣ) : k) * (α (x * b) g : k) * (α g a : k) * (α g x' : k) := by
    linear_combination (α g a : k) * (α g x' : k) * C2' - (α g a : k) * (α g x' : k) * C4'
      - (α g x' : k) * (α b g : k) * C1' + (α g a : k) * (α x g : k) * C3'
      + (α b g : k) * (α x g : k) * E1'
  have := mul_right_cancel₀ hZ (mul_right_cancel₀ hr0 (mul_right_cancel₀ hp0 key))
  exact this
