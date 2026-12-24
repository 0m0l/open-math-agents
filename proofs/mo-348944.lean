import OMAStatements.S_mo_348944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348944.main := by
  intro G K _ _ χ c hχ hc h0
  constructor
  · rintro ⟨W, hu, hi⟩ g hg
    obtain ⟨x, hx, huniq⟩ := hu 1
    have h1 := hi g x 1 hx
    have h2 := huniq _ h1
    rw [hg] at h2
    simpa using h2
  · intro hk
    have comm : ∀ g h, c (g * h) = c (h * g) := by
      intro g h
      have e : g * h = (g * h * (h * g)⁻¹) * (h * g) := by group
      have hk1 : χ (g * h * (h * g)⁻¹) = 1 := by
        have a := hχ (g * h * (h * g)⁻¹) (h * g)
        rw [← e, hχ g h, hχ h g, mul_comm (χ h)] at a
        have hne : χ g * χ h ≠ 0 := mul_ne_zero (h0 g) (h0 h)
        exact mul_right_cancel₀ hne (by rw [one_mul]; exact a.symm)
      conv_lhs => rw [e]
      rw [hc, hk1, hk _ hk1]
      ring
    have key : ∃ a : K, ∀ h, c h = a * (χ h - 1) := by
      by_cases H : ∀ g, χ g = 1
      · exact ⟨0, fun h => by rw [hk h (H h)]; ring⟩
      · push Not at H
        obtain ⟨g, hg⟩ := H
        have hg' : χ g - 1 ≠ 0 := sub_ne_zero.mpr hg
        refine ⟨c g / (χ g - 1), fun h => ?_⟩
        have := comm g h
        rw [hc, hc] at this
        field_simp
        linear_combination this
    obtain ⟨a, ha⟩ := key
    let W : Submodule K (K × K) :=
      { carrier := {p | p.1 = -a * p.2}
        add_mem' := by
          intro p q hp hq
          simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at *
          rw [hp, hq]; ring
        zero_mem' := by simp
        smul_mem' := by
          intro t p hp
          simp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
          rw [hp]; ring }
    refine ⟨W, fun y => ⟨-a * y, rfl, fun x hx => hx⟩, ?_⟩
    intro g x y h
    change x = -a * y at h
    change χ g * x + c g * y = -a * y
    rw [h, ha g]; ring
