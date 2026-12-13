import OMAStatements.S_mo_106201

open OMA.S_mo_106201

-- Idea: negation z is a central isometry; three cocycle identities with z give 2 f = d c for c g = f g z - f z g,
-- and since (2n+1) x = 0 the module-valued linear_combination closes f = d ((n+1) c) in one step.
theorem OMA.solution : type_of% @OMA.S_mo_106201.main := by
  intro A T _ _ q ⟨n, hn⟩ hq f h1 hc
  let z : isometries q := ⟨.neg A, neg_add, hq⟩
  let G (g : isometries q) := AddMonoidHom.mk' _ g.2.1
  have hz (g) : z * g = g * z := by ext; exact (map_neg (G g) _).symm
  have hs (g : isometries q) (x y : A) : g.val ((n+1) • (x - y)) = (n+1) • (g.val x - g.val y) :=
    (map_nsmul (G g) _ _).trans (congrArg _ (map_sub (G g) _ _))
  refine ⟨fun g => (n+1) • (f g z - f z g), by simp [h1], fun g h => ?_⟩
  have h₁ := hc z g h
  have h₂ := hc g z h
  have h₃ := hc g h z
  have := hn ▸ card_nsmul_eq_zero (x := f g h)
  rw [hz] at h₁ h₂
  simp only [hs]
  change _ = -f g h + _ at h₁
  linear_combination (norm := module) (n+1) • (h₁ + h₃ - h₂) - this
