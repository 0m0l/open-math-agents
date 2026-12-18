import OMAStatements.S_mo_325526
open OMA.S_mo_325526
-- Term-mode proof: J g x is ρ applied to the coset element itself; Same unfolds to that element
-- by cancelling s (g • x), the cocycle law is one simp after folding ρ a * ρ b into ρ (a * b).
theorem OMA.solution : type_of% @OMA.S_mo_325526.main := fun P ρ i s hs =>
  have rel (g x u v) : Same P ρ (i g * s x) u (s (g • x)) v ↔ v = ρ ⟨_, hs g x⟩ u :=
    ⟨fun ⟨q, h, e⟩ => e ▸ by congr; ext; simp [h, mul_assoc], fun e => ⟨_, by simp [mul_assoc], e⟩⟩
  ⟨fun g x => ρ ⟨_, hs g x⟩, fun _ _ => rfl, rel, fun g h x => by simp [← map_mul ρ, mul_smul, mul_assoc], fun _ => forall₂_congr fun _ _ => rel ..⟩
