import OMAStatements.S_arxiv_2205_02109
import Mathlib

open OMA.S_arxiv_2205_02109 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_02109.main := by
  show MainClaim
  unfold MainClaim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _
    have key : ∀ r : G → G → Prop, IsGroupCongruence r → ∀ a b, r (a * b⁻¹) 1 ↔ r a b := by
      intro r hr a b
      constructor
      · intro h
        have := hr.2 _ _ _ _ h (hr.1.refl b)
        simpa using this
      · intro h
        have := hr.2 _ _ _ _ h (hr.1.refl b⁻¹)
        simpa using this
    refine ⟨{
      toFun := fun r => ⟨{
        carrier := {g | r.1 g 1}
        one_mem' := r.2.1.refl 1
        mul_mem' := fun {a b} ha hb => by
          have := r.2.2 _ _ _ _ ha hb
          simpa using this
        inv_mem' := fun {a} ha => by
          have := (key r.1 r.2 1 a).2 (r.2.1.symm ha)
          simpa using this }, ⟨fun n hn g => by
            have := r.2.2 _ _ _ _ (r.2.2 _ _ _ _ (r.2.1.refl g) hn) (r.2.1.refl g⁻¹)
            simpa using this⟩⟩
      invFun := fun N => ⟨fun a b => a * b⁻¹ ∈ N.1, ⟨⟨fun a => by simp,
          fun {a b} h => by simpa using N.1.inv_mem h,
          fun {a b c} h1 h2 => by simpa using N.1.mul_mem h1 h2⟩,
          fun a b c d h1 h2 => by
            have h3 := N.1.mul_mem (N.2.conj_mem _ h2 a) h1
            have e : a * (c * d⁻¹) * a⁻¹ * (a * b⁻¹) = a * c * (b * d)⁻¹ := by group
            rwa [e] at h3⟩⟩
      left_inv := fun r => by
        apply Subtype.ext
        funext a b
        exact propext (key r.1 r.2 a b)
      right_inv := fun N => by
        apply Subtype.ext
        ext g
        show g * 1⁻¹ ∈ N.1 ↔ g ∈ N.1
        simp }, fun r g => Iff.rfl, fun N a b => Iff.rfl⟩
  · intro G A _ _ _ f g
    rw [← map_pow, pow_card_eq_one, map_one]
  · intro H G _ _ F σ hσ
    refine ⟨{
      toFun := fun h => (⟨h * (σ (F h))⁻¹, by simp [MonoidHom.mem_ker, hσ]⟩, F h)
      invFun := fun p => (p.1 : H) * σ p.2
      left_inv := fun h => by simp
      right_inv := fun p => by
        obtain ⟨⟨k, hk⟩, g⟩ := p
        have hk' : F k = 1 := hk
        simp [hσ, hk'] }, fun h => rfl, fun p => rfl⟩
  · intro H G F g₀ g₁ g
    exact ⟨{
      toFun := fun p => ⟨p.1, G.comp p.2 g⟩
      invFun := fun p => ⟨p.1, G.comp p.2 (G.inv g)⟩
      left_inv := fun p => by simp [G.comp_assoc, G.comp_inv, G.comp_id]
      right_inv := fun p => by simp [G.comp_assoc, G.inv_comp, G.comp_id] }, fun p => rfl⟩
  · intro X Y π σ hσ
    refine ⟨fun x => ⟨σ x, hσ x⟩, fun _ _ => by simp, ?_⟩
    intro M act h1 h2
    have key : ∀ (s : ∀ x, M (σ x)) (x x' : X) (_ : x' = x) (h : π (σ x') = π (σ x)),
        act h (s x') = s x := by
      intro s x x' e h
      subst e
      exact h1 _ _
    refine ⟨fun y => ⟨{
      toFun := act (hσ (π y))
      invFun := act (hσ (π y)).symm
      left_inv := fun v => by rw [h2]; exact h1 _ _
      right_inv := fun v => by rw [h2]; exact h1 _ _ }⟩, ⟨{
      toFun := fun s => ⟨fun y => act (hσ (π y)) (s (π y)), fun {y₀ y₁} h => by
        show act h (act (hσ (π y₀)) (s (π y₀))) = act (hσ (π y₁)) (s (π y₁))
        rw [h2, ← key s (π y₁) (π y₀) h (by rw [h]), h2]⟩
      invFun := fun t x => t.1 (σ x)
      left_inv := fun s => by
        funext x
        exact key s x _ (hσ x) _
      right_inv := fun t => by
        apply Subtype.ext
        funext y
        exact t.2 _ }, fun s x => key s x _ (hσ x) _, fun t x => rfl⟩⟩
