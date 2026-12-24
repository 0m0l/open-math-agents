import OMAStatements.S_arxiv_2205_02109
import Mathlib

open OMA.S_arxiv_2205_02109

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_02109.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _
    let toSub : {r : G → G → Prop // IsGroupCongruence r} → {N : Subgroup G // N.Normal} :=
      fun ⟨r, hEq, hMul⟩ =>
        ⟨{ carrier := {g | r g 1}
           one_mem' := hEq.refl 1
           mul_mem' := fun ha hb => by
             simpa using hMul _ _ _ _ ha hb
           inv_mem' := fun {a} ha => by
             have h1 : r (a⁻¹ * a) (a⁻¹ * 1) := hMul a⁻¹ a⁻¹ a 1 (hEq.refl a⁻¹) ha
             simpa using hEq.symm h1 },
         ⟨fun n hn g => by
           have h1 : r (g * n) (g * 1) := hMul g g n 1 (hEq.refl g) hn
           have h2 : r (g * n * g⁻¹) (g * 1 * g⁻¹) := hMul _ _ _ _ h1 (hEq.refl g⁻¹)
           simpa using h2⟩⟩
    let ofSub : {N : Subgroup G // N.Normal} → {r : G → G → Prop // IsGroupCongruence r} :=
      fun ⟨N, hN⟩ =>
        ⟨fun a b => a * b⁻¹ ∈ N,
         ⟨⟨fun a => by simp,
           fun {a b} h => by
             have := N.inv_mem h
             simpa [mul_inv_rev] using this,
           fun {a b c} h1 h2 => by
             have := N.mul_mem h1 h2
             simpa [mul_assoc] using this⟩,
          fun a b c d h1 h2 => by
            have hconj : a * (c * d⁻¹) * a⁻¹ ∈ N := hN.conj_mem (c * d⁻¹) h2 a
            have hmul := N.mul_mem hconj h1
            have heq : a * (c * d⁻¹) * a⁻¹ * (a * b⁻¹) = (a * c) * (b * d)⁻¹ := by group
            rwa [heq] at hmul⟩⟩
    let e : {r : G → G → Prop // IsGroupCongruence r} ≃ {N : Subgroup G // N.Normal} :=
      { toFun := toSub
        invFun := ofSub
        left_inv := fun ⟨r, hEq, hMul⟩ => by
          apply Subtype.ext
          funext a b
          apply propext
          change r (a * b⁻¹) 1 ↔ r a b
          constructor
          · intro h
            have h1 := hMul (a * b⁻¹) 1 b b h (hEq.refl b)
            simpa [mul_assoc] using h1
          · intro h
            have h1 := hMul a b b⁻¹ b⁻¹ h (hEq.refl b⁻¹)
            simpa [mul_assoc] using h1
        right_inv := fun ⟨N, hN⟩ => by
          apply Subtype.ext
          ext g
          change g * 1⁻¹ ∈ N ↔ g ∈ N
          simp }
    exact ⟨e, fun ⟨_, _, _⟩ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  · intro G A _ _ _ f g
    rw [← map_pow, pow_card_eq_one, map_one]
  · intro H G _ _ F σ hσ
    let e : H ≃ (F.ker × G) :=
      { toFun := fun h =>
          (⟨h * (σ (F h))⁻¹, by
            change F (h * (σ (F h))⁻¹) = 1
            rw [map_mul, map_inv, hσ, mul_inv_cancel]⟩,
           F h)
        invFun := fun p => (p.1 : H) * σ p.2
        left_inv := fun h => by
          simp [mul_assoc]
        right_inv := fun ⟨⟨k, hk⟩, g⟩ => by
          have hFk : F k = 1 := hk
          have hF : F (k * σ g) = g := by rw [map_mul, hFk, one_mul, hσ]
          apply Prod.ext
          · apply Subtype.ext
            simp [hF, mul_assoc]
          · exact hF }
    exact ⟨e, fun _ => rfl, fun _ => rfl⟩
  · intro H G F g₀ g₁ g
    let e : (Σ h : H.Obj, G.Hom (F.obj h) g₀) ≃ (Σ h : H.Obj, G.Hom (F.obj h) g₁) :=
      { toFun := fun p => ⟨p.1, G.comp p.2 g⟩
        invFun := fun p => ⟨p.1, G.comp p.2 (G.inv g)⟩
        left_inv := fun ⟨h, u⟩ => by
          simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
          rw [G.comp_assoc, G.comp_inv, G.comp_id]
        right_inv := fun ⟨h, v⟩ => by
          simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
          rw [G.comp_assoc, G.inv_comp, G.comp_id] }
    exact ⟨e, fun _ => rfl⟩
  · intro X Y π σ hσ
    refine ⟨fun x => ⟨σ x, hσ x⟩, fun y₀ y₁ => by simp, ?_⟩
    intro M act hId hComp
    refine ⟨fun y => ⟨{ toFun := act (hσ (π y))
                        invFun := act (hσ (π y)).symm
                        left_inv := fun v => by rw [hComp, hId]
                        right_inv := fun v => by rw [hComp, hId] }⟩, ?_⟩
    let e : (∀ x : X, M (σ x)) ≃
        {s : ∀ y : Y, M y // ∀ {y₀ y₁ : Y} (h : π y₀ = π y₁), act h (s y₀) = s y₁} :=
      { toFun := fun s =>
          ⟨fun y => act (hσ (π y)) (s (π y)),
           fun {y₀ y₁} h => by
             rw [hComp]
             have hcast : ∀ (x₀ x₁ : X) (hx : x₀ = x₁) (p₀ : π (σ x₀) = π y₀)
                 (p₁ : π (σ x₁) = π y₁),
                 act (p₀.trans h) (s x₀) = act p₁ (s x₁) := by
               rintro x₀ _ rfl p₀ p₁
               rfl
             exact hcast (π y₀) (π y₁) h (hσ (π y₀)) (hσ (π y₁))⟩
        invFun := fun t x => t.1 (σ x)
        left_inv := fun s => by
          funext x
          have h1 : act (hσ (π (σ x))) (s (π (σ x))) = s x := by
            have hgen : ∀ (x' : X) (hx : x' = x) (p : π (σ x') = π (σ x)),
                act p (s x') = s x := by
              rintro x' rfl p
              have : p = rfl := Subsingleton.elim _ _
              subst this
              exact hId (σ x') (s x')
            exact hgen (π (σ x)) (hσ x) (hσ (π (σ x)))
          exact h1
        right_inv := fun ⟨t, ht⟩ => by
          apply Subtype.ext
          funext y
          exact ht (hσ (π y)) }
    exact ⟨e, fun s x => by
      have hgen : ∀ (x' : X) (hx : x' = x) (p : π (σ x') = π (σ x)),
          act p (s x') = s x := by
        rintro x' rfl p
        have : p = rfl := Subsingleton.elim _ _
        subst this
        exact hId (σ x') (s x')
      exact hgen (π (σ x)) (hσ x) (hσ (π (σ x))), fun _ _ => rfl⟩
