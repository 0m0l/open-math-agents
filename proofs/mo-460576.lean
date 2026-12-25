import OMAStatements.S_mo_460576

open OMA.S_mo_460576

private def inducedEquiv (G k : Type) [Group G] [Field k] :
    indDiag G k ≃ₗ[k] (G → k) where
  toFun f x := f.1 (x, 1)
  invFun φ := ⟨fun h => φ (h.1 * h.2⁻¹), by
    intro a b g
    simp [mul_assoc]⟩
  left_inv f := by
    apply Subtype.ext
    funext h
    rcases h with ⟨a, b⟩
    change f.1 (a * b⁻¹, 1) = f.1 (a, b)
    simpa [mul_assoc] using f.2 a b b⁻¹
  right_inv φ := by
    funext x
    change φ (x * (1 : G)⁻¹) = φ x
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def reciprocity (G k V : Type) [Group G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : G × G → V →ₗ[k] V) (hid : ρ (1, 1) = LinearMap.id)
    (hmul : ∀ p q, ρ (p * q) = (ρ p).comp (ρ q)) :
    eqvHom G k V ρ ≃ₗ[k] diagInv G k V ρ := by
  have act (p q : G × G) (v : V) : ρ p (ρ q v) = ρ (p * q) v := by
    rw [hmul]
    rfl
  let eval (Φ : eqvHom G k V ρ) : diagInv G k V ρ :=
    ⟨{ toFun := fun v => Φ.1 v 1
       map_add' := fun v w => by rw [map_add]; rfl
       map_smul' := fun c v => by rw [map_smul]; rfl }, by
      intro g v
      change Φ.1 (ρ (g, g) v) 1 = Φ.1 v 1
      simpa [regAct] using congrFun (Φ.2 (g, g) v) 1⟩
  let extend (μ : diagInv G k V ρ) : eqvHom G k V ρ :=
    ⟨{ toFun := fun v x => μ.1 (ρ (x⁻¹, 1) v)
       map_add' := fun v w => by
         funext x
         change μ.1 (ρ (x⁻¹, 1) (v + w)) = _
         rw [map_add, map_add]
         rfl
       map_smul' := fun c v => by
         funext x
         change μ.1 (ρ (x⁻¹, 1) (c • v)) = _
         rw [map_smul, map_smul]
         rfl }, by
      rintro ⟨a, b⟩ v
      funext x
      change μ.1 (ρ (x⁻¹, 1) (ρ (a, b) v)) =
        μ.1 (ρ ((a⁻¹ * x * b)⁻¹, 1) v)
      rw [act]
      have hp : (x⁻¹, 1) * (a, b) = (b, b) * ((a⁻¹ * x * b)⁻¹, 1) := by
        apply Prod.ext
        · change x⁻¹ * a = b * (a⁻¹ * x * b)⁻¹
          simp [mul_assoc]
        · change 1 * b = b * 1
          simp
      rw [hp, ← act]
      exact μ.2 b _⟩
  exact
    { toFun := eval
      invFun := extend
      left_inv := fun Φ => by
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        funext x
        change Φ.1 (ρ (x⁻¹, 1) v) 1 = Φ.1 v x
        simpa [regAct] using congrFun (Φ.2 (x⁻¹, 1) v) 1
      right_inv := fun μ => by
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        change μ.1 (ρ ((1 : G)⁻¹, 1) v) = μ.1 v
        simp [hid]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def leftEquiv (G k : Type) [Group G] [Field k] :
    leftInv G k ≃ₗ[k] k where
  toFun φ := φ.1 1
  invFun c := ⟨fun _ => c, fun _ _ => rfl⟩
  left_inv φ := by
    apply Subtype.ext
    funext x
    change φ.1 1 = φ.1 x
    simpa using φ.2 x x
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_460576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G k _ _
    refine ⟨inducedEquiv G k, ?_, fun _ _ => rfl⟩
    rintro ⟨a, b⟩ f
    funext x
    change f.1 (a⁻¹ * x, b⁻¹ * 1) = f.1 (a⁻¹ * x * b, 1)
    simpa using (f.2 (a⁻¹ * x) b⁻¹ b).symm
  · intro G k V _ _ _ _ ρ hid hmul
    exact ⟨reciprocity G k V ρ hid hmul⟩
  · intro G k _ _ _
    classical
    have h : Module.finrank k (G → k) = Fintype.card G :=
      Module.finrank_fintype_fun_eq_card k
    refine ⟨h, ?_⟩
    constructor
    · rintro ⟨e⟩
      simpa [h] using e.finrank_eq
    · intro hc
      exact ⟨LinearEquiv.ofFinrankEq _ _ (by simp [h, hc])⟩
  · intro G k _ _
    refine ⟨⟨leftEquiv G k⟩, ?_⟩
    intro φ
    exact ⟨fun h g x => congrFun (h g) x, fun h g => funext (h g)⟩
