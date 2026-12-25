import OMAStatements.S_mo_460576
import Mathlib

open OMA.S_mo_460576

theorem OMA.solution : type_of% @OMA.S_mo_460576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G k _ _
    let e : indDiag G k ≃ₗ[k] (G → k) :=
      { toFun := fun f x => f.1 (x, 1)
        invFun := fun φ => ⟨fun h => φ (h.1 * h.2⁻¹), fun h1 h2 g => by
          change φ (h1 * g * (h2 * g)⁻¹) = φ (h1 * h2⁻¹)
          congr 1; group⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨f, hf⟩ => Subtype.ext (funext fun ⟨h1, h2⟩ => by
          change f (h1 * h2⁻¹, 1) = f (h1, h2)
          have := hf (h1 * h2⁻¹) 1 h2
          simpa using this.symm)
        right_inv := fun φ => funext fun x => by
          change φ (x * 1⁻¹) = φ x; simp }
    refine ⟨e, fun ⟨g1, g2⟩ ⟨f, hf⟩ => funext fun x => ?_, fun _ _ => rfl⟩
    change f (g1⁻¹ * x, g2⁻¹ * 1) = f (g1⁻¹ * x * g2, 1)
    have := hf (g1⁻¹ * x) (g2⁻¹ * 1) g2
    simpa [mul_assoc] using this.symm
  · intro G k V _ _ _ _ ρ h1 hmul
    have hact : ∀ p q : G × G, ∀ v : V, ρ (p * q) v = ρ p (ρ q v) := fun p q v =>
      congrFun (congrArg DFunLike.coe (hmul p q)) v
    have hid : ∀ v : V, ρ (1, 1) v = v := fun v =>
      congrFun (congrArg DFunLike.coe h1) v
    let toF : eqvHom G k V ρ →ₗ[k] diagInv G k V ρ :=
      { toFun := fun Φ => ⟨{
          toFun := fun v => Φ.1 v 1
          map_add' := fun a b => by simp
          map_smul' := fun c a => by simp }, fun g v => by
            change Φ.1 (ρ (g, g) v) 1 = Φ.1 v 1
            have := congrFun (Φ.2 (g, g) v) 1
            rw [this]
            change Φ.1 v (g⁻¹ * 1 * g) = Φ.1 v 1
            simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let invF : diagInv G k V ρ →ₗ[k] eqvHom G k V ρ :=
      { toFun := fun μ => ⟨{
          toFun := fun v x => μ.1 (ρ (x⁻¹, 1) v)
          map_add' := fun a b => funext fun x => by simp
          map_smul' := fun c a => funext fun x => by simp }, fun ⟨g1, g2⟩ v => funext fun x => by
            change μ.1 (ρ (x⁻¹, 1) (ρ (g1, g2) v)) = μ.1 (ρ ((g1⁻¹ * x * g2)⁻¹, 1) v)
            rw [← hact (x⁻¹, 1) (g1, g2) v]
            have hinv := μ.2 g2⁻¹ (ρ (x⁻¹ * g1, g2) v)
            have hmul_eq : (g2⁻¹, g2⁻¹) * (x⁻¹ * g1, g2) = ((g1⁻¹ * x * g2)⁻¹, 1) := by
              apply Prod.ext
              · change g2⁻¹ * (x⁻¹ * g1) = (g1⁻¹ * x * g2)⁻¹; group
              · change g2⁻¹ * g2 = 1; group
            rw [← hact (g2⁻¹, g2⁻¹) (x⁻¹ * g1, g2) v, hmul_eq] at hinv
            rw [show (x⁻¹, (1 : G)) * (g1, g2) = (x⁻¹ * g1, g2) by apply Prod.ext <;> simp]
            exact hinv.symm⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨LinearEquiv.ofLinearMap toF invF ?_ ?_⟩
    · ext μ v
      change μ.1 (ρ (1⁻¹, 1) v) = μ.1 v
      simp [hid v]
    · ext Φ v x
      change Φ.1 (ρ (x⁻¹, 1) v) 1 = Φ.1 v x
      have := congrFun (Φ.2 (x⁻¹, 1) v) 1
      rw [this]
      change Φ.1 v ((x⁻¹)⁻¹ * 1 * 1) = Φ.1 v x
      simp
  · intro G k _ _ _
    have hdim : Module.finrank k (G → k) = Fintype.card G := by simp
    refine ⟨hdim, ?_⟩
    constructor
    · rintro ⟨e⟩
      have := e.finrank_eq
      rw [hdim, Module.finrank_self] at this
      exact this
    · intro hcard
      have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      exact ⟨{
        toFun := fun φ => φ 1
        invFun := fun c _ => c
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun φ => funext fun g => by rw [Subsingleton.elim g 1]
        right_inv := fun _ => rfl }⟩
  · intro G k _ _
    refine ⟨⟨{
      toFun := fun φ => φ.1 1
      invFun := fun c => ⟨fun _ => c, fun _ _ => rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (funext fun x => by
        have := hφ x⁻¹ 1
        simpa using this.symm)
      right_inv := fun _ => rfl }⟩, fun φ => ?_⟩
    constructor
    · intro h g x; exact congrFun (h g) x
    · intro h g; funext x; exact h g x
