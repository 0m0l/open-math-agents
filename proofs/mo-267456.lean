import OMAStatements.S_mo_267456
import Mathlib
-- Credit: @pankajarm

namespace OMA.X267456

theorem key {R G A₁ A₂ A₃ M₁ M₂ M₃ : Type} [CommRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (br : G → G → G) (κ : G → G → R)
    (amul₁ : A₁ → A₁ → A₁) (amul₂ : A₂ → A₂ → A₂)
    (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (k₁ k₂ : R)
    (ρ₁ : G → A₁ → M₁ → M₁) (ρ₂ : G → A₂ → M₂ → M₂) (ρ₃ : G → A₃ → M₃ → M₃)
    (Y : M₁ → M₂ → M₃)
    (h₁ : OMA.S_mo_267456.IsAffineAction br κ amul₁ ω₁ k₁ ρ₁)
    (h₂ : OMA.S_mo_267456.IsAffineAction br κ amul₂ ω₂ k₂ ρ₂)
    (h₃ : ∀ x : G, ∀ a : A₃, ∀ u v : M₃, ρ₃ x a (u + v) = ρ₃ x a u + ρ₃ x a v)
    (hY : OMA.S_mo_267456.IsBiLinear (R := R) Y)
    (a₁ b₁ c₁ : A₁) (a₂ b₂ c₂ : A₂) (a₃ b₃ c₃ : A₃)
    (hc₁ : amul₁ a₁ b₁ = c₁) (hc₂ : amul₂ a₂ b₂ = c₂)
    (hA : ∀ z v₁ v₂, ρ₃ z a₃ (Y v₁ v₂) = Y (ρ₁ z a₁ v₁) v₂ + Y v₁ (ρ₂ z a₂ v₂))
    (hB : ∀ z v₁ v₂, ρ₃ z b₃ (Y v₁ v₂) = Y (ρ₁ z b₁ v₁) v₂ + Y v₁ (ρ₂ z b₂ v₂))
    (hC : ∀ z v₁ v₂, ρ₃ z c₃ (Y v₁ v₂) = Y (ρ₁ z c₁ v₁) v₂ + Y v₁ (ρ₂ z c₂ v₂))
    (x y : G) (v₁ : M₁) (v₂ : M₂) :
    ρ₃ x a₃ (ρ₃ y b₃ (Y v₁ v₂)) - ρ₃ y b₃ (ρ₃ x a₃ (Y v₁ v₂)) =
      ρ₃ (br x y) c₃ (Y v₁ v₂) +
        (k₁ * κ x y * ω₁ a₁ b₁ + k₂ * κ x y * ω₂ a₂ b₂) • Y v₁ v₂ := by
  obtain ⟨hY1, hY2, hY3, hY4⟩ := hY
  have e1 := h₁.2 x y a₁ b₁ v₁
  have e2 := h₂.2 x y a₂ b₂ v₂
  rw [hc₁] at e1
  rw [hc₂] at e2
  rw [sub_eq_iff_eq_add] at e1 e2
  simp only [hA, hB, hC, h₃]
  rw [e1, e2]
  simp only [hY1, hY2, hY3, hY4, add_smul]
  abel

theorem solution' : type_of% @OMA.S_mo_267456.main := by
  intro R G _ br κ
  have P1 : ∀ {A M₁ M₂ M₃ : Type} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
        [Module R M₁] [Module R M₂] [Module R M₃]
        (amul : A → A → A) (ω : A → A → R) (k₁ k₂ : R)
        (ρ₁ : G → A → M₁ → M₁) (ρ₂ : G → A → M₂ → M₂) (ρ₃ : G → A → M₃ → M₃)
        (Φ : M₁ → M₂ → M₃),
        OMA.S_mo_267456.IsAffineAction br κ amul ω k₁ ρ₁ →
        OMA.S_mo_267456.IsAffineAction br κ amul ω k₂ ρ₂ →
        (∀ x : G, ∀ a : A, ∀ u v : M₃, ρ₃ x a (u + v) = ρ₃ x a u + ρ₃ x a v) →
        OMA.S_mo_267456.IsBiLinear (R := R) Φ →
        OMA.S_mo_267456.IsDiagEquiv ρ₁ ρ₂ ρ₃ Φ →
        ∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂,
          ρ₃ x a (ρ₃ y b (Φ v₁ v₂)) - ρ₃ y b (ρ₃ x a (Φ v₁ v₂)) =
            ρ₃ (br x y) (amul a b) (Φ v₁ v₂) + ((k₁ + k₂) * κ x y * ω a b) • Φ v₁ v₂ := by
    intro A M₁ M₂ M₃ _ _ _ _ _ _ amul ω k₁ k₂ ρ₁ ρ₂ ρ₃ Φ h1 h2 h3 hY hD x y a b v₁ v₂
    rw [key br κ amul amul ω ω k₁ k₂ ρ₁ ρ₂ ρ₃ Φ h1 h2 h3 hY a b (amul a b) a b (amul a b)
      a b (amul a b) rfl rfl (hD · a) (hD · b) (hD · (amul a b)) x y v₁ v₂]
    congr 2
    ring
  have P3 : ∀ {O A₁ A₂ A₃ M₁ M₂ M₃ : Type}
        [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
        [Module R M₁] [Module R M₂] [Module R M₃]
        (omul : O → O → O)
        (amul₁ : A₁ → A₁ → A₁) (amul₂ : A₂ → A₂ → A₂) (amul₃ : A₃ → A₃ → A₃)
        (ω₁ : A₁ → A₁ → R) (ω₂ : A₂ → A₂ → R) (ω_inf : A₃ → A₃ → R)
        (e₁ : O → A₁) (e₂ : O → A₂) (e_inf : O → A₃)
        (k₁ k₂ k₃ : R)
        (ρ₁ : G → A₁ → M₁ → M₁) (ρ₂ : G → A₂ → M₂ → M₂) (ρ₃ : G → A₃ → M₃ → M₃)
        (Y : M₁ → M₂ → M₃),
        OMA.S_mo_267456.IsAlgMulHom omul amul₁ e₁ →
        OMA.S_mo_267456.IsAlgMulHom omul amul₂ e₂ →
        OMA.S_mo_267456.IsAlgMulHom omul amul₃ e_inf →
        OMA.S_mo_267456.IsAffineAction br κ amul₁ ω₁ k₁ ρ₁ →
        OMA.S_mo_267456.IsAffineAction br κ amul₂ ω₂ k₂ ρ₂ →
        OMA.S_mo_267456.IsAffineAction br κ amul₃ ω_inf k₃ ρ₃ →
        OMA.S_mo_267456.IsBiLinear (R := R) Y →
        OMA.S_mo_267456.IsWardEquiv e₁ e₂ e_inf ρ₁ ρ₂ ρ₃ Y →
        ∀ x y : G, ∀ f g : O, ∀ v₁ : M₁, ∀ v₂ : M₂,
          (κ x y * (k₃ * ω_inf (e_inf f) (e_inf g) -
            k₁ * ω₁ (e₁ f) (e₁ g) - k₂ * ω₂ (e₂ f) (e₂ g))) • Y v₁ v₂ = 0 := by
    intro O A₁ A₂ A₃ M₁ M₂ M₃ _ _ _ _ _ _ omul amul₁ amul₂ amul₃ ω₁ ω₂ ω_inf e₁ e₂ e_inf
      k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Y m1 m2 m3 h1 h2 h3 hY hW x y f g v₁ v₂
    have K := key br κ amul₁ amul₂ ω₁ ω₂ k₁ k₂ ρ₁ ρ₂ ρ₃ Y h1 h2 h3.1 hY
      (e₁ f) (e₁ g) (e₁ (omul f g)) (e₂ f) (e₂ g) (e₂ (omul f g))
      (e_inf f) (e_inf g) (e_inf (omul f g)) (m1 f g).symm (m2 f g).symm
      (hW · f) (hW · g) (hW · (omul f g)) x y v₁ v₂
    have K3 := h3.2 x y (e_inf f) (e_inf g) (Y v₁ v₂)
    rw [← m3 f g, K] at K3
    have K4 := congrArg (fun t => t - ρ₃ (br x y) (e_inf (omul f g)) (Y v₁ v₂)) K3
    simp only [add_sub_cancel_left] at K4
    have K5 : ((k₃ * κ x y * ω_inf (e_inf f) (e_inf g)) -
        (k₁ * κ x y * ω₁ (e₁ f) (e₁ g) + k₂ * κ x y * ω₂ (e₂ f) (e₂ g))) • Y v₁ v₂ = 0 := by
      rw [sub_smul, K4, sub_self]
    rw [← K5]
    congr 1
    ring
  refine ⟨?_, P1, P3, ?_, ?_, ?_⟩
  · intro A M₁ M₂ M₃ _ _ _ _ _ _ amul ω k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Φ h1 h2 h3 hY hD
    have Z : ∀ x y : G, ∀ a b : A, ∀ v₁ : M₁, ∀ v₂ : M₂,
        ((k₃ - (k₁ + k₂)) * κ x y * ω a b) • Φ v₁ v₂ = 0 := by
      intro x y a b v₁ v₂
      have K := P1 amul ω k₁ k₂ ρ₁ ρ₂ ρ₃ Φ h1 h2 h3.1 hY hD x y a b v₁ v₂
      rw [h3.2] at K
      have K4 := congrArg (fun t => t - ρ₃ (br x y) (amul a b) (Φ v₁ v₂)) K
      simp only [add_sub_cancel_left] at K4
      rw [show (k₃ - (k₁ + k₂)) * κ x y * ω a b = k₃ * κ x y * ω a b - (k₁ + k₂) * κ x y * ω a b
        by ring, sub_smul, K4, sub_self]
    refine ⟨Z, ?_⟩
    intro x y a b v₁ v₂ h1' hF
    have := hF _ (by rw [← Z x y a b v₁ v₂, mul_assoc, h1', mul_one])
    exact (sub_eq_zero.mp this)
  · intro O A₁ A₂ A₃ M₁ M₂ M₃ _ _ _ _ _ _ omul amul₁ amul₂ amul₃ ω₁ ω₂ ω_inf e₁ e₂ e_inf
      k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Y m1 m2 m3 h1 h2 h3 hY hW ⟨fA, gA, a1, a2, a3⟩ ⟨fB, gB, b1, b2, b3⟩
      ⟨x, y, hk⟩ ⟨v₁, v₂, hF⟩
    have ZA := P3 omul amul₁ amul₂ amul₃ ω₁ ω₂ ω_inf e₁ e₂ e_inf k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Y
      m1 m2 m3 h1 h2 h3 hY hW x y fA gA v₁ v₂
    have ZB := P3 omul amul₁ amul₂ amul₃ ω₁ ω₂ ω_inf e₁ e₂ e_inf k₁ k₂ k₃ ρ₁ ρ₂ ρ₃ Y
      m1 m2 m3 h1 h2 h3 hY hW x y fB gB v₁ v₂
    rw [a1, a2, a3, hk] at ZA
    rw [b1, b2, b3, hk] at ZB
    have hA := hF _ ZA
    have hB := hF _ ZB
    exact ⟨by linear_combination (-1 : R) * hA, by linear_combination (-1 : R) * hB,
      by linear_combination hB - hA⟩
  · intro O A₁ A₂ A₃ e₁ e₂ e_inf ω₁ ω₂ ω_inf k hR x y f g
    rw [hR f g]
    ring
  · intro A O A₁ A₂ A₃ M₁ M₂ M_ten M_fus _ _ _ _ _ _ _ _ amul ω omul amul₁ amul₂ amul₃
      ω₁ ω₂ ω_inf e₁ e₂ e_inf k k_ten k_fus ρ₁ ρ₂ ρ_ten σ₁ σ₂ σ_fus Φ Y h1 h2 h3 hΦ hD
      ⟨x, y, a, b, hxy⟩ ⟨v₁, v₂, hF⟩ m1 m2 m3 s1 s2 s3 hY hW ⟨fA, gA, a1, a2, a3⟩
      ⟨x', y', hk⟩ ⟨w₁, w₂, hG⟩
    have K := P1 amul ω k k ρ₁ ρ₂ ρ_ten Φ h1 h2 h3.1 hΦ hD x y a b v₁ v₂
    rw [h3.2] at K
    have K4 := congrArg (fun t => t - ρ_ten (br x y) (amul a b) (Φ v₁ v₂)) K
    simp only [add_sub_cancel_left] at K4
    have Z : (k_ten - (k + k)) • Φ v₁ v₂ = 0 := by
      rw [show k_ten - (k + k) = k_ten * (κ x y * ω a b) - (k + k) * (κ x y * ω a b) by
        rw [hxy]; ring, ← mul_assoc, ← mul_assoc, sub_smul, K4, sub_self]
    have ht := sub_eq_zero.mp (hF _ Z)
    have ZA := P3 omul amul₁ amul₂ amul₃ ω₁ ω₂ ω_inf e₁ e₂ e_inf k k k_fus σ₁ σ₂ σ_fus Y
      m1 m2 m3 s1 s2 s3 hY hW x' y' fA gA w₁ w₂
    rw [a1, a2, a3, hk] at ZA
    have hf := hG _ ZA
    have hf' : k_fus = k := by linear_combination hf
    refine ⟨ht, hf', by rw [ht, hf']; ring, ?_⟩
    rw [ht, hf']
    constructor
    · intro h; linear_combination h
    · intro h; rw [h]; ring

end OMA.X267456

theorem OMA.solution : type_of% @OMA.S_mo_267456.main := OMA.X267456.solution'
