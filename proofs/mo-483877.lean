import OMAStatements.S_mo_483877
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_483877

namespace OMA.P_mo_483877

lemma retract {Γ M P : Type} [Group Γ] [Group M] [Group P]
    [MulDistribMulAction Γ M] [MulDistribMulAction Γ P]
    (j : M →* P) (r : P →* M)
    (hre : IsEquivariant Γ r) (hr : ∀ m : M, r (j m) = m)
    (a b : Γ → M) (h : Cohomologous (j ∘ a) (j ∘ b)) :
    Cohomologous a b := by
  obtain ⟨g, hg⟩ := h
  refine ⟨r g, fun σ => ?_⟩
  have h' := congrArg r (hg σ)
  simpa only [Function.comp_apply, map_mul, map_inv, hr, hre σ g] using h'

lemma lift {Γ P G : Type} [Group Γ] [Group P] [Group G]
    [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
    (ι : P →* G) (hi : Function.Injective ι) (he : IsEquivariant Γ ι)
    (a b : Γ → P) (hl : HasBruhatLifting ι a)
    (h : Cohomologous (ι ∘ a) (ι ∘ b)) : Cohomologous a b := by
  obtain ⟨g, hg⟩ := h
  have hg' (σ : Γ) : ι (b σ) = g⁻¹ * ι (a σ) * (σ • g) := hg σ
  obtain ⟨p, hp⟩ := hl g (fun σ => by
    refine ⟨b σ * (a σ)⁻¹, ?_⟩
    change ι (a σ) * (σ • g) * (ι (a σ))⁻¹ = _
    rw [map_mul, map_inv, hg']
    group)
  refine ⟨p⁻¹, fun σ => hi ?_⟩
  have hf := hp σ
  change ι (a σ) * (σ • (g * ι p)) * (ι (a σ))⁻¹ = g * ι p at hf
  rw [smul_mul'] at hf
  calc
    ι (b σ) = g⁻¹ * ι (a σ) * (σ • g) := hg' σ
    _ = g⁻¹ * (ι (a σ) * ((σ • g) * (σ • ι p)) * (ι (a σ))⁻¹) *
          ι (a σ) * (σ • ι p)⁻¹ := by group
    _ = ι p * ι (a σ) * (σ • ι p)⁻¹ := by rw [hf]; group
    _ = ι ((p⁻¹)⁻¹ * a σ * (σ • p⁻¹)) := by
      simp only [map_mul, map_inv, inv_inv, smul_inv', he σ p]

end OMA.P_mo_483877

open OMA.P_mo_483877

theorem OMA.solution : type_of% @OMA.S_mo_483877.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ M P _ _ _ _ _ j r hj hr hret a b ha hb h
    exact retract j r hr hret a b h
  · intro Γ P G _ _ _ _ _ ι hi he a b ha hb hl h
    exact lift ι hi he a b hl h
  · intro Γ M P G _ _ _ _ _ _ _ j r ι hi hj hr he hret a b ha hb hl h
    apply retract j r hr hret a b
    exact lift ι hi he (j ∘ a) (j ∘ b) hl h
  · intro K _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X Y hX hY
      rcases hX with ⟨hc, ha, hd⟩
      rcases hY with ⟨hc', ha', hd'⟩
      refine ⟨?_, ?_, ?_⟩
      · simpa [IsGL2, mat2Det, hc] using mul_ne_zero ha hd
      · simp [IsTorus2, borelProj, ha, hd]
      · simp [borelProj, mat2Mul, hc, hc']
    · intro T hT
      rcases hT with ⟨hb, hc, ha, hd⟩
      refine ⟨⟨hc, ha, hd⟩, ?_⟩
      cases T
      simp_all [borelProj]
    · intro X hX
      rcases hX with ⟨hc, ha, hd⟩
      refine ⟨borelProj X, ⟨1, X.b / X.a, 0, 1⟩, ?_, ?_, ?_⟩
      · simp [IsTorus2, borelProj, ha, hd]
      · simp [IsUnip2]
      · cases X
        simp_all [borelProj, mat2Mul, mul_div_cancel₀]
    · intro x y h
      rcases h with hx | hy
      · exact ⟨⟨x, 0, y, 1⟩, by simpa [IsGL2, mat2Det] using hx, rfl, rfl⟩
      · exact ⟨⟨x, 1, y, 0⟩, by simpa [IsGL2, mat2Det] using hy, rfl, rfl⟩
  · intro K _ σ h2 hadd hmul hone hinv u hu
    refine ⟨u / 2, ?_⟩
    have hs2 : σ (2 : K) = 2 := by
      rw [show (2 : K) = 1 + 1 by ring, hadd, hone]
    have hdiv : (2 : K) * (u / 2) = u := mul_div_cancel₀ u h2
    have hsdiv : (2 : K) * σ (u / 2) = σ u := by
      have hh := congrArg σ hdiv
      rw [hmul, hs2] at hh
      exact hh
    apply mul_left_cancel₀ h2
    rw [mul_sub, hdiv, hsdiv]
    linear_combination hu
