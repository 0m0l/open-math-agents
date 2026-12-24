import OMAStatements.S_mo_149449
import Mathlib.Data.Set.Basic

theorem OMA.solution : type_of% @OMA.S_mo_149449.main := by
  intro V hne mem Code memVar eqVar impCode andCode iffCode allCode exCode Sat
    hmem heq himp hand hiff hall hex sepCode repCode
  have hsep : ∀ (φ : Code) (ρ : ℕ → V),
      (∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) →
      (Sat (sepCode φ) ρ ↔
        ∀ a : V, ∃ b : V, ∀ x : V,
          mem x b ↔ (mem x a ∧ Sat φ (Function.update (Function.update ρ 0 a) 2 x))) := by
    intro φ ρ hind1
    dsimp only [sepCode]
    simp only [hall, hex, hiff, hand, hmem]
    refine forall_congr' fun a => exists_congr fun b => forall_congr' fun x => ?_
    have hcomm : Function.update (Function.update (Function.update ρ 0 a) 1 b) 2 x =
        Function.update (Function.update (Function.update ρ 0 a) 2 x) 1 b :=
      Function.update_comm (by decide : (1 : ℕ) ≠ 2) b x (Function.update ρ 0 a)
    simp only [Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    rw [hcomm, hind1]
  have hrep : ∀ (φ : Code) (ρ : ℕ → V),
      (∀ σ x, Sat φ (Function.update σ 1 x) ↔ Sat φ σ) →
      (∀ σ x, Sat φ (Function.update σ 4 x) ↔ Sat φ σ) →
      (Sat (repCode φ) ρ ↔
        ∀ a : V,
          (∀ x : V, mem x a → ∀ y₁ y₂ : V,
            Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₁) →
            Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₂) →
            y₁ = y₂) →
          ∃ b : V, ∀ y : V,
            mem y b ↔ ∃ x : V, mem x a ∧
              Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y)) := by
    intro φ ρ hind1 hind4
    dsimp only [repCode]
    simp only [hall, hex, himp, hiff, hand, hmem, heq]
    refine forall_congr' fun a => ?_
    have hfun_iff :
        (∀ x : V, mem (Function.update (Function.update ρ 0 a) 2 x 2)
            (Function.update (Function.update ρ 0 a) 2 x 0) →
          ∃ z : V, ∀ y : V,
            Sat φ (Function.update (Function.update (Function.update (Function.update ρ 0 a) 2 x) 4 z) 3 y) →
            Function.update (Function.update (Function.update (Function.update ρ 0 a) 2 x) 4 z) 3 y 3 =
            Function.update (Function.update (Function.update (Function.update ρ 0 a) 2 x) 4 z) 3 y 4) ↔
        (∀ x : V, mem x a → ∀ y₁ y₂ : V,
          Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₁) →
          Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₂) →
          y₁ = y₂) := by
      refine forall_congr' fun x => ?_
      simp only [Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 3)]
      refine imp_congr_right fun _ => ?_
      have hcomm43 : ∀ z y : V,
          Sat φ (Function.update (Function.update (Function.update (Function.update ρ 0 a) 2 x) 4 z) 3 y) ↔
          Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y) := by
        intro z y
        rw [Function.update_comm (by decide : (4 : ℕ) ≠ 3), hind4]
      simp_rw [hcomm43]
      constructor
      · rintro ⟨z, hz⟩ y₁ y₂ h₁ h₂
        exact (hz y₁ h₁).trans (hz y₂ h₂).symm
      · intro huniq
        by_cases hex_y : ∃ y₀ : V, Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y₀)
        · obtain ⟨y₀, hy₀⟩ := hex_y
          exact ⟨y₀, fun y hy => huniq y y₀ hy hy₀⟩
        · obtain ⟨v₀⟩ := hne
          refine ⟨v₀, fun y hy => (hex_y ⟨y, hy⟩).elim⟩
    have hconcl_iff :
        (∃ b : V, ∀ y : V,
          mem (Function.update (Function.update (Function.update ρ 0 a) 1 b) 3 y 3)
              (Function.update (Function.update (Function.update ρ 0 a) 1 b) 3 y 1) ↔
          ∃ x : V,
            mem (Function.update (Function.update (Function.update (Function.update ρ 0 a) 1 b) 3 y) 2 x 2)
                (Function.update (Function.update (Function.update (Function.update ρ 0 a) 1 b) 3 y) 2 x 0) ∧
            Sat φ (Function.update (Function.update (Function.update (Function.update ρ 0 a) 1 b) 3 y) 2 x)) ↔
        (∃ b : V, ∀ y : V,
          mem y b ↔ ∃ x : V, mem x a ∧
            Sat φ (Function.update (Function.update (Function.update ρ 0 a) 2 x) 3 y)) := by
      refine exists_congr fun b => forall_congr' fun y => ?_
      simp only [Function.update_self,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun _ => ?_)
      rw [Function.update_comm (by decide : (3 : ℕ) ≠ 2),
        Function.update_comm (by decide : (1 : ℕ) ≠ 2),
        Function.update_comm (by decide : (1 : ℕ) ≠ 3), hind1]
    exact imp_congr hfun_iff hconcl_iff
  refine ⟨hsep, hrep, ?_⟩
  intro hSepAx hRepAx φ ρ
  exact ⟨fun h1 => (hsep φ ρ h1).mpr (hSepAx φ ρ),
    fun h1 h4 => (hrep φ ρ h1 h4).mpr (hRepAx φ ρ)⟩
