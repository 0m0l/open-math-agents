import OMAStatements.S_mo_149449

open OMA.S_mo_149449

namespace OMA.P_mo_149449

theorem unique_iff {V : Type*} [Nonempty V] (p : V → Prop) :
    (∃ z, ∀ y, p y → y = z) ↔
      (∀ y₁ y₂, p y₁ → p y₂ → y₁ = y₂) := by
  classical
  constructor
  · rintro ⟨z, hz⟩ y₁ y₂ h₁ h₂
    exact (hz y₁ h₁).trans (hz y₂ h₂).symm
  · intro h
    by_cases hp : ∃ y, p y
    · obtain ⟨z, hz⟩ := hp
      exact ⟨z, fun y hy => h y z hy hz⟩
    · exact ⟨Classical.choice inferInstance, fun y hy => (hp ⟨y, hy⟩).elim⟩

end OMA.P_mo_149449

open OMA.P_mo_149449

theorem OMA.solution : type_of% @OMA.S_mo_149449.main := by
  intro V _ mem Code memVar eqVar impCode andCode iffCode allCode exCode Sat
    hmem heq himp hand hiff hall hex
  dsimp only
  refine (fun hs hr => ⟨hs, hr, ?consequence⟩) ?separation ?replacement
  case separation =>
    intro φ ρ h₁
    simp (disch := decide) only [hall, hex, hiff, hand, hmem, Function.update_self,
      Function.update_of_ne]
    simp only [Function.update_comm (by decide : (1 : ℕ) ≠ 2), h₁]
  case replacement =>
    intro φ ρ h₁ h₄
    simp (disch := decide) only [hall, hex, himp, hiff, hand, hmem, heq,
      Function.update_self, Function.update_of_ne]
    simp only [Function.update_comm (by decide : (4 : ℕ) ≠ 3),
      Function.update_comm (by decide : (1 : ℕ) ≠ 3),
      Function.update_comm (by decide : (1 : ℕ) ≠ 2),
      Function.update_comm (by decide : (3 : ℕ) ≠ 2), h₁, h₄, unique_iff]
  case consequence =>
    intro sep rep φ ρ
    exact ⟨fun h₁ => (hs φ ρ h₁).2 (sep φ ρ),
      fun h₁ h₄ => (hr φ ρ h₁ h₄).2 (rep φ ρ)⟩
